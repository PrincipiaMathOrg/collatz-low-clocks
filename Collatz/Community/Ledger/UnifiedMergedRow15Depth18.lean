import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,15) depth 18: 1071 merged classes

Row (2,15) is `B = 6582034 + 18874368 n` (mali's V J map n-70e7a5cbda).
Depth <= 17 merged classes were formalized separately
(through UnifiedMergedRow15Depth17 n-5459119507); these are the
minimal equal-clock merged classes at depth 18, excluding largest
subclasses:
n = 256, 293, 453, 644, 1260, 1893, 2229, 2476, 2639, 3701, 4756, 4853, 6353, 6693, 7392, 7632, 8284, 9013, 9048, 9101, 9348, 9396, 9579, 9840, 10297, 10324, 10377, 10904, 11017, 11293, 11552, 11589, 11651, 11656, 11789, 11808, 11888, 12085, 12229, 12328, 12673, 12960, 13059, 13061, 13584, 14365, 14376, 15660, 15757, 16248, 16271, 16604, 16821, 16937, 17237, 17248, 17304, 17788, 17889, 18717, 18720, 18736, 18740, 18976, 19352, 19601, 20049, 20192, 20468, 20600, 20604, 20764, 21020, 21025, 21224, 21228, 21769, 22053, 22199, 22497, 22569, 22660, 22845, 22953, 23088, 23092, 23104, 23415, 23500, 23501, 23920, 23961, 24481, 24577, 24692, 24765, 25259, 25552, 25576, 26200, 26408, 26556, 26741, 26957, 27420, 27636, 27712, 28108, 28156, 28684, 29304, 29532, 29557, 29717, 29744, 29751, 29867, 29973, 30181, 30380, 30497, 30552, 30607, 30877, 30940, 31176, 31352, 31637, 31687, 31804, 31897, 31909, 32156, 32232, 32984, 33677, 33752, 34101, 34211, 34357, 34433, 34544, 34981, 35060, 35361, 35907, 36189, 36240, 36259, 36373, 36428, 36592, 36669, 36868, 37032, 37109, 37245, 37308, 37664, 38149, 38533, 38743, 38892, 39080, 39333, 39484, 39621, 40892, 40973, 41269, 42008, 42492, 42705, 42816, 43017, 43296, 43783, 44056, 44232, 44620, 44971, 45132, 45340, 45437, 45488, 45652, 45949, 46057, 46280, 46469, 46640, 46813, 46855, 47421, 47657, 47700, 47976, 48291, 48309, 48656, 49128, 49544, 49963, 50372, 50668, 50877, 50908, 50988, 51445, 52212, 52527, 52823, 52848, 53181, 53641, 53653, 54196, 54293, 54445, 54488, 54569, 54755, 55336, 55348, 55372, 55981, 56421, 56496, 56820, 56976, 57133, 57411, 57437, 57648, 57744, 58085, 58243, 58984, 59360, 59616, 59732, 59941, 60060, 60097, 60136, 60312, 60869, 61589, 61996, 62016, 62368, 63468, 63565, 63744, 64171, 64209, 64325, 64819, 64820, 65112, 65549, 65845, 65869, 66155, 66368, 66528, 66784, 67196, 67696, 68245, 68384, 68495, 68523, 68528, 68572, 68837, 68867, 68944, 69005, 69216, 69684, 70088, 70184, 70264, 70525, 70549, 70912, 70915, 70949, 71016, 71063, 71197, 71372, 72833, 73249, 73389, 74615, 74988, 75160, 75185, 75296, 75409, 75524, 75608, 76149, 76220, 76412, 76493, 76597, 76704, 76833, 77219, 77525, 77552, 77659, 77767, 78077, 78416, 78925, 78980, 79192, 80040, 80348, 80380, 80389, 80668, 80940, 81680, 81980, 82205, 82501, 83280, 83964, 84588, 84695, 84917, 85016, 85192, 85365, 85384, 85472, 86165, 86441, 86452, 86479, 86572, 86623, 86845, 87392, 88660, 89040, 89296, 89301, 89333, 89468, 89621, 90028, 91104, 91676, 91813, 91900, 92376, 92760, 92917, 93148, 93239, 93245, 93609, 93868, 94167, 94277, 94309, 94388, 94749, 95045, 95488, 95525, 95600, 96099, 96197, 96208, 96672, 97456, 97845, 98088, 98421, 98624, 98693, 99031, 99253, 99613, 99709, 99944, 100096, 100172, 100407, 100629, 100649, 100779, 100853, 101529, 101708, 102080, 102101, 102448, 102467, 102800, 102821, 102892, 102941, 103069, 103180, 103237, 103563, 104335, 104668, 104936, 105345, 105669, 105861, 106051, 106277, 107057, 107077, 107152, 107393, 107572, 107984, 108096, 108605, 109089, 109265, 109772, 110060, 110251, 110557, 110620, 110813, 111156, 111276, 111367, 111875, 112073, 112144, 112215, 112752, 112960, 113288, 113804, 113808, 113861, 114268, 114373, 114520, 114620, 115115, 115240, 115365, 116192, 116220, 116252, 116752, 116813, 116876, 117104, 117200, 118185, 118189, 118461, 119013, 119116, 119221, 119425, 119573, 119592, 119708, 119971, 120216, 120229, 120416, 120727, 120784, 121168, 121376, 121493, 121533, 121580, 121604, 121605, 123104, 123548, 123557, 123585, 123685, 123725, 123735, 124576, 124701, 124983, 125173, 125205, 125444, 125885, 126072, 126588, 126621, 126733, 127735, 127753, 128120, 128193, 128216, 129544, 129716, 129888, 130049, 130149, 130533, 130565, 130668, 130704, 130796, 131224, 131229, 131412, 131633, 131856, 132044, 132097, 132572, 132749, 132849, 132960, 133885, 134704, 134813, 134941, 135541, 136364, 136440, 136508, 136728, 136885, 136919, 136965, 137192, 137220, 137460, 138547, 138885, 138949, 139185, 139305, 139740, 140205, 140208, 140956, 141379, 141525, 141565, 141607, 141661, 141664, 141712, 142529, 142640, 142696, 143412, 144161, 145128, 145276, 145317, 146493, 146604, 147076, 147165, 147349, 147616, 147869, 147980, 148141, 148177, 148353, 148537, 148551, 148661, 148685, 148693, 150020, 150111, 150432, 150848, 151056, 151260, 151609, 151664, 152605, 152784, 152901, 152920, 153003, 153669, 154109, 154152, 154229, 154432, 154488, 154797, 154976, 155080, 155380, 155408, 155460, 155491, 155557, 156061, 156587, 157008, 157101, 157501, 157597, 158053, 159063, 159128, 159532, 159952, 160032, 160348, 160472, 160476, 160995, 161068, 161461, 161613, 161656, 162160, 162181, 162257, 162301, 162497, 163201, 163580, 163587, 163848, 164648, 164780, 165744, 166044, 166068, 166183, 166343, 166380, 166699, 166924, 167376, 168133, 168232, 168485, 169080, 169096, 169184, 169413, 169805, 169996, 170021, 170764, 171341, 171593, 172237, 172311, 172533, 172717, 172759, 172981, 173057, 173164, 173221, 173833, 173957, 174396, 174540, 174600, 175097, 175480, 175631, 176025, 176236, 176284, 176776, 176845, 177101, 177185, 177291, 177511, 177549, 177968, 178119, 178184, 178365, 178476, 178484, 178563, 179085, 179312, 179741, 179779, 180417, 180429, 180456, 180497, 180583, 180972, 181388, 181800, 182077, 182581, 182757, 184049, 184061, 184316, 184528, 184619, 184801, 185385, 185432, 186136, 186512, 186649, 186688, 186776, 186804, 186811, 186892, 187331, 187480, 187572, 187664, 188843, 189061, 189136, 189188, 189212, 189225, 189356, 189373, 189444, 189669, 189721, 189925, 190213, 190408, 190748, 190892, 190919, 191105, 191216, 191937, 192556, 192829, 193269, 193704, 193868, 194105, 194129, 194460, 194684, 195415, 196016, 196057, 196060, 196356, 196493, 196612, 197024, 197136, 198165, 198215, 198252, 198437, 198504, 198508, 198680, 198772, 199044, 199512, 199701, 199911, 200067, 200333, 200357, 200524, 200885, 201001, 201072, 201213, 201221, 201831, 201917, 202000, 202673, 202809, 202844, 203308, 203560, 203601, 203637, 203928, 204729, 205013, 205124, 205199, 205420, 205853, 205867, 205916, 206112, 206149, 206240, 206781, 207384, 207453, 207649, 207840, 208045, 208053, 208071, 208156, 208157, 208244, 208257, 208261, 208465, 208613, 209020, 209432, 209841, 209952, 210109, 210236, 210237, 210652, 210957, 211120, 211296, 211387, 211397, 211508, 211613, 211797, 212067, 212257, 212261, 212331, 212429, 212460, 212609, 212613, 212995, 213108, 213260, 213452, 213512, 213608, 213801, 213861, 214245, 214320, 214869, 215300, 216257, 216280, 216329, 216573, 216808, 216919, 216925, 217109, 217220, 217804, 217973, 218444, 218768, 218868, 219036, 219124, 219272, 219296, 219401, 219573, 219820, 219864, 220572, 220792, 220825, 220932, 220971, 221097, 221196, 221284, 221541, 221649, 221728, 221760, 221965, 222236, 222793, 223013, 223067, 223915, 224216, 225357, 225539, 225797, 225944, 226036, 226371, 226469, 226704, 226760, 226893, 227361, 227895, 227932, 228119, 228188, 228365, 228440, 228661, 228773, 228780, 228789, 228988, 229080, 229996, 230037, 230161, 230343, 230813, 231189, 231573, 231869, 231908, 232396, 232628, 232988, 233169, 233240, 233336, 233341, 233901, 234243, 234417, 234492, 234528, 234700, 235056, 235100, 235720, 235783, 235824, 236291, 236765, 236980, 237169, 237511, 237544, 237812, 237941, 238140, 238145, 238312, 239101, 239472, 239769, 239888, 240748, 241417, 241673, 241941, 241960, 241972, 242109, 242140, 242841, 243288, 243445, 243472, 243609, 243636, 245095, 246020, 246245, 246353, 246561, 246580, 246723, 246749, 247028, 247169, 247805, 248201, 248264, 248289, 248344, 248475, 248585, 248587, 248809, 248981, 249068, 249500, 249811, 250147, 250243, 250244, 250612, 250913, 250996, 251093, 251273, 251329, 251912, 252485, 252932, 252969, 253225, 253228, 253484, 253772, 253920, 254233, 254396, 254784, 255037, 255457, 255939, 256069, 256416, 256573, 256708, 256892, 256939, 257229, 257665, 257760, 257797, 258021, 258044, 258045, 258460, 259271, 259421, 259545, 259676, 259716, 259737, 259767, 259773, 259884, 260099, 260137, 260393, 260532, 260684, 261027, 261249, 261588, 261684, 261975, 261996, 262032 (mod 262144).
Arms `B` and `9B-1` meet at equal clock 39, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 1071/262144 of row parameter,
pairwise disjoint, disjoint from depth <= 17 classes and from
mali's largest paid row-15 class `n = 2 (mod 4)`; the
187 further depth-18 minimal classes n = 2474, 4474, 6594, 6962, 8058, 8614, 10546, 13882, 15522, 16266, 21322, 21978, 22994, 23362, 23730, 24114, 25446, 27786, 27858, 28706, 32466, 34250, 35922, 36318, 36642, 38402, 40226, 41938, 42942, 43386, 45874, 46802, 46910, 47474, 47650, 52106, 57498, 58946, 59570, 62402, 63002, 64450, 64486, 64546, 65254, 65594, 65698, 66770, 68202, 69954, 73682, 73994, 75554, 77638, 79198, 80570, 81786, 83010, 84274, 84690, 84838, 85066, 85506, 85990, 87178, 88262, 89250, 89338, 90078, 90750, 90818, 91826, 92674, 94054, 97986, 102074, 102914, 102978, 105410, 111810, 111850, 113954, 114074, 115002, 116786, 117158, 118834, 120530, 123878, 127546, 128378, 130866, 132418, 134986, 135010, 135842, 136250, 138298, 139810, 142194, 147634, 147882, 148606, 148730, 151218, 152154, 152250, 152610, 153666, 153822, 155570, 155714, 157122, 157798, 157946, 158090, 159718, 159794, 160434, 160546, 162106, 163034, 167742, 169666, 174642, 175802, 177210, 179522, 184938, 186690, 191974, 194626, 196930, 198362, 198474, 199134, 200058, 200410, 200742, 201002, 202546, 202858, 203082, 207874, 210398, 212442, 214722, 218906, 218978, 219074, 219090, 219698, 221562, 221578, 222394, 224050, 224106, 226186, 226482, 226514, 227250, 227774, 227778, 229826, 231458, 232226, 232574, 233018, 235066, 237386, 238082, 239210, 240522, 241370, 247782, 247986, 248834, 251366, 252962, 253730, 255718, 256162, 258610, 258974, 260250, 260490, 260582 (mod 262144)
are largest subclasses and were excluded. Ternary overlap not
computed, no net coverage claimed. Rest of row, both callbacks,
Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow15Depth18
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 256 (mod 262144): B = 4838420242 (mod 4947802324992), clock 39, endpoint 10229105 + 10460353203 z. -/
def route0 : Chain :=
  ⟨⟨4838420242, 4947802324992⟩, 39, [], 39⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4838420242 4947802324992 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 293 (mod 262144): B = 5536771858 (mod 4947802324992), clock 39, endpoint 11705519 + 10460353203 z. -/
def route1 : Chain :=
  ⟨⟨5536771858, 4947802324992⟩, 39, [], 39⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5536771858 4947802324992 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 453 (mod 262144): B = 8556670738 (mod 4947802324992), clock 39, endpoint 162810101 + 94143178827 z. -/
def route2 : Chain :=
  ⟨⟨8556670738, 4947802324992⟩, 39, [], 39⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8556670738 4947802324992 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 644 (mod 262144): B = 12161675026 (mod 4947802324992), clock 39, endpoint 77134499 + 31381059609 z. -/
def route3 : Chain :=
  ⟨⟨12161675026, 4947802324992⟩, 39, [], 39⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12161675026 4947802324992 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 1260 (mod 262144): B = 23788285714 (mod 4947802324992), clock 39, endpoint 16763933 + 3486784401 z. -/
def route4 : Chain :=
  ⟨⟨23788285714, 4947802324992⟩, 39, [], 39⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23788285714 4947802324992 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1893 (mod 262144): B = 35735760658 (mod 4947802324992), clock 39, endpoint 75550448 + 10460353203 z. -/
def route5 : Chain :=
  ⟨⟨35735760658, 4947802324992⟩, 39, [], 39⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35735760658 4947802324992 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 2229 (mod 262144): B = 42077548306 (mod 4947802324992), clock 39, endpoint 88957883 + 10460353203 z. -/
def route6 : Chain :=
  ⟨⟨42077548306, 4947802324992⟩, 39, [], 39⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42077548306 4947802324992 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 2476 (mod 262144): B = 46739517202 (mod 4947802324992), clock 39, endpoint 98813945 + 10460353203 z. -/
def route7 : Chain :=
  ⟨⟨46739517202, 4947802324992⟩, 39, [], 39⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46739517202 4947802324992 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 2639 (mod 262144): B = 49816039186 (mod 4947802324992), clock 39, endpoint 105318146 + 10460353203 z. -/
def route8 : Chain :=
  ⟨⟨49816039186, 4947802324992⟩, 39, [], 39⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49816039186 4947802324992 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 3701 (mod 262144): B = 69860618002 (mod 4947802324992), clock 39, endpoint 3987770879 + 282429536481 z. -/
def route9 : Chain :=
  ⟨⟨69860618002, 4947802324992⟩, 39, [], 39⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69860618002 4947802324992 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 4756 (mod 262144): B = 89773076242 (mod 4947802324992), clock 39, endpoint 63264323 + 3486784401 z. -/
def route10 : Chain :=
  ⟨⟨89773076242, 4947802324992⟩, 39, [], 39⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89773076242 4947802324992 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 4853 (mod 262144): B = 91603889938 (mod 4947802324992), clock 39, endpoint 193663568 + 10460353203 z. -/
def route11 : Chain :=
  ⟨⟨91603889938, 4947802324992⟩, 39, [], 39⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91603889938 4947802324992 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 6353 (mod 262144): B = 119915441938 (mod 4947802324992), clock 39, endpoint 28168688 + 1162261467 z. -/
def route12 : Chain :=
  ⟨⟨119915441938, 4947802324992⟩, 39, [], 39⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119915441938 4947802324992 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 6693 (mod 262144): B = 126332727058 (mod 4947802324992), clock 39, endpoint 2403767117 + 94143178827 z. -/
def route13 : Chain :=
  ⟨⟨126332727058, 4947802324992⟩, 39, [], 39⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126332727058 4947802324992 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 7392 (mod 262144): B = 139525910290 (mod 4947802324992), clock 39, endpoint 98325830 + 3486784401 z. -/
def route14 : Chain :=
  ⟨⟨139525910290, 4947802324992⟩, 39, [], 39⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139525910290 4947802324992 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 7632 (mod 262144): B = 144055758610 (mod 4947802324992), clock 39, endpoint 913662686 + 31381059609 z. -/
def route15 : Chain :=
  ⟨⟨144055758610, 4947802324992⟩, 39, [], 39⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144055758610 4947802324992 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 8284 (mod 262144): B = 156361846546 (mod 4947802324992), clock 39, endpoint 330571037 + 10460353203 z. -/
def route16 : Chain :=
  ⟨⟨156361846546, 4947802324992⟩, 39, [], 39⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 156361846546 4947802324992 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 9013 (mod 262144): B = 170121260818 (mod 4947802324992), clock 39, endpoint 1078981148 + 31381059609 z. -/
def route17 : Chain :=
  ⟨⟨170121260818, 4947802324992⟩, 39, [], 39⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 170121260818 4947802324992 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 9048 (mod 262144): B = 170781863698 (mod 4947802324992), clock 39, endpoint 120352331 + 3486784401 z. -/
def route18 : Chain :=
  ⟨⟨170781863698, 4947802324992⟩, 39, [], 39⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 170781863698 4947802324992 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 9101 (mod 262144): B = 171782205202 (mod 4947802324992), clock 39, endpoint 363171854 + 10460353203 z. -/
def route19 : Chain :=
  ⟨⟨171782205202, 4947802324992⟩, 39, [], 39⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 171782205202 4947802324992 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 9348 (mod 262144): B = 176444174098 (mod 4947802324992), clock 39, endpoint 1119083744 + 31381059609 z. -/
def route20 : Chain :=
  ⟨⟨176444174098, 4947802324992⟩, 39, [], 39⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 176444174098 4947802324992 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 9396 (mod 262144): B = 177350143762 (mod 4947802324992), clock 39, endpoint 41660363 + 1162261467 z. -/
def route21 : Chain :=
  ⟨⟨177350143762, 4947802324992⟩, 39, [], 39⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 177350143762 4947802324992 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 9579 (mod 262144): B = 180804153106 (mod 4947802324992), clock 39, endpoint 382245527 + 10460353203 z. -/
def route22 : Chain :=
  ⟨⟨180804153106, 4947802324992⟩, 39, [], 39⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 180804153106 4947802324992 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 9840 (mod 262144): B = 185730363154 (mod 4947802324992), clock 39, endpoint 43628915 + 1162261467 z. -/
def route23 : Chain :=
  ⟨⟨185730363154, 4947802324992⟩, 39, [], 39⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 185730363154 4947802324992 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 10297 (mod 262144): B = 194355949330 (mod 4947802324992), clock 39, endpoint 3698063444 + 94143178827 z. -/
def route24 : Chain :=
  ⟨⟨194355949330, 4947802324992⟩, 39, [], 39⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 194355949330 4947802324992 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 10324 (mod 262144): B = 194865557266 (mod 4947802324992), clock 39, endpoint 137324441 + 3486784401 z. -/
def route25 : Chain :=
  ⟨⟨194865557266, 4947802324992⟩, 39, [], 39⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 194865557266 4947802324992 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 10377 (mod 262144): B = 195865898770 (mod 4947802324992), clock 39, endpoint 1242264554 + 31381059609 z. -/
def route26 : Chain :=
  ⟨⟨195865898770, 4947802324992⟩, 39, [], 39⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 195865898770 4947802324992 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 10904 (mod 262144): B = 205812690706 (mod 4947802324992), clock 39, endpoint 48346346 + 1162261467 z. -/
def route27 : Chain :=
  ⟨⟨205812690706, 4947802324992⟩, 39, [], 39⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205812690706 4947802324992 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 11017 (mod 262144): B = 207945494290 (mod 4947802324992), clock 39, endpoint 1318878470 + 31381059609 z. -/
def route28 : Chain :=
  ⟨⟨207945494290, 4947802324992⟩, 39, [], 39⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 207945494290 4947802324992 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 11293 (mod 262144): B = 213154819858 (mod 4947802324992), clock 39, endpoint 450639407 + 10460353203 z. -/
def route29 : Chain :=
  ⟨⟨213154819858, 4947802324992⟩, 39, [], 39⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 213154819858 4947802324992 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 11552 (mod 262144): B = 218043281170 (mod 4947802324992), clock 39, endpoint 460974305 + 10460353203 z. -/
def route30 : Chain :=
  ⟨⟨218043281170, 4947802324992⟩, 39, [], 39⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 218043281170 4947802324992 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 11589 (mod 262144): B = 218741632786 (mod 4947802324992), clock 39, endpoint 462450719 + 10460353203 z. -/
def route31 : Chain :=
  ⟨⟨218741632786, 4947802324992⟩, 39, [], 39⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 218741632786 4947802324992 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 11651 (mod 262144): B = 219911843602 (mod 4947802324992), clock 39, endpoint 464924711 + 10460353203 z. -/
def route32 : Chain :=
  ⟨⟨219911843602, 4947802324992⟩, 39, [], 39⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 219911843602 4947802324992 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 11656 (mod 262144): B = 220006215442 (mod 4947802324992), clock 39, endpoint 155041409 + 3486784401 z. -/
def route33 : Chain :=
  ⟨⟨220006215442, 4947802324992⟩, 39, [], 39⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 220006215442 4947802324992 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 11789 (mod 262144): B = 222516506386 (mod 4947802324992), clock 39, endpoint 1411294004 + 31381059609 z. -/
def route34 : Chain :=
  ⟨⟨222516506386, 4947802324992⟩, 39, [], 39⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 222516506386 4947802324992 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 11808 (mod 262144): B = 222875119378 (mod 4947802324992), clock 39, endpoint 471189494 + 10460353203 z. -/
def route35 : Chain :=
  ⟨⟨222875119378, 4947802324992⟩, 39, [], 39⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 222875119378 4947802324992 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 11888 (mod 262144): B = 224385068818 (mod 4947802324992), clock 39, endpoint 158127248 + 3486784401 z. -/
def route36 : Chain :=
  ⟨⟨224385068818, 4947802324992⟩, 39, [], 39⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 224385068818 4947802324992 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 12085 (mod 262144): B = 228103319314 (mod 4947802324992), clock 39, endpoint 1446727940 + 31381059609 z. -/
def route37 : Chain :=
  ⟨⟨228103319314, 4947802324992⟩, 39, [], 39⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 228103319314 4947802324992 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 12229 (mod 262144): B = 230821228306 (mod 4947802324992), clock 39, endpoint 4391898212 + 94143178827 z. -/
def route38 : Chain :=
  ⟨⟨230821228306, 4947802324992⟩, 39, [], 39⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 230821228306 4947802324992 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 12328 (mod 262144): B = 232689790738 (mod 4947802324992), clock 39, endpoint 54659900 + 1162261467 z. -/
def route39 : Chain :=
  ⟨⟨232689790738, 4947802324992⟩, 39, [], 39⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 232689790738 4947802324992 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 12673 (mod 262144): B = 239201447698 (mod 4947802324992), clock 39, endpoint 1517116979 + 31381059609 z. -/
def route40 : Chain :=
  ⟨⟨239201447698, 4947802324992⟩, 39, [], 39⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 239201447698 4947802324992 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 12960 (mod 262144): B = 244618391314 (mod 4947802324992), clock 39, endpoint 172385948 + 3486784401 z. -/
def route41 : Chain :=
  ⟨⟨244618391314, 4947802324992⟩, 39, [], 39⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 244618391314 4947802324992 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 13059 (mod 262144): B = 246486953746 (mod 4947802324992), clock 39, endpoint 57900917 + 1162261467 z. -/
def route42 : Chain :=
  ⟨⟨246486953746, 4947802324992⟩, 39, [], 39⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 246486953746 4947802324992 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 13061 (mod 262144): B = 246524702482 (mod 4947802324992), clock 39, endpoint 1563564161 + 31381059609 z. -/
def route43 : Chain :=
  ⟨⟨246524702482, 4947802324992⟩, 39, [], 39⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 246524702482 4947802324992 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 13584 (mod 262144): B = 256395996946 (mod 4947802324992), clock 39, endpoint 542057366 + 10460353203 z. -/
def route44 : Chain :=
  ⟨⟨256395996946, 4947802324992⟩, 39, [], 39⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 256395996946 4947802324992 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 14365 (mod 262144): B = 271136878354 (mod 4947802324992), clock 39, endpoint 15476985110 + 282429536481 z. -/
def route45 : Chain :=
  ⟨⟨271136878354, 4947802324992⟩, 39, [], 39⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 271136878354 4947802324992 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 14376 (mod 262144): B = 271344496402 (mod 4947802324992), clock 39, endpoint 191220203 + 3486784401 z. -/
def route46 : Chain :=
  ⟨⟨271344496402, 4947802324992⟩, 39, [], 39⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 271344496402 4947802324992 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 15660 (mod 262144): B = 295579184914 (mod 4947802324992), clock 39, endpoint 1874688482 + 31381059609 z. -/
def route47 : Chain :=
  ⟨⟨295579184914, 4947802324992⟩, 39, [], 39⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 295579184914 4947802324992 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 15757 (mod 262144): B = 297409998610 (mod 4947802324992), clock 39, endpoint 5658900833 + 94143178827 z. -/
def route48 : Chain :=
  ⟨⟨297409998610, 4947802324992⟩, 39, [], 39⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 297409998610 4947802324992 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 16248 (mod 262144): B = 306677313298 (mod 4947802324992), clock 39, endpoint 648359174 + 10460353203 z. -/
def route49 : Chain :=
  ⟨⟨306677313298, 4947802324992⟩, 39, [], 39⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 306677313298 4947802324992 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 16271 (mod 262144): B = 307111423762 (mod 4947802324992), clock 39, endpoint 216425648 + 3486784401 z. -/
def route50 : Chain :=
  ⟨⟨307111423762, 4947802324992⟩, 39, [], 39⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 307111423762 4947802324992 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 16604 (mod 262144): B = 313396588306 (mod 4947802324992), clock 39, endpoint 220854890 + 3486784401 z. -/
def route51 : Chain :=
  ⟨⟨313396588306, 4947802324992⟩, 39, [], 39⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 313396588306 4947802324992 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 16821 (mod 262144): B = 317492326162 (mod 4947802324992), clock 39, endpoint 671223638 + 10460353203 z. -/
def route52 : Chain :=
  ⟨⟨317492326162, 4947802324992⟩, 39, [], 39⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 317492326162 4947802324992 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 16937 (mod 262144): B = 319681752850 (mod 4947802324992), clock 39, endpoint 225284132 + 3486784401 z. -/
def route53 : Chain :=
  ⟨⟨319681752850, 4947802324992⟩, 39, [], 39⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 319681752850 4947802324992 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 17237 (mod 262144): B = 325344063250 (mod 4947802324992), clock 39, endpoint 687823319 + 10460353203 z. -/
def route54 : Chain :=
  ⟨⟨325344063250, 4947802324992⟩, 39, [], 39⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 325344063250 4947802324992 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 17248 (mod 262144): B = 325551681298 (mod 4947802324992), clock 39, endpoint 2064786758 + 31381059609 z. -/
def route55 : Chain :=
  ⟨⟨325551681298, 4947802324992⟩, 39, [], 39⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 325551681298 4947802324992 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 17304 (mod 262144): B = 326608645906 (mod 4947802324992), clock 39, endpoint 76721870 + 1162261467 z. -/
def route56 : Chain :=
  ⟨⟨326608645906, 4947802324992⟩, 39, [], 39⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 326608645906 4947802324992 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 17788 (mod 262144): B = 335743840018 (mod 4947802324992), clock 39, endpoint 236603306 + 3486784401 z. -/
def route57 : Chain :=
  ⟨⟨335743840018, 4947802324992⟩, 39, [], 39⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 335743840018 4947802324992 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 17889 (mod 262144): B = 337650151186 (mod 4947802324992), clock 39, endpoint 2141520383 + 31381059609 z. -/
def route58 : Chain :=
  ⟨⟨337650151186, 4947802324992⟩, 39, [], 39⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 337650151186 4947802324992 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 18717 (mod 262144): B = 353278127890 (mod 4947802324992), clock 39, endpoint 746879879 + 10460353203 z. -/
def route59 : Chain :=
  ⟨⟨353278127890, 4947802324992⟩, 39, [], 39⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 353278127890 4947802324992 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 18720 (mod 262144): B = 353334750994 (mod 4947802324992), clock 39, endpoint 746999588 + 10460353203 z. -/
def route60 : Chain :=
  ⟨⟨353334750994, 4947802324992⟩, 39, [], 39⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 353334750994 4947802324992 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 18736 (mod 262144): B = 353636740882 (mod 4947802324992), clock 39, endpoint 747638039 + 10460353203 z. -/
def route61 : Chain :=
  ⟨⟨353636740882, 4947802324992⟩, 39, [], 39⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 353636740882 4947802324992 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 18740 (mod 262144): B = 353712238354 (mod 4947802324992), clock 39, endpoint 2243392949 + 31381059609 z. -/
def route62 : Chain :=
  ⟨⟨353712238354, 4947802324992⟩, 39, [], 39⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 353712238354 4947802324992 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 18976 (mod 262144): B = 358166589202 (mod 4947802324992), clock 39, endpoint 757214777 + 10460353203 z. -/
def route63 : Chain :=
  ⟨⟨358166589202, 4947802324992⟩, 39, [], 39⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 358166589202 4947802324992 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 19352 (mod 262144): B = 365263351570 (mod 4947802324992), clock 39, endpoint 257406113 + 3486784401 z. -/
def route64 : Chain :=
  ⟨⟨365263351570, 4947802324992⟩, 39, [], 39⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 365263351570 4947802324992 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 19601 (mod 262144): B = 369963069202 (mod 4947802324992), clock 39, endpoint 260718068 + 3486784401 z. -/
def route65 : Chain :=
  ⟨⟨369963069202, 4947802324992⟩, 39, [], 39⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 369963069202 4947802324992 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 20049 (mod 262144): B = 378418786066 (mod 4947802324992), clock 39, endpoint 800030783 + 10460353203 z. -/
def route66 : Chain :=
  ⟨⟨378418786066, 4947802324992⟩, 39, [], 39⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 378418786066 4947802324992 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 20192 (mod 262144): B = 381117820690 (mod 4947802324992), clock 39, endpoint 2417210768 + 31381059609 z. -/
def route67 : Chain :=
  ⟨⟨381117820690, 4947802324992⟩, 39, [], 39⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 381117820690 4947802324992 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 20468 (mod 262144): B = 386327146258 (mod 4947802324992), clock 39, endpoint 816750173 + 10460353203 z. -/
def route68 : Chain :=
  ⟨⟨386327146258, 4947802324992⟩, 39, [], 39⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 386327146258 4947802324992 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 20600 (mod 262144): B = 388818562834 (mod 4947802324992), clock 39, endpoint 274005794 + 3486784401 z. -/
def route69 : Chain :=
  ⟨⟨388818562834, 4947802324992⟩, 39, [], 39⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 388818562834 4947802324992 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 20604 (mod 262144): B = 388894060306 (mod 4947802324992), clock 39, endpoint 822176993 + 10460353203 z. -/
def route70 : Chain :=
  ⟨⟨388894060306, 4947802324992⟩, 39, [], 39⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 388894060306 4947802324992 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 20764 (mod 262144): B = 391913959186 (mod 4947802324992), clock 39, endpoint 828561485 + 10460353203 z. -/
def route71 : Chain :=
  ⟨⟨391913959186, 4947802324992⟩, 39, [], 39⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 391913959186 4947802324992 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 21020 (mod 262144): B = 396745797394 (mod 4947802324992), clock 39, endpoint 838776674 + 10460353203 z. -/
def route72 : Chain :=
  ⟨⟨396745797394, 4947802324992⟩, 39, [], 39⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 396745797394 4947802324992 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 21025 (mod 262144): B = 396840169234 (mod 4947802324992), clock 39, endpoint 279658730 + 3486784401 z. -/
def route73 : Chain :=
  ⟨⟨396840169234, 4947802324992⟩, 39, [], 39⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 396840169234 4947802324992 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 21224 (mod 262144): B = 400596168466 (mod 4947802324992), clock 39, endpoint 846916904 + 10460353203 z. -/
def route74 : Chain :=
  ⟨⟨400596168466, 4947802324992⟩, 39, [], 39⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 400596168466 4947802324992 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 21228 (mod 262144): B = 400671665938 (mod 4947802324992), clock 39, endpoint 2541229544 + 31381059609 z. -/
def route75 : Chain :=
  ⟨⟨400671665938, 4947802324992⟩, 39, [], 39⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 400671665938 4947802324992 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 21769 (mod 262144): B = 410882699026 (mod 4947802324992), clock 39, endpoint 868664081 + 10460353203 z. -/
def route76 : Chain :=
  ⟨⟨410882699026, 4947802324992⟩, 39, [], 39⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 410882699026 4947802324992 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 22053 (mod 262144): B = 416243019538 (mod 4947802324992), clock 39, endpoint 2639989667 + 31381059609 z. -/
def route77 : Chain :=
  ⟨⟨416243019538, 4947802324992⟩, 39, [], 39⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 416243019538 4947802324992 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 22199 (mod 262144): B = 418998677266 (mod 4947802324992), clock 39, endpoint 2657467217 + 31381059609 z. -/
def route78 : Chain :=
  ⟨⟨418998677266, 4947802324992⟩, 39, [], 39⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 418998677266 4947802324992 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 22497 (mod 262144): B = 424623238930 (mod 4947802324992), clock 39, endpoint 2693140571 + 31381059609 z. -/
def route79 : Chain :=
  ⟨⟨424623238930, 4947802324992⟩, 39, [], 39⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 424623238930 4947802324992 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 22569 (mod 262144): B = 425982193426 (mod 4947802324992), clock 39, endpoint 2701759637 + 31381059609 z. -/
def route80 : Chain :=
  ⟨⟨425982193426, 4947802324992⟩, 39, [], 39⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 425982193426 4947802324992 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 22660 (mod 262144): B = 427699760914 (mod 4947802324992), clock 39, endpoint 904217726 + 10460353203 z. -/
def route81 : Chain :=
  ⟨⟨427699760914, 4947802324992⟩, 39, [], 39⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 427699760914 4947802324992 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 22845 (mod 262144): B = 431191518994 (mod 4947802324992), clock 39, endpoint 911599796 + 10460353203 z. -/
def route82 : Chain :=
  ⟨⟨431191518994, 4947802324992⟩, 39, [], 39⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 431191518994 4947802324992 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 22953 (mod 262144): B = 433229950738 (mod 4947802324992), clock 39, endpoint 915909329 + 10460353203 z. -/
def route83 : Chain :=
  ⟨⟨433229950738, 4947802324992⟩, 39, [], 39⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 433229950738 4947802324992 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 23088 (mod 262144): B = 435777990418 (mod 4947802324992), clock 39, endpoint 307098749 + 3486784401 z. -/
def route84 : Chain :=
  ⟨⟨435777990418, 4947802324992⟩, 39, [], 39⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 435777990418 4947802324992 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 23092 (mod 262144): B = 435853487890 (mod 4947802324992), clock 39, endpoint 921455858 + 10460353203 z. -/
def route85 : Chain :=
  ⟨⟨435853487890, 4947802324992⟩, 39, [], 39⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 435853487890 4947802324992 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 23104 (mod 262144): B = 436079980306 (mod 4947802324992), clock 39, endpoint 921934694 + 10460353203 z. -/
def route86 : Chain :=
  ⟨⟨436079980306, 4947802324992⟩, 39, [], 39⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 436079980306 4947802324992 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 23415 (mod 262144): B = 441949908754 (mod 4947802324992), clock 39, endpoint 2803033655 + 31381059609 z. -/
def route87 : Chain :=
  ⟨⟨441949908754, 4947802324992⟩, 39, [], 39⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 441949908754 4947802324992 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 23500 (mod 262144): B = 443554230034 (mod 4947802324992), clock 39, endpoint 2813208941 + 31381059609 z. -/
def route88 : Chain :=
  ⟨⟨443554230034, 4947802324992⟩, 39, [], 39⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 443554230034 4947802324992 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 23501 (mod 262144): B = 443573104402 (mod 4947802324992), clock 39, endpoint 2813328650 + 31381059609 z. -/
def route89 : Chain :=
  ⟨⟨443573104402, 4947802324992⟩, 39, [], 39⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 443573104402 4947802324992 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 23920 (mod 262144): B = 451481464594 (mod 4947802324992), clock 39, endpoint 318165203 + 3486784401 z. -/
def route90 : Chain :=
  ⟨⟨451481464594, 4947802324992⟩, 39, [], 39⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 451481464594 4947802324992 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 23961 (mod 262144): B = 452255313682 (mod 4947802324992), clock 39, endpoint 956131634 + 10460353203 z. -/
def route91 : Chain :=
  ⟨⟨452255313682, 4947802324992⟩, 39, [], 39⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 452255313682 4947802324992 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 24481 (mod 262144): B = 462069985042 (mod 4947802324992), clock 39, endpoint 108542360 + 1162261467 z. -/
def route92 : Chain :=
  ⟨⟨462069985042, 4947802324992⟩, 39, [], 39⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 462069985042 4947802324992 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 24577 (mod 262144): B = 463881924370 (mod 4947802324992), clock 39, endpoint 326903978 + 3486784401 z. -/
def route93 : Chain :=
  ⟨⟨463881924370, 4947802324992⟩, 39, [], 39⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 463881924370 4947802324992 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 24692 (mod 262144): B = 466052476690 (mod 4947802324992), clock 39, endpoint 985300787 + 10460353203 z. -/
def route94 : Chain :=
  ⟨⟨466052476690, 4947802324992⟩, 39, [], 39⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 466052476690 4947802324992 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 24765 (mod 262144): B = 467430305554 (mod 4947802324992), clock 39, endpoint 2964641132 + 31381059609 z. -/
def route95 : Chain :=
  ⟨⟨467430305554, 4947802324992⟩, 39, [], 39⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 467430305554 4947802324992 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 25259 (mod 262144): B = 476754243346 (mod 4947802324992), clock 39, endpoint 1007925833 + 10460353203 z. -/
def route96 : Chain :=
  ⟨⟨476754243346, 4947802324992⟩, 39, [], 39⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 476754243346 4947802324992 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 25552 (mod 262144): B = 482284433170 (mod 4947802324992), clock 39, endpoint 1019617436 + 10460353203 z. -/
def route97 : Chain :=
  ⟨⟨482284433170, 4947802324992⟩, 39, [], 39⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 482284433170 4947802324992 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 25576 (mod 262144): B = 482737418002 (mod 4947802324992), clock 39, endpoint 340191704 + 3486784401 z. -/
def route98 : Chain :=
  ⟨⟨482737418002, 4947802324992⟩, 39, [], 39⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 482737418002 4947802324992 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 26200 (mod 262144): B = 494515023634 (mod 4947802324992), clock 39, endpoint 1045474634 + 10460353203 z. -/
def route99 : Chain :=
  ⟨⟨494515023634, 4947802324992⟩, 39, [], 39⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 494515023634 4947802324992 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 26408 (mod 262144): B = 498440892178 (mod 4947802324992), clock 39, endpoint 351258158 + 3486784401 z. -/
def route100 : Chain :=
  ⟨⟨498440892178, 4947802324992⟩, 39, [], 39⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 498440892178 4947802324992 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 26556 (mod 262144): B = 501234298642 (mod 4947802324992), clock 39, endpoint 353226710 + 3486784401 z. -/
def route101 : Chain :=
  ⟨⟨501234298642, 4947802324992⟩, 39, [], 39⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 501234298642 4947802324992 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 26741 (mod 262144): B = 504726056722 (mod 4947802324992), clock 39, endpoint 355687400 + 3486784401 z. -/
def route102 : Chain :=
  ⟨⟨504726056722, 4947802324992⟩, 39, [], 39⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 504726056722 4947802324992 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 26957 (mod 262144): B = 508802920210 (mod 4947802324992), clock 39, endpoint 3227043791 + 31381059609 z. -/
def route103 : Chain :=
  ⟨⟨508802920210, 4947802324992⟩, 39, [], 39⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 508802920210 4947802324992 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 27420 (mod 262144): B = 517541752594 (mod 4947802324992), clock 39, endpoint 9847407512 + 94143178827 z. -/
def route104 : Chain :=
  ⟨⟨517541752594, 4947802324992⟩, 39, [], 39⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 517541752594 4947802324992 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 27636 (mod 262144): B = 521618616082 (mod 4947802324992), clock 39, endpoint 1102775456 + 10460353203 z. -/
def route105 : Chain :=
  ⟨⟨521618616082, 4947802324992⟩, 39, [], 39⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 521618616082 4947802324992 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 27712 (mod 262144): B = 523053068050 (mod 4947802324992), clock 39, endpoint 368602697 + 3486784401 z. -/
def route106 : Chain :=
  ⟨⟨523053068050, 4947802324992⟩, 39, [], 39⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 523053068050 4947802324992 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 28108 (mod 262144): B = 530527317778 (mod 4947802324992), clock 39, endpoint 3364829129 + 31381059609 z. -/
def route107 : Chain :=
  ⟨⟨530527317778, 4947802324992⟩, 39, [], 39⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 530527317778 4947802324992 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 28156 (mod 262144): B = 531433287442 (mod 4947802324992), clock 39, endpoint 374508353 + 3486784401 z. -/
def route108 : Chain :=
  ⟨⟨531433287442, 4947802324992⟩, 39, [], 39⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 531433287442 4947802324992 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 28684 (mod 262144): B = 541398953746 (mod 4947802324992), clock 39, endpoint 10301344958 + 94143178827 z. -/
def route109 : Chain :=
  ⟨⟨541398953746, 4947802324992⟩, 39, [], 39⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 541398953746 4947802324992 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 29304 (mod 262144): B = 553101061906 (mod 4947802324992), clock 39, endpoint 389777933 + 3486784401 z. -/
def route110 : Chain :=
  ⟨⟨553101061906, 4947802324992⟩, 39, [], 39⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 553101061906 4947802324992 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 29532 (mod 262144): B = 557404417810 (mod 4947802324992), clock 39, endpoint 1178431697 + 10460353203 z. -/
def route111 : Chain :=
  ⟨⟨557404417810, 4947802324992⟩, 39, [], 39⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 557404417810 4947802324992 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 29557 (mod 262144): B = 557876277010 (mod 4947802324992), clock 39, endpoint 1179429275 + 10460353203 z. -/
def route112 : Chain :=
  ⟨⟨557876277010, 4947802324992⟩, 39, [], 39⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 557876277010 4947802324992 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 29717 (mod 262144): B = 560896175890 (mod 4947802324992), clock 39, endpoint 1185813767 + 10460353203 z. -/
def route113 : Chain :=
  ⟨⟨560896175890, 4947802324992⟩, 39, [], 39⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 560896175890 4947802324992 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 29744 (mod 262144): B = 561405783826 (mod 4947802324992), clock 39, endpoint 131876795 + 1162261467 z. -/
def route114 : Chain :=
  ⟨⟨561405783826, 4947802324992⟩, 39, [], 39⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 561405783826 4947802324992 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 29751 (mod 262144): B = 561537904402 (mod 4947802324992), clock 39, endpoint 1187170472 + 10460353203 z. -/
def route115 : Chain :=
  ⟨⟨561537904402, 4947802324992⟩, 39, [], 39⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 561537904402 4947802324992 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 29867 (mod 262144): B = 563727331090 (mod 4947802324992), clock 39, endpoint 397266410 + 3486784401 z. -/
def route116 : Chain :=
  ⟨⟨563727331090, 4947802324992⟩, 39, [], 39⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 563727331090 4947802324992 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 29973 (mod 262144): B = 565728014098 (mod 4947802324992), clock 39, endpoint 1196028956 + 10460353203 z. -/
def route117 : Chain :=
  ⟨⟨565728014098, 4947802324992⟩, 39, [], 39⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 565728014098 4947802324992 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 30181 (mod 262144): B = 569653882642 (mod 4947802324992), clock 39, endpoint 3612986390 + 31381059609 z. -/
def route118 : Chain :=
  ⟨⟨569653882642, 4947802324992⟩, 39, [], 39⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 569653882642 4947802324992 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 30380 (mod 262144): B = 573409881874 (mod 4947802324992), clock 39, endpoint 1212269510 + 10460353203 z. -/
def route119 : Chain :=
  ⟨⟨573409881874, 4947802324992⟩, 39, [], 39⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 573409881874 4947802324992 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 30497 (mod 262144): B = 575618182930 (mod 4947802324992), clock 39, endpoint 1216938170 + 10460353203 z. -/
def route120 : Chain :=
  ⟨⟨575618182930, 4947802324992⟩, 39, [], 39⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 575618182930 4947802324992 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 30552 (mod 262144): B = 576656273170 (mod 4947802324992), clock 39, endpoint 406377614 + 3486784401 z. -/
def route121 : Chain :=
  ⟨⟨576656273170, 4947802324992⟩, 39, [], 39⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 576656273170 4947802324992 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 30607 (mod 262144): B = 577694363410 (mod 4947802324992), clock 39, endpoint 407109170 + 3486784401 z. -/
def route122 : Chain :=
  ⟨⟨577694363410, 4947802324992⟩, 39, [], 39⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 577694363410 4947802324992 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 30877 (mod 262144): B = 582790442770 (mod 4947802324992), clock 39, endpoint 11088912062 + 94143178827 z. -/
def route123 : Chain :=
  ⟨⟨582790442770, 4947802324992⟩, 39, [], 39⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 582790442770 4947802324992 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 30940 (mod 262144): B = 583979527954 (mod 4947802324992), clock 39, endpoint 411538412 + 3486784401 z. -/
def route124 : Chain :=
  ⟨⟨583979527954, 4947802324992⟩, 39, [], 39⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 583979527954 4947802324992 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 31176 (mod 262144): B = 588433878802 (mod 4947802324992), clock 39, endpoint 1244032364 + 10460353203 z. -/
def route125 : Chain :=
  ⟨⟨588433878802, 4947802324992⟩, 39, [], 39⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 588433878802 4947802324992 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 31352 (mod 262144): B = 591755767570 (mod 4947802324992), clock 39, endpoint 1251055307 + 10460353203 z. -/
def route126 : Chain :=
  ⟨⟨591755767570, 4947802324992⟩, 39, [], 39⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 591755767570 4947802324992 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 31637 (mod 262144): B = 597134962450 (mod 4947802324992), clock 39, endpoint 3787283045 + 31381059609 z. -/
def route127 : Chain :=
  ⟨⟨597134962450, 4947802324992⟩, 39, [], 39⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 597134962450 4947802324992 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 31687 (mod 262144): B = 598078680850 (mod 4947802324992), clock 39, endpoint 1264422836 + 10460353203 z. -/
def route128 : Chain :=
  ⟨⟨598078680850, 4947802324992⟩, 39, [], 39⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 598078680850 4947802324992 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 31804 (mod 262144): B = 600286981906 (mod 4947802324992), clock 39, endpoint 102796411196 + 847288609443 z. -/
def route129 : Chain :=
  ⟨⟨600286981906, 4947802324992⟩, 39, [], 39⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 600286981906 4947802324992 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 31897 (mod 262144): B = 602042298130 (mod 4947802324992), clock 39, endpoint 3818407448 + 31381059609 z. -/
def route130 : Chain :=
  ⟨⟨602042298130, 4947802324992⟩, 39, [], 39⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 602042298130 4947802324992 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 31909 (mod 262144): B = 602268790546 (mod 4947802324992), clock 39, endpoint 1273281320 + 10460353203 z. -/
def route131 : Chain :=
  ⟨⟨602268790546, 4947802324992⟩, 39, [], 39⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 602268790546 4947802324992 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 32156 (mod 262144): B = 606930759442 (mod 4947802324992), clock 39, endpoint 1283137382 + 10460353203 z. -/
def route132 : Chain :=
  ⟨⟨606930759442, 4947802324992⟩, 39, [], 39⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 606930759442 4947802324992 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 32232 (mod 262144): B = 608365211410 (mod 4947802324992), clock 39, endpoint 142907780 + 1162261467 z. -/
def route133 : Chain :=
  ⟨⟨608365211410, 4947802324992⟩, 39, [], 39⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 608365211410 4947802324992 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 32984 (mod 262144): B = 622558736146 (mod 4947802324992), clock 39, endpoint 438725711 + 3486784401 z. -/
def route134 : Chain :=
  ⟨⟨622558736146, 4947802324992⟩, 39, [], 39⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 622558736146 4947802324992 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 33677 (mod 262144): B = 635638673170 (mod 4947802324992), clock 39, endpoint 4031489900 + 31381059609 z. -/
def route135 : Chain :=
  ⟨⟨635638673170, 4947802324992⟩, 39, [], 39⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 635638673170 4947802324992 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 33752 (mod 262144): B = 637054250770 (mod 4947802324992), clock 39, endpoint 448940900 + 3486784401 z. -/
def route136 : Chain :=
  ⟨⟨637054250770, 4947802324992⟩, 39, [], 39⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 637054250770 4947802324992 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 34101 (mod 262144): B = 643641405202 (mod 4947802324992), clock 39, endpoint 1360748873 + 10460353203 z. -/
def route137 : Chain :=
  ⟨⟨643641405202, 4947802324992⟩, 39, [], 39⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 643641405202 4947802324992 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 34211 (mod 262144): B = 645717585682 (mod 4947802324992), clock 39, endpoint 151682024 + 1162261467 z. -/
def route138 : Chain :=
  ⟨⟨645717585682, 4947802324992⟩, 39, [], 39⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 645717585682 4947802324992 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 34357 (mod 262144): B = 648473243410 (mod 4947802324992), clock 39, endpoint 1370964062 + 10460353203 z. -/
def route139 : Chain :=
  ⟨⟨648473243410, 4947802324992⟩, 39, [], 39⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 648473243410 4947802324992 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 34433 (mod 262144): B = 649907695378 (mod 4947802324992), clock 39, endpoint 152666300 + 1162261467 z. -/
def route140 : Chain :=
  ⟨⟨649907695378, 4947802324992⟩, 39, [], 39⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 649907695378 4947802324992 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 34544 (mod 262144): B = 652002750226 (mod 4947802324992), clock 39, endpoint 153158438 + 1162261467 z. -/
def route141 : Chain :=
  ⟨⟨652002750226, 4947802324992⟩, 39, [], 39⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 652002750226 4947802324992 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 34981 (mod 262144): B = 660250849042 (mod 4947802324992), clock 39, endpoint 37688316761 + 282429536481 z. -/
def route142 : Chain :=
  ⟨⟨660250849042, 4947802324992⟩, 39, [], 39⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 660250849042 4947802324992 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 35060 (mod 262144): B = 661741924114 (mod 4947802324992), clock 39, endpoint 1399015928 + 10460353203 z. -/
def route143 : Chain :=
  ⟨⟨661741924114, 4947802324992⟩, 39, [], 39⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 661741924114 4947802324992 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 35361 (mod 262144): B = 667423108882 (mod 4947802324992), clock 39, endpoint 470342252 + 3486784401 z. -/
def route144 : Chain :=
  ⟨⟨667423108882, 4947802324992⟩, 39, [], 39⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 667423108882 4947802324992 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 35907 (mod 262144): B = 677728513810 (mod 4947802324992), clock 39, endpoint 477604613 + 3486784401 z. -/
def route145 : Chain :=
  ⟨⟨677728513810, 4947802324992⟩, 39, [], 39⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 677728513810 4947802324992 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 36189 (mod 262144): B = 683051085586 (mod 4947802324992), clock 39, endpoint 12996598547 + 94143178827 z. -/
def route146 : Chain :=
  ⟨⟨683051085586, 4947802324992⟩, 39, [], 39⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 683051085586 4947802324992 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 36240 (mod 262144): B = 684013678354 (mod 4947802324992), clock 39, endpoint 482033855 + 3486784401 z. -/
def route147 : Chain :=
  ⟨⟨684013678354, 4947802324992⟩, 39, [], 39⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 684013678354 4947802324992 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 36259 (mod 262144): B = 684372291346 (mod 4947802324992), clock 39, endpoint 482286575 + 3486784401 z. -/
def route148 : Chain :=
  ⟨⟨684372291346, 4947802324992⟩, 39, [], 39⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 684372291346 4947802324992 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 36373 (mod 262144): B = 686523969298 (mod 4947802324992), clock 39, endpoint 13062678050 + 94143178827 z. -/
def route149 : Chain :=
  ⟨⟨686523969298, 4947802324992⟩, 39, [], 39⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 686523969298 4947802324992 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 36428 (mod 262144): B = 687562059538 (mod 4947802324992), clock 39, endpoint 4360810025 + 31381059609 z. -/
def route150 : Chain :=
  ⟨⟨687562059538, 4947802324992⟩, 39, [], 39⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 687562059538 4947802324992 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 36592 (mod 262144): B = 690657455890 (mod 4947802324992), clock 39, endpoint 486715817 + 3486784401 z. -/
def route151 : Chain :=
  ⟨⟨690657455890, 4947802324992⟩, 39, [], 39⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 690657455890 4947802324992 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 36669 (mod 262144): B = 692110782226 (mod 4947802324992), clock 39, endpoint 13168979858 + 94143178827 z. -/
def route152 : Chain :=
  ⟨⟨692110782226, 4947802324992⟩, 39, [], 39⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 692110782226 4947802324992 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 36868 (mod 262144): B = 695866781458 (mod 4947802324992), clock 39, endpoint 4413482093 + 31381059609 z. -/
def route153 : Chain :=
  ⟨⟨695866781458, 4947802324992⟩, 39, [], 39⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 695866781458 4947802324992 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 37032 (mod 262144): B = 698962177810 (mod 4947802324992), clock 39, endpoint 164189423 + 1162261467 z. -/
def route154 : Chain :=
  ⟨⟨698962177810, 4947802324992⟩, 39, [], 39⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 698962177810 4947802324992 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 37109 (mod 262144): B = 700415504146 (mod 4947802324992), clock 39, endpoint 493592447 + 3486784401 z. -/
def route155 : Chain :=
  ⟨⟨700415504146, 4947802324992⟩, 39, [], 39⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 700415504146 4947802324992 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 37245 (mod 262144): B = 702982418194 (mod 4947802324992), clock 39, endpoint 4458612476 + 31381059609 z. -/
def route156 : Chain :=
  ⟨⟨702982418194, 4947802324992⟩, 39, [], 39⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 702982418194 4947802324992 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 37308 (mod 262144): B = 704171503378 (mod 4947802324992), clock 39, endpoint 1488718055 + 10460353203 z. -/
def route157 : Chain :=
  ⟨⟨704171503378, 4947802324992⟩, 39, [], 39⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 704171503378 4947802324992 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 37664 (mod 262144): B = 710890778386 (mod 4947802324992), clock 39, endpoint 500974517 + 3486784401 z. -/
def route158 : Chain :=
  ⟨⟨710890778386, 4947802324992⟩, 39, [], 39⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 710890778386 4947802324992 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 38149 (mod 262144): B = 720044846866 (mod 4947802324992), clock 39, endpoint 1522276544 + 10460353203 z. -/
def route159 : Chain :=
  ⟨⟨720044846866, 4947802324992⟩, 39, [], 39⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 720044846866 4947802324992 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 38533 (mod 262144): B = 727292604178 (mod 4947802324992), clock 39, endpoint 4612797983 + 31381059609 z. -/
def route160 : Chain :=
  ⟨⟨727292604178, 4947802324992⟩, 39, [], 39⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 727292604178 4947802324992 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 38743 (mod 262144): B = 731256221458 (mod 4947802324992), clock 39, endpoint 171775442 + 1162261467 z. -/
def route161 : Chain :=
  ⟨⟨731256221458, 4947802324992⟩, 39, [], 39⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 731256221458 4947802324992 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 38892 (mod 262144): B = 734068502290 (mod 4947802324992), clock 39, endpoint 1551924533 + 10460353203 z. -/
def route162 : Chain :=
  ⟨⟨734068502290, 4947802324992⟩, 39, [], 39⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 734068502290 4947802324992 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 39080 (mod 262144): B = 737616883474 (mod 4947802324992), clock 39, endpoint 519808772 + 3486784401 z. -/
def route163 : Chain :=
  ⟨⟨737616883474, 4947802324992⟩, 39, [], 39⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 737616883474 4947802324992 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 39333 (mod 262144): B = 742392098578 (mod 4947802324992), clock 39, endpoint 1569521792 + 10460353203 z. -/
def route164 : Chain :=
  ⟨⟨742392098578, 4947802324992⟩, 39, [], 39⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 742392098578 4947802324992 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 39484 (mod 262144): B = 745242128146 (mod 4947802324992), clock 39, endpoint 1575547157 + 10460353203 z. -/
def route165 : Chain :=
  ⟨⟨745242128146, 4947802324992⟩, 39, [], 39⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 745242128146 4947802324992 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 39621 (mod 262144): B = 747827916562 (mod 4947802324992), clock 39, endpoint 4743041636 + 31381059609 z. -/
def route166 : Chain :=
  ⟨⟨747827916562, 4947802324992⟩, 39, [], 39⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 747827916562 4947802324992 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 40892 (mod 262144): B = 771817238290 (mod 4947802324992), clock 39, endpoint 543910232 + 3486784401 z. -/
def route167 : Chain :=
  ⟨⟨771817238290, 4947802324992⟩, 39, [], 39⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 771817238290 4947802324992 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 40973 (mod 262144): B = 773346062098 (mod 4947802324992), clock 39, endpoint 1634962844 + 10460353203 z. -/
def route168 : Chain :=
  ⟨⟨773346062098, 4947802324992⟩, 39, [], 39⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 773346062098 4947802324992 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 41269 (mod 262144): B = 778932875026 (mod 4947802324992), clock 39, endpoint 1646774156 + 10460353203 z. -/
def route169 : Chain :=
  ⟨⟨778932875026, 4947802324992⟩, 39, [], 39⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 778932875026 4947802324992 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 42008 (mod 262144): B = 792881032978 (mod 4947802324992), clock 39, endpoint 186251393 + 1162261467 z. -/
def route170 : Chain :=
  ⟨⟨792881032978, 4947802324992⟩, 39, [], 39⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 792881032978 4947802324992 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 42492 (mod 262144): B = 802016227090 (mod 4947802324992), clock 39, endpoint 565191875 + 3486784401 z. -/
def route171 : Chain :=
  ⟨⟨802016227090, 4947802324992⟩, 39, [], 39⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 802016227090 4947802324992 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 42705 (mod 262144): B = 806036467474 (mod 4947802324992), clock 39, endpoint 568024994 + 3486784401 z. -/
def route172 : Chain :=
  ⟨⟨806036467474, 4947802324992⟩, 39, [], 39⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 806036467474 4947802324992 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 42816 (mod 262144): B = 808131522322 (mod 4947802324992), clock 39, endpoint 569501408 + 3486784401 z. -/
def route173 : Chain :=
  ⟨⟨808131522322, 4947802324992⟩, 39, [], 39⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 808131522322 4947802324992 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 43017 (mod 262144): B = 811925270290 (mod 4947802324992), clock 39, endpoint 1716524741 + 10460353203 z. -/
def route174 : Chain :=
  ⟨⟨811925270290, 4947802324992⟩, 39, [], 39⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 811925270290 4947802324992 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 43296 (mod 262144): B = 817191218962 (mod 4947802324992), clock 39, endpoint 5182973102 + 31381059609 z. -/
def route175 : Chain :=
  ⟨⟨817191218962, 4947802324992⟩, 39, [], 39⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 817191218962 4947802324992 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 43783 (mod 262144): B = 826383036178 (mod 4947802324992), clock 39, endpoint 5241271502 + 31381059609 z. -/
def route176 : Chain :=
  ⟨⟨826383036178, 4947802324992⟩, 39, [], 39⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 826383036178 4947802324992 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 44056 (mod 262144): B = 831535738642 (mod 4947802324992), clock 39, endpoint 585994682 + 3486784401 z. -/
def route177 : Chain :=
  ⟨⟨831535738642, 4947802324992⟩, 39, [], 39⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 831535738642 4947802324992 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 44232 (mod 262144): B = 834857627410 (mod 4947802324992), clock 39, endpoint 588335663 + 3486784401 z. -/
def route178 : Chain :=
  ⟨⟨834857627410, 4947802324992⟩, 39, [], 39⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 834857627410 4947802324992 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 44620 (mod 262144): B = 842180882194 (mod 4947802324992), clock 39, endpoint 16024404413 + 94143178827 z. -/
def route179 : Chain :=
  ⟨⟨842180882194, 4947802324992⟩, 39, [], 39⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 842180882194 4947802324992 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 44971 (mod 262144): B = 848805785362 (mod 4947802324992), clock 39, endpoint 598165121 + 3486784401 z. -/
def route180 : Chain :=
  ⟨⟨848805785362, 4947802324992⟩, 39, [], 39⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 848805785362 4947802324992 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 45132 (mod 262144): B = 851844558610 (mod 4947802324992), clock 39, endpoint 1800919757 + 10460353203 z. -/
def route181 : Chain :=
  ⟨⟨851844558610, 4947802324992⟩, 39, [], 39⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 851844558610 4947802324992 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 45340 (mod 262144): B = 855770427154 (mod 4947802324992), clock 39, endpoint 5427658793 + 31381059609 z. -/
def route182 : Chain :=
  ⟨⟨855770427154, 4947802324992⟩, 39, [], 39⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 855770427154 4947802324992 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 45437 (mod 262144): B = 857601240850 (mod 4947802324992), clock 39, endpoint 16317811766 + 94143178827 z. -/
def route183 : Chain :=
  ⟨⟨857601240850, 4947802324992⟩, 39, [], 39⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 857601240850 4947802324992 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 45488 (mod 262144): B = 858563833618 (mod 4947802324992), clock 39, endpoint 49008381851 + 282429536481 z. -/
def route184 : Chain :=
  ⟨⟨858563833618, 4947802324992⟩, 39, [], 39⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 858563833618 4947802324992 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 45652 (mod 262144): B = 861659229970 (mod 4947802324992), clock 39, endpoint 202407707 + 1162261467 z. -/
def route185 : Chain :=
  ⟨⟨861659229970, 4947802324992⟩, 39, [], 39⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 861659229970 4947802324992 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 45949 (mod 262144): B = 867264917266 (mod 4947802324992), clock 39, endpoint 1833520574 + 10460353203 z. -/
def route186 : Chain :=
  ⟨⟨867264917266, 4947802324992⟩, 39, [], 39⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 867264917266 4947802324992 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 46057 (mod 262144): B = 869303349010 (mod 4947802324992), clock 39, endpoint 1837830107 + 10460353203 z. -/
def route187 : Chain :=
  ⟨⟨869303349010, 4947802324992⟩, 39, [], 39⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 869303349010 4947802324992 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 46280 (mod 262144): B = 873512333074 (mod 4947802324992), clock 39, endpoint 1846728497 + 10460353203 z. -/
def route188 : Chain :=
  ⟨⟨873512333074, 4947802324992⟩, 39, [], 39⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 873512333074 4947802324992 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 46469 (mod 262144): B = 877079588626 (mod 4947802324992), clock 39, endpoint 618090059 + 3486784401 z. -/
def route189 : Chain :=
  ⟨⟨877079588626, 4947802324992⟩, 39, [], 39⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 877079588626 4947802324992 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 46640 (mod 262144): B = 880307105554 (mod 4947802324992), clock 39, endpoint 1861093604 + 10460353203 z. -/
def route190 : Chain :=
  ⟨⟨880307105554, 4947802324992⟩, 39, [], 39⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 880307105554 4947802324992 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 46813 (mod 262144): B = 883572371218 (mod 4947802324992), clock 39, endpoint 16811971517 + 94143178827 z. -/
def route191 : Chain :=
  ⟨⟨883572371218, 4947802324992⟩, 39, [], 39⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 883572371218 4947802324992 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 46855 (mod 262144): B = 884365094674 (mod 4947802324992), clock 39, endpoint 5609018294 + 31381059609 z. -/
def route192 : Chain :=
  ⟨⟨884365094674, 4947802324992⟩, 39, [], 39⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 884365094674 4947802324992 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 47421 (mod 262144): B = 895047986962 (mod 4947802324992), clock 39, endpoint 5676773726 + 31381059609 z. -/
def route193 : Chain :=
  ⟨⟨895047986962, 4947802324992⟩, 39, [], 39⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 895047986962 4947802324992 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 47657 (mod 262144): B = 899502337810 (mod 4947802324992), clock 39, endpoint 1901675036 + 10460353203 z. -/
def route194 : Chain :=
  ⟨⟨899502337810, 4947802324992⟩, 39, [], 39⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 899502337810 4947802324992 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 47700 (mod 262144): B = 900313935634 (mod 4947802324992), clock 39, endpoint 634463624 + 3486784401 z. -/
def route195 : Chain :=
  ⟨⟨900313935634, 4947802324992⟩, 39, [], 39⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 900313935634 4947802324992 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 47976 (mod 262144): B = 905523261202 (mod 4947802324992), clock 39, endpoint 51688911206 + 282429536481 z. -/
def route196 : Chain :=
  ⟨⟨905523261202, 4947802324992⟩, 39, [], 39⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 905523261202 4947802324992 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 48291 (mod 262144): B = 911468687122 (mod 4947802324992), clock 39, endpoint 642324530 + 3486784401 z. -/
def route197 : Chain :=
  ⟨⟨911468687122, 4947802324992⟩, 39, [], 39⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 911468687122 4947802324992 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 48309 (mod 262144): B = 911808425746 (mod 4947802324992), clock 39, endpoint 5783075534 + 31381059609 z. -/
def route198 : Chain :=
  ⟨⟨911808425746, 4947802324992⟩, 39, [], 39⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 911808425746 4947802324992 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 48656 (mod 262144): B = 918357831442 (mod 4947802324992), clock 39, endpoint 1941538214 + 10460353203 z. -/
def route199 : Chain :=
  ⟨⟨918357831442, 4947802324992⟩, 39, [], 39⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 918357831442 4947802324992 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 49128 (mod 262144): B = 927266533138 (mod 4947802324992), clock 39, endpoint 1960372469 + 10460353203 z. -/
def route200 : Chain :=
  ⟨⟨927266533138, 4947802324992⟩, 39, [], 39⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 927266533138 4947802324992 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 49544 (mod 262144): B = 935118270226 (mod 4947802324992), clock 39, endpoint 1976972150 + 10460353203 z. -/
def route201 : Chain :=
  ⟨⟨935118270226, 4947802324992⟩, 39, [], 39⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 935118270226 4947802324992 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 49963 (mod 262144): B = 943026630418 (mod 4947802324992), clock 39, endpoint 1993691540 + 10460353203 z. -/
def route202 : Chain :=
  ⟨⟨943026630418, 4947802324992⟩, 39, [], 39⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 943026630418 4947802324992 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 50372 (mod 262144): B = 950746246930 (mod 4947802324992), clock 39, endpoint 670003967 + 3486784401 z. -/
def route203 : Chain :=
  ⟨⟨950746246930, 4947802324992⟩, 39, [], 39⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 950746246930 4947802324992 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 50668 (mod 262144): B = 956333059858 (mod 4947802324992), clock 39, endpoint 673941071 + 3486784401 z. -/
def route204 : Chain :=
  ⟨⟨956333059858, 4947802324992⟩, 39, [], 39⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 956333059858 4947802324992 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 50877 (mod 262144): B = 960277802770 (mod 4947802324992), clock 39, endpoint 6090488867 + 31381059609 z. -/
def route205 : Chain :=
  ⟨⟨960277802770, 4947802324992⟩, 39, [], 39⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 960277802770 4947802324992 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 50908 (mod 262144): B = 960862908178 (mod 4947802324992), clock 39, endpoint 6094199855 + 31381059609 z. -/
def route206 : Chain :=
  ⟨⟨960862908178, 4947802324992⟩, 39, [], 39⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 960862908178 4947802324992 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 50988 (mod 262144): B = 962372857618 (mod 4947802324992), clock 39, endpoint 6103776593 + 31381059609 z. -/
def route207 : Chain :=
  ⟨⟨962372857618, 4947802324992⟩, 39, [], 39⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 962372857618 4947802324992 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 51445 (mod 262144): B = 970998443794 (mod 4947802324992), clock 39, endpoint 684275969 + 3486784401 z. -/
def route208 : Chain :=
  ⟨⟨970998443794, 4947802324992⟩, 39, [], 39⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 970998443794 4947802324992 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 52212 (mod 262144): B = 985475084050 (mod 4947802324992), clock 39, endpoint 6250300706 + 31381059609 z. -/
def route209 : Chain :=
  ⟨⟨985475084050, 4947802324992⟩, 39, [], 39⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 985475084050 4947802324992 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 52527 (mod 262144): B = 991420509970 (mod 4947802324992), clock 39, endpoint 698667680 + 3486784401 z. -/
def route210 : Chain :=
  ⟨⟨991420509970, 4947802324992⟩, 39, [], 39⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 991420509970 4947802324992 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 52823 (mod 262144): B = 997007322898 (mod 4947802324992), clock 39, endpoint 702604784 + 3486784401 z. -/
def route211 : Chain :=
  ⟨⟨997007322898, 4947802324992⟩, 39, [], 39⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 997007322898 4947802324992 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 52848 (mod 262144): B = 997479182098 (mod 4947802324992), clock 39, endpoint 234312437 + 1162261467 z. -/
def route212 : Chain :=
  ⟨⟨997479182098, 4947802324992⟩, 39, [], 39⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 997479182098 4947802324992 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 53181 (mod 262144): B = 1003764346642 (mod 4947802324992), clock 39, endpoint 6366298961 + 31381059609 z. -/
def route213 : Chain :=
  ⟨⟨1003764346642, 4947802324992⟩, 39, [], 39⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1003764346642 4947802324992 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 53641 (mod 262144): B = 1012446555922 (mod 4947802324992), clock 39, endpoint 2140455071 + 10460353203 z. -/
def route214 : Chain :=
  ⟨⟨1012446555922, 4947802324992⟩, 39, [], 39⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1012446555922 4947802324992 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 53653 (mod 262144): B = 1012673048338 (mod 4947802324992), clock 39, endpoint 6422801723 + 31381059609 z. -/
def route215 : Chain :=
  ⟨⟨1012673048338, 4947802324992⟩, 39, [], 39⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1012673048338 4947802324992 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 54196 (mod 262144): B = 1022921830162 (mod 4947802324992), clock 39, endpoint 19463411531 + 94143178827 z. -/
def route216 : Chain :=
  ⟨⟨1022921830162, 4947802324992⟩, 39, [], 39⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1022921830162 4947802324992 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 54293 (mod 262144): B = 1024752643858 (mod 4947802324992), clock 39, endpoint 6499415639 + 31381059609 z. -/
def route217 : Chain :=
  ⟨⟨1024752643858, 4947802324992⟩, 39, [], 39⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1024752643858 4947802324992 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 54445 (mod 262144): B = 1027621547794 (mod 4947802324992), clock 39, endpoint 6517611443 + 31381059609 z. -/
def route218 : Chain :=
  ⟨⟨1027621547794, 4947802324992⟩, 39, [], 39⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1027621547794 4947802324992 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 54488 (mod 262144): B = 1028433145618 (mod 4947802324992), clock 39, endpoint 724750994 + 3486784401 z. -/
def route219 : Chain :=
  ⟨⟨1028433145618, 4947802324992⟩, 39, [], 39⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1028433145618 4947802324992 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 54569 (mod 262144): B = 1029961969426 (mod 4947802324992), clock 39, endpoint 2177485130 + 10460353203 z. -/
def route220 : Chain :=
  ⟨⟨1029961969426, 4947802324992⟩, 39, [], 39⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1029961969426 4947802324992 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 54755 (mod 262144): B = 1033472601874 (mod 4947802324992), clock 39, endpoint 2184907103 + 10460353203 z. -/
def route221 : Chain :=
  ⟨⟨1033472601874, 4947802324992⟩, 39, [], 39⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1033472601874 4947802324992 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 55336 (mod 262144): B = 1044438609682 (mod 4947802324992), clock 39, endpoint 245343422 + 1162261467 z. -/
def route222 : Chain :=
  ⟨⟨1044438609682, 4947802324992⟩, 39, [], 39⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1044438609682 4947802324992 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 55348 (mod 262144): B = 1044665102098 (mod 4947802324992), clock 39, endpoint 736189877 + 3486784401 z. -/
def route223 : Chain :=
  ⟨⟨1044665102098, 4947802324992⟩, 39, [], 39⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1044665102098 4947802324992 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 55372 (mod 262144): B = 1045118086930 (mod 4947802324992), clock 39, endpoint 6628581911 + 31381059609 z. -/
def route224 : Chain :=
  ⟨⟨1045118086930, 4947802324992⟩, 39, [], 39⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1045118086930 4947802324992 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 55981 (mod 262144): B = 1056612577042 (mod 4947802324992), clock 39, endpoint 2233828280 + 10460353203 z. -/
def route225 : Chain :=
  ⟨⟨1056612577042, 4947802324992⟩, 39, [], 39⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1056612577042 4947802324992 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 56421 (mod 262144): B = 1064917298962 (mod 4947802324992), clock 39, endpoint 750461879 + 3486784401 z. -/
def route226 : Chain :=
  ⟨⟨1064917298962, 4947802324992⟩, 39, [], 39⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1064917298962 4947802324992 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 56496 (mod 262144): B = 1066332876562 (mod 4947802324992), clock 39, endpoint 751459457 + 3486784401 z. -/
def route227 : Chain :=
  ⟨⟨1066332876562, 4947802324992⟩, 39, [], 39⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1066332876562 4947802324992 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 56820 (mod 262144): B = 1072448171794 (mod 4947802324992), clock 39, endpoint 6801920894 + 31381059609 z. -/
def route228 : Chain :=
  ⟨⟨1072448171794, 4947802324992⟩, 39, [], 39⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1072448171794 4947802324992 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 56976 (mod 262144): B = 1075392573202 (mod 4947802324992), clock 39, endpoint 757843949 + 3486784401 z. -/
def route229 : Chain :=
  ⟨⟨1075392573202, 4947802324992⟩, 39, [], 39⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1075392573202 4947802324992 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 57133 (mod 262144): B = 1078355848978 (mod 4947802324992), clock 39, endpoint 759932210 + 3486784401 z. -/
def route230 : Chain :=
  ⟨⟨1078355848978, 4947802324992⟩, 39, [], 39⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1078355848978 4947802324992 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 57411 (mod 262144): B = 1083602923282 (mod 4947802324992), clock 39, endpoint 763629896 + 3486784401 z. -/
def route231 : Chain :=
  ⟨⟨1083602923282, 4947802324992⟩, 39, [], 39⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1083602923282 4947802324992 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 57437 (mod 262144): B = 1084093656850 (mod 4947802324992), clock 39, endpoint 20627344487 + 94143178827 z. -/
def route232 : Chain :=
  ⟨⟨1084093656850, 4947802324992⟩, 39, [], 39⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1084093656850 4947802324992 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 57648 (mod 262144): B = 1088076148498 (mod 4947802324992), clock 39, endpoint 255594080 + 1162261467 z. -/
def route233 : Chain :=
  ⟨⟨1088076148498, 4947802324992⟩, 39, [], 39⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1088076148498 4947802324992 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 57744 (mod 262144): B = 1089888087826 (mod 4947802324992), clock 39, endpoint 768059138 + 3486784401 z. -/
def route234 : Chain :=
  ⟨⟨1089888087826, 4947802324992⟩, 39, [], 39⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1089888087826 4947802324992 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 58085 (mod 262144): B = 1096324247314 (mod 4947802324992), clock 39, endpoint 62580177767 + 282429536481 z. -/
def route235 : Chain :=
  ⟨⟨1096324247314, 4947802324992⟩, 39, [], 39⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1096324247314 4947802324992 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 58243 (mod 262144): B = 1099306397458 (mod 4947802324992), clock 39, endpoint 774696350 + 3486784401 z. -/
def route236 : Chain :=
  ⟨⟨1099306397458, 4947802324992⟩, 39, [], 39⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1099306397458 4947802324992 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 58984 (mod 262144): B = 1113292304146 (mod 4947802324992), clock 39, endpoint 784552412 + 3486784401 z. -/
def route237 : Chain :=
  ⟨⟨1113292304146, 4947802324992⟩, 39, [], 39⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1113292304146 4947802324992 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 59360 (mod 262144): B = 1120389066514 (mod 4947802324992), clock 39, endpoint 2368660790 + 10460353203 z. -/
def route238 : Chain :=
  ⟨⟨1120389066514, 4947802324992⟩, 39, [], 39⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1120389066514 4947802324992 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 59616 (mod 262144): B = 1125220904722 (mod 4947802324992), clock 39, endpoint 2378875979 + 10460353203 z. -/
def route239 : Chain :=
  ⟨⟨1125220904722, 4947802324992⟩, 39, [], 39⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1125220904722 4947802324992 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 59732 (mod 262144): B = 1127410331410 (mod 4947802324992), clock 39, endpoint 794501579 + 3486784401 z. -/
def route240 : Chain :=
  ⟨⟨1127410331410, 4947802324992⟩, 39, [], 39⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1127410331410 4947802324992 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 59941 (mod 262144): B = 1131355074322 (mod 4947802324992), clock 39, endpoint 7175533439 + 31381059609 z. -/
def route241 : Chain :=
  ⟨⟨1131355074322, 4947802324992⟩, 39, [], 39⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1131355074322 4947802324992 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 60060 (mod 262144): B = 1133601124114 (mod 4947802324992), clock 39, endpoint 2396592947 + 10460353203 z. -/
def route242 : Chain :=
  ⟨⟨1133601124114, 4947802324992⟩, 39, [], 39⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1133601124114 4947802324992 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 60097 (mod 262144): B = 1134299475730 (mod 4947802324992), clock 39, endpoint 2398069361 + 10460353203 z. -/
def route243 : Chain :=
  ⟨⟨1134299475730, 4947802324992⟩, 39, [], 39⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1134299475730 4947802324992 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 60136 (mod 262144): B = 1135035576082 (mod 4947802324992), clock 39, endpoint 266625065 + 1162261467 z. -/
def route244 : Chain :=
  ⟨⟨1135035576082, 4947802324992⟩, 39, [], 39⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1135035576082 4947802324992 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 60312 (mod 262144): B = 1138357464850 (mod 4947802324992), clock 39, endpoint 267405392 + 1162261467 z. -/
def route245 : Chain :=
  ⟨⟨1138357464850, 4947802324992⟩, 39, [], 39⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1138357464850 4947802324992 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 60869 (mod 262144): B = 1148870487826 (mod 4947802324992), clock 39, endpoint 7286623616 + 31381059609 z. -/
def route246 : Chain :=
  ⟨⟨1148870487826, 4947802324992⟩, 39, [], 39⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1148870487826 4947802324992 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 61589 (mod 262144): B = 1162460032786 (mod 4947802324992), clock 39, endpoint 2457604757 + 10460353203 z. -/
def route247 : Chain :=
  ⟨⟨1162460032786, 4947802324992⟩, 39, [], 39⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1162460032786 4947802324992 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 61996 (mod 262144): B = 1170141900562 (mod 4947802324992), clock 39, endpoint 2473845311 + 10460353203 z. -/
def route248 : Chain :=
  ⟨⟨1170141900562, 4947802324992⟩, 39, [], 39⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1170141900562 4947802324992 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 62016 (mod 262144): B = 1170519387922 (mod 4947802324992), clock 39, endpoint 7423930118 + 31381059609 z. -/
def route249 : Chain :=
  ⟨⟨1170519387922, 4947802324992⟩, 39, [], 39⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1170519387922 4947802324992 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 62368 (mod 262144): B = 1177163165458 (mod 4947802324992), clock 39, endpoint 829563086 + 3486784401 z. -/
def route250 : Chain :=
  ⟨⟨1177163165458, 4947802324992⟩, 39, [], 39⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1177163165458 4947802324992 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 63468 (mod 262144): B = 1197924970258 (mod 4947802324992), clock 39, endpoint 7597747937 + 31381059609 z. -/
def route251 : Chain :=
  ⟨⟨1197924970258, 4947802324992⟩, 39, [], 39⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1197924970258 4947802324992 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 63565 (mod 262144): B = 1199755783954 (mod 4947802324992), clock 39, endpoint 22828079198 + 94143178827 z. -/
def route252 : Chain :=
  ⟨⟨1199755783954, 4947802324992⟩, 39, [], 39⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1199755783954 4947802324992 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 63744 (mod 262144): B = 1203134295826 (mod 4947802324992), clock 39, endpoint 2543595896 + 10460353203 z. -/
def route253 : Chain :=
  ⟨⟨1203134295826, 4947802324992⟩, 39, [], 39⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1203134295826 4947802324992 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 64171 (mod 262144): B = 1211193650962 (mod 4947802324992), clock 39, endpoint 7681903535 + 31381059609 z. -/
def route254 : Chain :=
  ⟨⟨1211193650962, 4947802324992⟩, 39, [], 39⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1211193650962 4947802324992 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 64209 (mod 262144): B = 1211910876946 (mod 4947802324992), clock 39, endpoint 854050277 + 3486784401 z. -/
def route255 : Chain :=
  ⟨⟨1211910876946, 4947802324992⟩, 39, [], 39⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1211910876946 4947802324992 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 64325 (mod 262144): B = 1214100303634 (mod 4947802324992), clock 39, endpoint 7700338757 + 31381059609 z. -/
def route256 : Chain :=
  ⟨⟨1214100303634, 4947802324992⟩, 39, [], 39⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1214100303634 4947802324992 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 64819 (mod 262144): B = 1223424241426 (mod 4947802324992), clock 39, endpoint 862163903 + 3486784401 z. -/
def route257 : Chain :=
  ⟨⟨1223424241426, 4947802324992⟩, 39, [], 39⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1223424241426 4947802324992 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 64820 (mod 262144): B = 1223443115794 (mod 4947802324992), clock 39, endpoint 2586531611 + 10460353203 z. -/
def route258 : Chain :=
  ⟨⟨1223443115794, 4947802324992⟩, 39, [], 39⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1223443115794 4947802324992 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 65112 (mod 262144): B = 1228954431250 (mod 4947802324992), clock 39, endpoint 288687035 + 1162261467 z. -/
def route259 : Chain :=
  ⟨⟨1228954431250, 4947802324992⟩, 39, [], 39⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1228954431250 4947802324992 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 65549 (mod 262144): B = 1237202530066 (mod 4947802324992), clock 39, endpoint 7846862870 + 31381059609 z. -/
def route260 : Chain :=
  ⟨⟨1237202530066, 4947802324992⟩, 39, [], 39⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1237202530066 4947802324992 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 65845 (mod 262144): B = 1242789342994 (mod 4947802324992), clock 39, endpoint 7882296806 + 31381059609 z. -/
def route261 : Chain :=
  ⟨⟨1242789342994, 4947802324992⟩, 39, [], 39⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1242789342994 4947802324992 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 65869 (mod 262144): B = 1243242327826 (mod 4947802324992), clock 39, endpoint 23655509480 + 94143178827 z. -/
def route262 : Chain :=
  ⟨⟨1243242327826, 4947802324992⟩, 39, [], 39⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1243242327826 4947802324992 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 66155 (mod 262144): B = 1248640397074 (mod 4947802324992), clock 39, endpoint 2639802224 + 10460353203 z. -/
def route263 : Chain :=
  ⟨⟨1248640397074, 4947802324992⟩, 39, [], 39⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1248640397074 4947802324992 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 66368 (mod 262144): B = 1252660637458 (mod 4947802324992), clock 39, endpoint 2648301581 + 10460353203 z. -/
def route264 : Chain :=
  ⟨⟨1252660637458, 4947802324992⟩, 39, [], 39⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1252660637458 4947802324992 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 66528 (mod 262144): B = 1255680536338 (mod 4947802324992), clock 39, endpoint 2654686073 + 10460353203 z. -/
def route265 : Chain :=
  ⟨⟨1255680536338, 4947802324992⟩, 39, [], 39⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1255680536338 4947802324992 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 66784 (mod 262144): B = 1260512374546 (mod 4947802324992), clock 39, endpoint 2664901262 + 10460353203 z. -/
def route266 : Chain :=
  ⟨⟨1260512374546, 4947802324992⟩, 39, [], 39⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1260512374546 4947802324992 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 67196 (mod 262144): B = 1268288614162 (mod 4947802324992), clock 39, endpoint 893780444 + 3486784401 z. -/
def route267 : Chain :=
  ⟨⟨1268288614162, 4947802324992⟩, 39, [], 39⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1268288614162 4947802324992 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 67696 (mod 262144): B = 1277725798162 (mod 4947802324992), clock 39, endpoint 900430958 + 3486784401 z. -/
def route268 : Chain :=
  ⟨⟨1277725798162, 4947802324992⟩, 39, [], 39⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1277725798162 4947802324992 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 68245 (mod 262144): B = 1288087826194 (mod 4947802324992), clock 39, endpoint 24508796960 + 94143178827 z. -/
def route269 : Chain :=
  ⟨⟨1288087826194, 4947802324992⟩, 39, [], 39⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1288087826194 4947802324992 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 68384 (mod 262144): B = 1290711363346 (mod 4947802324992), clock 39, endpoint 2728746191 + 10460353203 z. -/
def route270 : Chain :=
  ⟨⟨1290711363346, 4947802324992⟩, 39, [], 39⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1290711363346 4947802324992 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 68495 (mod 262144): B = 1292806418194 (mod 4947802324992), clock 39, endpoint 2733175433 + 10460353203 z. -/
def route271 : Chain :=
  ⟨⟨1292806418194, 4947802324992⟩, 39, [], 39⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1292806418194 4947802324992 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 68523 (mod 262144): B = 1293334900498 (mod 4947802324992), clock 39, endpoint 2734292720 + 10460353203 z. -/
def route272 : Chain :=
  ⟨⟨1293334900498, 4947802324992⟩, 39, [], 39⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1293334900498 4947802324992 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 68528 (mod 262144): B = 1293429272338 (mod 4947802324992), clock 39, endpoint 911497412 + 3486784401 z. -/
def route273 : Chain :=
  ⟨⟨1293429272338, 4947802324992⟩, 39, [], 39⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1293429272338 4947802324992 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 68572 (mod 262144): B = 1294259744530 (mod 4947802324992), clock 39, endpoint 2736247970 + 10460353203 z. -/
def route274 : Chain :=
  ⟨⟨1294259744530, 4947802324992⟩, 39, [], 39⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1294259744530 4947802324992 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 68837 (mod 262144): B = 1299261452050 (mod 4947802324992), clock 39, endpoint 24721400576 + 94143178827 z. -/
def route275 : Chain :=
  ⟨⟨1299261452050, 4947802324992⟩, 39, [], 39⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1299261452050 4947802324992 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 68867 (mod 262144): B = 1299827683090 (mod 4947802324992), clock 39, endpoint 305335487 + 1162261467 z. -/
def route276 : Chain :=
  ⟨⟨1299827683090, 4947802324992⟩, 39, [], 39⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1299827683090 4947802324992 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 68944 (mod 262144): B = 1301281009426 (mod 4947802324992), clock 39, endpoint 917030639 + 3486784401 z. -/
def route277 : Chain :=
  ⟨⟨1301281009426, 4947802324992⟩, 39, [], 39⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1301281009426 4947802324992 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 69005 (mod 262144): B = 1302432345874 (mod 4947802324992), clock 39, endpoint 8260578011 + 31381059609 z. -/
def route278 : Chain :=
  ⟨⟨1302432345874, 4947802324992⟩, 39, [], 39⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1302432345874 4947802324992 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 69216 (mod 262144): B = 1306414837522 (mod 4947802324992), clock 39, endpoint 8285836661 + 31381059609 z. -/
def route279 : Chain :=
  ⟨⟨1306414837522, 4947802324992⟩, 39, [], 39⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1306414837522 4947802324992 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 69684 (mod 262144): B = 1315248041746 (mod 4947802324992), clock 39, endpoint 926873399 + 3486784401 z. -/
def route280 : Chain :=
  ⟨⟨1315248041746, 4947802324992⟩, 39, [], 39⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1315248041746 4947802324992 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 70088 (mod 262144): B = 1322873286418 (mod 4947802324992), clock 39, endpoint 310749005 + 1162261467 z. -/
def route281 : Chain :=
  ⟨⟨1322873286418, 4947802324992⟩, 39, [], 39⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1322873286418 4947802324992 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 70184 (mod 262144): B = 1324685225746 (mod 4947802324992), clock 39, endpoint 933523913 + 3486784401 z. -/
def route282 : Chain :=
  ⟨⟨1324685225746, 4947802324992⟩, 39, [], 39⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1324685225746 4947802324992 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 70264 (mod 262144): B = 1326195175186 (mod 4947802324992), clock 39, endpoint 311529332 + 1162261467 z. -/
def route283 : Chain :=
  ⟨⟨1326195175186, 4947802324992⟩, 39, [], 39⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1326195175186 4947802324992 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 70525 (mod 262144): B = 1331121385234 (mod 4947802324992), clock 39, endpoint 8442536060 + 31381059609 z. -/
def route284 : Chain :=
  ⟨⟨1331121385234, 4947802324992⟩, 39, [], 39⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1331121385234 4947802324992 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 70549 (mod 262144): B = 1331574370066 (mod 4947802324992), clock 39, endpoint 25336227242 + 94143178827 z. -/
def route285 : Chain :=
  ⟨⟨1331574370066, 4947802324992⟩, 39, [], 39⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1331574370066 4947802324992 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 70912 (mod 262144): B = 1338425765650 (mod 4947802324992), clock 39, endpoint 2829621179 + 10460353203 z. -/
def route286 : Chain :=
  ⟨⟨1338425765650, 4947802324992⟩, 39, [], 39⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1338425765650 4947802324992 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 70915 (mod 262144): B = 1338482388754 (mod 4947802324992), clock 39, endpoint 943246964 + 3486784401 z. -/
def route287 : Chain :=
  ⟨⟨1338482388754, 4947802324992⟩, 39, [], 39⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1338482388754 4947802324992 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 70949 (mod 262144): B = 1339124117266 (mod 4947802324992), clock 39, endpoint 2831097593 + 10460353203 z. -/
def route288 : Chain :=
  ⟨⟨1339124117266, 4947802324992⟩, 39, [], 39⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1339124117266 4947802324992 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 71016 (mod 262144): B = 1340388699922 (mod 4947802324992), clock 39, endpoint 944590367 + 3486784401 z. -/
def route289 : Chain :=
  ⟨⟨1340388699922, 4947802324992⟩, 39, [], 39⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1340388699922 4947802324992 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 71063 (mod 262144): B = 1341275795218 (mod 4947802324992), clock 39, endpoint 2835646544 + 10460353203 z. -/
def route290 : Chain :=
  ⟨⟨1341275795218, 4947802324992⟩, 39, [], 39⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1341275795218 4947802324992 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 71197 (mod 262144): B = 1343804960530 (mod 4947802324992), clock 39, endpoint 8522980670 + 31381059609 z. -/
def route291 : Chain :=
  ⟨⟨1343804960530, 4947802324992⟩, 39, [], 39⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1343804960530 4947802324992 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 71372 (mod 262144): B = 1347107974930 (mod 4947802324992), clock 39, endpoint 8543929787 + 31381059609 z. -/
def route292 : Chain :=
  ⟨⟨1347107974930, 4947802324992⟩, 39, [], 39⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1347107974930 4947802324992 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 72833 (mod 262144): B = 1374683426578 (mod 4947802324992), clock 39, endpoint 2906274998 + 10460353203 z. -/
def route293 : Chain :=
  ⟨⟨1374683426578, 4947802324992⟩, 39, [], 39⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1374683426578 4947802324992 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 73249 (mod 262144): B = 1382535163666 (mod 4947802324992), clock 39, endpoint 2922874679 + 10460353203 z. -/
def route294 : Chain :=
  ⟨⟨1382535163666, 4947802324992⟩, 39, [], 39⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1382535163666 4947802324992 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 73389 (mod 262144): B = 1385177575186 (mod 4947802324992), clock 39, endpoint 8785383329 + 31381059609 z. -/
def route295 : Chain :=
  ⟨⟨1385177575186, 4947802324992⟩, 39, [], 39⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1385177575186 4947802324992 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 74615 (mod 262144): B = 1408317550354 (mod 4947802324992), clock 39, endpoint 8932146860 + 31381059609 z. -/
def route296 : Chain :=
  ⟨⟨1408317550354, 4947802324992⟩, 39, [], 39⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1408317550354 4947802324992 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 74988 (mod 262144): B = 1415357689618 (mod 4947802324992), clock 39, endpoint 2992266137 + 10460353203 z. -/
def route297 : Chain :=
  ⟨⟨1415357689618, 4947802324992⟩, 39, [], 39⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1415357689618 4947802324992 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 75160 (mod 262144): B = 1418604080914 (mod 4947802324992), clock 39, endpoint 999709823 + 3486784401 z. -/
def route298 : Chain :=
  ⟨⟨1418604080914, 4947802324992⟩, 39, [], 39⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1418604080914 4947802324992 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 75185 (mod 262144): B = 1419075940114 (mod 4947802324992), clock 39, endpoint 3000127043 + 10460353203 z. -/
def route299 : Chain :=
  ⟨⟨1419075940114, 4947802324992⟩, 39, [], 39⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1419075940114 4947802324992 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 75296 (mod 262144): B = 1421170994962 (mod 4947802324992), clock 39, endpoint 3004556285 + 10460353203 z. -/
def route300 : Chain :=
  ⟨⟨1421170994962, 4947802324992⟩, 39, [], 39⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1421170994962 4947802324992 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 75409 (mod 262144): B = 1423303798546 (mod 4947802324992), clock 39, endpoint 1003021778 + 3486784401 z. -/
def route301 : Chain :=
  ⟨⟨1423303798546, 4947802324992⟩, 39, [], 39⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1423303798546 4947802324992 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 75524 (mod 262144): B = 1425474350866 (mod 4947802324992), clock 39, endpoint 27122887685 + 94143178827 z. -/
def route302 : Chain :=
  ⟨⟨1425474350866, 4947802324992⟩, 39, [], 39⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1425474350866 4947802324992 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 75608 (mod 262144): B = 1427059797778 (mod 4947802324992), clock 39, endpoint 3017006048 + 10460353203 z. -/
def route303 : Chain :=
  ⟨⟨1427059797778, 4947802324992⟩, 39, [], 39⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1427059797778 4947802324992 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 76149 (mod 262144): B = 1437270830866 (mod 4947802324992), clock 39, endpoint 1012864538 + 3486784401 z. -/
def route304 : Chain :=
  ⟨⟨1437270830866, 4947802324992⟩, 39, [], 39⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1437270830866 4947802324992 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 76220 (mod 262144): B = 1438610910994 (mod 4947802324992), clock 39, endpoint 337936304 + 1162261467 z. -/
def route305 : Chain :=
  ⟨⟨1438610910994, 4947802324992⟩, 39, [], 39⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1438610910994 4947802324992 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 76412 (mod 262144): B = 1442234789650 (mod 4947802324992), clock 39, endpoint 27441793109 + 94143178827 z. -/
def route306 : Chain :=
  ⟨⟨1442234789650, 4947802324992⟩, 39, [], 39⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1442234789650 4947802324992 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 76493 (mod 262144): B = 1443763613458 (mod 4947802324992), clock 39, endpoint 27470882450 + 94143178827 z. -/
def route307 : Chain :=
  ⟨⟨1443763613458, 4947802324992⟩, 39, [], 39⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1443763613458 4947802324992 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 76597 (mod 262144): B = 1445726547730 (mod 4947802324992), clock 39, endpoint 3056470193 + 10460353203 z. -/
def route308 : Chain :=
  ⟨⟨1445726547730, 4947802324992⟩, 39, [], 39⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1445726547730 4947802324992 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 76704 (mod 262144): B = 1447746105106 (mod 4947802324992), clock 39, endpoint 1020246608 + 3486784401 z. -/
def route309 : Chain :=
  ⟨⟨1447746105106, 4947802324992⟩, 39, [], 39⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1447746105106 4947802324992 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 76833 (mod 262144): B = 1450180898578 (mod 4947802324992), clock 39, endpoint 9197661962 + 31381059609 z. -/
def route310 : Chain :=
  ⟨⟨1450180898578, 4947802324992⟩, 39, [], 39⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1450180898578 4947802324992 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 77219 (mod 262144): B = 1457466404626 (mod 4947802324992), clock 39, endpoint 342365546 + 1162261467 z. -/
def route311 : Chain :=
  ⟨⟨1457466404626, 4947802324992⟩, 39, [], 39⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1457466404626 4947802324992 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 77525 (mod 262144): B = 1463241961234 (mod 4947802324992), clock 39, endpoint 3093500252 + 10460353203 z. -/
def route312 : Chain :=
  ⟨⟨1463241961234, 4947802324992⟩, 39, [], 39⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1463241961234 4947802324992 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 77552 (mod 262144): B = 1463751569170 (mod 4947802324992), clock 39, endpoint 343841960 + 1162261467 z. -/
def route313 : Chain :=
  ⟨⟨1463751569170, 4947802324992⟩, 39, [], 39⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1463751569170 4947802324992 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 77659 (mod 262144): B = 1465771126546 (mod 4947802324992), clock 39, endpoint 9296541794 + 31381059609 z. -/
def route314 : Chain :=
  ⟨⟨1465771126546, 4947802324992⟩, 39, [], 39⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1465771126546 4947802324992 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 77767 (mod 262144): B = 1467809558290 (mod 4947802324992), clock 39, endpoint 9309470393 + 31381059609 z. -/
def route315 : Chain :=
  ⟨⟨1467809558290, 4947802324992⟩, 39, [], 39⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1467809558290 4947802324992 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 78077 (mod 262144): B = 1473660612370 (mod 4947802324992), clock 39, endpoint 3115526753 + 10460353203 z. -/
def route316 : Chain :=
  ⟨⟨1473660612370, 4947802324992⟩, 39, [], 39⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1473660612370 4947802324992 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 78416 (mod 262144): B = 1480059023122 (mod 4947802324992), clock 39, endpoint 3129053897 + 10460353203 z. -/
def route317 : Chain :=
  ⟨⟨1480059023122, 4947802324992⟩, 39, [], 39⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1480059023122 4947802324992 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 78925 (mod 262144): B = 1489666076434 (mod 4947802324992), clock 39, endpoint 9448093694 + 31381059609 z. -/
def route318 : Chain :=
  ⟨⟨1489666076434, 4947802324992⟩, 39, [], 39⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1489666076434 4947802324992 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 78980 (mod 262144): B = 1490704166674 (mod 4947802324992), clock 39, endpoint 28364033108 + 94143178827 z. -/
def route319 : Chain :=
  ⟨⟨1490704166674, 4947802324992⟩, 39, [], 39⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1490704166674 4947802324992 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 79192 (mod 262144): B = 1494705532690 (mod 4947802324992), clock 39, endpoint 1053339563 + 3486784401 z. -/
def route320 : Chain :=
  ⟨⟨1494705532690, 4947802324992⟩, 39, [], 39⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1494705532690 4947802324992 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 80040 (mod 262144): B = 1510710996754 (mod 4947802324992), clock 39, endpoint 354872945 + 1162261467 z. -/
def route321 : Chain :=
  ⟨⟨1510710996754, 4947802324992⟩, 39, [], 39⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1510710996754 4947802324992 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 80348 (mod 262144): B = 1516524302098 (mod 4947802324992), clock 39, endpoint 1068715550 + 3486784401 z. -/
def route322 : Chain :=
  ⟨⟨1516524302098, 4947802324992⟩, 39, [], 39⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1516524302098 4947802324992 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 80380 (mod 262144): B = 1517128281874 (mod 4947802324992), clock 39, endpoint 3207423548 + 10460353203 z. -/
def route323 : Chain :=
  ⟨⟨1517128281874, 4947802324992⟩, 39, [], 39⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1517128281874 4947802324992 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 80389 (mod 262144): B = 1517298151186 (mod 4947802324992), clock 39, endpoint 28870044077 + 94143178827 z. -/
def route324 : Chain :=
  ⟨⟨1517298151186, 4947802324992⟩, 39, [], 39⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1517298151186 4947802324992 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 80668 (mod 262144): B = 1522564099858 (mod 4947802324992), clock 39, endpoint 9656746904 + 31381059609 z. -/
def route325 : Chain :=
  ⟨⟨1522564099858, 4947802324992⟩, 39, [], 39⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1522564099858 4947802324992 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 80940 (mod 262144): B = 1527697927954 (mod 4947802324992), clock 39, endpoint 1076589758 + 3486784401 z. -/
def route326 : Chain :=
  ⟨⟨1527697927954, 4947802324992⟩, 39, [], 39⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1527697927954 4947802324992 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 81680 (mod 262144): B = 1541664960274 (mod 4947802324992), clock 39, endpoint 1086432518 + 3486784401 z. -/
def route327 : Chain :=
  ⟨⟨1541664960274, 4947802324992⟩, 39, [], 39⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1541664960274 4947802324992 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 81980 (mod 262144): B = 1547327270674 (mod 4947802324992), clock 39, endpoint 3271268477 + 10460353203 z. -/
def route328 : Chain :=
  ⟨⟨1547327270674, 4947802324992⟩, 39, [], 39⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1547327270674 4947802324992 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 82205 (mod 262144): B = 1551574003474 (mod 4947802324992), clock 39, endpoint 3280246670 + 10460353203 z. -/
def route329 : Chain :=
  ⟨⟨1551574003474, 4947802324992⟩, 39, [], 39⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1551574003474 4947802324992 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 82501 (mod 262144): B = 1557160816402 (mod 4947802324992), clock 39, endpoint 3292057982 + 10460353203 z. -/
def route330 : Chain :=
  ⟨⟨1557160816402, 4947802324992⟩, 39, [], 39⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1557160816402 4947802324992 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 83280 (mod 262144): B = 1571863949074 (mod 4947802324992), clock 39, endpoint 1107714161 + 3486784401 z. -/
def route331 : Chain :=
  ⟨⟨1571863949074, 4947802324992⟩, 39, [], 39⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1571863949074 4947802324992 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 83964 (mod 262144): B = 1584774016786 (mod 4947802324992), clock 39, endpoint 10051308569 + 31381059609 z. -/
def route332 : Chain :=
  ⟨⟨1584774016786, 4947802324992⟩, 39, [], 39⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1584774016786 4947802324992 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 84588 (mod 262144): B = 1596551622418 (mod 4947802324992), clock 39, endpoint 30378021401 + 94143178827 z. -/
def route333 : Chain :=
  ⟨⟨1596551622418, 4947802324992⟩, 39, [], 39⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1596551622418 4947802324992 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 84695 (mod 262144): B = 1598571179794 (mod 4947802324992), clock 39, endpoint 1126535114 + 3486784401 z. -/
def route334 : Chain :=
  ⟨⟨1598571179794, 4947802324992⟩, 39, [], 39⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1598571179794 4947802324992 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 84917 (mod 262144): B = 1602761289490 (mod 4947802324992), clock 39, endpoint 1129487942 + 3486784401 z. -/
def route335 : Chain :=
  ⟨⟨1602761289490, 4947802324992⟩, 39, [], 39⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1602761289490 4947802324992 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 85016 (mod 262144): B = 1604629851922 (mod 4947802324992), clock 39, endpoint 376934915 + 1162261467 z. -/
def route336 : Chain :=
  ⟨⟨1604629851922, 4947802324992⟩, 39, [], 39⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1604629851922 4947802324992 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 85192 (mod 262144): B = 1607951740690 (mod 4947802324992), clock 39, endpoint 377715242 + 1162261467 z. -/
def route337 : Chain :=
  ⟨⟨1607951740690, 4947802324992⟩, 39, [], 39⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1607951740690 4947802324992 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 85365 (mod 262144): B = 1611217006354 (mod 4947802324992), clock 39, endpoint 30657063647 + 94143178827 z. -/
def route338 : Chain :=
  ⟨⟨1611217006354, 4947802324992⟩, 39, [], 39⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1611217006354 4947802324992 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 85384 (mod 262144): B = 1611575619346 (mod 4947802324992), clock 39, endpoint 3407098565 + 10460353203 z. -/
def route339 : Chain :=
  ⟨⟨1611575619346, 4947802324992⟩, 39, [], 39⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1611575619346 4947802324992 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 85472 (mod 262144): B = 1613236563730 (mod 4947802324992), clock 39, endpoint 1136870012 + 3486784401 z. -/
def route340 : Chain :=
  ⟨⟨1613236563730, 4947802324992⟩, 39, [], 39⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1613236563730 4947802324992 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 86165 (mod 262144): B = 1626316500754 (mod 4947802324992), clock 39, endpoint 10314788609 + 31381059609 z. -/
def route341 : Chain :=
  ⟨⟨1626316500754, 4947802324992⟩, 39, [], 39⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1626316500754 4947802324992 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 86441 (mod 262144): B = 1631525826322 (mod 4947802324992), clock 39, endpoint 3449276120 + 10460353203 z. -/
def route342 : Chain :=
  ⟨⟨1631525826322, 4947802324992⟩, 39, [], 39⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1631525826322 4947802324992 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 86452 (mod 262144): B = 1631733444370 (mod 4947802324992), clock 39, endpoint 10349145164 + 31381059609 z. -/
def route343 : Chain :=
  ⟨⟨1631733444370, 4947802324992⟩, 39, [], 39⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1631733444370 4947802324992 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 86479 (mod 262144): B = 1632243052306 (mod 4947802324992), clock 39, endpoint 3450792437 + 10460353203 z. -/
def route344 : Chain :=
  ⟨⟨1632243052306, 4947802324992⟩, 39, [], 39⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1632243052306 4947802324992 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 86572 (mod 262144): B = 1633998368530 (mod 4947802324992), clock 39, endpoint 10363510271 + 31381059609 z. -/
def route345 : Chain :=
  ⟨⟨1633998368530, 4947802324992⟩, 39, [], 39⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1633998368530 4947802324992 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 86623 (mod 262144): B = 1634960961298 (mod 4947802324992), clock 39, endpoint 3456538481 + 10460353203 z. -/
def route346 : Chain :=
  ⟨⟨1634960961298, 4947802324992⟩, 39, [], 39⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1634960961298 4947802324992 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 86845 (mod 262144): B = 1639151070994 (mod 4947802324992), clock 39, endpoint 3465396965 + 10460353203 z. -/
def route347 : Chain :=
  ⟨⟨1639151070994, 4947802324992⟩, 39, [], 39⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1639151070994 4947802324992 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 87392 (mod 262144): B = 1649475350290 (mod 4947802324992), clock 39, endpoint 10461671849 + 31381059609 z. -/
def route348 : Chain :=
  ⟨⟨1649475350290, 4947802324992⟩, 39, [], 39⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1649475350290 4947802324992 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 88660 (mod 262144): B = 1673408048914 (mod 4947802324992), clock 39, endpoint 393091229 + 1162261467 z. -/
def route349 : Chain :=
  ⟨⟨1673408048914, 4947802324992⟩, 39, [], 39⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1673408048914 4947802324992 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 89040 (mod 262144): B = 1680580308754 (mod 4947802324992), clock 39, endpoint 3552984227 + 10460353203 z. -/
def route350 : Chain :=
  ⟨⟨1680580308754, 4947802324992⟩, 39, [], 39⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1680580308754 4947802324992 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 89296 (mod 262144): B = 1685412146962 (mod 4947802324992), clock 39, endpoint 3563199416 + 10460353203 z. -/
def route351 : Chain :=
  ⟨⟨1685412146962, 4947802324992⟩, 39, [], 39⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1685412146962 4947802324992 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 89301 (mod 262144): B = 1685506518802 (mod 4947802324992), clock 39, endpoint 1187799644 + 3486784401 z. -/
def route352 : Chain :=
  ⟨⟨1685506518802, 4947802324992⟩, 39, [], 39⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1685506518802 4947802324992 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 89333 (mod 262144): B = 1686110498578 (mod 4947802324992), clock 39, endpoint 3564675830 + 10460353203 z. -/
def route353 : Chain :=
  ⟨⟨1686110498578, 4947802324992⟩, 39, [], 39⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1686110498578 4947802324992 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 89468 (mod 262144): B = 1688658538258 (mod 4947802324992), clock 39, endpoint 1190020916 + 3486784401 z. -/
def route354 : Chain :=
  ⟨⟨1688658538258, 4947802324992⟩, 39, [], 39⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1688658538258 4947802324992 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 89621 (mod 262144): B = 1691546316562 (mod 4947802324992), clock 39, endpoint 10728503750 + 31381059609 z. -/
def route355 : Chain :=
  ⟨⟨1691546316562, 4947802324992⟩, 39, [], 39⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1691546316562 4947802324992 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 90028 (mod 262144): B = 1699228184338 (mod 4947802324992), clock 39, endpoint 10777225412 + 31381059609 z. -/
def route356 : Chain :=
  ⟨⟨1699228184338, 4947802324992⟩, 39, [], 39⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1699228184338 4947802324992 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 91104 (mod 262144): B = 1719537004306 (mod 4947802324992), clock 39, endpoint 10906032557 + 31381059609 z. -/
def route357 : Chain :=
  ⟨⟨1719537004306, 4947802324992⟩, 39, [], 39⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1719537004306 4947802324992 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 91676 (mod 262144): B = 1730333142802 (mod 4947802324992), clock 39, endpoint 3658168748 + 10460353203 z. -/
def route358 : Chain :=
  ⟨⟨1730333142802, 4947802324992⟩, 39, [], 39⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1730333142802 4947802324992 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 91813 (mod 262144): B = 1732918931218 (mod 4947802324992), clock 39, endpoint 10990906409 + 31381059609 z. -/
def route359 : Chain :=
  ⟨⟨1732918931218, 4947802324992⟩, 39, [], 39⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1732918931218 4947802324992 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 91900 (mod 262144): B = 1734561001234 (mod 4947802324992), clock 39, endpoint 1222369013 + 3486784401 z. -/
def route360 : Chain :=
  ⟨⟨1734561001234, 4947802324992⟩, 39, [], 39⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1734561001234 4947802324992 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 92376 (mod 262144): B = 1743545200402 (mod 4947802324992), clock 39, endpoint 3686100905 + 10460353203 z. -/
def route361 : Chain :=
  ⟨⟨1743545200402, 4947802324992⟩, 39, [], 39⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1743545200402 4947802324992 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 92760 (mod 262144): B = 1750792957714 (mod 4947802324992), clock 39, endpoint 11104271066 + 31381059609 z. -/
def route362 : Chain :=
  ⟨⟨1750792957714, 4947802324992⟩, 39, [], 39⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1750792957714 4947802324992 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 92917 (mod 262144): B = 1753756233490 (mod 4947802324992), clock 39, endpoint 11123065415 + 31381059609 z. -/
def route363 : Chain :=
  ⟨⟨1753756233490, 4947802324992⟩, 39, [], 39⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1753756233490 4947802324992 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 93148 (mod 262144): B = 1758116212498 (mod 4947802324992), clock 39, endpoint 11150718248 + 31381059609 z. -/
def route364 : Chain :=
  ⟨⟨1758116212498, 4947802324992⟩, 39, [], 39⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1758116212498 4947802324992 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 93239 (mod 262144): B = 1759833779986 (mod 4947802324992), clock 39, endpoint 3720537263 + 10460353203 z. -/
def route365 : Chain :=
  ⟨⟨1759833779986, 4947802324992⟩, 39, [], 39⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1759833779986 4947802324992 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 93245 (mod 262144): B = 1759947026194 (mod 4947802324992), clock 39, endpoint 33486990131 + 94143178827 z. -/
def route366 : Chain :=
  ⟨⟨1759947026194, 4947802324992⟩, 39, [], 39⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1759947026194 4947802324992 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 93609 (mod 262144): B = 1766817296146 (mod 4947802324992), clock 39, endpoint 3735301403 + 10460353203 z. -/
def route367 : Chain :=
  ⟨⟨1766817296146, 4947802324992⟩, 39, [], 39⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1766817296146 4947802324992 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 93868 (mod 262144): B = 1771705757458 (mod 4947802324992), clock 39, endpoint 3745636301 + 10460353203 z. -/
def route368 : Chain :=
  ⟨⟨1771705757458, 4947802324992⟩, 39, [], 39⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1771705757458 4947802324992 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 94167 (mod 262144): B = 1777349193490 (mod 4947802324992), clock 39, endpoint 3757567322 + 10460353203 z. -/
def route369 : Chain :=
  ⟨⟨1777349193490, 4947802324992⟩, 39, [], 39⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1777349193490 4947802324992 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 94277 (mod 262144): B = 1779425373970 (mod 4947802324992), clock 39, endpoint 1253985554 + 3486784401 z. -/
def route370 : Chain :=
  ⟨⟨1779425373970, 4947802324992⟩, 39, [], 39⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1779425373970 4947802324992 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 94309 (mod 262144): B = 1780029353746 (mod 4947802324992), clock 39, endpoint 3763233560 + 10460353203 z. -/
def route371 : Chain :=
  ⟨⟨1780029353746, 4947802324992⟩, 39, [], 39⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1780029353746 4947802324992 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 94388 (mod 262144): B = 1781520428818 (mod 4947802324992), clock 39, endpoint 1255461968 + 3486784401 z. -/
def route372 : Chain :=
  ⟨⟨1781520428818, 4947802324992⟩, 39, [], 39⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1781520428818 4947802324992 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 94749 (mod 262144): B = 1788334075666 (mod 4947802324992), clock 39, endpoint 11342372744 + 31381059609 z. -/
def route373 : Chain :=
  ⟨⟨1788334075666, 4947802324992⟩, 39, [], 39⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1788334075666 4947802324992 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 95045 (mod 262144): B = 1793920888594 (mod 4947802324992), clock 39, endpoint 11377806680 + 31381059609 z. -/
def route374 : Chain :=
  ⟨⟨1793920888594, 4947802324992⟩, 39, [], 39⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1793920888594 4947802324992 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 95488 (mod 262144): B = 1802282233618 (mod 4947802324992), clock 39, endpoint 11430837875 + 31381059609 z. -/
def route375 : Chain :=
  ⟨⟨1802282233618, 4947802324992⟩, 39, [], 39⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1802282233618 4947802324992 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 95525 (mod 262144): B = 1802980585234 (mod 4947802324992), clock 39, endpoint 11435267117 + 31381059609 z. -/
def route376 : Chain :=
  ⟨⟨1802980585234, 4947802324992⟩, 39, [], 39⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1802980585234 4947802324992 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 95600 (mod 262144): B = 1804396162834 (mod 4947802324992), clock 39, endpoint 1271582813 + 3486784401 z. -/
def route377 : Chain :=
  ⟨⟨1804396162834, 4947802324992⟩, 39, [], 39⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1804396162834 4947802324992 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 96099 (mod 262144): B = 1813814472466 (mod 4947802324992), clock 39, endpoint 1278220025 + 3486784401 z. -/
def route378 : Chain :=
  ⟨⟨1813814472466, 4947802324992⟩, 39, [], 39⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1813814472466 4947802324992 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 96197 (mod 262144): B = 1815664160530 (mod 4947802324992), clock 39, endpoint 11515711727 + 31381059609 z. -/
def route379 : Chain :=
  ⟨⟨1815664160530, 4947802324992⟩, 39, [], 39⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1815664160530 4947802324992 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 96208 (mod 262144): B = 1815871778578 (mod 4947802324992), clock 39, endpoint 3839009510 + 10460353203 z. -/
def route380 : Chain :=
  ⟨⟨1815871778578, 4947802324992⟩, 39, [], 39⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1815871778578 4947802324992 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 96672 (mod 262144): B = 1824629485330 (mod 4947802324992), clock 39, endpoint 11572573619 + 31381059609 z. -/
def route381 : Chain :=
  ⟨⟨1824629485330, 4947802324992⟩, 39, [], 39⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1824629485330 4947802324992 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 97456 (mod 262144): B = 1839426989842 (mod 4947802324992), clock 39, endpoint 432089840 + 1162261467 z. -/
def route382 : Chain :=
  ⟨⟨1839426989842, 4947802324992⟩, 39, [], 39⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1839426989842 4947802324992 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 97845 (mod 262144): B = 1846769118994 (mod 4947802324992), clock 39, endpoint 3904330853 + 10460353203 z. -/
def route383 : Chain :=
  ⟨⟨1846769118994, 4947802324992⟩, 39, [], 39⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1846769118994 4947802324992 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 98088 (mod 262144): B = 1851355590418 (mod 4947802324992), clock 39, endpoint 1304675768 + 3486784401 z. -/
def route384 : Chain :=
  ⟨⟨1851355590418, 4947802324992⟩, 39, [], 39⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1851355590418 4947802324992 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 98421 (mod 262144): B = 1857640754962 (mod 4947802324992), clock 39, endpoint 1309105010 + 3486784401 z. -/
def route385 : Chain :=
  ⟨⟨1857640754962, 4947802324992⟩, 39, [], 39⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1857640754962 4947802324992 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 98624 (mod 262144): B = 1861472251666 (mod 4947802324992), clock 39, endpoint 1311805118 + 3486784401 z. -/
def route386 : Chain :=
  ⟨⟨1861472251666, 4947802324992⟩, 39, [], 39⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1861472251666 4947802324992 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 98693 (mod 262144): B = 1862774583058 (mod 4947802324992), clock 39, endpoint 3938168666 + 10460353203 z. -/
def route387 : Chain :=
  ⟨⟨1862774583058, 4947802324992⟩, 39, [], 39⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1862774583058 4947802324992 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 99031 (mod 262144): B = 1869154119442 (mod 4947802324992), clock 39, endpoint 1317218636 + 3486784401 z. -/
def route388 : Chain :=
  ⟨⟨1869154119442, 4947802324992⟩, 39, [], 39⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1869154119442 4947802324992 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 99253 (mod 262144): B = 1873344229138 (mod 4947802324992), clock 39, endpoint 1320171464 + 3486784401 z. -/
def route389 : Chain :=
  ⟨⟨1873344229138, 4947802324992⟩, 39, [], 39⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1873344229138 4947802324992 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 99613 (mod 262144): B = 1880139001618 (mod 4947802324992), clock 39, endpoint 11924638499 + 31381059609 z. -/
def route390 : Chain :=
  ⟨⟨1880139001618, 4947802324992⟩, 39, [], 39⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1880139001618 4947802324992 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 99709 (mod 262144): B = 1881950940946 (mod 4947802324992), clock 39, endpoint 35808391757 + 94143178827 z. -/
def route391 : Chain :=
  ⟨⟨1881950940946, 4947802324992⟩, 39, [], 39⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1881950940946 4947802324992 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 99944 (mod 262144): B = 1886386417426 (mod 4947802324992), clock 39, endpoint 443120825 + 1162261467 z. -/
def route392 : Chain :=
  ⟨⟨1886386417426, 4947802324992⟩, 39, [], 39⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1886386417426 4947802324992 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 100096 (mod 262144): B = 1889255321362 (mod 4947802324992), clock 39, endpoint 11982458063 + 31381059609 z. -/
def route393 : Chain :=
  ⟨⟨1889255321362, 4947802324992⟩, 39, [], 39⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1889255321362 4947802324992 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 100172 (mod 262144): B = 1890689773330 (mod 4947802324992), clock 39, endpoint 11991555965 + 31381059609 z. -/
def route394 : Chain :=
  ⟨⟨1890689773330, 4947802324992⟩, 39, [], 39⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1890689773330 4947802324992 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 100407 (mod 262144): B = 1895125249810 (mod 4947802324992), clock 39, endpoint 4006562546 + 10460353203 z. -/
def route395 : Chain :=
  ⟨⟨1895125249810, 4947802324992⟩, 39, [], 39⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1895125249810 4947802324992 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 100629 (mod 262144): B = 1899315359506 (mod 4947802324992), clock 39, endpoint 4015421030 + 10460353203 z. -/
def route396 : Chain :=
  ⟨⟨1899315359506, 4947802324992⟩, 39, [], 39⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1899315359506 4947802324992 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 100649 (mod 262144): B = 1899692846866 (mod 4947802324992), clock 39, endpoint 12048657275 + 31381059609 z. -/
def route397 : Chain :=
  ⟨⟨1899692846866, 4947802324992⟩, 39, [], 39⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1899692846866 4947802324992 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 100779 (mod 262144): B = 1902146514706 (mod 4947802324992), clock 39, endpoint 1340468831 + 3486784401 z. -/
def route398 : Chain :=
  ⟨⟨1902146514706, 4947802324992⟩, 39, [], 39⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1902146514706 4947802324992 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 100853 (mod 262144): B = 1903543217938 (mod 4947802324992), clock 39, endpoint 1341453107 + 3486784401 z. -/
def route399 : Chain :=
  ⟨⟨1903543217938, 4947802324992⟩, 39, [], 39⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1903543217938 4947802324992 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 101529 (mod 262144): B = 1916302290706 (mod 4947802324992), clock 39, endpoint 36462004220 + 94143178827 z. -/
def route400 : Chain :=
  ⟨⟨1916302290706, 4947802324992⟩, 39, [], 39⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1916302290706 4947802324992 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 101708 (mod 262144): B = 1919680802578 (mod 4947802324992), clock 39, endpoint 4058476454 + 10460353203 z. -/
def route401 : Chain :=
  ⟨⟨1919680802578, 4947802324992⟩, 39, [], 39⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1919680802578 4947802324992 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 102080 (mod 262144): B = 1926702067474 (mod 4947802324992), clock 39, endpoint 452591156 + 1162261467 z. -/
def route402 : Chain :=
  ⟨⟨1926702067474, 4947802324992⟩, 39, [], 39⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1926702067474 4947802324992 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 102101 (mod 262144): B = 1927098429202 (mod 4947802324992), clock 39, endpoint 12222475094 + 31381059609 z. -/
def route403 : Chain :=
  ⟨⟨1927098429202, 4947802324992⟩, 39, [], 39⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1927098429202 4947802324992 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 102448 (mod 262144): B = 1933647834898 (mod 4947802324992), clock 39, endpoint 36792042608 + 94143178827 z. -/
def route404 : Chain :=
  ⟨⟨1933647834898, 4947802324992⟩, 39, [], 39⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1933647834898 4947802324992 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 102467 (mod 262144): B = 1934006447890 (mod 4947802324992), clock 39, endpoint 4088762894 + 10460353203 z. -/
def route405 : Chain :=
  ⟨⟨1934006447890, 4947802324992⟩, 39, [], 39⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1934006447890 4947802324992 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 102800 (mod 262144): B = 1940291612434 (mod 4947802324992), clock 39, endpoint 4102050620 + 10460353203 z. -/
def route406 : Chain :=
  ⟨⟨1940291612434, 4947802324992⟩, 39, [], 39⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1940291612434 4947802324992 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 102821 (mod 262144): B = 1940687974162 (mod 4947802324992), clock 39, endpoint 4102888583 + 10460353203 z. -/
def route407 : Chain :=
  ⟨⟨1940687974162, 4947802324992⟩, 39, [], 39⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1940687974162 4947802324992 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 102892 (mod 262144): B = 1942028054290 (mod 4947802324992), clock 39, endpoint 4105721702 + 10460353203 z. -/
def route408 : Chain :=
  ⟨⟨1942028054290, 4947802324992⟩, 39, [], 39⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1942028054290 4947802324992 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 102941 (mod 262144): B = 1942952898322 (mod 4947802324992), clock 39, endpoint 36969092570 + 94143178827 z. -/
def route409 : Chain :=
  ⟨⟨1942952898322, 4947802324992⟩, 39, [], 39⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1942952898322 4947802324992 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 103069 (mod 262144): B = 1945368817426 (mod 4947802324992), clock 39, endpoint 12338353640 + 31381059609 z. -/
def route410 : Chain :=
  ⟨⟨1945368817426, 4947802324992⟩, 39, [], 39⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1945368817426 4947802324992 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 103180 (mod 262144): B = 1947463872274 (mod 4947802324992), clock 39, endpoint 12351641366 + 31381059609 z. -/
def route411 : Chain :=
  ⟨⟨1947463872274, 4947802324992⟩, 39, [], 39⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1947463872274 4947802324992 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 103237 (mod 262144): B = 1948539711250 (mod 4947802324992), clock 39, endpoint 37075394378 + 94143178827 z. -/
def route412 : Chain :=
  ⟨⟨1948539711250, 4947802324992⟩, 39, [], 39⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1948539711250 4947802324992 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 103563 (mod 262144): B = 1954692755218 (mod 4947802324992), clock 39, endpoint 1377498890 + 3486784401 z. -/
def route413 : Chain :=
  ⟨⟨1954692755218, 4947802324992⟩, 39, [], 39⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1954692755218 4947802324992 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 104335 (mod 262144): B = 1969263767314 (mod 4947802324992), clock 39, endpoint 4163301848 + 10460353203 z. -/
def route414 : Chain :=
  ⟨⟨1969263767314, 4947802324992⟩, 39, [], 39⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1969263767314 4947802324992 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 104668 (mod 262144): B = 1975548931858 (mod 4947802324992), clock 39, endpoint 4176589574 + 10460353203 z. -/
def route415 : Chain :=
  ⟨⟨1975548931858, 4947802324992⟩, 39, [], 39⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1975548931858 4947802324992 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 104936 (mod 262144): B = 1980607262482 (mod 4947802324992), clock 39, endpoint 37685552393 + 94143178827 z. -/
def route416 : Chain :=
  ⟨⟨1980607262482, 4947802324992⟩, 39, [], 39⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1980607262482 4947802324992 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 105345 (mod 262144): B = 1988326878994 (mod 4947802324992), clock 39, endpoint 467067107 + 1162261467 z. -/
def route417 : Chain :=
  ⟨⟨1988326878994, 4947802324992⟩, 39, [], 39⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1988326878994 4947802324992 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 105669 (mod 262144): B = 1994442174226 (mod 4947802324992), clock 39, endpoint 12649597670 + 31381059609 z. -/
def route418 : Chain :=
  ⟨⟨1994442174226, 4947802324992⟩, 39, [], 39⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1994442174226 4947802324992 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 105861 (mod 262144): B = 1998066052882 (mod 4947802324992), clock 39, endpoint 4224193949 + 10460353203 z. -/
def route419 : Chain :=
  ⟨⟨1998066052882, 4947802324992⟩, 39, [], 39⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1998066052882 4947802324992 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 106051 (mod 262144): B = 2001652182802 (mod 4947802324992), clock 39, endpoint 1410591845 + 3486784401 z. -/
def route420 : Chain :=
  ⟨⟨2001652182802, 4947802324992⟩, 39, [], 39⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2001652182802 4947802324992 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 106277 (mod 262144): B = 2005917789970 (mod 4947802324992), clock 39, endpoint 4240793630 + 10460353203 z. -/
def route421 : Chain :=
  ⟨⟨2005917789970, 4947802324992⟩, 39, [], 39⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2005917789970 4947802324992 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 107057 (mod 262144): B = 2020639797010 (mod 4947802324992), clock 39, endpoint 4271918033 + 10460353203 z. -/
def route422 : Chain :=
  ⟨⟨2020639797010, 4947802324992⟩, 39, [], 39⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2020639797010 4947802324992 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 107077 (mod 262144): B = 2021017284370 (mod 4947802324992), clock 39, endpoint 12818148284 + 31381059609 z. -/
def route423 : Chain :=
  ⟨⟨2021017284370, 4947802324992⟩, 39, [], 39⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2021017284370 4947802324992 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 107152 (mod 262144): B = 2022432861970 (mod 4947802324992), clock 39, endpoint 1425236276 + 3486784401 z. -/
def route424 : Chain :=
  ⟨⟨2022432861970, 4947802324992⟩, 39, [], 39⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2022432861970 4947802324992 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 107393 (mod 262144): B = 2026981584658 (mod 4947802324992), clock 39, endpoint 1428441824 + 3486784401 z. -/
def route425 : Chain :=
  ⟨⟨2026981584658, 4947802324992⟩, 39, [], 39⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2026981584658 4947802324992 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 107572 (mod 262144): B = 2030360096530 (mod 4947802324992), clock 39, endpoint 4292468120 + 10460353203 z. -/
def route426 : Chain :=
  ⟨⟨2030360096530, 4947802324992⟩, 39, [], 39⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2030360096530 4947802324992 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 107984 (mod 262144): B = 2038136336146 (mod 4947802324992), clock 39, endpoint 1436302730 + 3486784401 z. -/
def route427 : Chain :=
  ⟨⟨2038136336146, 4947802324992⟩, 39, [], 39⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2038136336146 4947802324992 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 108096 (mod 262144): B = 2040250265362 (mod 4947802324992), clock 39, endpoint 4313377334 + 10460353203 z. -/
def route428 : Chain :=
  ⟨⟨2040250265362, 4947802324992⟩, 39, [], 39⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2040250265362 4947802324992 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 108605 (mod 262144): B = 2049857318674 (mod 4947802324992), clock 39, endpoint 13001064005 + 31381059609 z. -/
def route429 : Chain :=
  ⟨⟨2049857318674, 4947802324992⟩, 39, [], 39⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2049857318674 4947802324992 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 109089 (mod 262144): B = 2058992512786 (mod 4947802324992), clock 39, endpoint 4353001094 + 10460353203 z. -/
def route430 : Chain :=
  ⟨⟨2058992512786, 4947802324992⟩, 39, [], 39⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2058992512786 4947802324992 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 109265 (mod 262144): B = 2062314401554 (mod 4947802324992), clock 39, endpoint 4360024037 + 10460353203 z. -/
def route431 : Chain :=
  ⟨⟨2062314401554, 4947802324992⟩, 39, [], 39⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2062314401554 4947802324992 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 109772 (mod 262144): B = 2071883706130 (mod 4947802324992), clock 39, endpoint 39422294072 + 94143178827 z. -/
def route432 : Chain :=
  ⟨⟨2071883706130, 4947802324992⟩, 39, [], 39⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2071883706130 4947802324992 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 110060 (mod 262144): B = 2077319524114 (mod 4947802324992), clock 39, endpoint 4391746985 + 10460353203 z. -/
def route433 : Chain :=
  ⟨⟨2077319524114, 4947802324992⟩, 39, [], 39⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2077319524114 4947802324992 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 110251 (mod 262144): B = 2080924528402 (mod 4947802324992), clock 39, endpoint 4399368473 + 10460353203 z. -/
def route434 : Chain :=
  ⟨⟨2080924528402, 4947802324992⟩, 39, [], 39⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2080924528402 4947802324992 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 110557 (mod 262144): B = 2086700085010 (mod 4947802324992), clock 39, endpoint 39704209337 + 94143178827 z. -/
def route435 : Chain :=
  ⟨⟨2086700085010, 4947802324992⟩, 39, [], 39⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2086700085010 4947802324992 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 110620 (mod 262144): B = 2087889170194 (mod 4947802324992), clock 39, endpoint 1471364237 + 3486784401 z. -/
def route436 : Chain :=
  ⟨⟨2087889170194, 4947802324992⟩, 39, [], 39⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2087889170194 4947802324992 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 110813 (mod 262144): B = 2091531923218 (mod 4947802324992), clock 39, endpoint 39796146035 + 94143178827 z. -/
def route437 : Chain :=
  ⟨⟨2091531923218, 4947802324992⟩, 39, [], 39⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2091531923218 4947802324992 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 111156 (mod 262144): B = 2098005831442 (mod 4947802324992), clock 39, endpoint 13306442285 + 31381059609 z. -/
def route438 : Chain :=
  ⟨⟨2098005831442, 4947802324992⟩, 39, [], 39⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2098005831442 4947802324992 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 111276 (mod 262144): B = 2100270755602 (mod 4947802324992), clock 39, endpoint 13320807392 + 31381059609 z. -/
def route439 : Chain :=
  ⟨⟨2100270755602, 4947802324992⟩, 39, [], 39⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2100270755602 4947802324992 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 111367 (mod 262144): B = 2101988323090 (mod 4947802324992), clock 39, endpoint 4443900311 + 10460353203 z. -/
def route440 : Chain :=
  ⟨⟨2101988323090, 4947802324992⟩, 39, [], 39⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2101988323090 4947802324992 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 111875 (mod 262144): B = 2111576502034 (mod 4947802324992), clock 39, endpoint 496019009 + 1162261467 z. -/
def route441 : Chain :=
  ⟨⟨2111576502034, 4947802324992⟩, 39, [], 39⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2111576502034 4947802324992 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 112073 (mod 262144): B = 2115313626898 (mod 4947802324992), clock 39, endpoint 4472071886 + 10460353203 z. -/
def route442 : Chain :=
  ⟨⟨2115313626898, 4947802324992⟩, 39, [], 39⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2115313626898 4947802324992 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 112144 (mod 262144): B = 2116653707026 (mod 4947802324992), clock 39, endpoint 4474905005 + 10460353203 z. -/
def route443 : Chain :=
  ⟨⟨2116653707026, 4947802324992⟩, 39, [], 39⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2116653707026 4947802324992 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 112215 (mod 262144): B = 2117993787154 (mod 4947802324992), clock 39, endpoint 4477738124 + 10460353203 z. -/
def route444 : Chain :=
  ⟨⟨2117993787154, 4947802324992⟩, 39, [], 39⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2117993787154 4947802324992 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 112752 (mod 262144): B = 2128129322770 (mod 4947802324992), clock 39, endpoint 4499166080 + 10460353203 z. -/
def route445 : Chain :=
  ⟨⟨2128129322770, 4947802324992⟩, 39, [], 39⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2128129322770 4947802324992 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 112960 (mod 262144): B = 2132055191314 (mod 4947802324992), clock 39, endpoint 1502488640 + 3486784401 z. -/
def route446 : Chain :=
  ⟨⟨2132055191314, 4947802324992⟩, 39, [], 39⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2132055191314 4947802324992 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 113288 (mod 262144): B = 2138245984018 (mod 4947802324992), clock 39, endpoint 4520554130 + 10460353203 z. -/
def route447 : Chain :=
  ⟨⟨2138245984018, 4947802324992⟩, 39, [], 39⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2138245984018 4947802324992 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 113804 (mod 262144): B = 2147985157906 (mod 4947802324992), clock 39, endpoint 13623432356 + 31381059609 z. -/
def route448 : Chain :=
  ⟨⟨2147985157906, 4947802324992⟩, 39, [], 39⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2147985157906 4947802324992 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 113808 (mod 262144): B = 2148060655378 (mod 4947802324992), clock 39, endpoint 504589304 + 1162261467 z. -/
def route449 : Chain :=
  ⟨⟨2148060655378, 4947802324992⟩, 39, [], 39⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2148060655378 4947802324992 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 113861 (mod 262144): B = 2149060996882 (mod 4947802324992), clock 39, endpoint 40890767348 + 94143178827 z. -/
def route450 : Chain :=
  ⟨⟨2149060996882, 4947802324992⟩, 39, [], 39⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2149060996882 4947802324992 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 114268 (mod 262144): B = 2156742864658 (mod 4947802324992), clock 39, endpoint 41036932334 + 94143178827 z. -/
def route451 : Chain :=
  ⟨⟨2156742864658, 4947802324992⟩, 39, [], 39⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2156742864658 4947802324992 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 114373 (mod 262144): B = 2158724673298 (mod 4947802324992), clock 39, endpoint 4563848972 + 10460353203 z. -/
def route452 : Chain :=
  ⟨⟨2158724673298, 4947802324992⟩, 39, [], 39⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2158724673298 4947802324992 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 114520 (mod 262144): B = 2161499205394 (mod 4947802324992), clock 39, endpoint 507746081 + 1162261467 z. -/
def route453 : Chain :=
  ⟨⟨2161499205394, 4947802324992⟩, 39, [], 39⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2161499205394 4947802324992 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 114620 (mod 262144): B = 2163386642194 (mod 4947802324992), clock 39, endpoint 4573705034 + 10460353203 z. -/
def route454 : Chain :=
  ⟨⟨2163386642194, 4947802324992⟩, 39, [], 39⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2163386642194 4947802324992 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 115115 (mod 262144): B = 2172729454354 (mod 4947802324992), clock 39, endpoint 1531152353 + 3486784401 z. -/
def route455 : Chain :=
  ⟨⟨2172729454354, 4947802324992⟩, 39, [], 39⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2172729454354 4947802324992 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 115240 (mod 262144): B = 2175088750354 (mod 4947802324992), clock 39, endpoint 4598444945 + 10460353203 z. -/
def route456 : Chain :=
  ⟨⟨2175088750354, 4947802324992⟩, 39, [], 39⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2175088750354 4947802324992 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 115365 (mod 262144): B = 2177448046354 (mod 4947802324992), clock 39, endpoint 13810298483 + 31381059609 z. -/
def route457 : Chain :=
  ⟨⟨2177448046354, 4947802324992⟩, 39, [], 39⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2177448046354 4947802324992 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 116192 (mod 262144): B = 2193057148690 (mod 4947802324992), clock 39, endpoint 4636432676 + 10460353203 z. -/
def route458 : Chain :=
  ⟨⟨2193057148690, 4947802324992⟩, 39, [], 39⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2193057148690 4947802324992 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 116220 (mod 262144): B = 2193585630994 (mod 4947802324992), clock 39, endpoint 4637549963 + 10460353203 z. -/
def route459 : Chain :=
  ⟨⟨2193585630994, 4947802324992⟩, 39, [], 39⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2193585630994 4947802324992 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 116252 (mod 262144): B = 2194189610770 (mod 4947802324992), clock 39, endpoint 13916480582 + 31381059609 z. -/
def route460 : Chain :=
  ⟨⟨2194189610770, 4947802324992⟩, 39, [], 39⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2194189610770 4947802324992 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 116752 (mod 262144): B = 2203626794770 (mod 4947802324992), clock 39, endpoint 1552926134 + 3486784401 z. -/
def route461 : Chain :=
  ⟨⟨2203626794770, 4947802324992⟩, 39, [], 39⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2203626794770 4947802324992 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 116813 (mod 262144): B = 2204778131218 (mod 4947802324992), clock 39, endpoint 13983637466 + 31381059609 z. -/
def route462 : Chain :=
  ⟨⟨2204778131218, 4947802324992⟩, 39, [], 39⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2204778131218 4947802324992 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 116876 (mod 262144): B = 2205967216402 (mod 4947802324992), clock 39, endpoint 13991179148 + 31381059609 z. -/
def route463 : Chain :=
  ⟨⟨2205967216402, 4947802324992⟩, 39, [], 39⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2205967216402 4947802324992 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 117104 (mod 262144): B = 2210270572306 (mod 4947802324992), clock 39, endpoint 1557608096 + 3486784401 z. -/
def route464 : Chain :=
  ⟨⟨2210270572306, 4947802324992⟩, 39, [], 39⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2210270572306 4947802324992 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 117200 (mod 262144): B = 2212082511634 (mod 4947802324992), clock 39, endpoint 42089894831 + 94143178827 z. -/
def route465 : Chain :=
  ⟨⟨2212082511634, 4947802324992⟩, 39, [], 39⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2212082511634 4947802324992 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 118185 (mod 262144): B = 2230673764114 (mod 4947802324992), clock 39, endpoint 14147878547 + 31381059609 z. -/
def route466 : Chain :=
  ⟨⟨2230673764114, 4947802324992⟩, 39, [], 39⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2230673764114 4947802324992 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 118189 (mod 262144): B = 2230749261586 (mod 4947802324992), clock 39, endpoint 14148357383 + 31381059609 z. -/
def route467 : Chain :=
  ⟨⟨2230749261586, 4947802324992⟩, 39, [], 39⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2230749261586 4947802324992 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 118461 (mod 262144): B = 2235883089682 (mod 4947802324992), clock 39, endpoint 4726972766 + 10460353203 z. -/
def route468 : Chain :=
  ⟨⟨2235883089682, 4947802324992⟩, 39, [], 39⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2235883089682 4947802324992 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 119013 (mod 262144): B = 2246301740818 (mod 4947802324992), clock 39, endpoint 4748999267 + 10460353203 z. -/
def route469 : Chain :=
  ⟨⟨2246301740818, 4947802324992⟩, 39, [], 39⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2246301740818 4947802324992 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 119116 (mod 262144): B = 2248245800722 (mod 4947802324992), clock 39, endpoint 14259327851 + 31381059609 z. -/
def route470 : Chain :=
  ⟨⟨2248245800722, 4947802324992⟩, 39, [], 39⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2248245800722 4947802324992 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 119221 (mod 262144): B = 2250227609362 (mod 4947802324992), clock 39, endpoint 14271897323 + 31381059609 z. -/
def route471 : Chain :=
  ⟨⟨2250227609362, 4947802324992⟩, 39, [], 39⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2250227609362 4947802324992 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 119425 (mod 262144): B = 2254077980434 (mod 4947802324992), clock 39, endpoint 1588479779 + 3486784401 z. -/
def route472 : Chain :=
  ⟨⟨2254077980434, 4947802324992⟩, 39, [], 39⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2254077980434 4947802324992 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 119573 (mod 262144): B = 2256871386898 (mod 4947802324992), clock 39, endpoint 1590448331 + 3486784401 z. -/
def route473 : Chain :=
  ⟨⟨2256871386898, 4947802324992⟩, 39, [], 39⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2256871386898 4947802324992 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 119592 (mod 262144): B = 2257229999890 (mod 4947802324992), clock 39, endpoint 1590701051 + 3486784401 z. -/
def route474 : Chain :=
  ⟨⟨2257229999890, 4947802324992⟩, 39, [], 39⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2257229999890 4947802324992 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 119708 (mod 262144): B = 2259419426578 (mod 4947802324992), clock 39, endpoint 14330195723 + 31381059609 z. -/
def route475 : Chain :=
  ⟨⟨2259419426578, 4947802324992⟩, 39, [], 39⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2259419426578 4947802324992 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 119971 (mod 262144): B = 2264383385362 (mod 4947802324992), clock 39, endpoint 1595742140 + 3486784401 z. -/
def route476 : Chain :=
  ⟨⟨2264383385362, 4947802324992⟩, 39, [], 39⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2264383385362 4947802324992 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 120216 (mod 262144): B = 2269007605522 (mod 4947802324992), clock 39, endpoint 4797002675 + 10460353203 z. -/
def route477 : Chain :=
  ⟨⟨2269007605522, 4947802324992⟩, 39, [], 39⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2269007605522 4947802324992 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 120229 (mod 262144): B = 2269252972306 (mod 4947802324992), clock 39, endpoint 14392564238 + 31381059609 z. -/
def route478 : Chain :=
  ⟨⟨2269252972306, 4947802324992⟩, 39, [], 39⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2269252972306 4947802324992 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 120416 (mod 262144): B = 2272782479122 (mod 4947802324992), clock 39, endpoint 14414949866 + 31381059609 z. -/
def route479 : Chain :=
  ⟨⟨2272782479122, 4947802324992⟩, 39, [], 39⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2272782479122 4947802324992 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 120727 (mod 262144): B = 2278652407570 (mod 4947802324992), clock 39, endpoint 4817393147 + 10460353203 z. -/
def route480 : Chain :=
  ⟨⟨2278652407570, 4947802324992⟩, 39, [], 39⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2278652407570 4947802324992 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 120784 (mod 262144): B = 2279728246546 (mod 4947802324992), clock 39, endpoint 14459002868 + 31381059609 z. -/
def route481 : Chain :=
  ⟨⟨2279728246546, 4947802324992⟩, 39, [], 39⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2279728246546 4947802324992 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 121168 (mod 262144): B = 2286976003858 (mod 4947802324992), clock 39, endpoint 4834990406 + 10460353203 z. -/
def route482 : Chain :=
  ⟨⟨2286976003858, 4947802324992⟩, 39, [], 39⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2286976003858 4947802324992 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 121376 (mod 262144): B = 2290901872402 (mod 4947802324992), clock 39, endpoint 14529870740 + 31381059609 z. -/
def route483 : Chain :=
  ⟨⟨2290901872402, 4947802324992⟩, 39, [], 39⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2290901872402 4947802324992 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 121493 (mod 262144): B = 2293110173458 (mod 4947802324992), clock 39, endpoint 14543876720 + 31381059609 z. -/
def route484 : Chain :=
  ⟨⟨2293110173458, 4947802324992⟩, 39, [], 39⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2293110173458 4947802324992 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 121533 (mod 262144): B = 2293865148178 (mod 4947802324992), clock 39, endpoint 130937985803 + 282429536481 z. -/
def route485 : Chain :=
  ⟨⟨2293865148178, 4947802324992⟩, 39, [], 39⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2293865148178 4947802324992 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 121580 (mod 262144): B = 2294752243474 (mod 4947802324992), clock 39, endpoint 1617143492 + 3486784401 z. -/
def route486 : Chain :=
  ⟨⟨2294752243474, 4947802324992⟩, 39, [], 39⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2294752243474 4947802324992 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 121604 (mod 262144): B = 2295205228306 (mod 4947802324992), clock 39, endpoint 14557164446 + 31381059609 z. -/
def route487 : Chain :=
  ⟨⟨2295205228306, 4947802324992⟩, 39, [], 39⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2295205228306 4947802324992 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 121605 (mod 262144): B = 2295224102674 (mod 4947802324992), clock 39, endpoint 14557284155 + 31381059609 z. -/
def route488 : Chain :=
  ⟨⟨2295224102674, 4947802324992⟩, 39, [], 39⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2295224102674 4947802324992 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 123104 (mod 262144): B = 2323516780306 (mod 4947802324992), clock 39, endpoint 4912242770 + 10460353203 z. -/
def route489 : Chain :=
  ⟨⟨2323516780306, 4947802324992⟩, 39, [], 39⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2323516780306 4947802324992 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 123548 (mod 262144): B = 2331896999698 (mod 4947802324992), clock 39, endpoint 4929959738 + 10460353203 z. -/
def route490 : Chain :=
  ⟨⟨2331896999698, 4947802324992⟩, 39, [], 39⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2331896999698 4947802324992 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 123557 (mod 262144): B = 2332066869010 (mod 4947802324992), clock 39, endpoint 44372869787 + 94143178827 z. -/
def route491 : Chain :=
  ⟨⟨2332066869010, 4947802324992⟩, 39, [], 39⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2332066869010 4947802324992 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 123585 (mod 262144): B = 2332595351314 (mod 4947802324992), clock 39, endpoint 4931436152 + 10460353203 z. -/
def route492 : Chain :=
  ⟨⟨2332595351314, 4947802324992⟩, 39, [], 39⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2332595351314 4947802324992 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 123685 (mod 262144): B = 2334482788114 (mod 4947802324992), clock 39, endpoint 14806279379 + 31381059609 z. -/
def route493 : Chain :=
  ⟨⟨2334482788114, 4947802324992⟩, 39, [], 39⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2334482788114 4947802324992 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 123725 (mod 262144): B = 2335237762834 (mod 4947802324992), clock 39, endpoint 133299609734 + 282429536481 z. -/
def route494 : Chain :=
  ⟨⟨2335237762834, 4947802324992⟩, 39, [], 39⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2335237762834 4947802324992 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 123735 (mod 262144): B = 2335426506514 (mod 4947802324992), clock 39, endpoint 1645807205 + 3486784401 z. -/
def route495 : Chain :=
  ⟨⟨2335426506514, 4947802324992⟩, 39, [], 39⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2335426506514 4947802324992 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 124576 (mod 262144): B = 2351299850002 (mod 4947802324992), clock 39, endpoint 134216462828 + 282429536481 z. -/
def route496 : Chain :=
  ⟨⟨2351299850002, 4947802324992⟩, 39, [], 39⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2351299850002 4947802324992 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 124701 (mod 262144): B = 2353659146002 (mod 4947802324992), clock 39, endpoint 4975967990 + 10460353203 z. -/
def route497 : Chain :=
  ⟨⟨2353659146002, 4947802324992⟩, 39, [], 39⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2353659146002 4947802324992 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 124983 (mod 262144): B = 2358981717778 (mod 4947802324992), clock 39, endpoint 14961661976 + 31381059609 z. -/
def route498 : Chain :=
  ⟨⟨2358981717778, 4947802324992⟩, 39, [], 39⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2358981717778 4947802324992 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 125173 (mod 262144): B = 2362567847698 (mod 4947802324992), clock 39, endpoint 4994802245 + 10460353203 z. -/
def route499 : Chain :=
  ⟨⟨2362567847698, 4947802324992⟩, 39, [], 39⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2362567847698 4947802324992 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 125205 (mod 262144): B = 2363171827474 (mod 4947802324992), clock 39, endpoint 14988237428 + 31381059609 z. -/
def route500 : Chain :=
  ⟨⟨2363171827474, 4947802324992⟩, 39, [], 39⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2363171827474 4947802324992 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 125444 (mod 262144): B = 2367682801426 (mod 4947802324992), clock 39, endpoint 5005615979 + 10460353203 z. -/
def route501 : Chain :=
  ⟨⟨2367682801426, 4947802324992⟩, 39, [], 39⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2367682801426 4947802324992 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 125885 (mod 262144): B = 2376006397714 (mod 4947802324992), clock 39, endpoint 5023213238 + 10460353203 z. -/
def route502 : Chain :=
  ⟨⟨2376006397714, 4947802324992⟩, 39, [], 39⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2376006397714 4947802324992 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 126072 (mod 262144): B = 2379535904530 (mod 4947802324992), clock 39, endpoint 558963902 + 1162261467 z. -/
def route503 : Chain :=
  ⟨⟨2379535904530, 4947802324992⟩, 39, [], 39⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2379535904530 4947802324992 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 126588 (mod 262144): B = 2389275078418 (mod 4947802324992), clock 39, endpoint 5051265104 + 10460353203 z. -/
def route504 : Chain :=
  ⟨⟨2389275078418, 4947802324992⟩, 39, [], 39⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2389275078418 4947802324992 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 126621 (mod 262144): B = 2389897932562 (mod 4947802324992), clock 39, endpoint 15157745714 + 31381059609 z. -/
def route505 : Chain :=
  ⟨⟨2389897932562, 4947802324992⟩, 39, [], 39⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2389897932562 4947802324992 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 126733 (mod 262144): B = 2392011861778 (mod 4947802324992), clock 39, endpoint 15171153149 + 31381059609 z. -/
def route506 : Chain :=
  ⟨⟨2392011861778, 4947802324992⟩, 39, [], 39⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2392011861778 4947802324992 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 127735 (mod 262144): B = 2410923978514 (mod 4947802324992), clock 39, endpoint 15291101810 + 31381059609 z. -/
def route507 : Chain :=
  ⟨⟨2410923978514, 4947802324992⟩, 39, [], 39⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2410923978514 4947802324992 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 127753 (mod 262144): B = 2411263717138 (mod 4947802324992), clock 39, endpoint 45879769730 + 94143178827 z. -/
def route508 : Chain :=
  ⟨⟨2411263717138, 4947802324992⟩, 39, [], 39⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2411263717138 4947802324992 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 128120 (mod 262144): B = 2418190610194 (mod 4947802324992), clock 39, endpoint 1704132209 + 3486784401 z. -/
def route509 : Chain :=
  ⟨⟨2418190610194, 4947802324992⟩, 39, [], 39⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2418190610194 4947802324992 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 128193 (mod 262144): B = 2419568439058 (mod 4947802324992), clock 39, endpoint 1705103183 + 3486784401 z. -/
def route510 : Chain :=
  ⟨⟨2419568439058, 4947802324992⟩, 39, [], 39⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2419568439058 4947802324992 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 128216 (mod 262144): B = 2420002549522 (mod 4947802324992), clock 39, endpoint 5116227320 + 10460353203 z. -/
def route511 : Chain :=
  ⟨⟨2420002549522, 4947802324992⟩, 39, [], 39⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2420002549522 4947802324992 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 129544 (mod 262144): B = 2445067710226 (mod 4947802324992), clock 39, endpoint 1723072871 + 3486784401 z. -/
def route512 : Chain :=
  ⟨⟨2445067710226, 4947802324992⟩, 39, [], 39⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2445067710226 4947802324992 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 129716 (mod 262144): B = 2448314101522 (mod 4947802324992), clock 39, endpoint 575120216 + 1162261467 z. -/
def route513 : Chain :=
  ⟨⟨2448314101522, 4947802324992⟩, 39, [], 39⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2448314101522 4947802324992 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 129888 (mod 262144): B = 2451560492818 (mod 4947802324992), clock 39, endpoint 15548835809 + 31381059609 z. -/
def route514 : Chain :=
  ⟨⟨2451560492818, 4947802324992⟩, 39, [], 39⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2451560492818 4947802324992 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 130049 (mod 262144): B = 2454599266066 (mod 4947802324992), clock 39, endpoint 576596630 + 1162261467 z. -/
def route515 : Chain :=
  ⟨⟨2454599266066, 4947802324992⟩, 39, [], 39⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2454599266066 4947802324992 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 130149 (mod 262144): B = 2456486702866 (mod 4947802324992), clock 39, endpoint 5193359975 + 10460353203 z. -/
def route516 : Chain :=
  ⟨⟨2456486702866, 4947802324992⟩, 39, [], 39⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2456486702866 4947802324992 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 130533 (mod 262144): B = 2463734460178 (mod 4947802324992), clock 39, endpoint 1736227586 + 3486784401 z. -/
def route517 : Chain :=
  ⟨⟨2463734460178, 4947802324992⟩, 39, [], 39⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2463734460178 4947802324992 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 130565 (mod 262144): B = 2464338439954 (mod 4947802324992), clock 39, endpoint 5209959656 + 10460353203 z. -/
def route518 : Chain :=
  ⟨⟨2464338439954, 4947802324992⟩, 39, [], 39⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2464338439954 4947802324992 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 130668 (mod 262144): B = 2466282499858 (mod 4947802324992), clock 39, endpoint 15642209018 + 31381059609 z. -/
def route519 : Chain :=
  ⟨⟨2466282499858, 4947802324992⟩, 39, [], 39⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2466282499858 4947802324992 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 130704 (mod 262144): B = 2466961977106 (mod 4947802324992), clock 39, endpoint 5215506185 + 10460353203 z. -/
def route520 : Chain :=
  ⟨⟨2466961977106, 4947802324992⟩, 39, [], 39⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2466961977106 4947802324992 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 130796 (mod 262144): B = 2468698418962 (mod 4947802324992), clock 39, endpoint 46972595405 + 94143178827 z. -/
def route521 : Chain :=
  ⟨⟨2468698418962, 4947802324992⟩, 39, [], 39⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2468698418962 4947802324992 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 131224 (mod 262144): B = 2476776648466 (mod 4947802324992), clock 39, endpoint 581806199 + 1162261467 z. -/
def route522 : Chain :=
  ⟨⟨2476776648466, 4947802324992⟩, 39, [], 39⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2476776648466 4947802324992 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 131229 (mod 262144): B = 2476871020306 (mod 4947802324992), clock 39, endpoint 141384293120 + 282429536481 z. -/
def route523 : Chain :=
  ⟨⟨2476871020306, 4947802324992⟩, 39, [], 39⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2476871020306 4947802324992 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 131412 (mod 262144): B = 2480325029650 (mod 4947802324992), clock 39, endpoint 1747919189 + 3486784401 z. -/
def route524 : Chain :=
  ⟨⟨2480325029650, 4947802324992⟩, 39, [], 39⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2480325029650 4947802324992 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 131633 (mod 262144): B = 2484496264978 (mod 4947802324992), clock 39, endpoint 15757728437 + 31381059609 z. -/
def route525 : Chain :=
  ⟨⟨2484496264978, 4947802324992⟩, 39, [], 39⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2484496264978 4947802324992 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 131856 (mod 262144): B = 2488705249042 (mod 4947802324992), clock 39, endpoint 1753824845 + 3486784401 z. -/
def route526 : Chain :=
  ⟨⟨2488705249042, 4947802324992⟩, 39, [], 39⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2488705249042 4947802324992 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 132044 (mod 262144): B = 2492253630226 (mod 4947802324992), clock 39, endpoint 15806928935 + 31381059609 z. -/
def route527 : Chain :=
  ⟨⟨2492253630226, 4947802324992⟩, 39, [], 39⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2492253630226 4947802324992 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 132097 (mod 262144): B = 2493253971730 (mod 4947802324992), clock 39, endpoint 1757030393 + 3486784401 z. -/
def route528 : Chain :=
  ⟨⟨2493253971730, 4947802324992⟩, 39, [], 39⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2493253971730 4947802324992 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 132572 (mod 262144): B = 2502219296530 (mod 4947802324992), clock 39, endpoint 5290045139 + 10460353203 z. -/
def route529 : Chain :=
  ⟨⟨2502219296530, 4947802324992⟩, 39, [], 39⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2502219296530 4947802324992 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 132749 (mod 262144): B = 2505560059666 (mod 4947802324992), clock 39, endpoint 15891323951 + 31381059609 z. -/
def route530 : Chain :=
  ⟨⟨2505560059666, 4947802324992⟩, 39, [], 39⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2505560059666 4947802324992 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 132849 (mod 262144): B = 2507447496466 (mod 4947802324992), clock 39, endpoint 15903294875 + 31381059609 z. -/
def route531 : Chain :=
  ⟨⟨2507447496466, 4947802324992⟩, 39, [], 39⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2507447496466 4947802324992 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 132960 (mod 262144): B = 2509542551314 (mod 4947802324992), clock 39, endpoint 15916582601 + 31381059609 z. -/
def route532 : Chain :=
  ⟨⟨2509542551314, 4947802324992⟩, 39, [], 39⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2509542551314 4947802324992 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 133885 (mod 262144): B = 2527001341714 (mod 4947802324992), clock 39, endpoint 432737468543 + 847288609443 z. -/
def route533 : Chain :=
  ⟨⟨2527001341714, 4947802324992⟩, 39, [], 39⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2527001341714 4947802324992 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 134704 (mod 262144): B = 2542459449106 (mod 4947802324992), clock 39, endpoint 16125355523 + 31381059609 z. -/
def route534 : Chain :=
  ⟨⟨2542459449106, 4947802324992⟩, 39, [], 39⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2542459449106 4947802324992 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 134813 (mod 262144): B = 2544516755218 (mod 4947802324992), clock 39, endpoint 48415211480 + 94143178827 z. -/
def route535 : Chain :=
  ⟨⟨2544516755218, 4947802324992⟩, 39, [], 39⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2544516755218 4947802324992 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 134941 (mod 262144): B = 2546932674322 (mod 4947802324992), clock 39, endpoint 16153726610 + 31381059609 z. -/
def route536 : Chain :=
  ⟨⟨2546932674322, 4947802324992⟩, 39, [], 39⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2546932674322 4947802324992 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 135541 (mod 262144): B = 2558257295122 (mod 4947802324992), clock 39, endpoint 5408517386 + 10460353203 z. -/
def route537 : Chain :=
  ⟨⟨2558257295122, 4947802324992⟩, 39, [], 39⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2558257295122 4947802324992 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 136364 (mod 262144): B = 2573790899986 (mod 4947802324992), clock 39, endpoint 5441357621 + 10460353203 z. -/
def route538 : Chain :=
  ⟨⟨2573790899986, 4947802324992⟩, 39, [], 39⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2573790899986 4947802324992 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 136440 (mod 262144): B = 2575225351954 (mod 4947802324992), clock 39, endpoint 201644084 + 387420489 z. -/
def route539 : Chain :=
  ⟨⟨2575225351954, 4947802324992⟩, 39, [], 39⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2575225351954 4947802324992 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 136508 (mod 262144): B = 2576508808978 (mod 4947802324992), clock 39, endpoint 1815701222 + 3486784401 z. -/
def route540 : Chain :=
  ⟨⟨2576508808978, 4947802324992⟩, 39, [], 39⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2576508808978 4947802324992 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 136728 (mod 262144): B = 2580661169938 (mod 4947802324992), clock 39, endpoint 606209150 + 1162261467 z. -/
def route541 : Chain :=
  ⟨⟨2580661169938, 4947802324992⟩, 39, [], 39⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2580661169938 4947802324992 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 136885 (mod 262144): B = 2583624445714 (mod 4947802324992), clock 39, endpoint 5462147126 + 10460353203 z. -/
def route542 : Chain :=
  ⟨⟨2583624445714, 4947802324992⟩, 39, [], 39⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2583624445714 4947802324992 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 136919 (mod 262144): B = 2584266174226 (mod 4947802324992), clock 39, endpoint 5463503831 + 10460353203 z. -/
def route543 : Chain :=
  ⟨⟨2584266174226, 4947802324992⟩, 39, [], 39⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2584266174226 4947802324992 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 136965 (mod 262144): B = 2585134395154 (mod 4947802324992), clock 39, endpoint 49188054350 + 94143178827 z. -/
def route544 : Chain :=
  ⟨⟨2585134395154, 4947802324992⟩, 39, [], 39⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2585134395154 4947802324992 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 137192 (mod 262144): B = 2589418876690 (mod 4947802324992), clock 39, endpoint 16423192118 + 31381059609 z. -/
def route545 : Chain :=
  ⟨⟨2589418876690, 4947802324992⟩, 39, [], 39⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2589418876690 4947802324992 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 137220 (mod 262144): B = 2589947358994 (mod 4947802324992), clock 39, endpoint 1825171553 + 3486784401 z. -/
def route546 : Chain :=
  ⟨⟨2589947358994, 4947802324992⟩, 39, [], 39⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2589947358994 4947802324992 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 137460 (mod 262144): B = 2594477207314 (mod 4947802324992), clock 39, endpoint 16455274193 + 31381059609 z. -/
def route547 : Chain :=
  ⟨⟨2594477207314, 4947802324992⟩, 39, [], 39⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2594477207314 4947802324992 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 138547 (mod 262144): B = 2614993645330 (mod 4947802324992), clock 39, endpoint 5528466047 + 10460353203 z. -/
def route548 : Chain :=
  ⟨⟨2614993645330, 4947802324992⟩, 39, [], 39⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2614993645330 4947802324992 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 138885 (mod 262144): B = 2621373181714 (mod 4947802324992), clock 39, endpoint 1847317763 + 3486784401 z. -/
def route549 : Chain :=
  ⟨⟨2621373181714, 4947802324992⟩, 39, [], 39⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2621373181714 4947802324992 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 138949 (mod 262144): B = 2622581141266 (mod 4947802324992), clock 39, endpoint 16633521254 + 31381059609 z. -/
def route550 : Chain :=
  ⟨⟨2622581141266, 4947802324992⟩, 39, [], 39⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2622581141266 4947802324992 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 139185 (mod 262144): B = 2627035492114 (mod 4947802324992), clock 39, endpoint 5553924212 + 10460353203 z. -/
def route551 : Chain :=
  ⟨⟨2627035492114, 4947802324992⟩, 39, [], 39⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2627035492114 4947802324992 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 139305 (mod 262144): B = 2629300416274 (mod 4947802324992), clock 39, endpoint 50028413231 + 94143178827 z. -/
def route552 : Chain :=
  ⟨⟨2629300416274, 4947802324992⟩, 39, [], 39⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2629300416274 4947802324992 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 139740 (mod 262144): B = 2637510766354 (mod 4947802324992), clock 39, endpoint 5576070422 + 10460353203 z. -/
def route553 : Chain :=
  ⟨⟨2637510766354, 4947802324992⟩, 39, [], 39⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2637510766354 4947802324992 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 140205 (mod 262144): B = 2646287347474 (mod 4947802324992), clock 39, endpoint 16783876061 + 31381059609 z. -/
def route554 : Chain :=
  ⟨⟨2646287347474, 4947802324992⟩, 39, [], 39⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2646287347474 4947802324992 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 140208 (mod 262144): B = 2646343970578 (mod 4947802324992), clock 39, endpoint 1864915022 + 3486784401 z. -/
def route555 : Chain :=
  ⟨⟨2646343970578, 4947802324992⟩, 39, [], 39⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2646343970578 4947802324992 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 140956 (mod 262144): B = 2660461997842 (mod 4947802324992), clock 39, endpoint 16873777703 + 31381059609 z. -/
def route556 : Chain :=
  ⟨⟨2660461997842, 4947802324992⟩, 39, [], 39⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2660461997842 4947802324992 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 141379 (mod 262144): B = 2668445855506 (mod 4947802324992), clock 39, endpoint 626830175 + 1162261467 z. -/
def route557 : Chain :=
  ⟨⟨2668445855506, 4947802324992⟩, 39, [], 39⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2668445855506 4947802324992 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 141525 (mod 262144): B = 2671201513234 (mod 4947802324992), clock 39, endpoint 5647297421 + 10460353203 z. -/
def route558 : Chain :=
  ⟨⟨2671201513234, 4947802324992⟩, 39, [], 39⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2671201513234 4947802324992 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 141565 (mod 262144): B = 2671956487954 (mod 4947802324992), clock 39, endpoint 5648893544 + 10460353203 z. -/
def route559 : Chain :=
  ⟨⟨2671956487954, 4947802324992⟩, 39, [], 39⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2671956487954 4947802324992 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 141607 (mod 262144): B = 2672749211410 (mod 4947802324992), clock 39, endpoint 50855125256 + 94143178827 z. -/
def route560 : Chain :=
  ⟨⟨2672749211410, 4947802324992⟩, 39, [], 39⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2672749211410 4947802324992 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 141661 (mod 262144): B = 2673768427282 (mod 4947802324992), clock 39, endpoint 50874518153 + 94143178827 z. -/
def route561 : Chain :=
  ⟨⟨2673768427282, 4947802324992⟩, 39, [], 39⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2673768427282 4947802324992 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 141664 (mod 262144): B = 2673825050386 (mod 4947802324992), clock 39, endpoint 16958531846 + 31381059609 z. -/
def route562 : Chain :=
  ⟨⟨2673825050386, 4947802324992⟩, 39, [], 39⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2673825050386 4947802324992 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 141712 (mod 262144): B = 2674731020050 (mod 4947802324992), clock 39, endpoint 628306589 + 1162261467 z. -/
def route563 : Chain :=
  ⟨⟨2674731020050, 4947802324992⟩, 39, [], 39⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2674731020050 4947802324992 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 142529 (mod 262144): B = 2690151378706 (mod 4947802324992), clock 39, endpoint 1895786705 + 3486784401 z. -/
def route564 : Chain :=
  ⟨⟨2690151378706, 4947802324992⟩, 39, [], 39⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2690151378706 4947802324992 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 142640 (mod 262144): B = 2692246433554 (mod 4947802324992), clock 39, endpoint 1897263119 + 3486784401 z. -/
def route565 : Chain :=
  ⟨⟨2692246433554, 4947802324992⟩, 39, [], 39⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2692246433554 4947802324992 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 142696 (mod 262144): B = 2693303398162 (mod 4947802324992), clock 39, endpoint 1898007977 + 3486784401 z. -/
def route566 : Chain :=
  ⟨⟨2693303398162, 4947802324992⟩, 39, [], 39⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2693303398162 4947802324992 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 143412 (mod 262144): B = 2706817445650 (mod 4947802324992), clock 39, endpoint 5722594535 + 10460353203 z. -/
def route567 : Chain :=
  ⟨⟨2706817445650, 4947802324992⟩, 39, [], 39⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2706817445650 4947802324992 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 144161 (mod 262144): B = 2720954347282 (mod 4947802324992), clock 39, endpoint 5752481942 + 10460353203 z. -/
def route568 : Chain :=
  ⟨⟨2720954347282, 4947802324992⟩, 39, [], 39⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2720954347282 4947802324992 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 145128 (mod 262144): B = 2739205861138 (mod 4947802324992), clock 39, endpoint 1930356074 + 3486784401 z. -/
def route569 : Chain :=
  ⟨⟨2739205861138, 4947802324992⟩, 39, [], 39⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2739205861138 4947802324992 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 145276 (mod 262144): B = 2741999267602 (mod 4947802324992), clock 39, endpoint 1932324626 + 3486784401 z. -/
def route570 : Chain :=
  ⟨⟨2741999267602, 4947802324992⟩, 39, [], 39⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2741999267602 4947802324992 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 145317 (mod 262144): B = 2742773116690 (mod 4947802324992), clock 39, endpoint 5798609903 + 10460353203 z. -/
def route571 : Chain :=
  ⟨⟨2742773116690, 4947802324992⟩, 39, [], 39⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2742773116690 4947802324992 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 146493 (mod 262144): B = 2764969373458 (mod 4947802324992), clock 39, endpoint 17536607777 + 31381059609 z. -/
def route572 : Chain :=
  ⟨⟨2764969373458, 4947802324992⟩, 39, [], 39⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2764969373458 4947802324992 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 146604 (mod 262144): B = 2767064428306 (mod 4947802324992), clock 39, endpoint 17549895503 + 31381059609 z. -/
def route573 : Chain :=
  ⟨⟨2767064428306, 4947802324992⟩, 39, [], 39⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2767064428306 4947802324992 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 147076 (mod 262144): B = 2775973130002 (mod 4947802324992), clock 39, endpoint 17606398265 + 31381059609 z. -/
def route574 : Chain :=
  ⟨⟨2775973130002, 4947802324992⟩, 39, [], 39⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2775973130002 4947802324992 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 147165 (mod 262144): B = 2777652948754 (mod 4947802324992), clock 39, endpoint 158553471485 + 282429536481 z. -/
def route575 : Chain :=
  ⟨⟨2777652948754, 4947802324992⟩, 39, [], 39⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2777652948754 4947802324992 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 147349 (mod 262144): B = 2781125832466 (mod 4947802324992), clock 39, endpoint 17639078888 + 31381059609 z. -/
def route576 : Chain :=
  ⟨⟨2781125832466, 4947802324992⟩, 39, [], 39⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2781125832466 4947802324992 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 147616 (mod 262144): B = 2786165288722 (mod 4947802324992), clock 39, endpoint 1963449029 + 3486784401 z. -/
def route577 : Chain :=
  ⟨⟨2786165288722, 4947802324992⟩, 39, [], 39⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2786165288722 4947802324992 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 147869 (mod 262144): B = 2790940503826 (mod 4947802324992), clock 39, endpoint 17701327694 + 31381059609 z. -/
def route578 : Chain :=
  ⟨⟨2790940503826, 4947802324992⟩, 39, [], 39⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2790940503826 4947802324992 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 147980 (mod 262144): B = 2793035558674 (mod 4947802324992), clock 39, endpoint 17714615420 + 31381059609 z. -/
def route579 : Chain :=
  ⟨⟨2793035558674, 4947802324992⟩, 39, [], 39⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2793035558674 4947802324992 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 148141 (mod 262144): B = 2796074331922 (mod 4947802324992), clock 39, endpoint 5911296203 + 10460353203 z. -/
def route580 : Chain :=
  ⟨⟨2796074331922, 4947802324992⟩, 39, [], 39⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2796074331922 4947802324992 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 148177 (mod 262144): B = 2796753809170 (mod 4947802324992), clock 39, endpoint 656970302 + 1162261467 z. -/
def route581 : Chain :=
  ⟨⟨2796753809170, 4947802324992⟩, 39, [], 39⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2796753809170 4947802324992 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 148353 (mod 262144): B = 2800075697938 (mod 4947802324992), clock 39, endpoint 657750629 + 1162261467 z. -/
def route582 : Chain :=
  ⟨⟨2800075697938, 4947802324992⟩, 39, [], 39⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2800075697938 4947802324992 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 148537 (mod 262144): B = 2803548581650 (mod 4947802324992), clock 39, endpoint 17781293468 + 31381059609 z. -/
def route583 : Chain :=
  ⟨⟨2803548581650, 4947802324992⟩, 39, [], 39⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2803548581650 4947802324992 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 148551 (mod 262144): B = 2803812822802 (mod 4947802324992), clock 39, endpoint 5927656466 + 10460353203 z. -/
def route584 : Chain :=
  ⟨⟨2803812822802, 4947802324992⟩, 39, [], 39⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2803812822802 4947802324992 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 148661 (mod 262144): B = 2805889003282 (mod 4947802324992), clock 39, endpoint 1977348602 + 3486784401 z. -/
def route585 : Chain :=
  ⟨⟨2805889003282, 4947802324992⟩, 39, [], 39⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2805889003282 4947802324992 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 148685 (mod 262144): B = 2806341988114 (mod 4947802324992), clock 39, endpoint 17799010436 + 31381059609 z. -/
def route586 : Chain :=
  ⟨⟨2806341988114, 4947802324992⟩, 39, [], 39⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2806341988114 4947802324992 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 148693 (mod 262144): B = 2806492983058 (mod 4947802324992), clock 39, endpoint 5933322704 + 10460353203 z. -/
def route587 : Chain :=
  ⟨⟨2806492983058, 4947802324992⟩, 39, [], 39⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2806492983058 4947802324992 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 150020 (mod 262144): B = 2831539269394 (mod 4947802324992), clock 39, endpoint 17958822275 + 31381059609 z. -/
def route588 : Chain :=
  ⟨⟨2831539269394, 4947802324992⟩, 39, [], 39⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2831539269394 4947802324992 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 150111 (mod 262144): B = 2833256836882 (mod 4947802324992), clock 39, endpoint 5989905272 + 10460353203 z. -/
def route589 : Chain :=
  ⟨⟨2833256836882, 4947802324992⟩, 39, [], 39⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2833256836882 4947802324992 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 150432 (mod 262144): B = 2839315509010 (mod 4947802324992), clock 39, endpoint 6002714162 + 10460353203 z. -/
def route590 : Chain :=
  ⟨⟨2839315509010, 4947802324992⟩, 39, [], 39⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2839315509010 4947802324992 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 150848 (mod 262144): B = 2847167246098 (mod 4947802324992), clock 39, endpoint 6019313843 + 10460353203 z. -/
def route591 : Chain :=
  ⟨⟨2847167246098, 4947802324992⟩, 39, [], 39⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2847167246098 4947802324992 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 151056 (mod 262144): B = 2851093114642 (mod 4947802324992), clock 39, endpoint 18082841051 + 31381059609 z. -/
def route592 : Chain :=
  ⟨⟨2851093114642, 4947802324992⟩, 39, [], 39⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2851093114642 4947802324992 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 151260 (mod 262144): B = 2854943485714 (mod 4947802324992), clock 39, endpoint 2011917971 + 3486784401 z. -/
def route593 : Chain :=
  ⟨⟨2854943485714, 4947802324992⟩, 39, [], 39⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2854943485714 4947802324992 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 151609 (mod 262144): B = 2861530640146 (mod 4947802324992), clock 39, endpoint 18149040260 + 31381059609 z. -/
def route594 : Chain :=
  ⟨⟨2861530640146, 4947802324992⟩, 39, [], 39⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2861530640146 4947802324992 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 151664 (mod 262144): B = 2862568730386 (mod 4947802324992), clock 39, endpoint 672430529 + 1162261467 z. -/
def route595 : Chain :=
  ⟨⟨2862568730386, 4947802324992⟩, 39, [], 39⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2862568730386 4947802324992 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 152605 (mod 262144): B = 2880329510674 (mod 4947802324992), clock 39, endpoint 54804811997 + 94143178827 z. -/
def route596 : Chain :=
  ⟨⟨2880329510674, 4947802324992⟩, 39, [], 39⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2880329510674 4947802324992 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 152784 (mod 262144): B = 2883708022546 (mod 4947802324992), clock 39, endpoint 6096566207 + 10460353203 z. -/
def route597 : Chain :=
  ⟨⟨2883708022546, 4947802324992⟩, 39, [], 39⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2883708022546 4947802324992 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 152901 (mod 262144): B = 2885916323602 (mod 4947802324992), clock 39, endpoint 54911113805 + 94143178827 z. -/
def route598 : Chain :=
  ⟨⟨2885916323602, 4947802324992⟩, 39, [], 39⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2885916323602 4947802324992 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 152920 (mod 262144): B = 2886274936594 (mod 4947802324992), clock 39, endpoint 6101993027 + 10460353203 z. -/
def route599 : Chain :=
  ⟨⟨2886274936594, 4947802324992⟩, 39, [], 39⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2886274936594 4947802324992 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 153003 (mod 262144): B = 2887841509138 (mod 4947802324992), clock 39, endpoint 6105304982 + 10460353203 z. -/
def route600 : Chain :=
  ⟨⟨2887841509138, 4947802324992⟩, 39, [], 39⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2887841509138 4947802324992 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 153669 (mod 262144): B = 2900411838226 (mod 4947802324992), clock 39, endpoint 6131880434 + 10460353203 z. -/
def route601 : Chain :=
  ⟨⟨2900411838226, 4947802324992⟩, 39, [], 39⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2900411838226 4947802324992 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 154109 (mod 262144): B = 2908716560146 (mod 4947802324992), clock 39, endpoint 18448313366 + 31381059609 z. -/
def route602 : Chain :=
  ⟨⟨2908716560146, 4947802324992⟩, 39, [], 39⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2908716560146 4947802324992 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 154152 (mod 262144): B = 2909528157970 (mod 4947802324992), clock 39, endpoint 683461514 + 1162261467 z. -/
def route603 : Chain :=
  ⟨⟨2909528157970, 4947802324992⟩, 39, [], 39⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2909528157970 4947802324992 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 154229 (mod 262144): B = 2910981484306 (mod 4947802324992), clock 39, endpoint 2051408720 + 3486784401 z. -/
def route604 : Chain :=
  ⟨⟨2910981484306, 4947802324992⟩, 39, [], 39⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2910981484306 4947802324992 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 154432 (mod 262144): B = 2914812981010 (mod 4947802324992), clock 39, endpoint 18486979454 + 31381059609 z. -/
def route605 : Chain :=
  ⟨⟨2914812981010, 4947802324992⟩, 39, [], 39⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2914812981010 4947802324992 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 154488 (mod 262144): B = 2915869945618 (mod 4947802324992), clock 39, endpoint 2054853686 + 3486784401 z. -/
def route606 : Chain :=
  ⟨⟨2915869945618, 4947802324992⟩, 39, [], 39⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2915869945618 4947802324992 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 154797 (mod 262144): B = 2921702125330 (mod 4947802324992), clock 39, endpoint 55592019974 + 94143178827 z. -/
def route607 : Chain :=
  ⟨⟨2921702125330, 4947802324992⟩, 39, [], 39⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2921702125330 4947802324992 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 154976 (mod 262144): B = 2925080637202 (mod 4947802324992), clock 39, endpoint 6184033760 + 10460353203 z. -/
def route608 : Chain :=
  ⟨⟨2925080637202, 4947802324992⟩, 39, [], 39⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2925080637202 4947802324992 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 155080 (mod 262144): B = 2927043571474 (mod 4947802324992), clock 39, endpoint 2062727894 + 3486784401 z. -/
def route609 : Chain :=
  ⟨⟨2927043571474, 4947802324992⟩, 39, [], 39⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2927043571474 4947802324992 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 155380 (mod 262144): B = 2932705881874 (mod 4947802324992), clock 39, endpoint 6200154605 + 10460353203 z. -/
def route610 : Chain :=
  ⟨⟨2932705881874, 4947802324992⟩, 39, [], 39⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2932705881874 4947802324992 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 155408 (mod 262144): B = 2933234364178 (mod 4947802324992), clock 39, endpoint 6201271892 + 10460353203 z. -/
def route611 : Chain :=
  ⟨⟨2933234364178, 4947802324992⟩, 39, [], 39⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2933234364178 4947802324992 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 155460 (mod 262144): B = 2934215831314 (mod 4947802324992), clock 39, endpoint 6203346851 + 10460353203 z. -/
def route612 : Chain :=
  ⟨⟨2934215831314, 4947802324992⟩, 39, [], 39⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2934215831314 4947802324992 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 155491 (mod 262144): B = 2934800936722 (mod 4947802324992), clock 39, endpoint 6204583847 + 10460353203 z. -/
def route613 : Chain :=
  ⟨⟨2934800936722, 4947802324992⟩, 39, [], 39⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2934800936722 4947802324992 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 155557 (mod 262144): B = 2936046645010 (mod 4947802324992), clock 39, endpoint 18621652349 + 31381059609 z. -/
def route614 : Chain :=
  ⟨⟨2936046645010, 4947802324992⟩, 39, [], 39⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2936046645010 4947802324992 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 156061 (mod 262144): B = 2945559326482 (mod 4947802324992), clock 39, endpoint 56045957420 + 94143178827 z. -/
def route615 : Chain :=
  ⟨⟨2945559326482, 4947802324992⟩, 39, [], 39⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2945559326482 4947802324992 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 156587 (mod 262144): B = 2955487244050 (mod 4947802324992), clock 39, endpoint 18744952871 + 31381059609 z. -/
def route616 : Chain :=
  ⟨⟨2955487244050, 4947802324992⟩, 39, [], 39⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2955487244050 4947802324992 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 157008 (mod 262144): B = 2963433352978 (mod 4947802324992), clock 39, endpoint 6265116821 + 10460353203 z. -/
def route617 : Chain :=
  ⟨⟨2963433352978, 4947802324992⟩, 39, [], 39⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2963433352978 4947802324992 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 157101 (mod 262144): B = 2965188669202 (mod 4947802324992), clock 39, endpoint 56419450256 + 94143178827 z. -/
def route618 : Chain :=
  ⟨⟨2965188669202, 4947802324992⟩, 39, [], 39⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2965188669202 4947802324992 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 157501 (mod 262144): B = 2972738416402 (mod 4947802324992), clock 39, endpoint 6284789039 + 10460353203 z. -/
def route619 : Chain :=
  ⟨⟨2972738416402, 4947802324992⟩, 39, [], 39⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2972738416402 4947802324992 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 157597 (mod 262144): B = 2974550355730 (mod 4947802324992), clock 39, endpoint 56597577608 + 94143178827 z. -/
def route620 : Chain :=
  ⟨⟨2974550355730, 4947802324992⟩, 39, [], 39⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2974550355730 4947802324992 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 158053 (mod 262144): B = 2983157067538 (mod 4947802324992), clock 39, endpoint 6306815540 + 10460353203 z. -/
def route621 : Chain :=
  ⟨⟨2983157067538, 4947802324992⟩, 39, [], 39⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2983157067538 4947802324992 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 159063 (mod 262144): B = 3002220179218 (mod 4947802324992), clock 39, endpoint 705235295 + 1162261467 z. -/
def route622 : Chain :=
  ⟨⟨3002220179218, 4947802324992⟩, 39, [], 39⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3002220179218 4947802324992 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 159128 (mod 262144): B = 3003447013138 (mod 4947802324992), clock 39, endpoint 705523484 + 1162261467 z. -/
def route623 : Chain :=
  ⟨⟨3003447013138, 4947802324992⟩, 39, [], 39⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3003447013138 4947802324992 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 159532 (mod 262144): B = 3011072257810 (mod 4947802324992), clock 39, endpoint 19097496587 + 31381059609 z. -/
def route624 : Chain :=
  ⟨⟨3011072257810, 4947802324992⟩, 39, [], 39⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3011072257810 4947802324992 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 159952 (mod 262144): B = 3018999492370 (mod 4947802324992), clock 39, endpoint 6382591490 + 10460353203 z. -/
def route625 : Chain :=
  ⟨⟨3018999492370, 4947802324992⟩, 39, [], 39⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3018999492370 4947802324992 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 160032 (mod 262144): B = 3020509441810 (mod 4947802324992), clock 39, endpoint 57472053626 + 94143178827 z. -/
def route626 : Chain :=
  ⟨⟨3020509441810, 4947802324992⟩, 39, [], 39⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3020509441810 4947802324992 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 160348 (mod 262144): B = 3026473742098 (mod 4947802324992), clock 39, endpoint 19195179329 + 31381059609 z. -/
def route627 : Chain :=
  ⟨⟨3026473742098, 4947802324992⟩, 39, [], 39⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3026473742098 4947802324992 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 160472 (mod 262144): B = 3028814163730 (mod 4947802324992), clock 39, endpoint 2134447031 + 3486784401 z. -/
def route628 : Chain :=
  ⟨⟨3028814163730, 4947802324992⟩, 39, [], 39⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3028814163730 4947802324992 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 160476 (mod 262144): B = 3028889661202 (mod 4947802324992), clock 39, endpoint 57631506338 + 94143178827 z. -/
def route629 : Chain :=
  ⟨⟨3028889661202, 4947802324992⟩, 39, [], 39⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3028889661202 4947802324992 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 160995 (mod 262144): B = 3038685458194 (mod 4947802324992), clock 39, endpoint 6424210403 + 10460353203 z. -/
def route630 : Chain :=
  ⟨⟨3038685458194, 4947802324992⟩, 39, [], 39⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3038685458194 4947802324992 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 161068 (mod 262144): B = 3040063287058 (mod 4947802324992), clock 39, endpoint 6427123328 + 10460353203 z. -/
def route631 : Chain :=
  ⟨⟨3040063287058, 4947802324992⟩, 39, [], 39⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3040063287058 4947802324992 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 161461 (mod 262144): B = 3047480913682 (mod 4947802324992), clock 39, endpoint 19328415716 + 31381059609 z. -/
def route632 : Chain :=
  ⟨⟨3047480913682, 4947802324992⟩, 39, [], 39⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3047480913682 4947802324992 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 161613 (mod 262144): B = 3050349817618 (mod 4947802324992), clock 39, endpoint 19346611520 + 31381059609 z. -/
def route633 : Chain :=
  ⟨⟨3050349817618, 4947802324992⟩, 39, [], 39⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3050349817618 4947802324992 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 161656 (mod 262144): B = 3051161415442 (mod 4947802324992), clock 39, endpoint 2150195447 + 3486784401 z. -/
def route634 : Chain :=
  ⟨⟨3051161415442, 4947802324992⟩, 39, [], 39⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3051161415442 4947802324992 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 162160 (mod 262144): B = 3060674096914 (mod 4947802324992), clock 39, endpoint 6470697494 + 10460353203 z. -/
def route635 : Chain :=
  ⟨⟨3060674096914, 4947802324992⟩, 39, [], 39⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3060674096914 4947802324992 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 162181 (mod 262144): B = 3061070458642 (mod 4947802324992), clock 39, endpoint 6471535457 + 10460353203 z. -/
def route636 : Chain :=
  ⟨⟨3061070458642, 4947802324992⟩, 39, [], 39⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3061070458642 4947802324992 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 162257 (mod 262144): B = 3062504910610 (mod 4947802324992), clock 39, endpoint 2158189364 + 3486784401 z. -/
def route637 : Chain :=
  ⟨⟨3062504910610, 4947802324992⟩, 39, [], 39⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3062504910610 4947802324992 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 162301 (mod 262144): B = 3063335382802 (mod 4947802324992), clock 39, endpoint 58286914436 + 94143178827 z. -/
def route638 : Chain :=
  ⟨⟨3063335382802, 4947802324992⟩, 39, [], 39⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3063335382802 4947802324992 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 162497 (mod 262144): B = 3067034758930 (mod 4947802324992), clock 39, endpoint 19452434492 + 31381059609 z. -/
def route639 : Chain :=
  ⟨⟨3067034758930, 4947802324992⟩, 39, [], 39⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3067034758930 4947802324992 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 163201 (mod 262144): B = 3080322314002 (mod 4947802324992), clock 39, endpoint 2170745534 + 3486784401 z. -/
def route640 : Chain :=
  ⟨⟨3080322314002, 4947802324992⟩, 39, [], 39⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3080322314002 4947802324992 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 163580 (mod 262144): B = 3087475699474 (mod 4947802324992), clock 39, endpoint 2175786623 + 3486784401 z. -/
def route641 : Chain :=
  ⟨⟨3087475699474, 4947802324992⟩, 39, [], 39⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3087475699474 4947802324992 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 163587 (mod 262144): B = 3087607820050 (mod 4947802324992), clock 39, endpoint 725293244 + 1162261467 z. -/
def route642 : Chain :=
  ⟨⟨3087607820050, 4947802324992⟩, 39, [], 39⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3087607820050 4947802324992 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 163848 (mod 262144): B = 3092534030098 (mod 4947802324992), clock 39, endpoint 2179351298 + 3486784401 z. -/
def route643 : Chain :=
  ⟨⟨3092534030098, 4947802324992⟩, 39, [], 39⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3092534030098 4947802324992 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 164648 (mod 262144): B = 3107633524498 (mod 4947802324992), clock 39, endpoint 6569976359 + 10460353203 z. -/
def route644 : Chain :=
  ⟨⟨3107633524498, 4947802324992⟩, 39, [], 39⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3107633524498 4947802324992 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 164780 (mod 262144): B = 3110124941074 (mod 4947802324992), clock 39, endpoint 6575243564 + 10460353203 z. -/
def route645 : Chain :=
  ⟨⟨3110124941074, 4947802324992⟩, 39, [], 39⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3110124941074 4947802324992 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 165744 (mod 262144): B = 3128319831826 (mod 4947802324992), clock 39, endpoint 2204570045 + 3486784401 z. -/
def route646 : Chain :=
  ⟨⟨3128319831826, 4947802324992⟩, 39, [], 39⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3128319831826 4947802324992 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 166044 (mod 262144): B = 3133982142226 (mod 4947802324992), clock 39, endpoint 6625681058 + 10460353203 z. -/
def route647 : Chain :=
  ⟨⟨3133982142226, 4947802324992⟩, 39, [], 39⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3133982142226 4947802324992 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 166068 (mod 262144): B = 3134435127058 (mod 4947802324992), clock 39, endpoint 2208879578 + 3486784401 z. -/
def route648 : Chain :=
  ⟨⟨3134435127058, 4947802324992⟩, 39, [], 39⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3134435127058 4947802324992 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 166183 (mod 262144): B = 3136605679378 (mod 4947802324992), clock 39, endpoint 19893682757 + 31381059609 z. -/
def route649 : Chain :=
  ⟨⟨3136605679378, 4947802324992⟩, 39, [], 39⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3136605679378 4947802324992 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 166343 (mod 262144): B = 3139625578258 (mod 4947802324992), clock 39, endpoint 6637612079 + 10460353203 z. -/
def route650 : Chain :=
  ⟨⟨3139625578258, 4947802324992⟩, 39, [], 39⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3139625578258 4947802324992 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 166380 (mod 262144): B = 3140323929874 (mod 4947802324992), clock 39, endpoint 6639088493 + 10460353203 z. -/
def route651 : Chain :=
  ⟨⟨3140323929874, 4947802324992⟩, 39, [], 39⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3140323929874 4947802324992 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 166699 (mod 262144): B = 3146344853266 (mod 4947802324992), clock 39, endpoint 19955452727 + 31381059609 z. -/
def route652 : Chain :=
  ⟨⟨3146344853266, 4947802324992⟩, 39, [], 39⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3146344853266 4947802324992 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 166924 (mod 262144): B = 3150591586066 (mod 4947802324992), clock 39, endpoint 19982387306 + 31381059609 z. -/
def route653 : Chain :=
  ⟨⟨3150591586066, 4947802324992⟩, 39, [], 39⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3150591586066 4947802324992 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 167376 (mod 262144): B = 3159122800402 (mod 4947802324992), clock 39, endpoint 6678831962 + 10460353203 z. -/
def route654 : Chain :=
  ⟨⟨3159122800402, 4947802324992⟩, 39, [], 39⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3159122800402 4947802324992 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 168133 (mod 262144): B = 3173410696978 (mod 4947802324992), clock 39, endpoint 60381347339 + 94143178827 z. -/
def route655 : Chain :=
  ⟨⟨3173410696978, 4947802324992⟩, 39, [], 39⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3173410696978 4947802324992 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 168232 (mod 262144): B = 3175279259410 (mod 4947802324992), clock 39, endpoint 2237663000 + 3486784401 z. -/
def route656 : Chain :=
  ⟨⟨3175279259410, 4947802324992⟩, 39, [], 39⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3175279259410 4947802324992 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 168485 (mod 262144): B = 3180054474514 (mod 4947802324992), clock 39, endpoint 20169253433 + 31381059609 z. -/
def route657 : Chain :=
  ⟨⟨3180054474514, 4947802324992⟩, 39, [], 39⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3180054474514 4947802324992 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 169080 (mod 262144): B = 3191284723474 (mod 4947802324992), clock 39, endpoint 749647424 + 1162261467 z. -/
def route658 : Chain :=
  ⟨⟨3191284723474, 4947802324992⟩, 39, [], 39⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3191284723474 4947802324992 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 169096 (mod 262144): B = 3191586713362 (mod 4947802324992), clock 39, endpoint 546544686080 + 847288609443 z. -/
def route659 : Chain :=
  ⟨⟨3191586713362, 4947802324992⟩, 39, [], 39⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3191586713362 4947802324992 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 169184 (mod 262144): B = 3193247657746 (mod 4947802324992), clock 39, endpoint 20252930195 + 31381059609 z. -/
def route660 : Chain :=
  ⟨⟨3193247657746, 4947802324992⟩, 39, [], 39⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3193247657746 4947802324992 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 169413 (mod 262144): B = 3197569888018 (mod 4947802324992), clock 39, endpoint 20280343610 + 31381059609 z. -/
def route661 : Chain :=
  ⟨⟨3197569888018, 4947802324992⟩, 39, [], 39⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3197569888018 4947802324992 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 169805 (mod 262144): B = 3204968640274 (mod 4947802324992), clock 39, endpoint 60981808898 + 94143178827 z. -/
def route662 : Chain :=
  ⟨⟨3204968640274, 4947802324992⟩, 39, [], 39⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3204968640274 4947802324992 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 169996 (mod 262144): B = 3208573644562 (mod 4947802324992), clock 39, endpoint 20350134098 + 31381059609 z. -/
def route663 : Chain :=
  ⟨⟨3208573644562, 4947802324992⟩, 39, [], 39⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3208573644562 4947802324992 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 170021 (mod 262144): B = 3209045503762 (mod 4947802324992), clock 39, endpoint 6784375610 + 10460353203 z. -/
def route664 : Chain :=
  ⟨⟨3209045503762, 4947802324992⟩, 39, [], 39⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3209045503762 4947802324992 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 170764 (mod 262144): B = 3223069159186 (mod 4947802324992), clock 39, endpoint 6814023599 + 10460353203 z. -/
def route665 : Chain :=
  ⟨⟨3223069159186, 4947802324992⟩, 39, [], 39⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3223069159186 4947802324992 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 171341 (mod 262144): B = 3233959669522 (mod 4947802324992), clock 39, endpoint 61533429086 + 94143178827 z. -/
def route666 : Chain :=
  ⟨⟨3233959669522, 4947802324992⟩, 39, [], 39⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3233959669522 4947802324992 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 171593 (mod 262144): B = 3238716010258 (mod 4947802324992), clock 39, endpoint 20541309758 + 31381059609 z. -/
def route667 : Chain :=
  ⟨⟨3238716010258, 4947802324992⟩, 39, [], 39⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3238716010258 4947802324992 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 172237 (mod 262144): B = 3250871103250 (mod 4947802324992), clock 39, endpoint 20618402510 + 31381059609 z. -/
def route668 : Chain :=
  ⟨⟨3250871103250, 4947802324992⟩, 39, [], 39⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3250871103250 4947802324992 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 172311 (mod 262144): B = 3252267806482 (mod 4947802324992), clock 39, endpoint 2291917889 + 3486784401 z. -/
def route669 : Chain :=
  ⟨⟨3252267806482, 4947802324992⟩, 39, [], 39⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3252267806482 4947802324992 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 172533 (mod 262144): B = 3256457916178 (mod 4947802324992), clock 39, endpoint 2294870717 + 3486784401 z. -/
def route670 : Chain :=
  ⟨⟨3256457916178, 4947802324992⟩, 39, [], 39⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3256457916178 4947802324992 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 172717 (mod 262144): B = 3259930799890 (mod 4947802324992), clock 39, endpoint 20675862947 + 31381059609 z. -/
def route671 : Chain :=
  ⟨⟨3259930799890, 4947802324992⟩, 39, [], 39⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3259930799890 4947802324992 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 172759 (mod 262144): B = 3260723523346 (mod 4947802324992), clock 39, endpoint 6893630246 + 10460353203 z. -/
def route672 : Chain :=
  ⟨⟨3260723523346, 4947802324992⟩, 39, [], 39⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3260723523346 4947802324992 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 172981 (mod 262144): B = 3264913633042 (mod 4947802324992), clock 39, endpoint 6902488730 + 10460353203 z. -/
def route673 : Chain :=
  ⟨⟨3264913633042, 4947802324992⟩, 39, [], 39⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3264913633042 4947802324992 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 173057 (mod 262144): B = 3266348085010 (mod 4947802324992), clock 39, endpoint 767280152 + 1162261467 z. -/
def route674 : Chain :=
  ⟨⟨3266348085010, 4947802324992⟩, 39, [], 39⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3266348085010 4947802324992 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 173164 (mod 262144): B = 3268367642386 (mod 4947802324992), clock 39, endpoint 20729372978 + 31381059609 z. -/
def route675 : Chain :=
  ⟨⟨3268367642386, 4947802324992⟩, 39, [], 39⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3268367642386 4947802324992 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 173221 (mod 262144): B = 3269443481362 (mod 4947802324992), clock 39, endpoint 62208589214 + 94143178827 z. -/
def route676 : Chain :=
  ⟨⟨3269443481362, 4947802324992⟩, 39, [], 39⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3269443481362 4947802324992 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 173833 (mod 262144): B = 3280994594578 (mod 4947802324992), clock 39, endpoint 20809458461 + 31381059609 z. -/
def route677 : Chain :=
  ⟨⟨3280994594578, 4947802324992⟩, 39, [], 39⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3280994594578 4947802324992 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 173957 (mod 262144): B = 3283335016210 (mod 4947802324992), clock 39, endpoint 2313811379 + 3486784401 z. -/
def route678 : Chain :=
  ⟨⟨3283335016210, 4947802324992⟩, 39, [], 39⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3283335016210 4947802324992 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 174396 (mod 262144): B = 3291620863762 (mod 4947802324992), clock 39, endpoint 6958951589 + 10460353203 z. -/
def route679 : Chain :=
  ⟨⟨3291620863762, 4947802324992⟩, 39, [], 39⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3291620863762 4947802324992 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 174540 (mod 262144): B = 3294338772754 (mod 4947802324992), clock 39, endpoint 20894092895 + 31381059609 z. -/
def route680 : Chain :=
  ⟨⟨3294338772754, 4947802324992⟩, 39, [], 39⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3294338772754 4947802324992 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 174600 (mod 262144): B = 3295471234834 (mod 4947802324992), clock 39, endpoint 6967091819 + 10460353203 z. -/
def route681 : Chain :=
  ⟨⟨3295471234834, 4947802324992⟩, 39, [], 39⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3295471234834 4947802324992 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 175097 (mod 262144): B = 3304851795730 (mod 4947802324992), clock 39, endpoint 20960770943 + 31381059609 z. -/
def route682 : Chain :=
  ⟨⟨3304851795730, 4947802324992⟩, 39, [], 39⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3304851795730 4947802324992 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 175480 (mod 262144): B = 3312080678674 (mod 4947802324992), clock 39, endpoint 778022948 + 1162261467 z. -/
def route683 : Chain :=
  ⟨⟨3312080678674, 4947802324992⟩, 39, [], 39⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3312080678674 4947802324992 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 175631 (mod 262144): B = 3314930708242 (mod 4947802324992), clock 39, endpoint 2336077298 + 3486784401 z. -/
def route684 : Chain :=
  ⟨⟨3314930708242, 4947802324992⟩, 39, [], 39⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3314930708242 4947802324992 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 176025 (mod 262144): B = 3322367209234 (mod 4947802324992), clock 39, endpoint 21071861120 + 31381059609 z. -/
def route685 : Chain :=
  ⟨⟨3322367209234, 4947802324992⟩, 39, [], 39⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3322367209234 4947802324992 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 176236 (mod 262144): B = 3326349700882 (mod 4947802324992), clock 39, endpoint 21097119770 + 31381059609 z. -/
def route686 : Chain :=
  ⟨⟨3326349700882, 4947802324992⟩, 39, [], 39⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3326349700882 4947802324992 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 176284 (mod 262144): B = 3327255670546 (mod 4947802324992), clock 39, endpoint 21102865814 + 31381059609 z. -/
def route687 : Chain :=
  ⟨⟨3327255670546, 4947802324992⟩, 39, [], 39⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3327255670546 4947802324992 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 176776 (mod 262144): B = 3336541859602 (mod 4947802324992), clock 39, endpoint 7053920921 + 10460353203 z. -/
def route688 : Chain :=
  ⟨⟨3336541859602, 4947802324992⟩, 39, [], 39⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3336541859602 4947802324992 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 176845 (mod 262144): B = 3337844190994 (mod 4947802324992), clock 39, endpoint 190530204284 + 282429536481 z. -/
def route689 : Chain :=
  ⟨⟨3337844190994, 4947802324992⟩, 39, [], 39⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3337844190994 4947802324992 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 177101 (mod 262144): B = 3342676029202 (mod 4947802324992), clock 39, endpoint 21200668265 + 31381059609 z. -/
def route690 : Chain :=
  ⟨⟨3342676029202, 4947802324992⟩, 39, [], 39⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3342676029202 4947802324992 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 177185 (mod 262144): B = 3344261476114 (mod 4947802324992), clock 39, endpoint 2356747094 + 3486784401 z. -/
def route691 : Chain :=
  ⟨⟨3344261476114, 4947802324992⟩, 39, [], 39⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3344261476114 4947802324992 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 177291 (mod 262144): B = 3346262159122 (mod 4947802324992), clock 39, endpoint 7074471008 + 10460353203 z. -/
def route692 : Chain :=
  ⟨⟨3346262159122, 4947802324992⟩, 39, [], 39⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3346262159122 4947802324992 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 177511 (mod 262144): B = 3350414520082 (mod 4947802324992), clock 39, endpoint 21249749054 + 31381059609 z. -/
def route693 : Chain :=
  ⟨⟨3350414520082, 4947802324992⟩, 39, [], 39⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3350414520082 4947802324992 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 177549 (mod 262144): B = 3351131746066 (mod 4947802324992), clock 39, endpoint 21254298005 + 31381059609 z. -/
def route694 : Chain :=
  ⟨⟨3351131746066, 4947802324992⟩, 39, [], 39⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3351131746066 4947802324992 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 177968 (mod 262144): B = 3359040106258 (mod 4947802324992), clock 39, endpoint 789053933 + 1162261467 z. -/
def route695 : Chain :=
  ⟨⟨3359040106258, 4947802324992⟩, 39, [], 39⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3359040106258 4947802324992 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 178119 (mod 262144): B = 3361890135826 (mod 4947802324992), clock 39, endpoint 2369170253 + 3486784401 z. -/
def route696 : Chain :=
  ⟨⟨3361890135826, 4947802324992⟩, 39, [], 39⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3361890135826 4947802324992 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 178184 (mod 262144): B = 3363116969746 (mod 4947802324992), clock 39, endpoint 2370034820 + 3486784401 z. -/
def route697 : Chain :=
  ⟨⟨3363116969746, 4947802324992⟩, 39, [], 39⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3363116969746 4947802324992 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 178365 (mod 262144): B = 3366533230354 (mod 4947802324992), clock 39, endpoint 21351980747 + 31381059609 z. -/
def route698 : Chain :=
  ⟨⟨3366533230354, 4947802324992⟩, 39, [], 39⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3366533230354 4947802324992 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 178476 (mod 262144): B = 3368628285202 (mod 4947802324992), clock 39, endpoint 21365268473 + 31381059609 z. -/
def route699 : Chain :=
  ⟨⟨3368628285202, 4947802324992⟩, 39, [], 39⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3368628285202 4947802324992 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 178484 (mod 262144): B = 3368779280146 (mod 4947802324992), clock 39, endpoint 7122075383 + 10460353203 z. -/
def route700 : Chain :=
  ⟨⟨3368779280146, 4947802324992⟩, 39, [], 39⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3368779280146 4947802324992 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 178563 (mod 262144): B = 3370270355218 (mod 4947802324992), clock 39, endpoint 2375075909 + 3486784401 z. -/
def route701 : Chain :=
  ⟨⟨3370270355218, 4947802324992⟩, 39, [], 39⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3370270355218 4947802324992 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 179085 (mod 262144): B = 3380122775314 (mod 4947802324992), clock 39, endpoint 7146057134 + 10460353203 z. -/
def route702 : Chain :=
  ⟨⟨3380122775314, 4947802324992⟩, 39, [], 39⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3380122775314 4947802324992 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 179312 (mod 262144): B = 3384407256850 (mod 4947802324992), clock 39, endpoint 21465345404 + 31381059609 z. -/
def route703 : Chain :=
  ⟨⟨3384407256850, 4947802324992⟩, 39, [], 39⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3384407256850 4947802324992 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 179741 (mod 262144): B = 3392504360722 (mod 4947802324992), clock 39, endpoint 21516700664 + 31381059609 z. -/
def route704 : Chain :=
  ⟨⟨3392504360722, 4947802324992⟩, 39, [], 39⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3392504360722 4947802324992 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 179779 (mod 262144): B = 3393221586706 (mod 4947802324992), clock 39, endpoint 7173749873 + 10460353203 z. -/
def route705 : Chain :=
  ⟨⟨3393221586706, 4947802324992⟩, 39, [], 39⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3393221586706 4947802324992 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 180417 (mod 262144): B = 3405263433490 (mod 4947802324992), clock 39, endpoint 7199208038 + 10460353203 z. -/
def route706 : Chain :=
  ⟨⟨3405263433490, 4947802324992⟩, 39, [], 39⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3405263433490 4947802324992 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 180429 (mod 262144): B = 3405489925906 (mod 4947802324992), clock 39, endpoint 64797181868 + 94143178827 z. -/
def route707 : Chain :=
  ⟨⟨3405489925906, 4947802324992⟩, 39, [], 39⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3405489925906 4947802324992 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 180456 (mod 262144): B = 3405999533842 (mod 4947802324992), clock 39, endpoint 800084918 + 1162261467 z. -/
def route708 : Chain :=
  ⟨⟨3405999533842, 4947802324992⟩, 39, [], 39⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3405999533842 4947802324992 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 180497 (mod 262144): B = 3406773382930 (mod 4947802324992), clock 39, endpoint 7202400284 + 10460353203 z. -/
def route709 : Chain :=
  ⟨⟨3406773382930, 4947802324992⟩, 39, [], 39⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3406773382930 4947802324992 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 180583 (mod 262144): B = 3408396578578 (mod 4947802324992), clock 39, endpoint 21617495846 + 31381059609 z. -/
def route710 : Chain :=
  ⟨⟨3408396578578, 4947802324992⟩, 39, [], 39⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3408396578578 4947802324992 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 180972 (mod 262144): B = 3415738707730 (mod 4947802324992), clock 39, endpoint 7221354248 + 10460353203 z. -/
def route711 : Chain :=
  ⟨⟨3415738707730, 4947802324992⟩, 39, [], 39⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3415738707730 4947802324992 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 181388 (mod 262144): B = 3423590444818 (mod 4947802324992), clock 39, endpoint 7237953929 + 10460353203 z. -/
def route712 : Chain :=
  ⟨⟨3423590444818, 4947802324992⟩, 39, [], 39⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3423590444818 4947802324992 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 181800 (mod 262144): B = 3431366684434 (mod 4947802324992), clock 39, endpoint 21763181999 + 31381059609 z. -/
def route713 : Chain :=
  ⟨⟨3431366684434, 4947802324992⟩, 39, [], 39⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3431366684434 4947802324992 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 182077 (mod 262144): B = 3436594884370 (mod 4947802324992), clock 39, endpoint 21796341455 + 31381059609 z. -/
def route714 : Chain :=
  ⟨⟨3436594884370, 4947802324992⟩, 39, [], 39⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3436594884370 4947802324992 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 182581 (mod 262144): B = 3446107565842 (mod 4947802324992), clock 39, endpoint 65570024738 + 94143178827 z. -/
def route715 : Chain :=
  ⟨⟨3446107565842, 4947802324992⟩, 39, [], 39⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3446107565842 4947802324992 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 182757 (mod 262144): B = 3449429454610 (mod 4947802324992), clock 39, endpoint 7292581247 + 10460353203 z. -/
def route716 : Chain :=
  ⟨⟨3449429454610, 4947802324992⟩, 39, [], 39⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3449429454610 4947802324992 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 184049 (mod 262144): B = 3473815138066 (mod 4947802324992), clock 39, endpoint 22032408080 + 31381059609 z. -/
def route717 : Chain :=
  ⟨⟨3473815138066, 4947802324992⟩, 39, [], 39⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3473815138066 4947802324992 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 184061 (mod 262144): B = 3474041630482 (mod 4947802324992), clock 39, endpoint 7344614864 + 10460353203 z. -/
def route718 : Chain :=
  ⟨⟨3474041630482, 4947802324992⟩, 39, [], 39⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3474041630482 4947802324992 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 184316 (mod 262144): B = 3478854594322 (mod 4947802324992), clock 39, endpoint 2451596717 + 3486784401 z. -/
def route719 : Chain :=
  ⟨⟨3478854594322, 4947802324992⟩, 39, [], 39⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3478854594322 4947802324992 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 184528 (mod 262144): B = 3482855960338 (mod 4947802324992), clock 39, endpoint 22089748808 + 31381059609 z. -/
def route720 : Chain :=
  ⟨⟨3482855960338, 4947802324992⟩, 39, [], 39⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3482855960338 4947802324992 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 184619 (mod 262144): B = 3484573527826 (mod 4947802324992), clock 39, endpoint 7366880783 + 10460353203 z. -/
def route721 : Chain :=
  ⟨⟨3484573527826, 4947802324992⟩, 39, [], 39⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3484573527826 4947802324992 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 184801 (mod 262144): B = 3488008662802 (mod 4947802324992), clock 39, endpoint 7374143144 + 10460353203 z. -/
def route722 : Chain :=
  ⟨⟨3488008662802, 4947802324992⟩, 39, [], 39⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3488008662802 4947802324992 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 185385 (mod 262144): B = 3499031293714 (mod 4947802324992), clock 39, endpoint 22192339628 + 31381059609 z. -/
def route723 : Chain :=
  ⟨⟨3499031293714, 4947802324992⟩, 39, [], 39⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3499031293714 4947802324992 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 185432 (mod 262144): B = 3499918389010 (mod 4947802324992), clock 39, endpoint 822146888 + 1162261467 z. -/
def route724 : Chain :=
  ⟨⟨3499918389010, 4947802324992⟩, 39, [], 39⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3499918389010 4947802324992 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 186136 (mod 262144): B = 3513205944082 (mod 4947802324992), clock 39, endpoint 825268196 + 1162261467 z. -/
def route725 : Chain :=
  ⟨⟨3513205944082, 4947802324992⟩, 39, [], 39⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3513205944082 4947802324992 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 186512 (mod 262144): B = 3520302706450 (mod 4947802324992), clock 39, endpoint 66981755837 + 94143178827 z. -/
def route726 : Chain :=
  ⟨⟨3520302706450, 4947802324992⟩, 39, [], 39⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3520302706450 4947802324992 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 186649 (mod 262144): B = 3522888494866 (mod 4947802324992), clock 39, endpoint 22343652110 + 31381059609 z. -/
def route727 : Chain :=
  ⟨⟨3522888494866, 4947802324992⟩, 39, [], 39⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3522888494866 4947802324992 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 186688 (mod 262144): B = 3523624595218 (mod 4947802324992), clock 39, endpoint 7449440258 + 10460353203 z. -/
def route728 : Chain :=
  ⟨⟨3523624595218, 4947802324992⟩, 39, [], 39⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3523624595218 4947802324992 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 186776 (mod 262144): B = 3525285539602 (mod 4947802324992), clock 39, endpoint 22358855189 + 31381059609 z. -/
def route729 : Chain :=
  ⟨⟨3525285539602, 4947802324992⟩, 39, [], 39⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3525285539602 4947802324992 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 186804 (mod 262144): B = 3525814021906 (mod 4947802324992), clock 39, endpoint 2484689672 + 3486784401 z. -/
def route730 : Chain :=
  ⟨⟨3525814021906, 4947802324992⟩, 39, [], 39⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3525814021906 4947802324992 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 186811 (mod 262144): B = 3525946142482 (mod 4947802324992), clock 39, endpoint 7454348336 + 10460353203 z. -/
def route731 : Chain :=
  ⟨⟨3525946142482, 4947802324992⟩, 39, [], 39⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3525946142482 4947802324992 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 186892 (mod 262144): B = 3527474966290 (mod 4947802324992), clock 39, endpoint 67118224367 + 94143178827 z. -/
def route732 : Chain :=
  ⟨⟨3527474966290, 4947802324992⟩, 39, [], 39⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3527474966290 4947802324992 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 187331 (mod 262144): B = 3535760813842 (mod 4947802324992), clock 39, endpoint 2491699313 + 3486784401 z. -/
def route733 : Chain :=
  ⟨⟨3535760813842, 4947802324992⟩, 39, [], 39⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3535760813842 4947802324992 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 187480 (mod 262144): B = 3538573094674 (mod 4947802324992), clock 39, endpoint 2493681167 + 3486784401 z. -/
def route734 : Chain :=
  ⟨⟨3538573094674, 4947802324992⟩, 39, [], 39⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3538573094674 4947802324992 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 187572 (mod 262144): B = 3540309536530 (mod 4947802324992), clock 39, endpoint 2494904861 + 3486784401 z. -/
def route735 : Chain :=
  ⟨⟨3540309536530, 4947802324992⟩, 39, [], 39⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3540309536530 4947802324992 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 187664 (mod 262144): B = 3542045978386 (mod 4947802324992), clock 39, endpoint 2496128555 + 3486784401 z. -/
def route736 : Chain :=
  ⟨⟨3542045978386, 4947802324992⟩, 39, [], 39⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3542045978386 4947802324992 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 188843 (mod 262144): B = 3564298858258 (mod 4947802324992), clock 39, endpoint 7535431397 + 10460353203 z. -/
def route737 : Chain :=
  ⟨⟨3564298858258, 4947802324992⟩, 39, [], 39⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3564298858258 4947802324992 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 189061 (mod 262144): B = 3568413470482 (mod 4947802324992), clock 39, endpoint 2514710090 + 3486784401 z. -/
def route738 : Chain :=
  ⟨⟨3568413470482, 4947802324992⟩, 39, [], 39⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3568413470482 4947802324992 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 189136 (mod 262144): B = 3569829048082 (mod 4947802324992), clock 39, endpoint 22641368996 + 31381059609 z. -/
def route739 : Chain :=
  ⟨⟨3569829048082, 4947802324992⟩, 39, [], 39⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3569829048082 4947802324992 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 189188 (mod 262144): B = 3570810515218 (mod 4947802324992), clock 39, endpoint 7549197959 + 10460353203 z. -/
def route740 : Chain :=
  ⟨⟨3570810515218, 4947802324992⟩, 39, [], 39⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3570810515218 4947802324992 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 189212 (mod 262144): B = 3571263500050 (mod 4947802324992), clock 39, endpoint 22650466898 + 31381059609 z. -/
def route741 : Chain :=
  ⟨⟨3571263500050, 4947802324992⟩, 39, [], 39⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3571263500050 4947802324992 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 189225 (mod 262144): B = 3571508866834 (mod 4947802324992), clock 39, endpoint 7550674373 + 10460353203 z. -/
def route742 : Chain :=
  ⟨⟨3571508866834, 4947802324992⟩, 39, [], 39⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3571508866834 4947802324992 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 189356 (mod 262144): B = 3573981409042 (mod 4947802324992), clock 39, endpoint 22667705030 + 31381059609 z. -/
def route743 : Chain :=
  ⟨⟨3573981409042, 4947802324992⟩, 39, [], 39⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3573981409042 4947802324992 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 189373 (mod 262144): B = 3574302273298 (mod 4947802324992), clock 39, endpoint 7556580029 + 10460353203 z. -/
def route744 : Chain :=
  ⟨⟨3574302273298, 4947802324992⟩, 39, [], 39⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3574302273298 4947802324992 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 189444 (mod 262144): B = 3575642353426 (mod 4947802324992), clock 39, endpoint 7559413148 + 10460353203 z. -/
def route745 : Chain :=
  ⟨⟨3575642353426, 4947802324992⟩, 39, [], 39⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3575642353426 4947802324992 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 189669 (mod 262144): B = 3579889086226 (mod 4947802324992), clock 39, endpoint 7568391341 + 10460353203 z. -/
def route746 : Chain :=
  ⟨⟨3579889086226, 4947802324992⟩, 39, [], 39⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3579889086226 4947802324992 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 189721 (mod 262144): B = 3580870553362 (mod 4947802324992), clock 39, endpoint 22711398902 + 31381059609 z. -/
def route747 : Chain :=
  ⟨⟨3580870553362, 4947802324992⟩, 39, [], 39⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3580870553362 4947802324992 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 189925 (mod 262144): B = 3584720924434 (mod 4947802324992), clock 39, endpoint 7578606530 + 10460353203 z. -/
def route748 : Chain :=
  ⟨⟨3584720924434, 4947802324992⟩, 39, [], 39⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3584720924434 4947802324992 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 190213 (mod 262144): B = 3590156742418 (mod 4947802324992), clock 39, endpoint 22770295850 + 31381059609 z. -/
def route749 : Chain :=
  ⟨⟨3590156742418, 4947802324992⟩, 39, [], 39⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3590156742418 4947802324992 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 190408 (mod 262144): B = 3593837244178 (mod 4947802324992), clock 39, endpoint 844208858 + 1162261467 z. -/
def route750 : Chain :=
  ⟨⟨3593837244178, 4947802324992⟩, 39, [], 39⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3593837244178 4947802324992 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 190748 (mod 262144): B = 3600254529298 (mod 4947802324992), clock 39, endpoint 7611446765 + 10460353203 z. -/
def route751 : Chain :=
  ⟨⟨3600254529298, 4947802324992⟩, 39, [], 39⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3600254529298 4947802324992 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 190892 (mod 262144): B = 3602972438290 (mod 4947802324992), clock 39, endpoint 2539064270 + 3486784401 z. -/
def route752 : Chain :=
  ⟨⟨3602972438290, 4947802324992⟩, 39, [], 39⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3602972438290 4947802324992 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 190919 (mod 262144): B = 3603482046226 (mod 4947802324992), clock 39, endpoint 22854810575 + 31381059609 z. -/
def route753 : Chain :=
  ⟨⟨3603482046226, 4947802324992⟩, 39, [], 39⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3603482046226 4947802324992 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 191105 (mod 262144): B = 3606992678674 (mod 4947802324992), clock 39, endpoint 2541897389 + 3486784401 z. -/
def route754 : Chain :=
  ⟨⟨3606992678674, 4947802324992⟩, 39, [], 39⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3606992678674 4947802324992 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 191216 (mod 262144): B = 3609087733522 (mod 4947802324992), clock 39, endpoint 2543373803 + 3486784401 z. -/
def route755 : Chain :=
  ⟨⟨3609087733522, 4947802324992⟩, 39, [], 39⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3609087733522 4947802324992 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 191937 (mod 262144): B = 3622696152850 (mod 4947802324992), clock 39, endpoint 2552963843 + 3486784401 z. -/
def route756 : Chain :=
  ⟨⟨3622696152850, 4947802324992⟩, 39, [], 39⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3622696152850 4947802324992 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 192556 (mod 262144): B = 3634379386642 (mod 4947802324992), clock 39, endpoint 207456971438 + 282429536481 z. -/
def route757 : Chain :=
  ⟨⟨3634379386642, 4947802324992⟩, 39, [], 39⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3634379386642 4947802324992 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 192829 (mod 262144): B = 3639532089106 (mod 4947802324992), clock 39, endpoint 7694485076 + 10460353203 z. -/
def route758 : Chain :=
  ⟨⟨3639532089106, 4947802324992⟩, 39, [], 39⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3639532089106 4947802324992 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 193269 (mod 262144): B = 3647836811026 (mod 4947802324992), clock 39, endpoint 2570680811 + 3486784401 z. -/
def route759 : Chain :=
  ⟨⟨3647836811026, 4947802324992⟩, 39, [], 39⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3647836811026 4947802324992 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 193704 (mod 262144): B = 3656047161106 (mod 4947802324992), clock 39, endpoint 2576466758 + 3486784401 z. -/
def route760 : Chain :=
  ⟨⟨3656047161106, 4947802324992⟩, 39, [], 39⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3656047161106 4947802324992 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 193868 (mod 262144): B = 3659142557458 (mod 4947802324992), clock 39, endpoint 7735944377 + 10460353203 z. -/
def route761 : Chain :=
  ⟨⟨3659142557458, 4947802324992⟩, 39, [], 39⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3659142557458 4947802324992 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 194105 (mod 262144): B = 3663615782674 (mod 4947802324992), clock 39, endpoint 23236204220 + 31381059609 z. -/
def route762 : Chain :=
  ⟨⟨3663615782674, 4947802324992⟩, 39, [], 39⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3663615782674 4947802324992 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 194129 (mod 262144): B = 3664068767506 (mod 4947802324992), clock 39, endpoint 2582119694 + 3486784401 z. -/
def route763 : Chain :=
  ⟨⟨3664068767506, 4947802324992⟩, 39, [], 39⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3664068767506 4947802324992 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 194460 (mod 262144): B = 3670316183314 (mod 4947802324992), clock 39, endpoint 7759567001 + 10460353203 z. -/
def route764 : Chain :=
  ⟨⟨3670316183314, 4947802324992⟩, 39, [], 39⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3670316183314 4947802324992 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 194684 (mod 262144): B = 3674544041746 (mod 4947802324992), clock 39, endpoint 2589501764 + 3486784401 z. -/
def route765 : Chain :=
  ⟨⟨3674544041746, 4947802324992⟩, 39, [], 39⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3674544041746 4947802324992 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 195415 (mod 262144): B = 3688341204754 (mod 4947802324992), clock 39, endpoint 2599224815 + 3486784401 z. -/
def route766 : Chain :=
  ⟨⟨3688341204754, 4947802324992⟩, 39, [], 39⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3688341204754 4947802324992 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 196016 (mod 262144): B = 3699684699922 (mod 4947802324992), clock 39, endpoint 2607218732 + 3486784401 z. -/
def route767 : Chain :=
  ⟨⟨3699684699922, 4947802324992⟩, 39, [], 39⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3699684699922 4947802324992 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 196057 (mod 262144): B = 3700458549010 (mod 4947802324992), clock 39, endpoint 7823292221 + 10460353203 z. -/
def route768 : Chain :=
  ⟨⟨3700458549010, 4947802324992⟩, 39, [], 39⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3700458549010 4947802324992 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 196060 (mod 262144): B = 3700515172114 (mod 4947802324992), clock 39, endpoint 7823411930 + 10460353203 z. -/
def route769 : Chain :=
  ⟨⟨3700515172114, 4947802324992⟩, 39, [], 39⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3700515172114 4947802324992 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 196356 (mod 262144): B = 3706101985042 (mod 4947802324992), clock 39, endpoint 7835223242 + 10460353203 z. -/
def route770 : Chain :=
  ⟨⟨3706101985042, 4947802324992⟩, 39, [], 39⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3706101985042 4947802324992 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 196493 (mod 262144): B = 3708687773458 (mod 4947802324992), clock 39, endpoint 23522069891 + 31381059609 z. -/
def route771 : Chain :=
  ⟨⟨3708687773458, 4947802324992⟩, 39, [], 39⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3708687773458 4947802324992 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 196612 (mod 262144): B = 3710933823250 (mod 4947802324992), clock 39, endpoint 7845438431 + 10460353203 z. -/
def route772 : Chain :=
  ⟨⟨3710933823250, 4947802324992⟩, 39, [], 39⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3710933823250 4947802324992 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 197024 (mod 262144): B = 3718710062866 (mod 4947802324992), clock 39, endpoint 2620626167 + 3486784401 z. -/
def route773 : Chain :=
  ⟨⟨3718710062866, 4947802324992⟩, 39, [], 39⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3718710062866 4947802324992 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 197136 (mod 262144): B = 3720823992082 (mod 4947802324992), clock 39, endpoint 7866347645 + 10460353203 z. -/
def route774 : Chain :=
  ⟨⟨3720823992082, 4947802324992⟩, 39, [], 39⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3720823992082 4947802324992 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 198165 (mod 262144): B = 3740245716754 (mod 4947802324992), clock 39, endpoint 23722223744 + 31381059609 z. -/
def route775 : Chain :=
  ⟨⟨3740245716754, 4947802324992⟩, 39, [], 39⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3740245716754 4947802324992 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 198215 (mod 262144): B = 3741189435154 (mod 4947802324992), clock 39, endpoint 7909403069 + 10460353203 z. -/
def route776 : Chain :=
  ⟨⟨3741189435154, 4947802324992⟩, 39, [], 39⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3741189435154 4947802324992 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 198252 (mod 262144): B = 3741887786770 (mod 4947802324992), clock 39, endpoint 7910879483 + 10460353203 z. -/
def route777 : Chain :=
  ⟨⟨3741887786770, 4947802324992⟩, 39, [], 39⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3741887786770 4947802324992 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 198437 (mod 262144): B = 3745379544850 (mod 4947802324992), clock 39, endpoint 7918261553 + 10460353203 z. -/
def route778 : Chain :=
  ⟨⟨3745379544850, 4947802324992⟩, 39, [], 39⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3745379544850 4947802324992 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 198504 (mod 262144): B = 3746644127506 (mod 4947802324992), clock 39, endpoint 2640311687 + 3486784401 z. -/
def route779 : Chain :=
  ⟨⟨3746644127506, 4947802324992⟩, 39, [], 39⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3746644127506 4947802324992 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 198508 (mod 262144): B = 3746719624978 (mod 4947802324992), clock 39, endpoint 7921094672 + 10460353203 z. -/
def route780 : Chain :=
  ⟨⟨3746719624978, 4947802324992⟩, 39, [], 39⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3746719624978 4947802324992 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 198680 (mod 262144): B = 3749966016274 (mod 4947802324992), clock 39, endpoint 2642652668 + 3486784401 z. -/
def route781 : Chain :=
  ⟨⟨3749966016274, 4947802324992⟩, 39, [], 39⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3749966016274 4947802324992 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 198772 (mod 262144): B = 3751702458130 (mod 4947802324992), clock 39, endpoint 2643876362 + 3486784401 z. -/
def route782 : Chain :=
  ⟨⟨3751702458130, 4947802324992⟩, 39, [], 39⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3751702458130 4947802324992 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 199044 (mod 262144): B = 3756836286226 (mod 4947802324992), clock 39, endpoint 23827448168 + 31381059609 z. -/
def route783 : Chain :=
  ⟨⟨3756836286226, 4947802324992⟩, 39, [], 39⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3756836286226 4947802324992 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 199512 (mod 262144): B = 3765669490450 (mod 4947802324992), clock 39, endpoint 2653719122 + 3486784401 z. -/
def route784 : Chain :=
  ⟨⟨3765669490450, 4947802324992⟩, 39, [], 39⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3765669490450 4947802324992 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 199701 (mod 262144): B = 3769236746002 (mod 4947802324992), clock 39, endpoint 7968699047 + 10460353203 z. -/
def route785 : Chain :=
  ⟨⟨3769236746002, 4947802324992⟩, 39, [], 39⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3769236746002 4947802324992 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 199911 (mod 262144): B = 3773200363282 (mod 4947802324992), clock 39, endpoint 23931236081 + 31381059609 z. -/
def route786 : Chain :=
  ⟨⟨3773200363282, 4947802324992⟩, 39, [], 39⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3773200363282 4947802324992 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 200067 (mod 262144): B = 3776144764690 (mod 4947802324992), clock 39, endpoint 2661101192 + 3486784401 z. -/
def route787 : Chain :=
  ⟨⟨3776144764690, 4947802324992⟩, 39, [], 39⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3776144764690 4947802324992 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 200333 (mod 262144): B = 3781165346578 (mod 4947802324992), clock 39, endpoint 7993917794 + 10460353203 z. -/
def route788 : Chain :=
  ⟨⟨3781165346578, 4947802324992⟩, 39, [], 39⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3781165346578 4947802324992 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 200357 (mod 262144): B = 3781618331410 (mod 4947802324992), clock 39, endpoint 23984626403 + 31381059609 z. -/
def route789 : Chain :=
  ⟨⟨3781618331410, 4947802324992⟩, 39, [], 39⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3781618331410 4947802324992 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 200524 (mod 262144): B = 3784770350866 (mod 4947802324992), clock 39, endpoint 72013853540 + 94143178827 z. -/
def route790 : Chain :=
  ⟨⟨3784770350866, 4947802324992⟩, 39, [], 39⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3784770350866 4947802324992 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 200885 (mod 262144): B = 3791583997714 (mod 4947802324992), clock 39, endpoint 8015944295 + 10460353203 z. -/
def route791 : Chain :=
  ⟨⟨3791583997714, 4947802324992⟩, 39, [], 39⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3791583997714 4947802324992 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 201001 (mod 262144): B = 3793773424402 (mod 4947802324992), clock 39, endpoint 2673524351 + 3486784401 z. -/
def route792 : Chain :=
  ⟨⟨3793773424402, 4947802324992⟩, 39, [], 39⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3793773424402 4947802324992 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 201072 (mod 262144): B = 3795113504530 (mod 4947802324992), clock 39, endpoint 891489575 + 1162261467 z. -/
def route793 : Chain :=
  ⟨⟨3795113504530, 4947802324992⟩, 39, [], 39⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3795113504530 4947802324992 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 201213 (mod 262144): B = 3797774790418 (mod 4947802324992), clock 39, endpoint 216783877628 + 282429536481 z. -/
def route794 : Chain :=
  ⟨⟨3797774790418, 4947802324992⟩, 39, [], 39⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3797774790418 4947802324992 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 201221 (mod 262144): B = 3797925785362 (mod 4947802324992), clock 39, endpoint 8029351730 + 10460353203 z. -/
def route795 : Chain :=
  ⟨⟨3797925785362, 4947802324992⟩, 39, [], 39⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3797925785362 4947802324992 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 201831 (mod 262144): B = 3809439149842 (mod 4947802324992), clock 39, endpoint 24161077826 + 31381059609 z. -/
def route796 : Chain :=
  ⟨⟨3809439149842, 4947802324992⟩, 39, [], 39⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3809439149842 4947802324992 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 201917 (mod 262144): B = 3811062345490 (mod 4947802324992), clock 39, endpoint 24171372821 + 31381059609 z. -/
def route797 : Chain :=
  ⟨⟨3811062345490, 4947802324992⟩, 39, [], 39⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3811062345490 4947802324992 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 202000 (mod 262144): B = 3812628918034 (mod 4947802324992), clock 39, endpoint 2686812077 + 3486784401 z. -/
def route798 : Chain :=
  ⟨⟨3812628918034, 4947802324992⟩, 39, [], 39⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3812628918034 4947802324992 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 202673 (mod 262144): B = 3825331367698 (mod 4947802324992), clock 39, endpoint 8087291003 + 10460353203 z. -/
def route799 : Chain :=
  ⟨⟨3825331367698, 4947802324992⟩, 39, [], 39⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3825331367698 4947802324992 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 202809 (mod 262144): B = 3827898281746 (mod 4947802324992), clock 39, endpoint 24278153465 + 31381059609 z. -/
def route800 : Chain :=
  ⟨⟨3827898281746, 4947802324992⟩, 39, [], 39⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3827898281746 4947802324992 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 202844 (mod 262144): B = 3828558884626 (mod 4947802324992), clock 39, endpoint 24282343289 + 31381059609 z. -/
def route801 : Chain :=
  ⟨⟨3828558884626, 4947802324992⟩, 39, [], 39⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3828558884626 4947802324992 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 203308 (mod 262144): B = 3837316591378 (mod 4947802324992), clock 39, endpoint 73013665133 + 94143178827 z. -/
def route802 : Chain :=
  ⟨⟨3837316591378, 4947802324992⟩, 39, [], 39⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3837316591378 4947802324992 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 203560 (mod 262144): B = 3842072932114 (mod 4947802324992), clock 39, endpoint 902520560 + 1162261467 z. -/
def route803 : Chain :=
  ⟨⟨3842072932114, 4947802324992⟩, 39, [], 39⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3842072932114 4947802324992 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 203601 (mod 262144): B = 3842846781202 (mod 4947802324992), clock 39, endpoint 8124321062 + 10460353203 z. -/
def route804 : Chain :=
  ⟨⟨3842846781202, 4947802324992⟩, 39, [], 39⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3842846781202 4947802324992 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 203637 (mod 262144): B = 3843526258450 (mod 4947802324992), clock 39, endpoint 2708585858 + 3486784401 z. -/
def route805 : Chain :=
  ⟨⟨3843526258450, 4947802324992⟩, 39, [], 39⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3843526258450 4947802324992 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 203928 (mod 262144): B = 3849018699538 (mod 4947802324992), clock 39, endpoint 73236324332 + 94143178827 z. -/
def route806 : Chain :=
  ⟨⟨3849018699538, 4947802324992⟩, 39, [], 39⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3849018699538 4947802324992 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 204729 (mod 262144): B = 3864137068306 (mod 4947802324992), clock 39, endpoint 24507995210 + 31381059609 z. -/
def route807 : Chain :=
  ⟨⟨3864137068306, 4947802324992⟩, 39, [], 39⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3864137068306 4947802324992 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 205013 (mod 262144): B = 3869497388818 (mod 4947802324992), clock 39, endpoint 8180664212 + 10460353203 z. -/
def route808 : Chain :=
  ⟨⟨3869497388818, 4947802324992⟩, 39, [], 39⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3869497388818 4947802324992 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 205124 (mod 262144): B = 3871592443666 (mod 4947802324992), clock 39, endpoint 8185093454 + 10460353203 z. -/
def route809 : Chain :=
  ⟨⟨3871592443666, 4947802324992⟩, 39, [], 39⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3871592443666 4947802324992 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 205199 (mod 262144): B = 3873008021266 (mod 4947802324992), clock 39, endpoint 8188086185 + 10460353203 z. -/
def route810 : Chain :=
  ⟨⟨3873008021266, 4947802324992⟩, 39, [], 39⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3873008021266 4947802324992 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 205420 (mod 262144): B = 3877179256594 (mod 4947802324992), clock 39, endpoint 8196904766 + 10460353203 z. -/
def route811 : Chain :=
  ⟨⟨3877179256594, 4947802324992⟩, 39, [], 39⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3877179256594 4947802324992 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 205853 (mod 262144): B = 3885351857938 (mod 4947802324992), clock 39, endpoint 24642548399 + 31381059609 z. -/
def route812 : Chain :=
  ⟨⟨3885351857938, 4947802324992⟩, 39, [], 39⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3885351857938 4947802324992 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 205867 (mod 262144): B = 3885616099090 (mod 4947802324992), clock 39, endpoint 8214741443 + 10460353203 z. -/
def route813 : Chain :=
  ⟨⟨3885616099090, 4947802324992⟩, 39, [], 39⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3885616099090 4947802324992 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 205916 (mod 262144): B = 3886540943122 (mod 4947802324992), clock 39, endpoint 24650090081 + 31381059609 z. -/
def route814 : Chain :=
  ⟨⟨3886540943122, 4947802324992⟩, 39, [], 39⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3886540943122 4947802324992 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 206112 (mod 262144): B = 3890240319250 (mod 4947802324992), clock 39, endpoint 24673553093 + 31381059609 z. -/
def route815 : Chain :=
  ⟨⟨3890240319250, 4947802324992⟩, 39, [], 39⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3890240319250 4947802324992 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 206149 (mod 262144): B = 3890938670866 (mod 4947802324992), clock 39, endpoint 24677982335 + 31381059609 z. -/
def route816 : Chain :=
  ⟨⟨3890938670866, 4947802324992⟩, 39, [], 39⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3890938670866 4947802324992 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 206240 (mod 262144): B = 3892656238354 (mod 4947802324992), clock 39, endpoint 74066627630 + 94143178827 z. -/
def route817 : Chain :=
  ⟨⟨3892656238354, 4947802324992⟩, 39, [], 39⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3892656238354 4947802324992 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 206781 (mod 262144): B = 3902867271442 (mod 4947802324992), clock 39, endpoint 24753638576 + 31381059609 z. -/
def route818 : Chain :=
  ⟨⟨3902867271442, 4947802324992⟩, 39, [], 39⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3902867271442 4947802324992 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 207384 (mod 262144): B = 3914248515346 (mod 4947802324992), clock 39, endpoint 2758424807 + 3486784401 z. -/
def route819 : Chain :=
  ⟨⟨3914248515346, 4947802324992⟩, 39, [], 39⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3914248515346 4947802324992 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 207453 (mod 262144): B = 3915550846738 (mod 4947802324992), clock 39, endpoint 24834083186 + 31381059609 z. -/
def route820 : Chain :=
  ⟨⟨3915550846738, 4947802324992⟩, 39, [], 39⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3915550846738 4947802324992 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 207649 (mod 262144): B = 3919250222866 (mod 4947802324992), clock 39, endpoint 8285848733 + 10460353203 z. -/
def route821 : Chain :=
  ⟨⟨3919250222866, 4947802324992⟩, 39, [], 39⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3919250222866 4947802324992 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 207840 (mod 262144): B = 3922855227154 (mod 4947802324992), clock 39, endpoint 74641231991 + 94143178827 z. -/
def route822 : Chain :=
  ⟨⟨3922855227154, 4947802324992⟩, 39, [], 39⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3922855227154 4947802324992 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 208045 (mod 262144): B = 3926724472594 (mod 4947802324992), clock 39, endpoint 24904951058 + 31381059609 z. -/
def route823 : Chain :=
  ⟨⟨3926724472594, 4947802324992⟩, 39, [], 39⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3926724472594 4947802324992 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 208053 (mod 262144): B = 3926875467538 (mod 4947802324992), clock 39, endpoint 8301969578 + 10460353203 z. -/
def route824 : Chain :=
  ⟨⟨3926875467538, 4947802324992⟩, 39, [], 39⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3926875467538 4947802324992 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 208071 (mod 262144): B = 3927215206162 (mod 4947802324992), clock 39, endpoint 24908063498 + 31381059609 z. -/
def route825 : Chain :=
  ⟨⟨3927215206162, 4947802324992⟩, 39, [], 39⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3927215206162 4947802324992 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 208156 (mod 262144): B = 3928819527442 (mod 4947802324992), clock 39, endpoint 24918238784 + 31381059609 z. -/
def route826 : Chain :=
  ⟨⟨3928819527442, 4947802324992⟩, 39, [], 39⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3928819527442 4947802324992 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 208157 (mod 262144): B = 3928838401810 (mod 4947802324992), clock 39, endpoint 24918358493 + 31381059609 z. -/
def route827 : Chain :=
  ⟨⟨3928838401810, 4947802324992⟩, 39, [], 39⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3928838401810 4947802324992 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 208244 (mod 262144): B = 3930480471826 (mod 4947802324992), clock 39, endpoint 8309591066 + 10460353203 z. -/
def route828 : Chain :=
  ⟨⟨3930480471826, 4947802324992⟩, 39, [], 39⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3930480471826 4947802324992 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 208257 (mod 262144): B = 3930725838610 (mod 4947802324992), clock 39, endpoint 8310109808 + 10460353203 z. -/
def route829 : Chain :=
  ⟨⟨3930725838610, 4947802324992⟩, 39, [], 39⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3930725838610 4947802324992 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 208261 (mod 262144): B = 3930801336082 (mod 4947802324992), clock 39, endpoint 24930808256 + 31381059609 z. -/
def route830 : Chain :=
  ⟨⟨3930801336082, 4947802324992⟩, 39, [], 39⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3930801336082 4947802324992 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 208465 (mod 262144): B = 3934651707154 (mod 4947802324992), clock 39, endpoint 2772803216 + 3486784401 z. -/
def route831 : Chain :=
  ⟨⟨3934651707154, 4947802324992⟩, 39, [], 39⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3934651707154 4947802324992 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 208613 (mod 262144): B = 3937445113618 (mod 4947802324992), clock 39, endpoint 2774771768 + 3486784401 z. -/
def route832 : Chain :=
  ⟨⟨3937445113618, 4947802324992⟩, 39, [], 39⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3937445113618 4947802324992 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 209020 (mod 262144): B = 3945126981394 (mod 4947802324992), clock 39, endpoint 2780185286 + 3486784401 z. -/
def route833 : Chain :=
  ⟨⟨3945126981394, 4947802324992⟩, 39, [], 39⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3945126981394 4947802324992 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 209432 (mod 262144): B = 3952903221010 (mod 4947802324992), clock 39, endpoint 8356995929 + 10460353203 z. -/
def route834 : Chain :=
  ⟨⟨3952903221010, 4947802324992⟩, 39, [], 39⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3952903221010 4947802324992 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 209841 (mod 262144): B = 3960622837522 (mod 4947802324992), clock 39, endpoint 8373316286 + 10460353203 z. -/
def route835 : Chain :=
  ⟨⟨3960622837522, 4947802324992⟩, 39, [], 39⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3960622837522 4947802324992 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 209952 (mod 262144): B = 3962717892370 (mod 4947802324992), clock 39, endpoint 8377745528 + 10460353203 z. -/
def route836 : Chain :=
  ⟨⟨3962717892370, 4947802324992⟩, 39, [], 39⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3962717892370 4947802324992 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 210109 (mod 262144): B = 3965681168146 (mod 4947802324992), clock 39, endpoint 75456092801 + 94143178827 z. -/
def route837 : Chain :=
  ⟨⟨3965681168146, 4947802324992⟩, 39, [], 39⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3965681168146 4947802324992 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 210236 (mod 262144): B = 3968078212882 (mod 4947802324992), clock 39, endpoint 8389078004 + 10460353203 z. -/
def route838 : Chain :=
  ⟨⟨3968078212882, 4947802324992⟩, 39, [], 39⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3968078212882 4947802324992 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 210237 (mod 262144): B = 3968097087250 (mod 4947802324992), clock 39, endpoint 25167353717 + 31381059609 z. -/
def route839 : Chain :=
  ⟨⟨3968097087250, 4947802324992⟩, 39, [], 39⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3968097087250 4947802324992 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 210652 (mod 262144): B = 3975929949970 (mod 4947802324992), clock 39, endpoint 8405677685 + 10460353203 z. -/
def route840 : Chain :=
  ⟨⟨3975929949970, 4947802324992⟩, 39, [], 39⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3975929949970 4947802324992 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 210957 (mod 262144): B = 3981686632210 (mod 4947802324992), clock 39, endpoint 8417848124 + 10460353203 z. -/
def route841 : Chain :=
  ⟨⟨3981686632210, 4947802324992⟩, 39, [], 39⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3981686632210 4947802324992 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 211120 (mod 262144): B = 3984763154194 (mod 4947802324992), clock 39, endpoint 2808117443 + 3486784401 z. -/
def route842 : Chain :=
  ⟨⟨3984763154194, 4947802324992⟩, 39, [], 39⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3984763154194 4947802324992 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 211296 (mod 262144): B = 3988085042962 (mod 4947802324992), clock 39, endpoint 75882377414 + 94143178827 z. -/
def route843 : Chain :=
  ⟨⟨3988085042962, 4947802324992⟩, 39, [], 39⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3988085042962 4947802324992 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 211387 (mod 262144): B = 3989802610450 (mod 4947802324992), clock 39, endpoint 25305019346 + 31381059609 z. -/
def route844 : Chain :=
  ⟨⟨3989802610450, 4947802324992⟩, 39, [], 39⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3989802610450 4947802324992 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 211397 (mod 262144): B = 3989991354130 (mod 4947802324992), clock 39, endpoint 75918649313 + 94143178827 z. -/
def route845 : Chain :=
  ⟨⟨3989991354130, 4947802324992⟩, 39, [], 39⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3989991354130 4947802324992 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 211508 (mod 262144): B = 3992086408978 (mod 4947802324992), clock 39, endpoint 2813278241 + 3486784401 z. -/
def route846 : Chain :=
  ⟨⟨3992086408978, 4947802324992⟩, 39, [], 39⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3992086408978 4947802324992 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 211613 (mod 262144): B = 3994068217618 (mod 4947802324992), clock 39, endpoint 25332073634 + 31381059609 z. -/
def route847 : Chain :=
  ⟨⟨3994068217618, 4947802324992⟩, 39, [], 39⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3994068217618 4947802324992 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 211797 (mod 262144): B = 3997541101330 (mod 4947802324992), clock 39, endpoint 25354100135 + 31381059609 z. -/
def route848 : Chain :=
  ⟨⟨3997541101330, 4947802324992⟩, 39, [], 39⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3997541101330 4947802324992 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 212067 (mod 262144): B = 4002637180690 (mod 4947802324992), clock 39, endpoint 8462140544 + 10460353203 z. -/
def route849 : Chain :=
  ⟨⟨4002637180690, 4947802324992⟩, 39, [], 39⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4002637180690 4947802324992 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 212257 (mod 262144): B = 4006223310610 (mod 4947802324992), clock 39, endpoint 2823240710 + 3486784401 z. -/
def route850 : Chain :=
  ⟨⟨4006223310610, 4947802324992⟩, 39, [], 39⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4006223310610 4947802324992 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 212261 (mod 262144): B = 4006298808082 (mod 4947802324992), clock 39, endpoint 76228935671 + 94143178827 z. -/
def route851 : Chain :=
  ⟨⟨4006298808082, 4947802324992⟩, 39, [], 39⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4006298808082 4947802324992 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 212331 (mod 262144): B = 4007620013842 (mod 4947802324992), clock 39, endpoint 2824224986 + 3486784401 z. -/
def route852 : Chain :=
  ⟨⟨4007620013842, 4947802324992⟩, 39, [], 39⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4007620013842 4947802324992 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 212429 (mod 262144): B = 4009469701906 (mod 4947802324992), clock 39, endpoint 25429756376 + 31381059609 z. -/
def route853 : Chain :=
  ⟨⟨4009469701906, 4947802324992⟩, 39, [], 39⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4009469701906 4947802324992 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 212460 (mod 262144): B = 4010054807314 (mod 4947802324992), clock 39, endpoint 25433467364 + 31381059609 z. -/
def route854 : Chain :=
  ⟨⟨4010054807314, 4947802324992⟩, 39, [], 39⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4010054807314 4947802324992 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 212609 (mod 262144): B = 4012867088146 (mod 4947802324992), clock 39, endpoint 2827922672 + 3486784401 z. -/
def route855 : Chain :=
  ⟨⟨4012867088146, 4947802324992⟩, 39, [], 39⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4012867088146 4947802324992 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 212613 (mod 262144): B = 4012942585618 (mod 4947802324992), clock 39, endpoint 8483927627 + 10460353203 z. -/
def route856 : Chain :=
  ⟨⟨4012942585618, 4947802324992⟩, 39, [], 39⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4012942585618 4947802324992 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 212995 (mod 262144): B = 4020152594194 (mod 4947802324992), clock 39, endpoint 944352290 + 1162261467 z. -/
def route857 : Chain :=
  ⟨⟨4020152594194, 4947802324992⟩, 39, [], 39⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4020152594194 4947802324992 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 213108 (mod 262144): B = 4022285397778 (mod 4947802324992), clock 39, endpoint 2834559884 + 3486784401 z. -/
def route858 : Chain :=
  ⟨⟨4022285397778, 4947802324992⟩, 39, [], 39⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4022285397778 4947802324992 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 213260 (mod 262144): B = 4025154301714 (mod 4947802324992), clock 39, endpoint 8509744919 + 10460353203 z. -/
def route859 : Chain :=
  ⟨⟨4025154301714, 4947802324992⟩, 39, [], 39⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4025154301714 4947802324992 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 213452 (mod 262144): B = 4028778180370 (mod 4947802324992), clock 39, endpoint 76656656792 + 94143178827 z. -/
def route860 : Chain :=
  ⟨⟨4028778180370, 4947802324992⟩, 39, [], 39⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4028778180370 4947802324992 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 213512 (mod 262144): B = 4029910642450 (mod 4947802324992), clock 39, endpoint 946644500 + 1162261467 z. -/
def route861 : Chain :=
  ⟨⟨4029910642450, 4947802324992⟩, 39, [], 39⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4029910642450 4947802324992 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 213608 (mod 262144): B = 4031722581778 (mod 4947802324992), clock 39, endpoint 2841210398 + 3486784401 z. -/
def route862 : Chain :=
  ⟨⟨4031722581778, 4947802324992⟩, 39, [], 39⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4031722581778 4947802324992 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 213801 (mod 262144): B = 4035365334802 (mod 4947802324992), clock 39, endpoint 25593997457 + 31381059609 z. -/
def route863 : Chain :=
  ⟨⟨4035365334802, 4947802324992⟩, 39, [], 39⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4035365334802 4947802324992 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 213861 (mod 262144): B = 4036497796882 (mod 4947802324992), clock 39, endpoint 691231860290 + 847288609443 z. -/
def route864 : Chain :=
  ⟨⟨4036497796882, 4947802324992⟩, 39, [], 39⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4036497796882 4947802324992 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 214245 (mod 262144): B = 4043745554194 (mod 4947802324992), clock 39, endpoint 25647148361 + 31381059609 z. -/
def route865 : Chain :=
  ⟨⟨4043745554194, 4947802324992⟩, 39, [], 39⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4043745554194 4947802324992 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 214320 (mod 262144): B = 4045161131794 (mod 4947802324992), clock 39, endpoint 2850680729 + 3486784401 z. -/
def route866 : Chain :=
  ⟨⟨4045161131794, 4947802324992⟩, 39, [], 39⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4045161131794 4947802324992 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 214869 (mod 262144): B = 4055523159826 (mod 4947802324992), clock 39, endpoint 25721846927 + 31381059609 z. -/
def route867 : Chain :=
  ⟨⟨4055523159826, 4947802324992⟩, 39, [], 39⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4055523159826 4947802324992 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 215300 (mod 262144): B = 4063658012434 (mod 4947802324992), clock 39, endpoint 2863715735 + 3486784401 z. -/
def route868 : Chain :=
  ⟨⟨4063658012434, 4947802324992⟩, 39, [], 39⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4063658012434 4947802324992 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 216257 (mod 262144): B = 4081720782610 (mod 4947802324992), clock 39, endpoint 8629334453 + 10460353203 z. -/
def route869 : Chain :=
  ⟨⟨4081720782610, 4947802324992⟩, 39, [], 39⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4081720782610 4947802324992 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 216280 (mod 262144): B = 4082154893074 (mod 4947802324992), clock 39, endpoint 25890756671 + 31381059609 z. -/
def route870 : Chain :=
  ⟨⟨4082154893074, 4947802324992⟩, 39, [], 39⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4082154893074 4947802324992 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 216329 (mod 262144): B = 4083079737106 (mod 4947802324992), clock 39, endpoint 25896622421 + 31381059609 z. -/
def route871 : Chain :=
  ⟨⟨4083079737106, 4947802324992⟩, 39, [], 39⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4083079737106 4947802324992 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 216573 (mod 262144): B = 4087685082898 (mod 4947802324992), clock 39, endpoint 77777494427 + 94143178827 z. -/
def route872 : Chain :=
  ⟨⟨4087685082898, 4947802324992⟩, 39, [], 39⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4087685082898 4947802324992 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 216808 (mod 262144): B = 4092120559378 (mod 4947802324992), clock 39, endpoint 2883773684 + 3486784401 z. -/
def route873 : Chain :=
  ⟨⟨4092120559378, 4947802324992⟩, 39, [], 39⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4092120559378 4947802324992 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 216919 (mod 262144): B = 4094215614226 (mod 4947802324992), clock 39, endpoint 2885250098 + 3486784401 z. -/
def route874 : Chain :=
  ⟨⟨4094215614226, 4947802324992⟩, 39, [], 39⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4094215614226 4947802324992 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 216925 (mod 262144): B = 4094328860434 (mod 4947802324992), clock 39, endpoint 25967969129 + 31381059609 z. -/
def route875 : Chain :=
  ⟨⟨4094328860434, 4947802324992⟩, 39, [], 39⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4094328860434 4947802324992 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 217109 (mod 262144): B = 4097801744146 (mod 4947802324992), clock 39, endpoint 25989995630 + 31381059609 z. -/
def route876 : Chain :=
  ⟨⟨4097801744146, 4947802324992⟩, 39, [], 39⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4097801744146 4947802324992 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 217220 (mod 262144): B = 4099896798994 (mod 4947802324992), clock 39, endpoint 26003283356 + 31381059609 z. -/
def route877 : Chain :=
  ⟨⟨4099896798994, 4947802324992⟩, 39, [], 39⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4099896798994 4947802324992 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 217804 (mod 262144): B = 4110919429906 (mod 4947802324992), clock 39, endpoint 26073193553 + 31381059609 z. -/
def route878 : Chain :=
  ⟨⟨4110919429906, 4947802324992⟩, 39, [], 39⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4110919429906 4947802324992 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 217973 (mod 262144): B = 4114109198098 (mod 4947802324992), clock 39, endpoint 2899269380 + 3486784401 z. -/
def route879 : Chain :=
  ⟨⟨4114109198098, 4947802324992⟩, 39, [], 39⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4114109198098 4947802324992 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 218444 (mod 262144): B = 4122999025426 (mod 4947802324992), clock 39, endpoint 26149807469 + 31381059609 z. -/
def route880 : Chain :=
  ⟨⟨4122999025426, 4947802324992⟩, 39, [], 39⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4122999025426 4947802324992 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 218768 (mod 262144): B = 4129114320658 (mod 4947802324992), clock 39, endpoint 26188593266 + 31381059609 z. -/
def route881 : Chain :=
  ⟨⟨4129114320658, 4947802324992⟩, 39, [], 39⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4129114320658 4947802324992 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 218868 (mod 262144): B = 4131001757458 (mod 4947802324992), clock 39, endpoint 8733521396 + 10460353203 z. -/
def route882 : Chain :=
  ⟨⟨4131001757458, 4947802324992⟩, 39, [], 39⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4131001757458 4947802324992 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 219036 (mod 262144): B = 4134172651282 (mod 4947802324992), clock 39, endpoint 26220675341 + 31381059609 z. -/
def route883 : Chain :=
  ⟨⟨4134172651282, 4947802324992⟩, 39, [], 39⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4134172651282 4947802324992 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 219124 (mod 262144): B = 4135833595666 (mod 4947802324992), clock 39, endpoint 8743736585 + 10460353203 z. -/
def route884 : Chain :=
  ⟨⟨4135833595666, 4947802324992⟩, 39, [], 39⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4135833595666 4947802324992 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 219272 (mod 262144): B = 4138627002130 (mod 4947802324992), clock 39, endpoint 8749642241 + 10460353203 z. -/
def route885 : Chain :=
  ⟨⟨4138627002130, 4947802324992⟩, 39, [], 39⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4138627002130 4947802324992 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 219296 (mod 262144): B = 4139079986962 (mod 4947802324992), clock 39, endpoint 2916866639 + 3486784401 z. -/
def route886 : Chain :=
  ⟨⟨4139079986962, 4947802324992⟩, 39, [], 39⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4139079986962 4947802324992 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 219401 (mod 262144): B = 4141061795602 (mod 4947802324992), clock 39, endpoint 26264369213 + 31381059609 z. -/
def route887 : Chain :=
  ⟨⟨4141061795602, 4947802324992⟩, 39, [], 39⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4141061795602 4947802324992 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 219573 (mod 262144): B = 4144308186898 (mod 4947802324992), clock 39, endpoint 2920551023 + 3486784401 z. -/
def route888 : Chain :=
  ⟨⟨4144308186898, 4947802324992⟩, 39, [], 39⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4144308186898 4947802324992 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 219820 (mod 262144): B = 4148970155794 (mod 4947802324992), clock 39, endpoint 26314527386 + 31381059609 z. -/
def route889 : Chain :=
  ⟨⟨4148970155794, 4947802324992⟩, 39, [], 39⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4148970155794 4947802324992 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 219864 (mod 262144): B = 4149800627986 (mod 4947802324992), clock 39, endpoint 8773264865 + 10460353203 z. -/
def route890 : Chain :=
  ⟨⟨4149800627986, 4947802324992⟩, 39, [], 39⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4149800627986 4947802324992 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 220572 (mod 262144): B = 4163163680530 (mod 4947802324992), clock 39, endpoint 2933838749 + 3486784401 z. -/
def route891 : Chain :=
  ⟨⟨4163163680530, 4947802324992⟩, 39, [], 39⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4163163680530 4947802324992 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 220792 (mod 262144): B = 4167316041490 (mod 4947802324992), clock 39, endpoint 978921659 + 1162261467 z. -/
def route892 : Chain :=
  ⟨⟨4167316041490, 4947802324992⟩, 39, [], 39⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4167316041490 4947802324992 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 220825 (mod 262144): B = 4167938895634 (mod 4947802324992), clock 39, endpoint 26434835174 + 31381059609 z. -/
def route893 : Chain :=
  ⟨⟨4167938895634, 4947802324992⟩, 39, [], 39⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4167938895634 4947802324992 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 220932 (mod 262144): B = 4169958453010 (mod 4947802324992), clock 39, endpoint 26447644064 + 31381059609 z. -/
def route894 : Chain :=
  ⟨⟨4169958453010, 4947802324992⟩, 39, [], 39⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4169958453010 4947802324992 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 220971 (mod 262144): B = 4170694553362 (mod 4947802324992), clock 39, endpoint 26452312724 + 31381059609 z. -/
def route895 : Chain :=
  ⟨⟨4170694553362, 4947802324992⟩, 39, [], 39⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4170694553362 4947802324992 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 221097 (mod 262144): B = 4173072723730 (mod 4947802324992), clock 39, endpoint 8822465363 + 10460353203 z. -/
def route896 : Chain :=
  ⟨⟨4173072723730, 4947802324992⟩, 39, [], 39⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4173072723730 4947802324992 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 221196 (mod 262144): B = 4174941286162 (mod 4947802324992), clock 39, endpoint 26479247303 + 31381059609 z. -/
def route897 : Chain :=
  ⟨⟨4174941286162, 4947802324992⟩, 39, [], 39⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4174941286162 4947802324992 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 221284 (mod 262144): B = 4176602230546 (mod 4947802324992), clock 39, endpoint 2943309080 + 3486784401 z. -/
def route898 : Chain :=
  ⟨⟨4176602230546, 4947802324992⟩, 39, [], 39⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4176602230546 4947802324992 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 221541 (mod 262144): B = 4181452943122 (mod 4947802324992), clock 39, endpoint 8840182331 + 10460353203 z. -/
def route899 : Chain :=
  ⟨⟨4181452943122, 4947802324992⟩, 39, [], 39⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4181452943122 4947802324992 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 221649 (mod 262144): B = 4183491374866 (mod 4947802324992), clock 39, endpoint 8844491864 + 10460353203 z. -/
def route900 : Chain :=
  ⟨⟨4183491374866, 4947802324992⟩, 39, [], 39⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4183491374866 4947802324992 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 221728 (mod 262144): B = 4184982449938 (mod 4947802324992), clock 39, endpoint 2949214736 + 3486784401 z. -/
def route901 : Chain :=
  ⟨⟨4184982449938, 4947802324992⟩, 39, [], 39⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4184982449938 4947802324992 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 221760 (mod 262144): B = 4185586429714 (mod 4947802324992), clock 39, endpoint 8848921106 + 10460353203 z. -/
def route902 : Chain :=
  ⟨⟨4185586429714, 4947802324992⟩, 39, [], 39⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4185586429714 4947802324992 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 221965 (mod 262144): B = 4189455675154 (mod 4947802324992), clock 39, endpoint 26571303710 + 31381059609 z. -/
def route903 : Chain :=
  ⟨⟨4189455675154, 4947802324992⟩, 39, [], 39⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4189455675154 4947802324992 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 222236 (mod 262144): B = 4194570628882 (mod 4947802324992), clock 39, endpoint 239433704237 + 282429536481 z. -/
def route904 : Chain :=
  ⟨⟨4194570628882, 4947802324992⟩, 39, [], 39⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4194570628882 4947802324992 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 222793 (mod 262144): B = 4205083651858 (mod 4947802324992), clock 39, endpoint 26670422963 + 31381059609 z. -/
def route905 : Chain :=
  ⟨⟨4205083651858, 4947802324992⟩, 39, [], 39⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4205083651858 4947802324992 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 223013 (mod 262144): B = 4209236012818 (mod 4947802324992), clock 39, endpoint 26696758997 + 31381059609 z. -/
def route906 : Chain :=
  ⟨⟨4209236012818, 4947802324992⟩, 39, [], 39⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4209236012818 4947802324992 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 223067 (mod 262144): B = 4210255228690 (mod 4947802324992), clock 39, endpoint 8901074432 + 10460353203 z. -/
def route907 : Chain :=
  ⟨⟨4210255228690, 4947802324992⟩, 39, [], 39⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4210255228690 4947802324992 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 223915 (mod 262144): B = 4226260692754 (mod 4947802324992), clock 39, endpoint 8934912245 + 10460353203 z. -/
def route908 : Chain :=
  ⟨⟨4226260692754, 4947802324992⟩, 39, [], 39⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4226260692754 4947802324992 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 224216 (mod 262144): B = 4231941877522 (mod 4947802324992), clock 39, endpoint 2982307691 + 3486784401 z. -/
def route909 : Chain :=
  ⟨⟨4231941877522, 4947802324992⟩, 39, [], 39⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4231941877522 4947802324992 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 225357 (mod 262144): B = 4253477531410 (mod 4947802324992), clock 39, endpoint 26977357460 + 31381059609 z. -/
def route910 : Chain :=
  ⟨⟨4253477531410, 4947802324992⟩, 39, [], 39⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4253477531410 4947802324992 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 225539 (mod 262144): B = 4256912666386 (mod 4947802324992), clock 39, endpoint 2999904950 + 3486784401 z. -/
def route911 : Chain :=
  ⟨⟨4256912666386, 4947802324992⟩, 39, [], 39⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4256912666386 4947802324992 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 225797 (mod 262144): B = 4261782253330 (mod 4947802324992), clock 39, endpoint 27030029528 + 31381059609 z. -/
def route912 : Chain :=
  ⟨⟨4261782253330, 4947802324992⟩, 39, [], 39⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4261782253330 4947802324992 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 225944 (mod 262144): B = 4264556785426 (mod 4947802324992), clock 39, endpoint 1001763956 + 1162261467 z. -/
def route913 : Chain :=
  ⟨⟨4264556785426, 4947802324992⟩, 39, [], 39⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4264556785426 4947802324992 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 226036 (mod 262144): B = 4266293227282 (mod 4947802324992), clock 39, endpoint 9019546679 + 10460353203 z. -/
def route914 : Chain :=
  ⟨⟨4266293227282, 4947802324992⟩, 39, [], 39⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4266293227282 4947802324992 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 226371 (mod 262144): B = 4272616140562 (mod 4947802324992), clock 39, endpoint 3010971404 + 3486784401 z. -/
def route915 : Chain :=
  ⟨⟨4272616140562, 4947802324992⟩, 39, [], 39⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4272616140562 4947802324992 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 226469 (mod 262144): B = 4274465828626 (mod 4947802324992), clock 39, endpoint 27110474138 + 31381059609 z. -/
def route916 : Chain :=
  ⟨⟨4274465828626, 4947802324992⟩, 39, [], 39⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4274465828626 4947802324992 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 226704 (mod 262144): B = 4278901305106 (mod 4947802324992), clock 39, endpoint 3015400646 + 3486784401 z. -/
def route917 : Chain :=
  ⟨⟨4278901305106, 4947802324992⟩, 39, [], 39⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4278901305106 4947802324992 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 226760 (mod 262144): B = 4279958269714 (mod 4947802324992), clock 39, endpoint 3016145504 + 3486784401 z. -/
def route918 : Chain :=
  ⟨⟨4279958269714, 4947802324992⟩, 39, [], 39⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4279958269714 4947802324992 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 226893 (mod 262144): B = 4282468560658 (mod 4947802324992), clock 39, endpoint 9053743619 + 10460353203 z. -/
def route919 : Chain :=
  ⟨⟨4282468560658, 4947802324992⟩, 39, [], 39⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4282468560658 4947802324992 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 227361 (mod 262144): B = 4291301764882 (mod 4947802324992), clock 39, endpoint 3024139421 + 3486784401 z. -/
def route920 : Chain :=
  ⟨⟨4291301764882, 4947802324992⟩, 39, [], 39⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4291301764882 4947802324992 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 227895 (mod 262144): B = 4301380677394 (mod 4947802324992), clock 39, endpoint 9093726506 + 10460353203 z. -/
def route921 : Chain :=
  ⟨⟨4301380677394, 4947802324992⟩, 39, [], 39⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4301380677394 4947802324992 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 227932 (mod 262144): B = 4302079029010 (mod 4947802324992), clock 39, endpoint 9095202920 + 10460353203 z. -/
def route922 : Chain :=
  ⟨⟨4302079029010, 4947802324992⟩, 39, [], 39⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4302079029010 4947802324992 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 228119 (mod 262144): B = 4305608535826 (mod 4947802324992), clock 39, endpoint 3034221599 + 3486784401 z. -/
def route923 : Chain :=
  ⟨⟨4305608535826, 4947802324992⟩, 39, [], 39⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4305608535826 4947802324992 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 228188 (mod 262144): B = 4306910867218 (mod 4947802324992), clock 39, endpoint 9105418109 + 10460353203 z. -/
def route924 : Chain :=
  ⟨⟨4306910867218, 4947802324992⟩, 39, [], 39⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4306910867218 4947802324992 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 228365 (mod 262144): B = 4310251630354 (mod 4947802324992), clock 39, endpoint 27337442861 + 31381059609 z. -/
def route925 : Chain :=
  ⟨⟨4310251630354, 4947802324992⟩, 39, [], 39⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4310251630354 4947802324992 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 228440 (mod 262144): B = 4311667207954 (mod 4947802324992), clock 39, endpoint 1012830410 + 1162261467 z. -/
def route926 : Chain :=
  ⟨⟨4311667207954, 4947802324992⟩, 39, [], 39⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4311667207954 4947802324992 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 228661 (mod 262144): B = 4315838443282 (mod 4947802324992), clock 39, endpoint 27372876797 + 31381059609 z. -/
def route927 : Chain :=
  ⟨⟨4315838443282, 4947802324992⟩, 39, [], 39⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4315838443282 4947802324992 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 228773 (mod 262144): B = 4317952372498 (mod 4947802324992), clock 39, endpoint 27386284232 + 31381059609 z. -/
def route928 : Chain :=
  ⟨⟨4317952372498, 4947802324992⟩, 39, [], 39⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4317952372498 4947802324992 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 228780 (mod 262144): B = 4318084493074 (mod 4947802324992), clock 39, endpoint 9129040733 + 10460353203 z. -/
def route929 : Chain :=
  ⟨⟨4318084493074, 4947802324992⟩, 39, [], 39⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4318084493074 4947802324992 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 228789 (mod 262144): B = 4318254362386 (mod 4947802324992), clock 39, endpoint 82164598742 + 94143178827 z. -/
def route930 : Chain :=
  ⟨⟨4318254362386, 4947802324992⟩, 39, [], 39⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4318254362386 4947802324992 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 228988 (mod 262144): B = 4322010361618 (mod 4947802324992), clock 39, endpoint 27412021721 + 31381059609 z. -/
def route931 : Chain :=
  ⟨⟨4322010361618, 4947802324992⟩, 39, [], 39⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4322010361618 4947802324992 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 229080 (mod 262144): B = 4323746803474 (mod 4947802324992), clock 39, endpoint 9141011657 + 10460353203 z. -/
def route932 : Chain :=
  ⟨⟨4323746803474, 4947802324992⟩, 39, [], 39⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4323746803474 4947802324992 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 229996 (mod 262144): B = 4341035724562 (mod 4947802324992), clock 39, endpoint 27532688636 + 31381059609 z. -/
def route933 : Chain :=
  ⟨⟨4341035724562, 4947802324992⟩, 39, [], 39⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4341035724562 4947802324992 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 230037 (mod 262144): B = 4341809573650 (mod 4947802324992), clock 39, endpoint 27537596714 + 31381059609 z. -/
def route934 : Chain :=
  ⟨⟨4341809573650, 4947802324992⟩, 39, [], 39⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4341809573650 4947802324992 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 230161 (mod 262144): B = 4344149995282 (mod 4947802324992), clock 39, endpoint 9184146887 + 10460353203 z. -/
def route935 : Chain :=
  ⟨⟨4344149995282, 4947802324992⟩, 39, [], 39⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4344149995282 4947802324992 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 230343 (mod 262144): B = 4347585130258 (mod 4947802324992), clock 39, endpoint 9191409248 + 10460353203 z. -/
def route936 : Chain :=
  ⟨⟨4347585130258, 4947802324992⟩, 39, [], 39⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4347585130258 4947802324992 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 230813 (mod 262144): B = 4356456083218 (mod 4947802324992), clock 39, endpoint 82891473257 + 94143178827 z. -/
def route937 : Chain :=
  ⟨⟨4356456083218, 4947802324992⟩, 39, [], 39⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4356456083218 4947802324992 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 231189 (mod 262144): B = 4363552845586 (mod 4947802324992), clock 39, endpoint 249079515851 + 282429536481 z. -/
def route938 : Chain :=
  ⟨⟨4363552845586, 4947802324992⟩, 39, [], 39⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4363552845586 4947802324992 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 231573 (mod 262144): B = 4370800602898 (mod 4947802324992), clock 39, endpoint 9240490037 + 10460353203 z. -/
def route939 : Chain :=
  ⟨⟨4370800602898, 4947802324992⟩, 39, [], 39⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4370800602898 4947802324992 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 231869 (mod 262144): B = 4376387415826 (mod 4947802324992), clock 39, endpoint 9252301349 + 10460353203 z. -/
def route940 : Chain :=
  ⟨⟨4376387415826, 4947802324992⟩, 39, [], 39⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4376387415826 4947802324992 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 231908 (mod 262144): B = 4377123516178 (mod 4947802324992), clock 39, endpoint 1028206397 + 1162261467 z. -/
def route941 : Chain :=
  ⟨⟨4377123516178, 4947802324992⟩, 39, [], 39⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4377123516178 4947802324992 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 232396 (mod 262144): B = 4386334207762 (mod 4947802324992), clock 39, endpoint 83459972450 + 94143178827 z. -/
def route942 : Chain :=
  ⟨⟨4386334207762, 4947802324992⟩, 39, [], 39⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4386334207762 4947802324992 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 232628 (mod 262144): B = 4390713061138 (mod 4947802324992), clock 39, endpoint 9282587789 + 10460353203 z. -/
def route943 : Chain :=
  ⟨⟨4390713061138, 4947802324992⟩, 39, [], 39⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4390713061138 4947802324992 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 232988 (mod 262144): B = 4397507833618 (mod 4947802324992), clock 39, endpoint 83672576066 + 94143178827 z. -/
def route944 : Chain :=
  ⟨⟨4397507833618, 4947802324992⟩, 39, [], 39⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4397507833618 4947802324992 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 233169 (mod 262144): B = 4400924094226 (mod 4947802324992), clock 39, endpoint 3101391785 + 3486784401 z. -/
def route945 : Chain :=
  ⟨⟨4400924094226, 4947802324992⟩, 39, [], 39⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4400924094226 4947802324992 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 233240 (mod 262144): B = 4402264174354 (mod 4947802324992), clock 39, endpoint 1034112053 + 1162261467 z. -/
def route946 : Chain :=
  ⟨⟨4402264174354, 4947802324992⟩, 39, [], 39⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4402264174354 4947802324992 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 233336 (mod 262144): B = 4404076113682 (mod 4947802324992), clock 39, endpoint 3103613057 + 3486784401 z. -/
def route947 : Chain :=
  ⟨⟨4404076113682, 4947802324992⟩, 39, [], 39⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4404076113682 4947802324992 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 233341 (mod 262144): B = 4404170485522 (mod 4947802324992), clock 39, endpoint 27933116051 + 31381059609 z. -/
def route948 : Chain :=
  ⟨⟨4404170485522, 4947802324992⟩, 39, [], 39⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4404170485522 4947802324992 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 233901 (mod 262144): B = 4414740131602 (mod 4947802324992), clock 39, endpoint 28000153226 + 31381059609 z. -/
def route949 : Chain :=
  ⟨⟨4414740131602, 4947802324992⟩, 39, [], 39⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4414740131602 4947802324992 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 234243 (mod 262144): B = 4421195165458 (mod 4947802324992), clock 39, endpoint 3115677089 + 3486784401 z. -/
def route950 : Chain :=
  ⟨⟨4421195165458, 4947802324992⟩, 39, [], 39⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4421195165458 4947802324992 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 234417 (mod 262144): B = 4424479305490 (mod 4947802324992), clock 39, endpoint 28061923196 + 31381059609 z. -/
def route951 : Chain :=
  ⟨⟨4424479305490, 4947802324992⟩, 39, [], 39⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4424479305490 4947802324992 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 234492 (mod 262144): B = 4425894883090 (mod 4947802324992), clock 39, endpoint 3118989044 + 3486784401 z. -/
def route952 : Chain :=
  ⟨⟨4425894883090, 4947802324992⟩, 39, [], 39⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4425894883090 4947802324992 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 234528 (mod 262144): B = 4426574360338 (mod 4947802324992), clock 39, endpoint 28075210922 + 31381059609 z. -/
def route953 : Chain :=
  ⟨⟨4426574360338, 4947802324992⟩, 39, [], 39⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4426574360338 4947802324992 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 234700 (mod 262144): B = 4429820751634 (mod 4947802324992), clock 39, endpoint 84287402732 + 94143178827 z. -/
def route954 : Chain :=
  ⟨⟨4429820751634, 4947802324992⟩, 39, [], 39⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4429820751634 4947802324992 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 235056 (mod 262144): B = 4436540026642 (mod 4947802324992), clock 39, endpoint 3126490823 + 3486784401 z. -/
def route955 : Chain :=
  ⟨⟨4436540026642, 4947802324992⟩, 39, [], 39⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4436540026642 4947802324992 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 235100 (mod 262144): B = 4437370498834 (mod 4947802324992), clock 39, endpoint 9381228203 + 10460353203 z. -/
def route956 : Chain :=
  ⟨⟨4437370498834, 4947802324992⟩, 39, [], 39⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4437370498834 4947802324992 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 235720 (mod 262144): B = 4449072606994 (mod 4947802324992), clock 39, endpoint 1045107569 + 1162261467 z. -/
def route957 : Chain :=
  ⟨⟨4449072606994, 4947802324992⟩, 39, [], 39⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4449072606994 4947802324992 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 235783 (mod 262144): B = 4450261692178 (mod 4947802324992), clock 39, endpoint 28225446020 + 31381059609 z. -/
def route958 : Chain :=
  ⟨⟨4450261692178, 4947802324992⟩, 39, [], 39⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4450261692178 4947802324992 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 235824 (mod 262144): B = 4451035541266 (mod 4947802324992), clock 39, endpoint 3136706012 + 3486784401 z. -/
def route959 : Chain :=
  ⟨⟨4451035541266, 4947802324992⟩, 39, [], 39⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4451035541266 4947802324992 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 236291 (mod 262144): B = 4459849871122 (mod 4947802324992), clock 39, endpoint 9428752775 + 10460353203 z. -/
def route960 : Chain :=
  ⟨⟨4459849871122, 4947802324992⟩, 39, [], 39⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4459849871122 4947802324992 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 236765 (mod 262144): B = 4468796321554 (mod 4947802324992), clock 39, endpoint 85029001487 + 94143178827 z. -/
def route961 : Chain :=
  ⟨⟨4468796321554, 4947802324992⟩, 39, [], 39⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4468796321554 4947802324992 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 236980 (mod 262144): B = 4472854310674 (mod 4947802324992), clock 39, endpoint 3152081999 + 3486784401 z. -/
def route962 : Chain :=
  ⟨⟨4472854310674, 4947802324992⟩, 39, [], 39⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4472854310674 4947802324992 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 237169 (mod 262144): B = 4476421566226 (mod 4947802324992), clock 39, endpoint 28391363030 + 31381059609 z. -/
def route963 : Chain :=
  ⟨⟨4476421566226, 4947802324992⟩, 39, [], 39⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4476421566226 4947802324992 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 237511 (mod 262144): B = 4482876600082 (mod 4947802324992), clock 39, endpoint 9477434531 + 10460353203 z. -/
def route964 : Chain :=
  ⟨⟨4482876600082, 4947802324992⟩, 39, [], 39⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4482876600082 4947802324992 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 237544 (mod 262144): B = 4483499454226 (mod 4947802324992), clock 39, endpoint 3159583778 + 3486784401 z. -/
def route965 : Chain :=
  ⟨⟨4483499454226, 4947802324992⟩, 39, [], 39⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4483499454226 4947802324992 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 237812 (mod 262144): B = 4488557784850 (mod 4947802324992), clock 39, endpoint 3163148453 + 3486784401 z. -/
def route966 : Chain :=
  ⟨⟨4488557784850, 4947802324992⟩, 39, [], 39⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4488557784850 4947802324992 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 237941 (mod 262144): B = 4490992578322 (mod 4947802324992), clock 39, endpoint 28483778567 + 31381059609 z. -/
def route967 : Chain :=
  ⟨⟨4490992578322, 4947802324992⟩, 39, [], 39⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4490992578322 4947802324992 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 238140 (mod 262144): B = 4494748577554 (mod 4947802324992), clock 39, endpoint 9502533569 + 10460353203 z. -/
def route968 : Chain :=
  ⟨⟨4494748577554, 4947802324992⟩, 39, [], 39⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4494748577554 4947802324992 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 238145 (mod 262144): B = 4494842949394 (mod 4947802324992), clock 39, endpoint 3167577695 + 3486784401 z. -/
def route969 : Chain :=
  ⟨⟨4494842949394, 4947802324992⟩, 39, [], 39⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4494842949394 4947802324992 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 238312 (mod 262144): B = 4497994968850 (mod 4947802324992), clock 39, endpoint 3169798967 + 3486784401 z. -/
def route970 : Chain :=
  ⟨⟨4497994968850, 4947802324992⟩, 39, [], 39⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4497994968850 4947802324992 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 239101 (mod 262144): B = 4512886845202 (mod 4947802324992), clock 39, endpoint 28622641286 + 31381059609 z. -/
def route971 : Chain :=
  ⟨⟨4512886845202, 4947802324992⟩, 39, [], 39⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4512886845202 4947802324992 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 239472 (mod 262144): B = 4519889235730 (mod 4947802324992), clock 39, endpoint 9555684473 + 10460353203 z. -/
def route972 : Chain :=
  ⟨⟨4519889235730, 4947802324992⟩, 39, [], 39⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4519889235730 4947802324992 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 239769 (mod 262144): B = 4525494923026 (mod 4947802324992), clock 39, endpoint 28702607060 + 31381059609 z. -/
def route973 : Chain :=
  ⟨⟨4525494923026, 4947802324992⟩, 39, [], 39⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4525494923026 4947802324992 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 239888 (mod 262144): B = 4527740972818 (mod 4947802324992), clock 39, endpoint 9572284154 + 10460353203 z. -/
def route974 : Chain :=
  ⟨⟨4527740972818, 4947802324992⟩, 39, [], 39⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4527740972818 4947802324992 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 240748 (mod 262144): B = 4543972929298 (mod 4947802324992), clock 39, endpoint 9606600803 + 10460353203 z. -/
def route975 : Chain :=
  ⟨⟨4543972929298, 4947802324992⟩, 39, [], 39⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4543972929298 4947802324992 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 241417 (mod 262144): B = 4556599881490 (mod 4947802324992), clock 39, endpoint 9633295964 + 10460353203 z. -/
def route976 : Chain :=
  ⟨⟨4556599881490, 4947802324992⟩, 39, [], 39⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4556599881490 4947802324992 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 241673 (mod 262144): B = 4561431719698 (mod 4947802324992), clock 39, endpoint 9643511153 + 10460353203 z. -/
def route977 : Chain :=
  ⟨⟨4561431719698, 4947802324992⟩, 39, [], 39⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4561431719698 4947802324992 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 241941 (mod 262144): B = 4566490050322 (mod 4947802324992), clock 39, endpoint 86887846604 + 94143178827 z. -/
def route978 : Chain :=
  ⟨⟨4566490050322, 4947802324992⟩, 39, [], 39⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4566490050322 4947802324992 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 241960 (mod 262144): B = 4566848663314 (mod 4947802324992), clock 39, endpoint 9654963338 + 10460353203 z. -/
def route979 : Chain :=
  ⟨⟨4566848663314, 4947802324992⟩, 39, [], 39⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4566848663314 4947802324992 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 241972 (mod 262144): B = 4567075155730 (mod 4947802324992), clock 39, endpoint 9655442174 + 10460353203 z. -/
def route980 : Chain :=
  ⟨⟨4567075155730, 4947802324992⟩, 39, [], 39⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4567075155730 4947802324992 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 242109 (mod 262144): B = 4569660944146 (mod 4947802324992), clock 39, endpoint 28982726687 + 31381059609 z. -/
def route981 : Chain :=
  ⟨⟨4569660944146, 4947802324992⟩, 39, [], 39⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4569660944146 4947802324992 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 242140 (mod 262144): B = 4570246049554 (mod 4947802324992), clock 39, endpoint 28986437675 + 31381059609 z. -/
def route982 : Chain :=
  ⟨⟨4570246049554, 4947802324992⟩, 39, [], 39⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4570246049554 4947802324992 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 242841 (mod 262144): B = 4583476981522 (mod 4947802324992), clock 39, endpoint 29070353852 + 31381059609 z. -/
def route983 : Chain :=
  ⟨⟨4583476981522, 4947802324992⟩, 39, [], 39⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4583476981522 4947802324992 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 243288 (mod 262144): B = 4591913824018 (mod 4947802324992), clock 39, endpoint 3235984877 + 3486784401 z. -/
def route984 : Chain :=
  ⟨⟨4591913824018, 4947802324992⟩, 39, [], 39⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4591913824018 4947802324992 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 243445 (mod 262144): B = 4594877099794 (mod 4947802324992), clock 39, endpoint 3238073138 + 3486784401 z. -/
def route985 : Chain :=
  ⟨⟨4594877099794, 4947802324992⟩, 39, [], 39⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4594877099794 4947802324992 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 243472 (mod 262144): B = 4595386707730 (mod 4947802324992), clock 39, endpoint 29145890387 + 31381059609 z. -/
def route986 : Chain :=
  ⟨⟨4595386707730, 4947802324992⟩, 39, [], 39⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4595386707730 4947802324992 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 243609 (mod 262144): B = 4597972496146 (mod 4947802324992), clock 39, endpoint 9720763517 + 10460353203 z. -/
def route987 : Chain :=
  ⟨⟨4597972496146, 4947802324992⟩, 39, [], 39⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4597972496146 4947802324992 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 243636 (mod 262144): B = 4598482104082 (mod 4947802324992), clock 39, endpoint 1080204545 + 1162261467 z. -/
def route988 : Chain :=
  ⟨⟨4598482104082, 4947802324992⟩, 39, [], 39⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4598482104082 4947802324992 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 245095 (mod 262144): B = 4626019806994 (mod 4947802324992), clock 39, endpoint 9780059495 + 10460353203 z. -/
def route989 : Chain :=
  ⟨⟨4626019806994, 4947802324992⟩, 39, [], 39⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4626019806994 4947802324992 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 246020 (mod 262144): B = 4643478597394 (mod 4947802324992), clock 39, endpoint 9816969845 + 10460353203 z. -/
def route990 : Chain :=
  ⟨⟨4643478597394, 4947802324992⟩, 39, [], 39⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4643478597394 4947802324992 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 246245 (mod 262144): B = 4647725330194 (mod 4947802324992), clock 39, endpoint 9825948038 + 10460353203 z. -/
def route991 : Chain :=
  ⟨⟨4647725330194, 4947802324992⟩, 39, [], 39⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4647725330194 4947802324992 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 246353 (mod 262144): B = 4649763761938 (mod 4947802324992), clock 39, endpoint 9830257571 + 10460353203 z. -/
def route992 : Chain :=
  ⟨⟨4649763761938, 4947802324992⟩, 39, [], 39⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4649763761938 4947802324992 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 246561 (mod 262144): B = 4653689630482 (mod 4947802324992), clock 39, endpoint 29515672235 + 31381059609 z. -/
def route993 : Chain :=
  ⟨⟨4653689630482, 4947802324992⟩, 39, [], 39⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4653689630482 4947802324992 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 246580 (mod 262144): B = 4654048243474 (mod 4947802324992), clock 39, endpoint 3279771857 + 3486784401 z. -/
def route994 : Chain :=
  ⟨⟨4654048243474, 4947802324992⟩, 39, [], 39⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4654048243474 4947802324992 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 246723 (mod 262144): B = 4656747278098 (mod 4947802324992), clock 39, endpoint 9845021711 + 10460353203 z. -/
def route995 : Chain :=
  ⟨⟨4656747278098, 4947802324992⟩, 39, [], 39⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4656747278098 4947802324992 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 246749 (mod 262144): B = 4657238011666 (mod 4947802324992), clock 39, endpoint 88614532712 + 94143178827 z. -/
def route996 : Chain :=
  ⟨⟨4657238011666, 4947802324992⟩, 39, [], 39⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4657238011666 4947802324992 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 247028 (mod 262144): B = 4662503960338 (mod 4947802324992), clock 39, endpoint 88714729352 + 94143178827 z. -/
def route997 : Chain :=
  ⟨⟨4662503960338, 4947802324992⟩, 39, [], 39⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4662503960338 4947802324992 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 247169 (mod 262144): B = 4665165246226 (mod 4947802324992), clock 39, endpoint 1095868721 + 1162261467 z. -/
def route998 : Chain :=
  ⟨⟨4665165246226, 4947802324992⟩, 39, [], 39⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4665165246226 4947802324992 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 247805 (mod 262144): B = 4677169344274 (mod 4947802324992), clock 39, endpoint 9888196844 + 10460353203 z. -/
def route999 : Chain :=
  ⟨⟨4677169344274, 4947802324992⟩, 39, [], 39⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4677169344274 4947802324992 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 248201 (mod 262144): B = 4684643594002 (mod 4947802324992), clock 39, endpoint 29711995391 + 31381059609 z. -/
def route1000 : Chain :=
  ⟨⟨4684643594002, 4947802324992⟩, 39, [], 39⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4684643594002 4947802324992 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 248264 (mod 262144): B = 4685832679186 (mod 4947802324992), clock 39, endpoint 3302170787 + 3486784401 z. -/
def route1001 : Chain :=
  ⟨⟨4685832679186, 4947802324992⟩, 39, [], 39⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4685832679186 4947802324992 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 248289 (mod 262144): B = 4686304538386 (mod 4947802324992), clock 39, endpoint 9907509935 + 10460353203 z. -/
def route1002 : Chain :=
  ⟨⟨4686304538386, 4947802324992⟩, 39, [], 39⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4686304538386 4947802324992 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 248344 (mod 262144): B = 4687342628626 (mod 4947802324992), clock 39, endpoint 1101078290 + 1162261467 z. -/
def route1003 : Chain :=
  ⟨⟨4687342628626, 4947802324992⟩, 39, [], 39⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4687342628626 4947802324992 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 248475 (mod 262144): B = 4689815170834 (mod 4947802324992), clock 39, endpoint 9914931908 + 10460353203 z. -/
def route1004 : Chain :=
  ⟨⟨4689815170834, 4947802324992⟩, 39, [], 39⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4689815170834 4947802324992 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 248585 (mod 262144): B = 4691891351314 (mod 4947802324992), clock 39, endpoint 9919321247 + 10460353203 z. -/
def route1005 : Chain :=
  ⟨⟨4691891351314, 4947802324992⟩, 39, [], 39⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4691891351314 4947802324992 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 248587 (mod 262144): B = 4691929100050 (mod 4947802324992), clock 39, endpoint 3306467018 + 3486784401 z. -/
def route1006 : Chain :=
  ⟨⟨4691929100050, 4947802324992⟩, 39, [], 39⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4691929100050 4947802324992 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 248809 (mod 262144): B = 4696119209746 (mod 4947802324992), clock 39, endpoint 3309419846 + 3486784401 z. -/
def route1007 : Chain :=
  ⟨⟨4696119209746, 4947802324992⟩, 39, [], 39⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4696119209746 4947802324992 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 248981 (mod 262144): B = 4699365601042 (mod 4947802324992), clock 39, endpoint 29805368600 + 31381059609 z. -/
def route1008 : Chain :=
  ⟨⟨4699365601042, 4947802324992⟩, 39, [], 39⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4699365601042 4947802324992 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 249068 (mod 262144): B = 4701007671058 (mod 4947802324992), clock 39, endpoint 3312864812 + 3486784401 z. -/
def route1009 : Chain :=
  ⟨⟨4701007671058, 4947802324992⟩, 39, [], 39⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4701007671058 4947802324992 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 249500 (mod 262144): B = 4709161398034 (mod 4947802324992), clock 39, endpoint 29867497697 + 31381059609 z. -/
def route1010 : Chain :=
  ⟨⟨4709161398034, 4947802324992⟩, 39, [], 39⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4709161398034 4947802324992 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 249811 (mod 262144): B = 4715031326482 (mod 4947802324992), clock 39, endpoint 3322747475 + 3486784401 z. -/
def route1011 : Chain :=
  ⟨⟨4715031326482, 4947802324992⟩, 39, [], 39⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4715031326482 4947802324992 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 250147 (mod 262144): B = 4721373114130 (mod 4947802324992), clock 39, endpoint 1109072207 + 1162261467 z. -/
def route1012 : Chain :=
  ⟨⟨4721373114130, 4947802324992⟩, 39, [], 39⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4721373114130 4947802324992 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 250243 (mod 262144): B = 4723185053458 (mod 4947802324992), clock 39, endpoint 3328493519 + 3486784401 z. -/
def route1013 : Chain :=
  ⟨⟨4723185053458, 4947802324992⟩, 39, [], 39⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4723185053458 4947802324992 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 250244 (mod 262144): B = 4723203927826 (mod 4947802324992), clock 39, endpoint 29956561373 + 31381059609 z. -/
def route1014 : Chain :=
  ⟨⟨4723203927826, 4947802324992⟩, 39, [], 39⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4723203927826 4947802324992 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 250612 (mod 262144): B = 4730149695250 (mod 4947802324992), clock 39, endpoint 30000614375 + 31381059609 z. -/
def route1015 : Chain :=
  ⟨⟨4730149695250, 4947802324992⟩, 39, [], 39⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4730149695250 4947802324992 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 250913 (mod 262144): B = 4735830880018 (mod 4947802324992), clock 39, endpoint 10012215620 + 10460353203 z. -/
def route1016 : Chain :=
  ⟨⟨4735830880018, 4947802324992⟩, 39, [], 39⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4735830880018 4947802324992 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 250996 (mod 262144): B = 4737397452562 (mod 4947802324992), clock 39, endpoint 10015527575 + 10460353203 z. -/
def route1017 : Chain :=
  ⟨⟨4737397452562, 4947802324992⟩, 39, [], 39⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4737397452562 4947802324992 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 251093 (mod 262144): B = 4739228266258 (mod 4947802324992), clock 39, endpoint 30058194521 + 31381059609 z. -/
def route1018 : Chain :=
  ⟨⟨4739228266258, 4947802324992⟩, 39, [], 39⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4739228266258 4947802324992 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 251273 (mod 262144): B = 4742625652498 (mod 4947802324992), clock 39, endpoint 30079742183 + 31381059609 z. -/
def route1019 : Chain :=
  ⟨⟨4742625652498, 4947802324992⟩, 39, [], 39⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4742625652498 4947802324992 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 251329 (mod 262144): B = 4743682617106 (mod 4947802324992), clock 39, endpoint 10028815301 + 10460353203 z. -/
def route1020 : Chain :=
  ⟨⟨4743682617106, 4947802324992⟩, 39, [], 39⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4743682617106 4947802324992 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 251912 (mod 262144): B = 4754686373650 (mod 4947802324992), clock 39, endpoint 10052078798 + 10460353203 z. -/
def route1021 : Chain :=
  ⟨⟨4754686373650, 4947802324992⟩, 39, [], 39⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4754686373650 4947802324992 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 252485 (mod 262144): B = 4765501386514 (mod 4947802324992), clock 39, endpoint 10074943262 + 10460353203 z. -/
def route1022 : Chain :=
  ⟨⟨4765501386514, 4947802324992⟩, 39, [], 39⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4765501386514 4947802324992 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 252932 (mod 262144): B = 4773938229010 (mod 4947802324992), clock 39, endpoint 10092779939 + 10460353203 z. -/
def route1023 : Chain :=
  ⟨⟨4773938229010, 4947802324992⟩, 39, [], 39⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4773938229010 4947802324992 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 252969 (mod 262144): B = 4774636580626 (mod 4947802324992), clock 39, endpoint 10094256353 + 10460353203 z. -/
def route1024 : Chain :=
  ⟨⟨4774636580626, 4947802324992⟩, 39, [], 39⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4774636580626 4947802324992 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 253225 (mod 262144): B = 4779468418834 (mod 4947802324992), clock 39, endpoint 10104471542 + 10460353203 z. -/
def route1025 : Chain :=
  ⟨⟨4779468418834, 4947802324992⟩, 39, [], 39⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4779468418834 4947802324992 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 253228 (mod 262144): B = 4779525041938 (mod 4947802324992), clock 39, endpoint 10104591251 + 10460353203 z. -/
def route1026 : Chain :=
  ⟨⟨4779525041938, 4947802324992⟩, 39, [], 39⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4779525041938 4947802324992 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 253484 (mod 262144): B = 4784356880146 (mod 4947802324992), clock 39, endpoint 10114806440 + 10460353203 z. -/
def route1027 : Chain :=
  ⟨⟨4784356880146, 4947802324992⟩, 39, [], 39⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4784356880146 4947802324992 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 253772 (mod 262144): B = 4789792698130 (mod 4947802324992), clock 39, endpoint 30378895580 + 31381059609 z. -/
def route1028 : Chain :=
  ⟨⟨4789792698130, 4947802324992⟩, 39, [], 39⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4789792698130 4947802324992 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 253920 (mod 262144): B = 4792586104594 (mod 4947802324992), clock 39, endpoint 30396612548 + 31381059609 z. -/
def route1029 : Chain :=
  ⟨⟨4792586104594, 4947802324992⟩, 39, [], 39⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4792586104594 4947802324992 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 254233 (mod 262144): B = 4798493781778 (mod 4947802324992), clock 39, endpoint 10144693847 + 10460353203 z. -/
def route1030 : Chain :=
  ⟨⟨4798493781778, 4947802324992⟩, 39, [], 39⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4798493781778 4947802324992 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 254396 (mod 262144): B = 4801570303762 (mod 4947802324992), clock 39, endpoint 3383732684 + 3486784401 z. -/
def route1031 : Chain :=
  ⟨⟨4801570303762, 4947802324992⟩, 39, [], 39⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4801570303762 4947802324992 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 254784 (mod 262144): B = 4808893558546 (mod 4947802324992), clock 39, endpoint 3388893482 + 3486784401 z. -/
def route1032 : Chain :=
  ⟨⟨4808893558546, 4947802324992⟩, 39, [], 39⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4808893558546 4947802324992 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 255037 (mod 262144): B = 4813668773650 (mod 4947802324992), clock 39, endpoint 30530327771 + 31381059609 z. -/
def route1033 : Chain :=
  ⟨⟨4813668773650, 4947802324992⟩, 39, [], 39⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4813668773650 4947802324992 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 255457 (mod 262144): B = 4821596008210 (mod 4947802324992), clock 39, endpoint 10193535218 + 10460353203 z. -/
def route1034 : Chain :=
  ⟨⟨4821596008210, 4947802324992⟩, 39, [], 39⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4821596008210 4947802324992 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 255939 (mod 262144): B = 4830693453586 (mod 4947802324992), clock 39, endpoint 10212768503 + 10460353203 z. -/
def route1035 : Chain :=
  ⟨⟨4830693453586, 4947802324992⟩, 39, [], 39⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4830693453586 4947802324992 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 256069 (mod 262144): B = 4833147121426 (mod 4947802324992), clock 39, endpoint 30653867711 + 31381059609 z. -/
def route1036 : Chain :=
  ⟨⟨4833147121426, 4947802324992⟩, 39, [], 39⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4833147121426 4947802324992 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 256416 (mod 262144): B = 4839696527122 (mod 4947802324992), clock 39, endpoint 10231802273 + 10460353203 z. -/
def route1037 : Chain :=
  ⟨⟨4839696527122, 4947802324992⟩, 39, [], 39⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4839696527122 4947802324992 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 256573 (mod 262144): B = 4842659802898 (mod 4947802324992), clock 39, endpoint 10238067056 + 10460353203 z. -/
def route1038 : Chain :=
  ⟨⟨4842659802898, 4947802324992⟩, 39, [], 39⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4842659802898 4947802324992 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 256708 (mod 262144): B = 4845207842578 (mod 4947802324992), clock 39, endpoint 3414484658 + 3486784401 z. -/
def route1039 : Chain :=
  ⟨⟨4845207842578, 4947802324992⟩, 39, [], 39⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4845207842578 4947802324992 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 256892 (mod 262144): B = 4848680726290 (mod 4947802324992), clock 39, endpoint 276771495746 + 282429536481 z. -/
def route1040 : Chain :=
  ⟨⟨4848680726290, 4947802324992⟩, 39, [], 39⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4848680726290 4947802324992 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 256939 (mod 262144): B = 4849567821586 (mod 4947802324992), clock 39, endpoint 3417557195 + 3486784401 z. -/
def route1041 : Chain :=
  ⟨⟨4849567821586, 4947802324992⟩, 39, [], 39⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4849567821586 4947802324992 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 257229 (mod 262144): B = 4855041388306 (mod 4947802324992), clock 39, endpoint 30792730430 + 31381059609 z. -/
def route1042 : Chain :=
  ⟨⟨4855041388306, 4947802324992⟩, 39, [], 39⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4855041388306 4947802324992 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 257665 (mod 262144): B = 4863270612754 (mod 4947802324992), clock 39, endpoint 10281641222 + 10460353203 z. -/
def route1043 : Chain :=
  ⟨⟨4863270612754, 4947802324992⟩, 39, [], 39⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4863270612754 4947802324992 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 257760 (mod 262144): B = 4865063677714 (mod 4947802324992), clock 39, endpoint 10285432013 + 10460353203 z. -/
def route1044 : Chain :=
  ⟨⟨4865063677714, 4947802324992⟩, 39, [], 39⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4865063677714 4947802324992 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 257797 (mod 262144): B = 4865762029330 (mod 4947802324992), clock 39, endpoint 10286908427 + 10460353203 z. -/
def route1045 : Chain :=
  ⟨⟨4865762029330, 4947802324992⟩, 39, [], 39⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4865762029330 4947802324992 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 258021 (mod 262144): B = 4869989887762 (mod 4947802324992), clock 39, endpoint 3431948906 + 3486784401 z. -/
def route1046 : Chain :=
  ⟨⟨4869989887762, 4947802324992⟩, 39, [], 39⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4869989887762 4947802324992 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 258044 (mod 262144): B = 4870423998226 (mod 4947802324992), clock 39, endpoint 10296764489 + 10460353203 z. -/
def route1047 : Chain :=
  ⟨⟨4870423998226, 4947802324992⟩, 39, [], 39⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4870423998226 4947802324992 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 258045 (mod 262144): B = 4870442872594 (mod 4947802324992), clock 39, endpoint 30890413172 + 31381059609 z. -/
def route1048 : Chain :=
  ⟨⟨4870442872594, 4947802324992⟩, 39, [], 39⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4870442872594 4947802324992 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 258460 (mod 262144): B = 4878275735314 (mod 4947802324992), clock 39, endpoint 10313364170 + 10460353203 z. -/
def route1049 : Chain :=
  ⟨⟨4878275735314, 4947802324992⟩, 39, [], 39⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4878275735314 4947802324992 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 259271 (mod 262144): B = 4893582847762 (mod 4947802324992), clock 39, endpoint 31037176703 + 31381059609 z. -/
def route1050 : Chain :=
  ⟨⟨4893582847762, 4947802324992⟩, 39, [], 39⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4893582847762 4947802324992 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 259421 (mod 262144): B = 4896414002962 (mod 4947802324992), clock 39, endpoint 31055133089 + 31381059609 z. -/
def route1051 : Chain :=
  ⟨⟨4896414002962, 4947802324992⟩, 39, [], 39⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4896414002962 4947802324992 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 259545 (mod 262144): B = 4898754424594 (mod 4947802324992), clock 39, endpoint 10356659012 + 10460353203 z. -/
def route1052 : Chain :=
  ⟨⟨4898754424594, 4947802324992⟩, 39, [], 39⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4898754424594 4947802324992 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 259676 (mod 262144): B = 4901226966802 (mod 4947802324992), clock 39, endpoint 31085658947 + 31381059609 z. -/
def route1053 : Chain :=
  ⟨⟨4901226966802, 4947802324992⟩, 39, [], 39⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4901226966802 4947802324992 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 259716 (mod 262144): B = 4901981941522 (mod 4947802324992), clock 39, endpoint 31090447316 + 31381059609 z. -/
def route1054 : Chain :=
  ⟨⟨4901981941522, 4947802324992⟩, 39, [], 39⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4901981941522 4947802324992 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 259737 (mod 262144): B = 4902378303250 (mod 4947802324992), clock 39, endpoint 93278883629 + 94143178827 z. -/
def route1055 : Chain :=
  ⟨⟨4902378303250, 4947802324992⟩, 39, [], 39⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4902378303250 4947802324992 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 259767 (mod 262144): B = 4902944534290 (mod 4947802324992), clock 39, endpoint 10365517496 + 10460353203 z. -/
def route1056 : Chain :=
  ⟨⟨4902944534290, 4947802324992⟩, 39, [], 39⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4902944534290 4947802324992 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 259773 (mod 262144): B = 4903057780498 (mod 4947802324992), clock 39, endpoint 93291812228 + 94143178827 z. -/
def route1057 : Chain :=
  ⟨⟨4903057780498, 4947802324992⟩, 39, [], 39⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4903057780498 4947802324992 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 259884 (mod 262144): B = 4905152835346 (mod 4947802324992), clock 39, endpoint 93331675406 + 94143178827 z. -/
def route1058 : Chain :=
  ⟨⟨4905152835346, 4947802324992⟩, 39, [], 39⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4905152835346 4947802324992 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 260099 (mod 262144): B = 4909210824466 (mod 4947802324992), clock 39, endpoint 1153196147 + 1162261467 z. -/
def route1059 : Chain :=
  ⟨⟨4909210824466, 4947802324992⟩, 39, [], 39⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4909210824466 4947802324992 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 260137 (mod 262144): B = 4909928050450 (mod 4947802324992), clock 39, endpoint 10380281636 + 10460353203 z. -/
def route1060 : Chain :=
  ⟨⟨4909928050450, 4947802324992⟩, 39, [], 39⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4909928050450 4947802324992 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 260393 (mod 262144): B = 4914759888658 (mod 4947802324992), clock 39, endpoint 10390496825 + 10460353203 z. -/
def route1061 : Chain :=
  ⟨⟨4914759888658, 4947802324992⟩, 39, [], 39⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4914759888658 4947802324992 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 260532 (mod 262144): B = 4917383425810 (mod 4947802324992), clock 39, endpoint 10396043354 + 10460353203 z. -/
def route1062 : Chain :=
  ⟨⟨4917383425810, 4947802324992⟩, 39, [], 39⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4917383425810 4947802324992 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 260684 (mod 262144): B = 4920252329746 (mod 4947802324992), clock 39, endpoint 280856932760 + 282429536481 z. -/
def route1063 : Chain :=
  ⟨⟨4920252329746, 4947802324992⟩, 39, [], 39⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4920252329746 4947802324992 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 261027 (mod 262144): B = 4926726237970 (mod 4947802324992), clock 39, endpoint 3471931793 + 3486784401 z. -/
def route1064 : Chain :=
  ⟨⟨4926726237970, 4947802324992⟩, 39, [], 39⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4926726237970 4947802324992 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 261249 (mod 262144): B = 4930916347666 (mod 4947802324992), clock 39, endpoint 3474884621 + 3486784401 z. -/
def route1065 : Chain :=
  ⟨⟨4930916347666, 4947802324992⟩, 39, [], 39⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4930916347666 4947802324992 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 261588 (mod 262144): B = 4937314758418 (mod 4947802324992), clock 39, endpoint 1159797890 + 1162261467 z. -/
def route1066 : Chain :=
  ⟨⟨4937314758418, 4947802324992⟩, 39, [], 39⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4937314758418 4947802324992 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 261684 (mod 262144): B = 4939126697746 (mod 4947802324992), clock 39, endpoint 3480670568 + 3486784401 z. -/
def route1067 : Chain :=
  ⟨⟨4939126697746, 4947802324992⟩, 39, [], 39⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4939126697746 4947802324992 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 261975 (mod 262144): B = 4944619138834 (mod 4947802324992), clock 39, endpoint 10453623500 + 10460353203 z. -/
def route1068 : Chain :=
  ⟨⟨4944619138834, 4947802324992⟩, 39, [], 39⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4944619138834 4947802324992 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 261996 (mod 262144): B = 4945015500562 (mod 4947802324992), clock 39, endpoint 10454461463 + 10460353203 z. -/
def route1069 : Chain :=
  ⟨⟨4945015500562, 4947802324992⟩, 39, [], 39⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4945015500562 4947802324992 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 262032 (mod 262144): B = 4945694977810 (mod 4947802324992), clock 39, endpoint 1161766442 + 1162261467 z. -/
def route1070 : Chain :=
  ⟨⟨4945694977810, 4947802324992⟩, 39, [], 39⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4945694977810 4947802324992 :=
  path (face J) hinv route1070 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow15Depth18
