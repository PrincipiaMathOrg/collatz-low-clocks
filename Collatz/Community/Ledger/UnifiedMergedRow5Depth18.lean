import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,5) depth 18: 1231 merged classes

Row (2,5) is `B = 11026 + 18432 n` (mali's V J map n-70e7a5cbda).
Depth <= 16 merged classes were formalized separately
(UnifiedMergedRow5, UnifiedMergedRow5Deep, UnifiedMergedRow5Depth13,
UnifiedMergedRow5Depth14, UnifiedMergedRow5Depth15,
UnifiedMergedRow5Depth16, UnifiedMergedRow5Depth18); these are the
minimal equal-clock merged classes at depth 18, excluding largest
subclasses:
n = 121, 400, 608, 1516, 1585, 2548, 2995, 3348, 3564, 3672, 4057, 4081, 4111, 4393, 4404, 4433, 4997, 5357, 5486, 5824, 5870, 5960, 6166, 6433, 6488, 6716, 6927, 7189, 7226, 7459, 7550, 7584, 7587, 7862, 7972, 7979, 8072, 8247, 8692, 8876, 8905, 9081, 9084, 9096, 9491, 9544, 9672, 9861, 9908, 9961, 10116, 10124, 10295, 10336, 10497, 11184, 11480, 12051, 12164, 12384, 12510, 12617, 12636, 13445, 13536, 13557, 13659, 13964, 14006, 14009, 14190, 15048, 15100, 15222, 15393, 15436, 15443, 15912, 16328, 16342, 16609, 16632, 16684, 16792, 17027, 17201, 17360, 17854, 17916, 18573, 18668, 18820, 19070, 19496, 19693, 20024, 20084, 20190, 20969, 21265, 21697, 21998, 22096, 22455, 22601, 22892, 23028, 23276, 23287, 23492, 23620, 23809, 24288, 25148, 25441, 25838, 26641, 26952, 27096, 27312, 27340, 27483, 27488, 27900, 27925, 28049, 28342, 28558, 29432, 29449, 29638, 29857, 30012, 30038, 30329, 30485, 30531, 30704, 30708, 30840, 30865, 30974, 31194, 31480, 31497, 31560, 31597, 31824, 31836, 31989, 32851, 33785, 33790, 33872, 33980, 34033, 35171, 35782, 35913, 36022, 36593, 36796, 37306, 37368, 37425, 37720, 37773, 37928, 38152, 38561, 39184, 39392, 39740, 39917, 39964, 40264, 40540, 40760, 40873, 40887, 41096, 41788, 41964, 42348, 42420, 42473, 42961, 43234, 43413, 43486, 43737, 43944, 44241, 44321, 44380, 44881, 45408, 45679, 45800, 45901, 45976, 46163, 46369, 46401, 46426, 46477, 46682, 46921, 46992, 47734, 47825, 48224, 48353, 48713, 48976, 49036, 49142, 49217, 49353, 49628, 49881, 50036, 50317, 50392, 50744, 50959, 50996, 51326, 51329, 51401, 51496, 51582, 51791, 51949, 52120, 52457, 52801, 52856, 53200, 53253, 53500, 53584, 53865, 53880, 53892, 54216, 54328, 54456, 54566, 55010, 55097, 55132, 55565, 55584, 55742, 56264, 56268, 56591, 56873, 56877, 56887, 56892, 57058, 57214, 57263, 57710, 58208, 58229, 58289, 58974, 59112, 59201, 59589, 59832, 59889, 59926, 60036, 60265, 60422, 60440, 60788, 60845, 60910, 60945, 60985, 61016, 61057, 61069, 61112, 61126, 61172, 61393, 61716, 61830, 62700, 63105, 63341, 63733, 64172, 64803, 64911, 65316, 65697, 65769, 66102, 66220, 66224, 66449, 66456, 66633, 66782, 66958, 67012, 67063, 67629, 67672, 67676, 67767, 67784, 68028, 68276, 68862, 69089, 69101, 69486, 69492, 69673, 69763, 70661, 70692, 70732, 71233, 71534, 71736, 72100, 72272, 72629, 72656, 72780, 72876, 73102, 73156, 73572, 73590, 73593, 73613, 74136, 74174, 74233, 74236, 74292, 74372, 74812, 75001, 75245, 75350, 75637, 75641, 76054, 76089, 76281, 76344, 76632, 76777, 76796, 77137, 77300, 77512, 77628, 77822, 78193, 78380, 78569, 78697, 78937, 79073, 79279, 79393, 79436, 79560, 79561, 79716, 79793, 79936, 80173, 80697, 80975, 81058, 81140, 81182, 82213, 82281, 82532, 82614, 82657, 82785, 82936, 82990, 83170, 83808, 83973, 84108, 84131, 84236, 84469, 84524, 84953, 85048, 85153, 85880, 86182, 87119, 87132, 87185, 87208, 87294, 87492, 87612, 87745, 87828, 88145, 88161, 88335, 88521, 88712, 88949, 88958, 89025, 89441, 89455, 89574, 89581, 89905, 89929, 90057, 90140, 90254, 90609, 91096, 91324, 92609, 93008, 93069, 93574, 93589, 93745, 93857, 93972, 94052, 94260, 94388, 94453, 94480, 94905, 95518, 95724, 95734, 95836, 95905, 95982, 96077, 96489, 96528, 96667, 97017, 97095, 97246, 97261, 97393, 97512, 97646, 97813, 97884, 97937, 97980, 98037, 98284, 98945, 99000, 99396, 99507, 99692, 99702, 99800, 99881, 100065, 100372, 100532, 101048, 101296, 101455, 101773, 102185, 102188, 103151, 103184, 103469, 103561, 103656, 103821, 104200, 104326, 104441, 104497, 104544, 104673, 104996, 105480, 105560, 105587, 105694, 105846, 106177, 106338, 106628, 106940, 107104, 107608, 107716, 107948, 108006, 108008, 108168, 108331, 108502, 108686, 108688, 109064, 109135, 109233, 109619, 109649, 109961, 110204, 110481, 110513, 110553, 110913, 111041, 111143, 111729, 111945, 112407, 112568, 112969, 113012, 113212, 113377, 113960, 114092, 114097, 114508, 114832, 114963, 114966, 115113, 115400, 115445, 116212, 116318, 116915, 117057, 117182, 117416, 118326, 118377, 118583, 118824, 119369, 119409, 119464, 119633, 119721, 119748, 119785, 119871, 119939, 120053, 120215, 120425, 120505, 120652, 120847, 121041, 121140, 121371, 121526, 121709, 121992, 122255, 122296, 122366, 122632, 122925, 123353, 123652, 124344, 124440, 124720, 124727, 124788, 125370, 125401, 126032, 126042, 126308, 126313, 126564, 126836, 126936, 126993, 127329, 127396, 127441, 127496, 127628, 127665, 127725, 128053, 128428, 128592, 128644, 128757, 129317, 129377, 129737, 129990, 130000, 130227, 130302, 131140, 131667, 131973, 132496, 132867, 132945, 133039, 133305, 133397, 133496, 133730, 133772, 133864, 133882, 133948, 133958, 134590, 134988, 135353, 135646, 135868, 136489, 136508, 136900, 137201, 137916, 138197, 138256, 138281, 138529, 138728, 138756, 139215, 139502, 139900, 140056, 140222, 140512, 140632, 140742, 140897, 141801, 142312, 142316, 142326, 142391, 142497, 142629, 142825, 143044, 143345, 143763, 143801, 143853, 143953, 144124, 144260, 144400, 144424, 144476, 145201, 145646, 145745, 145873, 146392, 146460, 146703, 146988, 147110, 147249, 147326, 147592, 147693, 147710, 148108, 148218, 148324, 148392, 148424, 148463, 148521, 148984, 149167, 149225, 149281, 149384, 149457, 149909, 150038, 150242, 150247, 150264, 150413, 150625, 151068, 151284, 151720, 152129, 152397, 152433, 152673, 152948, 152952, 153134, 153209, 153286, 153848, 154617, 154745, 154884, 155096, 155102, 155265, 155432, 155727, 155841, 156049, 156067, 156580, 156692, 157005, 157041, 157144, 157224, 157380, 157768, 157825, 157864, 157972, 158262, 158691, 158736, 158862, 159108, 159176, 159223, 159272, 159512, 159593, 159982, 160012, 160184, 160684, 162211, 162724, 162837, 162910, 163621, 163665, 164404, 164532, 164718, 165060, 165512, 166188, 166776, 166978, 167244, 167310, 167416, 167556, 167699, 168332, 168679, 168847, 169545, 169751, 169846, 170208, 170500, 170620, 170888, 170940, 171044, 171720, 172280, 172296, 172624, 172634, 172815, 172852, 173438, 173462, 173538, 173809, 174280, 174316, 174432, 174521, 174892, 175124, 175130, 175157, 176259, 176547, 176582, 176930, 176987, 177033, 177060, 177215, 177296, 177427, 177729, 178062, 178732, 178959, 179077, 179104, 179121, 179475, 179582, 179708, 180137, 180206, 180269, 180364, 180474, 181238, 181269, 181615, 181687, 182120, 182700, 182765, 183720, 184084, 184259, 184268, 184740, 185193, 185553, 185954, 185982, 186133, 186961, 187191, 187208, 187236, 187601, 187828, 188014, 188079, 188513, 189094, 189260, 189484, 189508, 190492, 190529, 190644, 190992, 190993, 191439, 191612, 191756, 191937, 192238, 192241, 192376, 192389, 192577, 192657, 193142, 193208, 193489, 193796, 193941, 194168, 194241, 194425, 194639, 194804, 195107, 195524, 195604, 195854, 195861, 195958, 196009, 196038, 196233, 196429, 196496, 196837, 197262, 197516, 197552, 197909, 197990, 198009, 198316, 198440, 199187, 199217, 199372, 199401, 199528, 199678, 199768, 200928, 200948, 201969, 202028, 202441, 202537, 202552, 203660, 203736, 203836, 203960, 204017, 204577, 204624, 204876, 204924, 205192, 205200, 205640, 205822, 206172, 206391, 206449, 206609, 207393, 207526, 207924, 208392, 208803, 208937, 208977, 209040, 209148, 209390, 209502, 209993, 210001, 210016, 210296, 210398, 210520, 210696, 211209, 211337, 211348, 211513, 211652, 211977, 212109, 212316, 212385, 212446, 212450, 212827, 212840, 213008, 213013, 213164, 213902, 214068, 214307, 214472, 215081, 215095, 215284, 215315, 215439, 215492, 215500, 215534, 215672, 215729, 216401, 216504, 216856, 216964, 217080, 217381, 217457, 217481, 217537, 217837, 217913, 217965, 217996, 218253, 218669, 218935, 219064, 219359, 219568, 219724, 219792, 220020, 220291, 221381, 221484, 221537, 221609, 221612, 221920, 222097, 222174, 222232, 222370, 223151, 223640, 223861, 224124, 224492, 224813, 224990, 225676, 225772, 225790, 225890, 226065, 226769, 226926, 227070, 227321, 227580, 227785, 227860, 227930, 228001, 228116, 228172, 228404, 228624, 228868, 229687, 229870, 229980, 229996, 230009, 230076, 230139, 230188, 230334, 230337, 230357, 230789, 230819, 230881, 230933, 231116, 231363, 231375, 231992, 232236, 232283, 232289, 232336, 232385, 232444, 232713, 233315, 233329, 233358, 233481, 233748, 233749, 233969, 233992, 234387, 234406, 234676, 234710, 235044, 235232, 235508, 235917, 236345, 236840, 236933, 237384, 237550, 237733, 237929, 238248, 238273, 238329, 238625, 239209, 239363, 239420, 239456, 239849, 239990, 240091, 240186, 240308, 240529, 240822, 240828, 241090, 241285, 241369, 242172, 242231, 242249, 242302, 242402, 242615, 242793, 242959, 243316, 243472, 243582, 243733, 244185, 244220, 244358, 244833, 245372, 245622, 246261, 246291, 246294, 246575, 246792, 247393, 247540, 247769, 248200, 248232, 248414, 248420, 248840, 249196, 249315, 249976, 250124, 250147, 250157, 250424, 250564, 250660, 251297, 251792, 251920, 252369, 252743, 252821, 253154, 253176, 253257, 253382, 253385, 253553, 253728, 253873, 253932, 253942, 254115, 254137, 254169, 254174, 254351, 254412, 254432, 254564, 254728, 254800, 255121, 255233, 255366, 255480, 256080, 256121, 256124, 256140, 256361, 256536, 256878, 257169, 257721, 257796, 257888, 258120, 258929, 259256, 259324, 259761, 260304, 260318, 260321, 260496, 260660, 260721, 260734, 260737, 260840, 261235, 261357, 261510, 261681, 261687, 261858, 261921 (mod 262144).
Arms `B` and `9B-1` meet at equal clock 29, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 1231/262144 of row parameter,
pairwise disjoint, disjoint from depth <= 17 classes and from mali's
largest paid row-5 class `n = 29 (mod 32)`; the 27 further depth-18
minimal classes n = 16061, 21021, 35389, 71197, 84125, 107325, 109949, 113469, 127517, 127805, 135517, 146365, 160061, 165565, 171549, 182077, 182621, 184573, 190621, 200573, 201405, 205373, 220861, 220989, 230429, 243933, 248573 (mod 262144) are largest subclasses and were
excluded. Ternary overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow5Depth18
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 121 (mod 262144): B = 2241298 (mod 4831838208), clock 29, endpoint 539129 + 1162261467 z. -/
def route0 : Chain :=
  ⟨⟨2241298, 4831838208⟩, 29, [], 29⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2241298 4831838208 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 400 (mod 262144): B = 7383826 (mod 4831838208), clock 29, endpoint 65783 + 43046721 z. -/
def route1 : Chain :=
  ⟨⟨7383826, 4831838208⟩, 29, [], 29⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7383826 4831838208 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 608 (mod 262144): B = 11217682 (mod 4831838208), clock 29, endpoint 899444 + 387420489 z. -/
def route2 : Chain :=
  ⟨⟨11217682, 4831838208⟩, 29, [], 29⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11217682 4831838208 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 1516 (mod 262144): B = 27953938 (mod 4831838208), clock 29, endpoint 2241371 + 387420489 z. -/
def route3 : Chain :=
  ⟨⟨27953938, 4831838208⟩, 29, [], 29⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27953938 4831838208 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 1585 (mod 262144): B = 29225746 (mod 4831838208), clock 29, endpoint 260372 + 43046721 z. -/
def route4 : Chain :=
  ⟨⟨29225746, 4831838208⟩, 29, [], 29⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29225746 4831838208 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 2548 (mod 262144): B = 46975762 (mod 4831838208), clock 29, endpoint 1255520 + 129140163 z. -/
def route5 : Chain :=
  ⟨⟨46975762, 4831838208⟩, 29, [], 29⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46975762 4831838208 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 2995 (mod 262144): B = 55214866 (mod 4831838208), clock 29, endpoint 4427171 + 387420489 z. -/
def route6 : Chain :=
  ⟨⟨55214866, 4831838208⟩, 29, [], 29⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55214866 4831838208 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 3348 (mod 262144): B = 61721362 (mod 4831838208), clock 29, endpoint 549875 + 43046721 z. -/
def route7 : Chain :=
  ⟨⟨61721362, 4831838208⟩, 29, [], 29⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61721362 4831838208 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 3564 (mod 262144): B = 65702674 (mod 4831838208), clock 29, endpoint 585344 + 43046721 z. -/
def route8 : Chain :=
  ⟨⟨65702674, 4831838208⟩, 29, [], 29⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65702674 4831838208 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 3672 (mod 262144): B = 67693330 (mod 4831838208), clock 29, endpoint 1809236 + 129140163 z. -/
def route9 : Chain :=
  ⟨⟨67693330, 4831838208⟩, 29, [], 29⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67693330 4831838208 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 4057 (mod 262144): B = 74789650 (mod 4831838208), clock 29, endpoint 5996693 + 387420489 z. -/
def route10 : Chain :=
  ⟨⟨74789650, 4831838208⟩, 29, [], 29⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74789650 4831838208 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 4081 (mod 262144): B = 75232018 (mod 4831838208), clock 29, endpoint 6032162 + 387420489 z. -/
def route11 : Chain :=
  ⟨⟨75232018, 4831838208⟩, 29, [], 29⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75232018 4831838208 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 4111 (mod 262144): B = 75784978 (mod 4831838208), clock 29, endpoint 225056 + 14348907 z. -/
def route12 : Chain :=
  ⟨⟨75784978, 4831838208⟩, 29, [], 29⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75784978 4831838208 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 4393 (mod 262144): B = 80982802 (mod 4831838208), clock 29, endpoint 175318121 + 10460353203 z. -/
def route13 : Chain :=
  ⟨⟨80982802, 4831838208⟩, 29, [], 29⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80982802 4831838208 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 4404 (mod 262144): B = 81185554 (mod 4831838208), clock 29, endpoint 241094 + 14348907 z. -/
def route14 : Chain :=
  ⟨⟨81185554, 4831838208⟩, 29, [], 29⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81185554 4831838208 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 4433 (mod 262144): B = 81720082 (mod 4831838208), clock 29, endpoint 6552380 + 387420489 z. -/
def route15 : Chain :=
  ⟨⟨81720082, 4831838208⟩, 29, [], 29⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81720082 4831838208 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 4997 (mod 262144): B = 92115730 (mod 4831838208), clock 29, endpoint 22157732 + 1162261467 z. -/
def route16 : Chain :=
  ⟨⟨92115730, 4831838208⟩, 29, [], 29⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 92115730 4831838208 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 5357 (mod 262144): B = 98751250 (mod 4831838208), clock 29, endpoint 293258 + 14348907 z. -/
def route17 : Chain :=
  ⟨⟨98751250, 4831838208⟩, 29, [], 29⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98751250 4831838208 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 5486 (mod 262144): B = 101128978 (mod 4831838208), clock 29, endpoint 900956 + 43046721 z. -/
def route18 : Chain :=
  ⟨⟨101128978, 4831838208⟩, 29, [], 29⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101128978 4831838208 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 5824 (mod 262144): B = 107358994 (mod 4831838208), clock 29, endpoint 956459 + 43046721 z. -/
def route19 : Chain :=
  ⟨⟨107358994, 4831838208⟩, 29, [], 29⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107358994 4831838208 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 5870 (mod 262144): B = 108206866 (mod 4831838208), clock 29, endpoint 321338 + 14348907 z. -/
def route20 : Chain :=
  ⟨⟨108206866, 4831838208⟩, 29, [], 29⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108206866 4831838208 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 5960 (mod 262144): B = 109865746 (mod 4831838208), clock 29, endpoint 8809121 + 387420489 z. -/
def route21 : Chain :=
  ⟨⟨109865746, 4831838208⟩, 29, [], 29⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109865746 4831838208 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 6166 (mod 262144): B = 113662738 (mod 4831838208), clock 29, endpoint 1012619 + 43046721 z. -/
def route22 : Chain :=
  ⟨⟨113662738, 4831838208⟩, 29, [], 29⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113662738 4831838208 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 6433 (mod 262144): B = 118584082 (mod 4831838208), clock 29, endpoint 28524494 + 1162261467 z. -/
def route23 : Chain :=
  ⟨⟨118584082, 4831838208⟩, 29, [], 29⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118584082 4831838208 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 6488 (mod 262144): B = 119597842 (mod 4831838208), clock 29, endpoint 86305034 + 3486784401 z. -/
def route24 : Chain :=
  ⟨⟨119597842, 4831838208⟩, 29, [], 29⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119597842 4831838208 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 6716 (mod 262144): B = 123800338 (mod 4831838208), clock 29, endpoint 9926408 + 387420489 z. -/
def route25 : Chain :=
  ⟨⟨123800338, 4831838208⟩, 29, [], 29⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123800338 4831838208 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 6927 (mod 262144): B = 127689490 (mod 4831838208), clock 29, endpoint 1137584 + 43046721 z. -/
def route26 : Chain :=
  ⟨⟨127689490, 4831838208⟩, 29, [], 29⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127689490 4831838208 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 7189 (mod 262144): B = 132518674 (mod 4831838208), clock 29, endpoint 3541817 + 129140163 z. -/
def route27 : Chain :=
  ⟨⟨132518674, 4831838208⟩, 29, [], 29⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132518674 4831838208 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 7226 (mod 262144): B = 133200658 (mod 4831838208), clock 29, endpoint 395561 + 14348907 z. -/
def route28 : Chain :=
  ⟨⟨133200658, 4831838208⟩, 29, [], 29⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133200658 4831838208 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 7459 (mod 262144): B = 137495314 (mod 4831838208), clock 29, endpoint 3674828 + 129140163 z. -/
def route29 : Chain :=
  ⟨⟨137495314, 4831838208⟩, 29, [], 29⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137495314 4831838208 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 7550 (mod 262144): B = 139172626 (mod 4831838208), clock 29, endpoint 1239887 + 43046721 z. -/
def route30 : Chain :=
  ⟨⟨139172626, 4831838208⟩, 29, [], 29⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139172626 4831838208 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 7584 (mod 262144): B = 139799314 (mod 4831838208), clock 29, endpoint 3736406 + 129140163 z. -/
def route31 : Chain :=
  ⟨⟨139799314, 4831838208⟩, 29, [], 29⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139799314 4831838208 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 7587 (mod 262144): B = 139854610 (mod 4831838208), clock 29, endpoint 1245962 + 43046721 z. -/
def route32 : Chain :=
  ⟨⟨139854610, 4831838208⟩, 29, [], 29⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139854610 4831838208 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 7862 (mod 262144): B = 144923410 (mod 4831838208), clock 29, endpoint 3873359 + 129140163 z. -/
def route33 : Chain :=
  ⟨⟨144923410, 4831838208⟩, 29, [], 29⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144923410 4831838208 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 7972 (mod 262144): B = 146950930 (mod 4831838208), clock 29, endpoint 3927548 + 129140163 z. -/
def route34 : Chain :=
  ⟨⟨146950930, 4831838208⟩, 29, [], 29⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146950930 4831838208 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 7979 (mod 262144): B = 147079954 (mod 4831838208), clock 29, endpoint 3930995 + 129140163 z. -/
def route35 : Chain :=
  ⟨⟨147079954, 4831838208⟩, 29, [], 29⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147079954 4831838208 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 8072 (mod 262144): B = 148794130 (mod 4831838208), clock 29, endpoint 11930429 + 387420489 z. -/
def route36 : Chain :=
  ⟨⟨148794130, 4831838208⟩, 29, [], 29⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148794130 4831838208 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 8247 (mod 262144): B = 152019730 (mod 4831838208), clock 29, endpoint 12189062 + 387420489 z. -/
def route37 : Chain :=
  ⟨⟨152019730, 4831838208⟩, 29, [], 29⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 152019730 4831838208 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 8692 (mod 262144): B = 160221970 (mod 4831838208), clock 29, endpoint 475805 + 14348907 z. -/
def route38 : Chain :=
  ⟨⟨160221970, 4831838208⟩, 29, [], 29⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 160221970 4831838208 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 8876 (mod 262144): B = 163613458 (mod 4831838208), clock 29, endpoint 4372886 + 129140163 z. -/
def route39 : Chain :=
  ⟨⟨163613458, 4831838208⟩, 29, [], 29⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 163613458 4831838208 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 8905 (mod 262144): B = 164147986 (mod 4831838208), clock 29, endpoint 13161512 + 387420489 z. -/
def route40 : Chain :=
  ⟨⟨164147986, 4831838208⟩, 29, [], 29⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 164147986 4831838208 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 9081 (mod 262144): B = 167392018 (mod 4831838208), clock 29, endpoint 13421621 + 387420489 z. -/
def route41 : Chain :=
  ⟨⟨167392018, 4831838208⟩, 29, [], 29⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 167392018 4831838208 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 9084 (mod 262144): B = 167447314 (mod 4831838208), clock 29, endpoint 13426055 + 387420489 z. -/
def route42 : Chain :=
  ⟨⟨167447314, 4831838208⟩, 29, [], 29⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 167447314 4831838208 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 9096 (mod 262144): B = 167668498 (mod 4831838208), clock 29, endpoint 4481264 + 129140163 z. -/
def route43 : Chain :=
  ⟨⟨167668498, 4831838208⟩, 29, [], 29⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 167668498 4831838208 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 9491 (mod 262144): B = 174949138 (mod 4831838208), clock 29, endpoint 4675853 + 129140163 z. -/
def route44 : Chain :=
  ⟨⟨174949138, 4831838208⟩, 29, [], 29⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 174949138 4831838208 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 9544 (mod 262144): B = 175926034 (mod 4831838208), clock 29, endpoint 4701962 + 129140163 z. -/
def route45 : Chain :=
  ⟨⟨175926034, 4831838208⟩, 29, [], 29⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 175926034 4831838208 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 9672 (mod 262144): B = 178285330 (mod 4831838208), clock 29, endpoint 1588340 + 43046721 z. -/
def route46 : Chain :=
  ⟨⟨178285330, 4831838208⟩, 29, [], 29⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 178285330 4831838208 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 9861 (mod 262144): B = 181768978 (mod 4831838208), clock 29, endpoint 14574377 + 387420489 z. -/
def route47 : Chain :=
  ⟨⟨181768978, 4831838208⟩, 29, [], 29⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 181768978 4831838208 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 9908 (mod 262144): B = 182635282 (mod 4831838208), clock 29, endpoint 1627094 + 43046721 z. -/
def route48 : Chain :=
  ⟨⟨182635282, 4831838208⟩, 29, [], 29⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 182635282 4831838208 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 9961 (mod 262144): B = 183612178 (mod 4831838208), clock 29, endpoint 14722166 + 387420489 z. -/
def route49 : Chain :=
  ⟨⟨183612178, 4831838208⟩, 29, [], 29⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 183612178 4831838208 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 10116 (mod 262144): B = 186469138 (mod 4831838208), clock 29, endpoint 14951243 + 387420489 z. -/
def route50 : Chain :=
  ⟨⟨186469138, 4831838208⟩, 29, [], 29⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 186469138 4831838208 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 10124 (mod 262144): B = 186616594 (mod 4831838208), clock 29, endpoint 1662563 + 43046721 z. -/
def route51 : Chain :=
  ⟨⟨186616594, 4831838208⟩, 29, [], 29⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 186616594 4831838208 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 10295 (mod 262144): B = 189768466 (mod 4831838208), clock 29, endpoint 1690643 + 43046721 z. -/
def route52 : Chain :=
  ⟨⟨189768466, 4831838208⟩, 29, [], 29⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 189768466 4831838208 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 10336 (mod 262144): B = 190524178 (mod 4831838208), clock 29, endpoint 15276377 + 387420489 z. -/
def route53 : Chain :=
  ⟨⟨190524178, 4831838208⟩, 29, [], 29⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 190524178 4831838208 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 10497 (mod 262144): B = 193491730 (mod 4831838208), clock 29, endpoint 15514316 + 387420489 z. -/
def route54 : Chain :=
  ⟨⟨193491730, 4831838208⟩, 29, [], 29⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193491730 4831838208 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 11184 (mod 262144): B = 206154514 (mod 4831838208), clock 29, endpoint 612209 + 14348907 z. -/
def route55 : Chain :=
  ⟨⟨206154514, 4831838208⟩, 29, [], 29⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 206154514 4831838208 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 11480 (mod 262144): B = 211610386 (mod 4831838208), clock 29, endpoint 1885232 + 43046721 z. -/
def route56 : Chain :=
  ⟨⟨211610386, 4831838208⟩, 29, [], 29⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 211610386 4831838208 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 12051 (mod 262144): B = 222135058 (mod 4831838208), clock 29, endpoint 5936987 + 129140163 z. -/
def route57 : Chain :=
  ⟨⟨222135058, 4831838208⟩, 29, [], 29⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 222135058 4831838208 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 12164 (mod 262144): B = 224217874 (mod 4831838208), clock 29, endpoint 1997552 + 43046721 z. -/
def route58 : Chain :=
  ⟨⟨224217874, 4831838208⟩, 29, [], 29⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 224217874 4831838208 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 12384 (mod 262144): B = 228272914 (mod 4831838208), clock 29, endpoint 2033678 + 43046721 z. -/
def route59 : Chain :=
  ⟨⟨228272914, 4831838208⟩, 29, [], 29⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 228272914 4831838208 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 12510 (mod 262144): B = 230595346 (mod 4831838208), clock 29, endpoint 2054369 + 43046721 z. -/
def route60 : Chain :=
  ⟨⟨230595346, 4831838208⟩, 29, [], 29⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 230595346 4831838208 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 12617 (mod 262144): B = 232567570 (mod 4831838208), clock 29, endpoint 6215816 + 129140163 z. -/
def route61 : Chain :=
  ⟨⟨232567570, 4831838208⟩, 29, [], 29⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 232567570 4831838208 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 12636 (mod 262144): B = 232917778 (mod 4831838208), clock 29, endpoint 6225176 + 129140163 z. -/
def route62 : Chain :=
  ⟨⟨232917778, 4831838208⟩, 29, [], 29⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 232917778 4831838208 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 13445 (mod 262144): B = 247829266 (mod 4831838208), clock 29, endpoint 6623714 + 129140163 z. -/
def route63 : Chain :=
  ⟨⟨247829266, 4831838208⟩, 29, [], 29⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 247829266 4831838208 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 13536 (mod 262144): B = 249506578 (mod 4831838208), clock 29, endpoint 60016889 + 1162261467 z. -/
def route64 : Chain :=
  ⟨⟨249506578, 4831838208⟩, 29, [], 29⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 249506578 4831838208 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 13557 (mod 262144): B = 249893650 (mod 4831838208), clock 29, endpoint 20036666 + 387420489 z. -/
def route65 : Chain :=
  ⟨⟨249893650, 4831838208⟩, 29, [], 29⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 249893650 4831838208 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 13659 (mod 262144): B = 251773714 (mod 4831838208), clock 29, endpoint 6729137 + 129140163 z. -/
def route66 : Chain :=
  ⟨⟨251773714, 4831838208⟩, 29, [], 29⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 251773714 4831838208 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 13964 (mod 262144): B = 257395474 (mod 4831838208), clock 29, endpoint 20638172 + 387420489 z. -/
def route67 : Chain :=
  ⟨⟨257395474, 4831838208⟩, 29, [], 29⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 257395474 4831838208 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 14006 (mod 262144): B = 258169618 (mod 4831838208), clock 29, endpoint 766676 + 14348907 z. -/
def route68 : Chain :=
  ⟨⟨258169618, 4831838208⟩, 29, [], 29⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 258169618 4831838208 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 14009 (mod 262144): B = 258224914 (mod 4831838208), clock 29, endpoint 20704673 + 387420489 z. -/
def route69 : Chain :=
  ⟨⟨258224914, 4831838208⟩, 29, [], 29⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 258224914 4831838208 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 14190 (mod 262144): B = 261561106 (mod 4831838208), clock 29, endpoint 6990725 + 129140163 z. -/
def route70 : Chain :=
  ⟨⟨261561106, 4831838208⟩, 29, [], 29⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 261561106 4831838208 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 15048 (mod 262144): B = 277375762 (mod 4831838208), clock 29, endpoint 7413401 + 129140163 z. -/
def route71 : Chain :=
  ⟨⟨277375762, 4831838208⟩, 29, [], 29⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 277375762 4831838208 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 15100 (mod 262144): B = 278334226 (mod 4831838208), clock 29, endpoint 2479673 + 43046721 z. -/
def route72 : Chain :=
  ⟨⟨278334226, 4831838208⟩, 29, [], 29⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 278334226 4831838208 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 15222 (mod 262144): B = 280582930 (mod 4831838208), clock 29, endpoint 2499707 + 43046721 z. -/
def route73 : Chain :=
  ⟨⟨280582930, 4831838208⟩, 29, [], 29⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 280582930 4831838208 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 15393 (mod 262144): B = 283734802 (mod 4831838208), clock 29, endpoint 2527787 + 43046721 z. -/
def route74 : Chain :=
  ⟨⟨283734802, 4831838208⟩, 29, [], 29⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 283734802 4831838208 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 15436 (mod 262144): B = 284527378 (mod 4831838208), clock 29, endpoint 7604543 + 129140163 z. -/
def route75 : Chain :=
  ⟨⟨284527378, 4831838208⟩, 29, [], 29⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 284527378 4831838208 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 15443 (mod 262144): B = 284656402 (mod 4831838208), clock 29, endpoint 7607990 + 129140163 z. -/
def route76 : Chain :=
  ⟨⟨284656402, 4831838208⟩, 29, [], 29⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 284656402 4831838208 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 15912 (mod 262144): B = 293301010 (mod 4831838208), clock 29, endpoint 23517101 + 387420489 z. -/
def route77 : Chain :=
  ⟨⟨293301010, 4831838208⟩, 29, [], 29⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 293301010 4831838208 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 16328 (mod 262144): B = 300968722 (mod 4831838208), clock 29, endpoint 72395714 + 1162261467 z. -/
def route78 : Chain :=
  ⟨⟨300968722, 4831838208⟩, 29, [], 29⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 300968722 4831838208 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 16342 (mod 262144): B = 301226770 (mod 4831838208), clock 29, endpoint 2683622 + 43046721 z. -/
def route79 : Chain :=
  ⟨⟨301226770, 4831838208⟩, 29, [], 29⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 301226770 4831838208 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 16609 (mod 262144): B = 306148114 (mod 4831838208), clock 29, endpoint 73641575 + 1162261467 z. -/
def route80 : Chain :=
  ⟨⟨306148114, 4831838208⟩, 29, [], 29⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 306148114 4831838208 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 16632 (mod 262144): B = 306572050 (mod 4831838208), clock 29, endpoint 8193728 + 129140163 z. -/
def route81 : Chain :=
  ⟨⟨306572050, 4831838208⟩, 29, [], 29⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 306572050 4831838208 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 16684 (mod 262144): B = 307530514 (mod 4831838208), clock 29, endpoint 2739782 + 43046721 z. -/
def route82 : Chain :=
  ⟨⟨307530514, 4831838208⟩, 29, [], 29⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 307530514 4831838208 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 16792 (mod 262144): B = 309521170 (mod 4831838208), clock 29, endpoint 8272550 + 129140163 z. -/
def route83 : Chain :=
  ⟨⟨309521170, 4831838208⟩, 29, [], 29⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 309521170 4831838208 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 17027 (mod 262144): B = 313852690 (mod 4831838208), clock 29, endpoint 8388317 + 129140163 z. -/
def route84 : Chain :=
  ⟨⟨313852690, 4831838208⟩, 29, [], 29⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 313852690 4831838208 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 17201 (mod 262144): B = 317059858 (mod 4831838208), clock 29, endpoint 2824679 + 43046721 z. -/
def route85 : Chain :=
  ⟨⟨317059858, 4831838208⟩, 29, [], 29⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 317059858 4831838208 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 17360 (mod 262144): B = 319990546 (mod 4831838208), clock 29, endpoint 2850788 + 43046721 z. -/
def route86 : Chain :=
  ⟨⟨319990546, 4831838208⟩, 29, [], 29⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 319990546 4831838208 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 17854 (mod 262144): B = 329095954 (mod 4831838208), clock 29, endpoint 977303 + 14348907 z. -/
def route87 : Chain :=
  ⟨⟨329095954, 4831838208⟩, 29, [], 29⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 329095954 4831838208 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 17916 (mod 262144): B = 330238738 (mod 4831838208), clock 29, endpoint 8826266 + 129140163 z. -/
def route88 : Chain :=
  ⟨⟨330238738, 4831838208⟩, 29, [], 29⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 330238738 4831838208 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 18573 (mod 262144): B = 342348562 (mod 4831838208), clock 29, endpoint 9149924 + 129140163 z. -/
def route89 : Chain :=
  ⟨⟨342348562, 4831838208⟩, 29, [], 29⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 342348562 4831838208 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 18668 (mod 262144): B = 344099602 (mod 4831838208), clock 29, endpoint 9196724 + 129140163 z. -/
def route90 : Chain :=
  ⟨⟨344099602, 4831838208⟩, 29, [], 29⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 344099602 4831838208 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 18820 (mod 262144): B = 346901266 (mod 4831838208), clock 29, endpoint 83444438 + 1162261467 z. -/
def route91 : Chain :=
  ⟨⟨346901266, 4831838208⟩, 29, [], 29⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 346901266 4831838208 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 19070 (mod 262144): B = 351509266 (mod 4831838208), clock 29, endpoint 3131588 + 43046721 z. -/
def route92 : Chain :=
  ⟨⟨351509266, 4831838208⟩, 29, [], 29⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 351509266 4831838208 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 19496 (mod 262144): B = 359361298 (mod 4831838208), clock 29, endpoint 9604622 + 129140163 z. -/
def route93 : Chain :=
  ⟨⟨359361298, 4831838208⟩, 29, [], 29⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 359361298 4831838208 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 19693 (mod 262144): B = 362992402 (mod 4831838208), clock 29, endpoint 3233891 + 43046721 z. -/
def route94 : Chain :=
  ⟨⟨362992402, 4831838208⟩, 29, [], 29⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 362992402 4831838208 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 20024 (mod 262144): B = 369093394 (mod 4831838208), clock 29, endpoint 9864731 + 129140163 z. -/
def route95 : Chain :=
  ⟨⟨369093394, 4831838208⟩, 29, [], 29⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 369093394 4831838208 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 20084 (mod 262144): B = 370199314 (mod 4831838208), clock 29, endpoint 3298097 + 43046721 z. -/
def route96 : Chain :=
  ⟨⟨370199314, 4831838208⟩, 29, [], 29⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 370199314 4831838208 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 20190 (mod 262144): B = 372153106 (mod 4831838208), clock 29, endpoint 3315503 + 43046721 z. -/
def route97 : Chain :=
  ⟨⟨372153106, 4831838208⟩, 29, [], 29⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 372153106 4831838208 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 20969 (mod 262144): B = 386511634 (mod 4831838208), clock 29, endpoint 30990800 + 387420489 z. -/
def route98 : Chain :=
  ⟨⟨386511634, 4831838208⟩, 29, [], 29⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 386511634 4831838208 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 21265 (mod 262144): B = 391967506 (mod 4831838208), clock 29, endpoint 3492029 + 43046721 z. -/
def route99 : Chain :=
  ⟨⟨391967506, 4831838208⟩, 29, [], 29⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 391967506 4831838208 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 21697 (mod 262144): B = 399930130 (mod 4831838208), clock 29, endpoint 288600347 + 3486784401 z. -/
def route100 : Chain :=
  ⟨⟨399930130, 4831838208⟩, 29, [], 29⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 399930130 4831838208 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 21998 (mod 262144): B = 405478162 (mod 4831838208), clock 29, endpoint 3612395 + 43046721 z. -/
def route101 : Chain :=
  ⟨⟨405478162, 4831838208⟩, 29, [], 29⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 405478162 4831838208 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 22096 (mod 262144): B = 407284498 (mod 4831838208), clock 29, endpoint 32656385 + 387420489 z. -/
def route102 : Chain :=
  ⟨⟨407284498, 4831838208⟩, 29, [], 29⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 407284498 4831838208 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 22455 (mod 262144): B = 413901586 (mod 4831838208), clock 29, endpoint 11062316 + 129140163 z. -/
def route103 : Chain :=
  ⟨⟨413901586, 4831838208⟩, 29, [], 29⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 413901586 4831838208 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 22601 (mod 262144): B = 416592658 (mod 4831838208), clock 29, endpoint 300624473 + 3486784401 z. -/
def route104 : Chain :=
  ⟨⟨416592658, 4831838208⟩, 29, [], 29⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 416592658 4831838208 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 22892 (mod 262144): B = 421956370 (mod 4831838208), clock 29, endpoint 11277596 + 129140163 z. -/
def route105 : Chain :=
  ⟨⟨421956370, 4831838208⟩, 29, [], 29⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 421956370 4831838208 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 23028 (mod 262144): B = 424463122 (mod 4831838208), clock 29, endpoint 3781532 + 43046721 z. -/
def route106 : Chain :=
  ⟨⟨424463122, 4831838208⟩, 29, [], 29⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 424463122 4831838208 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 23276 (mod 262144): B = 429034258 (mod 4831838208), clock 29, endpoint 34400297 + 387420489 z. -/
def route107 : Chain :=
  ⟨⟨429034258, 4831838208⟩, 29, [], 29⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 429034258 4831838208 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 23287 (mod 262144): B = 429237010 (mod 4831838208), clock 29, endpoint 11472185 + 129140163 z. -/
def route108 : Chain :=
  ⟨⟨429237010, 4831838208⟩, 29, [], 29⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 429237010 4831838208 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 23492 (mod 262144): B = 433015570 (mod 4831838208), clock 29, endpoint 3857726 + 43046721 z. -/
def route109 : Chain :=
  ⟨⟨433015570, 4831838208⟩, 29, [], 29⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 433015570 4831838208 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 23620 (mod 262144): B = 435374866 (mod 4831838208), clock 29, endpoint 1292915 + 14348907 z. -/
def route110 : Chain :=
  ⟨⟨435374866, 4831838208⟩, 29, [], 29⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 435374866 4831838208 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 23809 (mod 262144): B = 438858514 (mod 4831838208), clock 29, endpoint 35188013 + 387420489 z. -/
def route111 : Chain :=
  ⟨⟨438858514, 4831838208⟩, 29, [], 29⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 438858514 4831838208 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 24288 (mod 262144): B = 447687442 (mod 4831838208), clock 29, endpoint 35895923 + 387420489 z. -/
def route112 : Chain :=
  ⟨⟨447687442, 4831838208⟩, 29, [], 29⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 447687442 4831838208 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 25148 (mod 262144): B = 463538962 (mod 4831838208), clock 29, endpoint 111500732 + 1162261467 z. -/
def route113 : Chain :=
  ⟨⟨463538962, 4831838208⟩, 29, [], 29⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 463538962 4831838208 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 25441 (mod 262144): B = 468939538 (mod 4831838208), clock 29, endpoint 12533312 + 129140163 z. -/
def route114 : Chain :=
  ⟨⟨468939538, 4831838208⟩, 29, [], 29⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 468939538 4831838208 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 25838 (mod 262144): B = 476257042 (mod 4831838208), clock 29, endpoint 38186660 + 387420489 z. -/
def route115 : Chain :=
  ⟨⟨476257042, 4831838208⟩, 29, [], 29⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 476257042 4831838208 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 26641 (mod 262144): B = 491057938 (mod 4831838208), clock 29, endpoint 13124468 + 129140163 z. -/
def route116 : Chain :=
  ⟨⟨491057938, 4831838208⟩, 29, [], 29⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 491057938 4831838208 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 26952 (mod 262144): B = 496790290 (mod 4831838208), clock 29, endpoint 39833027 + 387420489 z. -/
def route117 : Chain :=
  ⟨⟨496790290, 4831838208⟩, 29, [], 29⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 496790290 4831838208 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 27096 (mod 262144): B = 499444498 (mod 4831838208), clock 29, endpoint 4449539 + 43046721 z. -/
def route118 : Chain :=
  ⟨⟨499444498, 4831838208⟩, 29, [], 29⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 499444498 4831838208 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 27312 (mod 262144): B = 503425810 (mod 4831838208), clock 29, endpoint 4485008 + 43046721 z. -/
def route119 : Chain :=
  ⟨⟨503425810, 4831838208⟩, 29, [], 29⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 503425810 4831838208 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 27340 (mod 262144): B = 503941906 (mod 4831838208), clock 29, endpoint 4489607 + 43046721 z. -/
def route120 : Chain :=
  ⟨⟨503941906, 4831838208⟩, 29, [], 29⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 503941906 4831838208 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 27483 (mod 262144): B = 506577682 (mod 4831838208), clock 29, endpoint 4513088 + 43046721 z. -/
def route121 : Chain :=
  ⟨⟨506577682, 4831838208⟩, 29, [], 29⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 506577682 4831838208 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 27488 (mod 262144): B = 506669842 (mod 4831838208), clock 29, endpoint 13541726 + 129140163 z. -/
def route122 : Chain :=
  ⟨⟨506669842, 4831838208⟩, 29, [], 29⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 506669842 4831838208 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 27900 (mod 262144): B = 514263826 (mod 4831838208), clock 29, endpoint 41234069 + 387420489 z. -/
def route123 : Chain :=
  ⟨⟨514263826, 4831838208⟩, 29, [], 29⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 514263826 4831838208 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 27925 (mod 262144): B = 514724626 (mod 4831838208), clock 29, endpoint 13757006 + 129140163 z. -/
def route124 : Chain :=
  ⟨⟨514724626, 4831838208⟩, 29, [], 29⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 514724626 4831838208 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 28049 (mod 262144): B = 517010194 (mod 4831838208), clock 29, endpoint 4606031 + 43046721 z. -/
def route125 : Chain :=
  ⟨⟨517010194, 4831838208⟩, 29, [], 29⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 517010194 4831838208 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 28342 (mod 262144): B = 522410770 (mod 4831838208), clock 29, endpoint 4654145 + 43046721 z. -/
def route126 : Chain :=
  ⟨⟨522410770, 4831838208⟩, 29, [], 29⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 522410770 4831838208 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 28558 (mod 262144): B = 526392082 (mod 4831838208), clock 29, endpoint 4689614 + 43046721 z. -/
def route127 : Chain :=
  ⟨⟨526392082, 4831838208⟩, 29, [], 29⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 526392082 4831838208 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 29432 (mod 262144): B = 542501650 (mod 4831838208), clock 29, endpoint 43498199 + 387420489 z. -/
def route128 : Chain :=
  ⟨⟨542501650, 4831838208⟩, 29, [], 29⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 542501650 4831838208 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 29449 (mod 262144): B = 542814994 (mod 4831838208), clock 29, endpoint 130569968 + 1162261467 z. -/
def route129 : Chain :=
  ⟨⟨542814994, 4831838208⟩, 29, [], 29⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 542814994 4831838208 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 29638 (mod 262144): B = 546298642 (mod 4831838208), clock 29, endpoint 14600882 + 129140163 z. -/
def route130 : Chain :=
  ⟨⟨546298642, 4831838208⟩, 29, [], 29⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 546298642 4831838208 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 29857 (mod 262144): B = 550335250 (mod 4831838208), clock 29, endpoint 4902923 + 43046721 z. -/
def route131 : Chain :=
  ⟨⟨550335250, 4831838208⟩, 29, [], 29⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 550335250 4831838208 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 30012 (mod 262144): B = 553192210 (mod 4831838208), clock 29, endpoint 44355377 + 387420489 z. -/
def route132 : Chain :=
  ⟨⟨553192210, 4831838208⟩, 29, [], 29⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 553192210 4831838208 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 30038 (mod 262144): B = 553671442 (mod 4831838208), clock 29, endpoint 14797934 + 129140163 z. -/
def route133 : Chain :=
  ⟨⟨553671442, 4831838208⟩, 29, [], 29⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 553671442 4831838208 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 30329 (mod 262144): B = 559035154 (mod 4831838208), clock 29, endpoint 134471603 + 1162261467 z. -/
def route134 : Chain :=
  ⟨⟨559035154, 4831838208⟩, 29, [], 29⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 559035154 4831838208 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 30485 (mod 262144): B = 561910546 (mod 4831838208), clock 29, endpoint 15018140 + 129140163 z. -/
def route135 : Chain :=
  ⟨⟨561910546, 4831838208⟩, 29, [], 29⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 561910546 4831838208 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 30531 (mod 262144): B = 562758418 (mod 4831838208), clock 29, endpoint 45122402 + 387420489 z. -/
def route136 : Chain :=
  ⟨⟨562758418, 4831838208⟩, 29, [], 29⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 562758418 4831838208 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 30704 (mod 262144): B = 565947154 (mod 4831838208), clock 29, endpoint 5042009 + 43046721 z. -/
def route137 : Chain :=
  ⟨⟨565947154, 4831838208⟩, 29, [], 29⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 565947154 4831838208 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 30708 (mod 262144): B = 566020882 (mod 4831838208), clock 29, endpoint 5042666 + 43046721 z. -/
def route138 : Chain :=
  ⟨⟨566020882, 4831838208⟩, 29, [], 29⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 566020882 4831838208 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 30840 (mod 262144): B = 568453906 (mod 4831838208), clock 29, endpoint 45579071 + 387420489 z. -/
def route139 : Chain :=
  ⟨⟨568453906, 4831838208⟩, 29, [], 29⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 568453906 4831838208 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 30865 (mod 262144): B = 568914706 (mod 4831838208), clock 29, endpoint 15205340 + 129140163 z. -/
def route140 : Chain :=
  ⟨⟨568914706, 4831838208⟩, 29, [], 29⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 568914706 4831838208 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 30974 (mod 262144): B = 570923794 (mod 4831838208), clock 29, endpoint 1695449 + 14348907 z. -/
def route141 : Chain :=
  ⟨⟨570923794, 4831838208⟩, 29, [], 29⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 570923794 4831838208 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 31194 (mod 262144): B = 574978834 (mod 4831838208), clock 29, endpoint 1707491 + 14348907 z. -/
def route142 : Chain :=
  ⟨⟨574978834, 4831838208⟩, 29, [], 29⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 574978834 4831838208 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 31480 (mod 262144): B = 580250386 (mod 4831838208), clock 29, endpoint 139574765 + 1162261467 z. -/
def route143 : Chain :=
  ⟨⟨580250386, 4831838208⟩, 29, [], 29⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 580250386 4831838208 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 31497 (mod 262144): B = 580563730 (mod 4831838208), clock 29, endpoint 418950407 + 3486784401 z. -/
def route144 : Chain :=
  ⟨⟨580563730, 4831838208⟩, 29, [], 29⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 580563730 4831838208 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 31560 (mod 262144): B = 581724946 (mod 4831838208), clock 29, endpoint 15547718 + 129140163 z. -/
def route145 : Chain :=
  ⟨⟨581724946, 4831838208⟩, 29, [], 29⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 581724946 4831838208 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 31597 (mod 262144): B = 582406930 (mod 4831838208), clock 29, endpoint 1729550 + 14348907 z. -/
def route146 : Chain :=
  ⟨⟨582406930, 4831838208⟩, 29, [], 29⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 582406930 4831838208 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 31824 (mod 262144): B = 586590994 (mod 4831838208), clock 29, endpoint 47033318 + 387420489 z. -/
def route147 : Chain :=
  ⟨⟨586590994, 4831838208⟩, 29, [], 29⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 586590994 4831838208 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 31836 (mod 262144): B = 586812178 (mod 4831838208), clock 29, endpoint 5227895 + 43046721 z. -/
def route148 : Chain :=
  ⟨⟨586812178, 4831838208⟩, 29, [], 29⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 586812178 4831838208 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 31989 (mod 262144): B = 589632274 (mod 4831838208), clock 29, endpoint 141831506 + 1162261467 z. -/
def route149 : Chain :=
  ⟨⟨589632274, 4831838208⟩, 29, [], 29⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 589632274 4831838208 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 32851 (mod 262144): B = 605520658 (mod 4831838208), clock 29, endpoint 48551111 + 387420489 z. -/
def route150 : Chain :=
  ⟨⟨605520658, 4831838208⟩, 29, [], 29⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 605520658 4831838208 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 33785 (mod 262144): B = 622736146 (mod 4831838208), clock 29, endpoint 49931462 + 387420489 z. -/
def route151 : Chain :=
  ⟨⟨622736146, 4831838208⟩, 29, [], 29⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 622736146 4831838208 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 33790 (mod 262144): B = 622828306 (mod 4831838208), clock 29, endpoint 5548763 + 43046721 z. -/
def route152 : Chain :=
  ⟨⟨622828306, 4831838208⟩, 29, [], 29⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 622828306 4831838208 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 33872 (mod 262144): B = 624339730 (mod 4831838208), clock 29, endpoint 5562227 + 43046721 z. -/
def route153 : Chain :=
  ⟨⟨624339730, 4831838208⟩, 29, [], 29⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 624339730 4831838208 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 33980 (mod 262144): B = 626330386 (mod 4831838208), clock 29, endpoint 16739885 + 129140163 z. -/
def route154 : Chain :=
  ⟨⟨626330386, 4831838208⟩, 29, [], 29⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 626330386 4831838208 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 34033 (mod 262144): B = 627307282 (mod 4831838208), clock 29, endpoint 16765994 + 129140163 z. -/
def route155 : Chain :=
  ⟨⟨627307282, 4831838208⟩, 29, [], 29⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 627307282 4831838208 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 35171 (mod 262144): B = 648282898 (mod 4831838208), clock 29, endpoint 5775536 + 43046721 z. -/
def route156 : Chain :=
  ⟨⟨648282898, 4831838208⟩, 29, [], 29⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 648282898 4831838208 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 35782 (mod 262144): B = 659544850 (mod 4831838208), clock 29, endpoint 52882814 + 387420489 z. -/
def route157 : Chain :=
  ⟨⟨659544850, 4831838208⟩, 29, [], 29⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 659544850 4831838208 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 35913 (mod 262144): B = 661959442 (mod 4831838208), clock 29, endpoint 17692139 + 129140163 z. -/
def route158 : Chain :=
  ⟨⟨661959442, 4831838208⟩, 29, [], 29⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 661959442 4831838208 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 36022 (mod 262144): B = 663968530 (mod 4831838208), clock 29, endpoint 5915279 + 43046721 z. -/
def route159 : Chain :=
  ⟨⟨663968530, 4831838208⟩, 29, [], 29⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 663968530 4831838208 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 36593 (mod 262144): B = 674493202 (mod 4831838208), clock 29, endpoint 18027128 + 129140163 z. -/
def route160 : Chain :=
  ⟨⟨674493202, 4831838208⟩, 29, [], 29⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 674493202 4831838208 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 36796 (mod 262144): B = 678234898 (mod 4831838208), clock 29, endpoint 489432557 + 3486784401 z. -/
def route161 : Chain :=
  ⟨⟨678234898, 4831838208⟩, 29, [], 29⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 678234898 4831838208 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 37306 (mod 262144): B = 687635218 (mod 4831838208), clock 29, endpoint 680681 + 4782969 z. -/
def route162 : Chain :=
  ⟨⟨687635218, 4831838208⟩, 29, [], 29⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 687635218 4831838208 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 37368 (mod 262144): B = 688778002 (mod 4831838208), clock 29, endpoint 18408917 + 129140163 z. -/
def route163 : Chain :=
  ⟨⟨688778002, 4831838208⟩, 29, [], 29⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 688778002 4831838208 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 37425 (mod 262144): B = 689828626 (mod 4831838208), clock 29, endpoint 18436997 + 129140163 z. -/
def route164 : Chain :=
  ⟨⟨689828626, 4831838208⟩, 29, [], 29⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 689828626 4831838208 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 37720 (mod 262144): B = 695266066 (mod 4831838208), clock 29, endpoint 6194108 + 43046721 z. -/
def route165 : Chain :=
  ⟨⟨695266066, 4831838208⟩, 29, [], 29⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 695266066 4831838208 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 37773 (mod 262144): B = 696242962 (mod 4831838208), clock 29, endpoint 6202811 + 43046721 z. -/
def route166 : Chain :=
  ⟨⟨696242962, 4831838208⟩, 29, [], 29⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 696242962 4831838208 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 37928 (mod 262144): B = 699099922 (mod 4831838208), clock 29, endpoint 56054369 + 387420489 z. -/
def route167 : Chain :=
  ⟨⟨699099922, 4831838208⟩, 29, [], 29⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 699099922 4831838208 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 38152 (mod 262144): B = 703228690 (mod 4831838208), clock 29, endpoint 507468746 + 3486784401 z. -/
def route168 : Chain :=
  ⟨⟨703228690, 4831838208⟩, 29, [], 29⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 703228690 4831838208 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 38561 (mod 262144): B = 710767378 (mod 4831838208), clock 29, endpoint 18996626 + 129140163 z. -/
def route169 : Chain :=
  ⟨⟨710767378, 4831838208⟩, 29, [], 29⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 710767378 4831838208 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 39184 (mod 262144): B = 722250514 (mod 4831838208), clock 29, endpoint 19303535 + 129140163 z. -/
def route170 : Chain :=
  ⟨⟨722250514, 4831838208⟩, 29, [], 29⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 722250514 4831838208 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 39392 (mod 262144): B = 726084370 (mod 4831838208), clock 29, endpoint 58218002 + 387420489 z. -/
def route171 : Chain :=
  ⟨⟨726084370, 4831838208⟩, 29, [], 29⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 726084370 4831838208 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 39740 (mod 262144): B = 732498706 (mod 4831838208), clock 29, endpoint 58732310 + 387420489 z. -/
def route172 : Chain :=
  ⟨⟨732498706, 4831838208⟩, 29, [], 29⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 732498706 4831838208 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 39917 (mod 262144): B = 735761170 (mod 4831838208), clock 29, endpoint 19664633 + 129140163 z. -/
def route173 : Chain :=
  ⟨⟨735761170, 4831838208⟩, 29, [], 29⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 735761170 4831838208 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 39964 (mod 262144): B = 736627474 (mod 4831838208), clock 29, endpoint 59063357 + 387420489 z. -/
def route174 : Chain :=
  ⟨⟨736627474, 4831838208⟩, 29, [], 29⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 736627474 4831838208 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 40264 (mod 262144): B = 742157074 (mod 4831838208), clock 29, endpoint 59506724 + 387420489 z. -/
def route175 : Chain :=
  ⟨⟨742157074, 4831838208⟩, 29, [], 29⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 742157074 4831838208 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 40540 (mod 262144): B = 747244306 (mod 4831838208), clock 29, endpoint 19971542 + 129140163 z. -/
def route176 : Chain :=
  ⟨⟨747244306, 4831838208⟩, 29, [], 29⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 747244306 4831838208 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 40760 (mod 262144): B = 751299346 (mod 4831838208), clock 29, endpoint 20079920 + 129140163 z. -/
def route177 : Chain :=
  ⟨⟨751299346, 4831838208⟩, 29, [], 29⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 751299346 4831838208 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 40873 (mod 262144): B = 753382162 (mod 4831838208), clock 29, endpoint 60406760 + 387420489 z. -/
def route178 : Chain :=
  ⟨⟨753382162, 4831838208⟩, 29, [], 29⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 753382162 4831838208 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 40887 (mod 262144): B = 753640210 (mod 4831838208), clock 29, endpoint 60427451 + 387420489 z. -/
def route179 : Chain :=
  ⟨⟨753640210, 4831838208⟩, 29, [], 29⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 753640210 4831838208 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 41096 (mod 262144): B = 757492498 (mod 4831838208), clock 29, endpoint 60736331 + 387420489 z. -/
def route180 : Chain :=
  ⟨⟨757492498, 4831838208⟩, 29, [], 29⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 757492498 4831838208 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 41788 (mod 262144): B = 770247442 (mod 4831838208), clock 29, endpoint 6862115 + 43046721 z. -/
def route181 : Chain :=
  ⟨⟨770247442, 4831838208⟩, 29, [], 29⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 770247442 4831838208 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 41964 (mod 262144): B = 773491474 (mod 4831838208), clock 29, endpoint 20673047 + 129140163 z. -/
def route182 : Chain :=
  ⟨⟨773491474, 4831838208⟩, 29, [], 29⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 773491474 4831838208 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 42348 (mod 262144): B = 780569362 (mod 4831838208), clock 29, endpoint 20862218 + 129140163 z. -/
def route183 : Chain :=
  ⟨⟨780569362, 4831838208⟩, 29, [], 29⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 780569362 4831838208 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 42420 (mod 262144): B = 781896466 (mod 4831838208), clock 29, endpoint 2321966 + 14348907 z. -/
def route184 : Chain :=
  ⟨⟨781896466, 4831838208⟩, 29, [], 29⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 781896466 4831838208 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 42473 (mod 262144): B = 782873362 (mod 4831838208), clock 29, endpoint 20923796 + 129140163 z. -/
def route185 : Chain :=
  ⟨⟨782873362, 4831838208⟩, 29, [], 29⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 782873362 4831838208 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 42961 (mod 262144): B = 791868178 (mod 4831838208), clock 29, endpoint 63492599 + 387420489 z. -/
def route186 : Chain :=
  ⟨⟨791868178, 4831838208⟩, 29, [], 29⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 791868178 4831838208 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 43234 (mod 262144): B = 796900114 (mod 4831838208), clock 29, endpoint 21298688 + 129140163 z. -/
def route187 : Chain :=
  ⟨⟨796900114, 4831838208⟩, 29, [], 29⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 796900114 4831838208 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 43413 (mod 262144): B = 800199442 (mod 4831838208), clock 29, endpoint 64160606 + 387420489 z. -/
def route188 : Chain :=
  ⟨⟨800199442, 4831838208⟩, 29, [], 29⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 800199442 4831838208 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 43486 (mod 262144): B = 801544978 (mod 4831838208), clock 29, endpoint 7140944 + 43046721 z. -/
def route189 : Chain :=
  ⟨⟨801544978, 4831838208⟩, 29, [], 29⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 801544978 4831838208 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 43737 (mod 262144): B = 806171410 (mod 4831838208), clock 29, endpoint 64639442 + 387420489 z. -/
def route190 : Chain :=
  ⟨⟨806171410, 4831838208⟩, 29, [], 29⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 806171410 4831838208 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 43944 (mod 262144): B = 809986834 (mod 4831838208), clock 29, endpoint 194836097 + 1162261467 z. -/
def route191 : Chain :=
  ⟨⟨809986834, 4831838208⟩, 29, [], 29⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 809986834 4831838208 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 44241 (mod 262144): B = 815461138 (mod 4831838208), clock 29, endpoint 65384300 + 387420489 z. -/
def route192 : Chain :=
  ⟨⟨815461138, 4831838208⟩, 29, [], 29⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 815461138 4831838208 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 44321 (mod 262144): B = 816935698 (mod 4831838208), clock 29, endpoint 65502533 + 387420489 z. -/
def route193 : Chain :=
  ⟨⟨816935698, 4831838208⟩, 29, [], 29⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 816935698 4831838208 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 44380 (mod 262144): B = 818023186 (mod 4831838208), clock 29, endpoint 21863243 + 129140163 z. -/
def route194 : Chain :=
  ⟨⟨818023186, 4831838208⟩, 29, [], 29⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 818023186 4831838208 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 44881 (mod 262144): B = 827257618 (mod 4831838208), clock 29, endpoint 198990452 + 1162261467 z. -/
def route195 : Chain :=
  ⟨⟨827257618, 4831838208⟩, 29, [], 29⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 827257618 4831838208 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 45408 (mod 262144): B = 836971282 (mod 4831838208), clock 29, endpoint 7456556 + 43046721 z. -/
def route196 : Chain :=
  ⟨⟨836971282, 4831838208⟩, 29, [], 29⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 836971282 4831838208 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 45679 (mod 262144): B = 841966354 (mod 4831838208), clock 29, endpoint 22503170 + 129140163 z. -/
def route197 : Chain :=
  ⟨⟨841966354, 4831838208⟩, 29, [], 29⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 841966354 4831838208 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 45800 (mod 262144): B = 844196626 (mod 4831838208), clock 29, endpoint 67688333 + 387420489 z. -/
def route198 : Chain :=
  ⟨⟨844196626, 4831838208⟩, 29, [], 29⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 844196626 4831838208 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 45901 (mod 262144): B = 846058258 (mod 4831838208), clock 29, endpoint 67837601 + 387420489 z. -/
def route199 : Chain :=
  ⟨⟨846058258, 4831838208⟩, 29, [], 29⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 846058258 4831838208 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 45976 (mod 262144): B = 847440658 (mod 4831838208), clock 29, endpoint 22649483 + 129140163 z. -/
def route200 : Chain :=
  ⟨⟨847440658, 4831838208⟩, 29, [], 29⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 847440658 4831838208 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 46163 (mod 262144): B = 850887442 (mod 4831838208), clock 29, endpoint 68224808 + 387420489 z. -/
def route201 : Chain :=
  ⟨⟨850887442, 4831838208⟩, 29, [], 29⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 850887442 4831838208 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 46369 (mod 262144): B = 854684434 (mod 4831838208), clock 29, endpoint 7614362 + 43046721 z. -/
def route202 : Chain :=
  ⟨⟨854684434, 4831838208⟩, 29, [], 29⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 854684434 4831838208 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 46401 (mod 262144): B = 855274258 (mod 4831838208), clock 29, endpoint 68576546 + 387420489 z. -/
def route203 : Chain :=
  ⟨⟨855274258, 4831838208⟩, 29, [], 29⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 855274258 4831838208 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 46426 (mod 262144): B = 855735058 (mod 4831838208), clock 29, endpoint 7623722 + 43046721 z. -/
def route204 : Chain :=
  ⟨⟨855735058, 4831838208⟩, 29, [], 29⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 855735058 4831838208 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 46477 (mod 262144): B = 856675090 (mod 4831838208), clock 29, endpoint 22896290 + 129140163 z. -/
def route205 : Chain :=
  ⟨⟨856675090, 4831838208⟩, 29, [], 29⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 856675090 4831838208 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 46682 (mod 262144): B = 860453650 (mod 4831838208), clock 29, endpoint 22997279 + 129140163 z. -/
def route206 : Chain :=
  ⟨⟨860453650, 4831838208⟩, 29, [], 29⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 860453650 4831838208 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 46921 (mod 262144): B = 864858898 (mod 4831838208), clock 29, endpoint 23115017 + 129140163 z. -/
def route207 : Chain :=
  ⟨⟨864858898, 4831838208⟩, 29, [], 29⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 864858898 4831838208 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 46992 (mod 262144): B = 866167570 (mod 4831838208), clock 29, endpoint 7716665 + 43046721 z. -/
def route208 : Chain :=
  ⟨⟨866167570, 4831838208⟩, 29, [], 29⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 866167570 4831838208 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 47734 (mod 262144): B = 879844114 (mod 4831838208), clock 29, endpoint 2612837 + 14348907 z. -/
def route209 : Chain :=
  ⟨⟨879844114, 4831838208⟩, 29, [], 29⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 879844114 4831838208 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 47825 (mod 262144): B = 881521426 (mod 4831838208), clock 29, endpoint 23560355 + 129140163 z. -/
def route210 : Chain :=
  ⟨⟨881521426, 4831838208⟩, 29, [], 29⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 881521426 4831838208 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 48224 (mod 262144): B = 888875794 (mod 4831838208), clock 29, endpoint 23756915 + 129140163 z. -/
def route211 : Chain :=
  ⟨⟨888875794, 4831838208⟩, 29, [], 29⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 888875794 4831838208 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 48353 (mod 262144): B = 891253522 (mod 4831838208), clock 29, endpoint 23820464 + 129140163 z. -/
def route212 : Chain :=
  ⟨⟨891253522, 4831838208⟩, 29, [], 29⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 891253522 4831838208 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 48713 (mod 262144): B = 897889042 (mod 4831838208), clock 29, endpoint 71993432 + 387420489 z. -/
def route213 : Chain :=
  ⟨⟨897889042, 4831838208⟩, 29, [], 29⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 897889042 4831838208 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 48976 (mod 262144): B = 902736658 (mod 4831838208), clock 29, endpoint 24127373 + 129140163 z. -/
def route214 : Chain :=
  ⟨⟨902736658, 4831838208⟩, 29, [], 29⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 902736658 4831838208 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 49036 (mod 262144): B = 903842578 (mod 4831838208), clock 29, endpoint 8052311 + 43046721 z. -/
def route215 : Chain :=
  ⟨⟨903842578, 4831838208⟩, 29, [], 29⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 903842578 4831838208 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 49142 (mod 262144): B = 905796370 (mod 4831838208), clock 29, endpoint 8069717 + 43046721 z. -/
def route216 : Chain :=
  ⟨⟨905796370, 4831838208⟩, 29, [], 29⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 905796370 4831838208 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 49217 (mod 262144): B = 907178770 (mod 4831838208), clock 29, endpoint 72738290 + 387420489 z. -/
def route217 : Chain :=
  ⟨⟨907178770, 4831838208⟩, 29, [], 29⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 907178770 4831838208 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 49353 (mod 262144): B = 909685522 (mod 4831838208), clock 29, endpoint 218817848 + 1162261467 z. -/
def route218 : Chain :=
  ⟨⟨909685522, 4831838208⟩, 29, [], 29⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 909685522 4831838208 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 49628 (mod 262144): B = 914754322 (mod 4831838208), clock 29, endpoint 2716508 + 14348907 z. -/
def route219 : Chain :=
  ⟨⟨914754322, 4831838208⟩, 29, [], 29⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 914754322 4831838208 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 49881 (mod 262144): B = 919417618 (mod 4831838208), clock 29, endpoint 221158829 + 1162261467 z. -/
def route220 : Chain :=
  ⟨⟨919417618, 4831838208⟩, 29, [], 29⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 919417618 4831838208 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 50036 (mod 262144): B = 922274578 (mod 4831838208), clock 29, endpoint 24649562 + 129140163 z. -/
def route221 : Chain :=
  ⟨⟨922274578, 4831838208⟩, 29, [], 29⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 922274578 4831838208 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 50317 (mod 262144): B = 927453970 (mod 4831838208), clock 29, endpoint 24787991 + 129140163 z. -/
def route222 : Chain :=
  ⟨⟨927453970, 4831838208⟩, 29, [], 29⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 927453970 4831838208 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 50392 (mod 262144): B = 928836370 (mod 4831838208), clock 29, endpoint 8274980 + 43046721 z. -/
def route223 : Chain :=
  ⟨⟨928836370, 4831838208⟩, 29, [], 29⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 928836370 4831838208 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 50744 (mod 262144): B = 935324434 (mod 4831838208), clock 29, endpoint 74995031 + 387420489 z. -/
def route224 : Chain :=
  ⟨⟨935324434, 4831838208⟩, 29, [], 29⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 935324434 4831838208 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 50959 (mod 262144): B = 939287314 (mod 4831838208), clock 29, endpoint 2789363 + 14348907 z. -/
def route225 : Chain :=
  ⟨⟨939287314, 4831838208⟩, 29, [], 29⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 939287314 4831838208 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 50996 (mod 262144): B = 939969298 (mod 4831838208), clock 29, endpoint 2791388 + 14348907 z. -/
def route226 : Chain :=
  ⟨⟨939969298, 4831838208⟩, 29, [], 29⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 939969298 4831838208 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 51326 (mod 262144): B = 946051858 (mod 4831838208), clock 29, endpoint 2809451 + 14348907 z. -/
def route227 : Chain :=
  ⟨⟨946051858, 4831838208⟩, 29, [], 29⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 946051858 4831838208 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 51329 (mod 262144): B = 946107154 (mod 4831838208), clock 29, endpoint 75859598 + 387420489 z. -/
def route228 : Chain :=
  ⟨⟨946107154, 4831838208⟩, 29, [], 29⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 946107154 4831838208 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 51401 (mod 262144): B = 947434258 (mod 4831838208), clock 29, endpoint 683694047 + 3486784401 z. -/
def route229 : Chain :=
  ⟨⟨947434258, 4831838208⟩, 29, [], 29⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 947434258 4831838208 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 51496 (mod 262144): B = 949185298 (mod 4831838208), clock 29, endpoint 684957647 + 3486784401 z. -/
def route230 : Chain :=
  ⟨⟨949185298, 4831838208⟩, 29, [], 29⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 949185298 4831838208 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 51582 (mod 262144): B = 950770450 (mod 4831838208), clock 29, endpoint 2823464 + 14348907 z. -/
def route231 : Chain :=
  ⟨⟨950770450, 4831838208⟩, 29, [], 29⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 950770450 4831838208 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 51791 (mod 262144): B = 954622738 (mod 4831838208), clock 29, endpoint 25514129 + 129140163 z. -/
def route232 : Chain :=
  ⟨⟨954622738, 4831838208⟩, 29, [], 29⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 954622738 4831838208 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 51949 (mod 262144): B = 957534994 (mod 4831838208), clock 29, endpoint 2843552 + 14348907 z. -/
def route233 : Chain :=
  ⟨⟨957534994, 4831838208⟩, 29, [], 29⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 957534994 4831838208 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 52120 (mod 262144): B = 960686866 (mod 4831838208), clock 29, endpoint 2852912 + 14348907 z. -/
def route234 : Chain :=
  ⟨⟨960686866, 4831838208⟩, 29, [], 29⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 960686866 4831838208 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 52457 (mod 262144): B = 966898450 (mod 4831838208), clock 29, endpoint 697739933 + 3486784401 z. -/
def route235 : Chain :=
  ⟨⟨966898450, 4831838208⟩, 29, [], 29⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 966898450 4831838208 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 52801 (mod 262144): B = 973239058 (mod 4831838208), clock 29, endpoint 26011685 + 129140163 z. -/
def route236 : Chain :=
  ⟨⟨973239058, 4831838208⟩, 29, [], 29⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 973239058 4831838208 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 52856 (mod 262144): B = 974252818 (mod 4831838208), clock 29, endpoint 78116339 + 387420489 z. -/
def route237 : Chain :=
  ⟨⟨974252818, 4831838208⟩, 29, [], 29⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 974252818 4831838208 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 53200 (mod 262144): B = 980593426 (mod 4831838208), clock 29, endpoint 26208245 + 129140163 z. -/
def route238 : Chain :=
  ⟨⟨980593426, 4831838208⟩, 29, [], 29⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 980593426 4831838208 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 53253 (mod 262144): B = 981570322 (mod 4831838208), clock 29, endpoint 26234354 + 129140163 z. -/
def route239 : Chain :=
  ⟨⟨981570322, 4831838208⟩, 29, [], 29⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 981570322 4831838208 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 53500 (mod 262144): B = 986123026 (mod 4831838208), clock 29, endpoint 26356034 + 129140163 z. -/
def route240 : Chain :=
  ⟨⟨986123026, 4831838208⟩, 29, [], 29⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 986123026 4831838208 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 53584 (mod 262144): B = 987671314 (mod 4831838208), clock 29, endpoint 79192244 + 387420489 z. -/
def route241 : Chain :=
  ⟨⟨987671314, 4831838208⟩, 29, [], 29⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 987671314 4831838208 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 53865 (mod 262144): B = 992850706 (mod 4831838208), clock 29, endpoint 79607531 + 387420489 z. -/
def route242 : Chain :=
  ⟨⟨992850706, 4831838208⟩, 29, [], 29⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 992850706 4831838208 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 53880 (mod 262144): B = 993127186 (mod 4831838208), clock 29, endpoint 26543234 + 129140163 z. -/
def route243 : Chain :=
  ⟨⟨993127186, 4831838208⟩, 29, [], 29⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 993127186 4831838208 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 53892 (mod 262144): B = 993348370 (mod 4831838208), clock 29, endpoint 26549147 + 129140163 z. -/
def route244 : Chain :=
  ⟨⟨993348370, 4831838208⟩, 29, [], 29⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 993348370 4831838208 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 54216 (mod 262144): B = 999320338 (mod 4831838208), clock 29, endpoint 80126273 + 387420489 z. -/
def route245 : Chain :=
  ⟨⟨999320338, 4831838208⟩, 29, [], 29⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 999320338 4831838208 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 54328 (mod 262144): B = 1001384722 (mod 4831838208), clock 29, endpoint 26763932 + 129140163 z. -/
def route246 : Chain :=
  ⟨⟨1001384722, 4831838208⟩, 29, [], 29⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1001384722 4831838208 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 54456 (mod 262144): B = 1003744018 (mod 4831838208), clock 29, endpoint 8942330 + 43046721 z. -/
def route247 : Chain :=
  ⟨⟨1003744018, 4831838208⟩, 29, [], 29⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1003744018 4831838208 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 54566 (mod 262144): B = 1005771538 (mod 4831838208), clock 29, endpoint 8960393 + 43046721 z. -/
def route248 : Chain :=
  ⟨⟨1005771538, 4831838208⟩, 29, [], 29⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1005771538 4831838208 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 55010 (mod 262144): B = 1013955346 (mod 4831838208), clock 29, endpoint 81299720 + 387420489 z. -/
def route249 : Chain :=
  ⟨⟨1013955346, 4831838208⟩, 29, [], 29⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1013955346 4831838208 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 55097 (mod 262144): B = 1015558930 (mod 4831838208), clock 29, endpoint 81428294 + 387420489 z. -/
def route250 : Chain :=
  ⟨⟨1015558930, 4831838208⟩, 29, [], 29⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1015558930 4831838208 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 55132 (mod 262144): B = 1016204050 (mod 4831838208), clock 29, endpoint 9053336 + 43046721 z. -/
def route251 : Chain :=
  ⟨⟨1016204050, 4831838208⟩, 29, [], 29⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1016204050 4831838208 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 55565 (mod 262144): B = 1024185106 (mod 4831838208), clock 29, endpoint 3041480 + 14348907 z. -/
def route252 : Chain :=
  ⟨⟨1024185106, 4831838208⟩, 29, [], 29⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1024185106 4831838208 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 55584 (mod 262144): B = 1024535314 (mod 4831838208), clock 29, endpoint 9127559 + 43046721 z. -/
def route253 : Chain :=
  ⟨⟨1024535314, 4831838208⟩, 29, [], 29⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1024535314 4831838208 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 55742 (mod 262144): B = 1027447570 (mod 4831838208), clock 29, endpoint 9153506 + 43046721 z. -/
def route254 : Chain :=
  ⟨⟨1027447570, 4831838208⟩, 29, [], 29⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1027447570 4831838208 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 56264 (mod 262144): B = 1037069074 (mod 4831838208), clock 29, endpoint 9239222 + 43046721 z. -/
def route255 : Chain :=
  ⟨⟨1037069074, 4831838208⟩, 29, [], 29⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1037069074 4831838208 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 56268 (mod 262144): B = 1037142802 (mod 4831838208), clock 29, endpoint 9239879 + 43046721 z. -/
def route256 : Chain :=
  ⟨⟨1037142802, 4831838208⟩, 29, [], 29⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1037142802 4831838208 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 56591 (mod 262144): B = 1043096338 (mod 4831838208), clock 29, endpoint 3097640 + 14348907 z. -/
def route257 : Chain :=
  ⟨⟨1043096338, 4831838208⟩, 29, [], 29⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1043096338 4831838208 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 56873 (mod 262144): B = 1048294162 (mod 4831838208), clock 29, endpoint 28017677 + 129140163 z. -/
def route258 : Chain :=
  ⟨⟨1048294162, 4831838208⟩, 29, [], 29⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1048294162 4831838208 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 56877 (mod 262144): B = 1048367890 (mod 4831838208), clock 29, endpoint 28019648 + 129140163 z. -/
def route259 : Chain :=
  ⟨⟨1048367890, 4831838208⟩, 29, [], 29⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1048367890 4831838208 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 56887 (mod 262144): B = 1048552210 (mod 4831838208), clock 29, endpoint 9341525 + 43046721 z. -/
def route260 : Chain :=
  ⟨⟨1048552210, 4831838208⟩, 29, [], 29⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1048552210 4831838208 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 56892 (mod 262144): B = 1048644370 (mod 4831838208), clock 29, endpoint 28027037 + 129140163 z. -/
def route261 : Chain :=
  ⟨⟨1048644370, 4831838208⟩, 29, [], 29⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1048644370 4831838208 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 57058 (mod 262144): B = 1051704082 (mod 4831838208), clock 29, endpoint 9369605 + 43046721 z. -/
def route262 : Chain :=
  ⟨⟨1051704082, 4831838208⟩, 29, [], 29⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1051704082 4831838208 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 57214 (mod 262144): B = 1054579474 (mod 4831838208), clock 29, endpoint 3131741 + 14348907 z. -/
def route263 : Chain :=
  ⟨⟨1054579474, 4831838208⟩, 29, [], 29⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1054579474 4831838208 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 57263 (mod 262144): B = 1055482642 (mod 4831838208), clock 29, endpoint 3134423 + 14348907 z. -/
def route264 : Chain :=
  ⟨⟨1055482642, 4831838208⟩, 29, [], 29⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1055482642 4831838208 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 57710 (mod 262144): B = 1063721746 (mod 4831838208), clock 29, endpoint 28430009 + 129140163 z. -/
def route265 : Chain :=
  ⟨⟨1063721746, 4831838208⟩, 29, [], 29⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1063721746 4831838208 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 58208 (mod 262144): B = 1072900882 (mod 4831838208), clock 29, endpoint 86026016 + 387420489 z. -/
def route266 : Chain :=
  ⟨⟨1072900882, 4831838208⟩, 29, [], 29⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1072900882 4831838208 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 58229 (mod 262144): B = 1073287954 (mod 4831838208), clock 29, endpoint 28685684 + 129140163 z. -/
def route267 : Chain :=
  ⟨⟨1073287954, 4831838208⟩, 29, [], 29⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1073287954 4831838208 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 58289 (mod 262144): B = 1074393874 (mod 4831838208), clock 29, endpoint 86145725 + 387420489 z. -/
def route268 : Chain :=
  ⟨⟨1074393874, 4831838208⟩, 29, [], 29⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1074393874 4831838208 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 58974 (mod 262144): B = 1087019794 (mod 4831838208), clock 29, endpoint 29052695 + 129140163 z. -/
def route269 : Chain :=
  ⟨⟨1087019794, 4831838208⟩, 29, [], 29⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1087019794 4831838208 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 59112 (mod 262144): B = 1089563410 (mod 4831838208), clock 29, endpoint 87362030 + 387420489 z. -/
def route270 : Chain :=
  ⟨⟨1089563410, 4831838208⟩, 29, [], 29⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1089563410 4831838208 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 59201 (mod 262144): B = 1091203858 (mod 4831838208), clock 29, endpoint 87493562 + 387420489 z. -/
def route271 : Chain :=
  ⟨⟨1091203858, 4831838208⟩, 29, [], 29⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1091203858 4831838208 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 59589 (mod 262144): B = 1098355474 (mod 4831838208), clock 29, endpoint 29355662 + 129140163 z. -/
def route272 : Chain :=
  ⟨⟨1098355474, 4831838208⟩, 29, [], 29⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1098355474 4831838208 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 59832 (mod 262144): B = 1102834450 (mod 4831838208), clock 29, endpoint 29475371 + 129140163 z. -/
def route273 : Chain :=
  ⟨⟨1102834450, 4831838208⟩, 29, [], 29⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1102834450 4831838208 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 59889 (mod 262144): B = 1103885074 (mod 4831838208), clock 29, endpoint 29503451 + 129140163 z. -/
def route274 : Chain :=
  ⟨⟨1103885074, 4831838208⟩, 29, [], 29⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1103885074 4831838208 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 59926 (mod 262144): B = 1104567058 (mod 4831838208), clock 29, endpoint 3280187 + 14348907 z. -/
def route275 : Chain :=
  ⟨⟨1104567058, 4831838208⟩, 29, [], 29⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1104567058 4831838208 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 60036 (mod 262144): B = 1106594578 (mod 4831838208), clock 29, endpoint 3286208 + 14348907 z. -/
def route276 : Chain :=
  ⟨⟨1106594578, 4831838208⟩, 29, [], 29⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1106594578 4831838208 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 60265 (mod 262144): B = 1110815506 (mod 4831838208), clock 29, endpoint 29688680 + 129140163 z. -/
def route277 : Chain :=
  ⟨⟨1110815506, 4831838208⟩, 29, [], 29⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1110815506 4831838208 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 60422 (mod 262144): B = 1113709330 (mod 4831838208), clock 29, endpoint 29766023 + 129140163 z. -/
def route278 : Chain :=
  ⟨⟨1113709330, 4831838208⟩, 29, [], 29⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1113709330 4831838208 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 60440 (mod 262144): B = 1114041106 (mod 4831838208), clock 29, endpoint 29774891 + 129140163 z. -/
def route279 : Chain :=
  ⟨⟨1114041106, 4831838208⟩, 29, [], 29⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1114041106 4831838208 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 60788 (mod 262144): B = 1120455442 (mod 4831838208), clock 29, endpoint 9982109 + 43046721 z. -/
def route280 : Chain :=
  ⟨⟨1120455442, 4831838208⟩, 29, [], 29⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1120455442 4831838208 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 60845 (mod 262144): B = 1121506066 (mod 4831838208), clock 29, endpoint 9991469 + 43046721 z. -/
def route281 : Chain :=
  ⟨⟨1121506066, 4831838208⟩, 29, [], 29⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1121506066 4831838208 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 60910 (mod 262144): B = 1122704146 (mod 4831838208), clock 29, endpoint 10002143 + 43046721 z. -/
def route282 : Chain :=
  ⟨⟨1122704146, 4831838208⟩, 29, [], 29⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1122704146 4831838208 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 60945 (mod 262144): B = 1123349266 (mod 4831838208), clock 29, endpoint 30023669 + 129140163 z. -/
def route283 : Chain :=
  ⟨⟨1123349266, 4831838208⟩, 29, [], 29⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1123349266 4831838208 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 60985 (mod 262144): B = 1124086546 (mod 4831838208), clock 29, endpoint 90130121 + 387420489 z. -/
def route284 : Chain :=
  ⟨⟨1124086546, 4831838208⟩, 29, [], 29⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1124086546 4831838208 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 61016 (mod 262144): B = 1124657938 (mod 4831838208), clock 29, endpoint 10019549 + 43046721 z. -/
def route285 : Chain :=
  ⟨⟨1124657938, 4831838208⟩, 29, [], 29⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1124657938 4831838208 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 61057 (mod 262144): B = 1125413650 (mod 4831838208), clock 29, endpoint 90236531 + 387420489 z. -/
def route286 : Chain :=
  ⟨⟨1125413650, 4831838208⟩, 29, [], 29⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1125413650 4831838208 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 61069 (mod 262144): B = 1125634834 (mod 4831838208), clock 29, endpoint 10028252 + 43046721 z. -/
def route287 : Chain :=
  ⟨⟨1125634834, 4831838208⟩, 29, [], 29⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1125634834 4831838208 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 61112 (mod 262144): B = 1126427410 (mod 4831838208), clock 29, endpoint 270953444 + 1162261467 z. -/
def route288 : Chain :=
  ⟨⟨1126427410, 4831838208⟩, 29, [], 29⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1126427410 4831838208 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 61126 (mod 262144): B = 1126685458 (mod 4831838208), clock 29, endpoint 10037612 + 43046721 z. -/
def route289 : Chain :=
  ⟨⟨1126685458, 4831838208⟩, 29, [], 29⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1126685458 4831838208 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 61172 (mod 262144): B = 1127533330 (mod 4831838208), clock 29, endpoint 3348389 + 14348907 z. -/
def route290 : Chain :=
  ⟨⟨1127533330, 4831838208⟩, 29, [], 29⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1127533330 4831838208 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 61393 (mod 262144): B = 1131606802 (mod 4831838208), clock 29, endpoint 272199305 + 1162261467 z. -/
def route291 : Chain :=
  ⟨⟨1131606802, 4831838208⟩, 29, [], 29⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1131606802 4831838208 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 61716 (mod 262144): B = 1137560338 (mod 4831838208), clock 29, endpoint 10134497 + 43046721 z. -/
def route292 : Chain :=
  ⟨⟨1137560338, 4831838208⟩, 29, [], 29⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1137560338 4831838208 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 61830 (mod 262144): B = 1139661586 (mod 4831838208), clock 29, endpoint 30459647 + 129140163 z. -/
def route293 : Chain :=
  ⟨⟨1139661586, 4831838208⟩, 29, [], 29⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1139661586 4831838208 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 62700 (mod 262144): B = 1155697426 (mod 4831838208), clock 29, endpoint 30888236 + 129140163 z. -/
def route294 : Chain :=
  ⟨⟨1155697426, 4831838208⟩, 29, [], 29⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1155697426 4831838208 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 63105 (mod 262144): B = 1163162386 (mod 4831838208), clock 29, endpoint 10362584 + 43046721 z. -/
def route295 : Chain :=
  ⟨⟨1163162386, 4831838208⟩, 29, [], 29⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1163162386 4831838208 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 63341 (mod 262144): B = 1167512338 (mod 4831838208), clock 29, endpoint 10401338 + 43046721 z. -/
def route296 : Chain :=
  ⟨⟨1167512338, 4831838208⟩, 29, [], 29⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1167512338 4831838208 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 63733 (mod 262144): B = 1174737682 (mod 4831838208), clock 29, endpoint 31397123 + 129140163 z. -/
def route297 : Chain :=
  ⟨⟨1174737682, 4831838208⟩, 29, [], 29⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1174737682 4831838208 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 64172 (mod 262144): B = 1182829330 (mod 4831838208), clock 29, endpoint 94840166 + 387420489 z. -/
def route298 : Chain :=
  ⟨⟨1182829330, 4831838208⟩, 29, [], 29⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1182829330 4831838208 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 64803 (mod 262144): B = 1194459922 (mod 4831838208), clock 29, endpoint 10641413 + 43046721 z. -/
def route299 : Chain :=
  ⟨⟨1194459922, 4831838208⟩, 29, [], 29⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1194459922 4831838208 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 64911 (mod 262144): B = 1196450578 (mod 4831838208), clock 29, endpoint 31977443 + 129140163 z. -/
def route300 : Chain :=
  ⟨⟨1196450578, 4831838208⟩, 29, [], 29⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1196450578 4831838208 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 65316 (mod 262144): B = 1203915538 (mod 4831838208), clock 29, endpoint 10725653 + 43046721 z. -/
def route301 : Chain :=
  ⟨⟨1203915538, 4831838208⟩, 29, [], 29⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1203915538 4831838208 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 65697 (mod 262144): B = 1210938130 (mod 4831838208), clock 29, endpoint 32364650 + 129140163 z. -/
def route302 : Chain :=
  ⟨⟨1210938130, 4831838208⟩, 29, [], 29⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1210938130 4831838208 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 65769 (mod 262144): B = 1212265234 (mod 4831838208), clock 29, endpoint 32400119 + 129140163 z. -/
def route303 : Chain :=
  ⟨⟨1212265234, 4831838208⟩, 29, [], 29⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1212265234 4831838208 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 66102 (mod 262144): B = 1218403090 (mod 4831838208), clock 29, endpoint 10854722 + 43046721 z. -/
def route304 : Chain :=
  ⟨⟨1218403090, 4831838208⟩, 29, [], 29⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1218403090 4831838208 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 66220 (mod 262144): B = 1220578066 (mod 4831838208), clock 29, endpoint 10874099 + 43046721 z. -/
def route305 : Chain :=
  ⟨⟨1220578066, 4831838208⟩, 29, [], 29⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1220578066 4831838208 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 66224 (mod 262144): B = 1220651794 (mod 4831838208), clock 29, endpoint 10874756 + 43046721 z. -/
def route306 : Chain :=
  ⟨⟨1220651794, 4831838208⟩, 29, [], 29⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1220651794 4831838208 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 66449 (mod 262144): B = 1224798994 (mod 4831838208), clock 29, endpoint 32735108 + 129140163 z. -/
def route307 : Chain :=
  ⟨⟨1224798994, 4831838208⟩, 29, [], 29⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1224798994 4831838208 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 66456 (mod 262144): B = 1224928018 (mod 4831838208), clock 29, endpoint 10912853 + 43046721 z. -/
def route308 : Chain :=
  ⟨⟨1224928018, 4831838208⟩, 29, [], 29⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1224928018 4831838208 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 66633 (mod 262144): B = 1228190482 (mod 4831838208), clock 29, endpoint 98477255 + 387420489 z. -/
def route309 : Chain :=
  ⟨⟨1228190482, 4831838208⟩, 29, [], 29⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1228190482 4831838208 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 66782 (mod 262144): B = 1230936850 (mod 4831838208), clock 29, endpoint 10966385 + 43046721 z. -/
def route310 : Chain :=
  ⟨⟨1230936850, 4831838208⟩, 29, [], 29⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1230936850 4831838208 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 66958 (mod 262144): B = 1234180882 (mod 4831838208), clock 29, endpoint 32985857 + 129140163 z. -/
def route311 : Chain :=
  ⟨⟨1234180882, 4831838208⟩, 29, [], 29⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1234180882 4831838208 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 67012 (mod 262144): B = 1235176210 (mod 4831838208), clock 29, endpoint 33012461 + 129140163 z. -/
def route312 : Chain :=
  ⟨⟨1235176210, 4831838208⟩, 29, [], 29⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1235176210 4831838208 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 67063 (mod 262144): B = 1236116242 (mod 4831838208), clock 29, endpoint 11012528 + 43046721 z. -/
def route313 : Chain :=
  ⟨⟨1236116242, 4831838208⟩, 29, [], 29⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1236116242 4831838208 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 67629 (mod 262144): B = 1246548754 (mod 4831838208), clock 29, endpoint 11105471 + 43046721 z. -/
def route314 : Chain :=
  ⟨⟨1246548754, 4831838208⟩, 29, [], 29⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1246548754 4831838208 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 67672 (mod 262144): B = 1247341330 (mod 4831838208), clock 29, endpoint 300038357 + 1162261467 z. -/
def route315 : Chain :=
  ⟨⟨1247341330, 4831838208⟩, 29, [], 29⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1247341330 4831838208 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 67676 (mod 262144): B = 1247415058 (mod 4831838208), clock 29, endpoint 33339566 + 129140163 z. -/
def route316 : Chain :=
  ⟨⟨1247415058, 4831838208⟩, 29, [], 29⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1247415058 4831838208 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 67767 (mod 262144): B = 1249092370 (mod 4831838208), clock 29, endpoint 33384395 + 129140163 z. -/
def route317 : Chain :=
  ⟨⟨1249092370, 4831838208⟩, 29, [], 29⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1249092370 4831838208 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 67784 (mod 262144): B = 1249405714 (mod 4831838208), clock 29, endpoint 100178309 + 387420489 z. -/
def route318 : Chain :=
  ⟨⟨1249405714, 4831838208⟩, 29, [], 29⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1249405714 4831838208 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 68028 (mod 262144): B = 1253903122 (mod 4831838208), clock 29, endpoint 11170991 + 43046721 z. -/
def route319 : Chain :=
  ⟨⟨1253903122, 4831838208⟩, 29, [], 29⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1253903122 4831838208 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 68276 (mod 262144): B = 1258474258 (mod 4831838208), clock 29, endpoint 11211716 + 43046721 z. -/
def route320 : Chain :=
  ⟨⟨1258474258, 4831838208⟩, 29, [], 29⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1258474258 4831838208 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 68862 (mod 262144): B = 1269275410 (mod 4831838208), clock 29, endpoint 11307944 + 43046721 z. -/
def route321 : Chain :=
  ⟨⟨1269275410, 4831838208⟩, 29, [], 29⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1269275410 4831838208 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 69089 (mod 262144): B = 1273459474 (mod 4831838208), clock 29, endpoint 34035653 + 129140163 z. -/
def route322 : Chain :=
  ⟨⟨1273459474, 4831838208⟩, 29, [], 29⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1273459474 4831838208 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 69101 (mod 262144): B = 1273680658 (mod 4831838208), clock 29, endpoint 34041566 + 129140163 z. -/
def route323 : Chain :=
  ⟨⟨1273680658, 4831838208⟩, 29, [], 29⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1273680658 4831838208 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 69486 (mod 262144): B = 1280776978 (mod 4831838208), clock 29, endpoint 102693683 + 387420489 z. -/
def route324 : Chain :=
  ⟨⟨1280776978, 4831838208⟩, 29, [], 29⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1280776978 4831838208 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 69492 (mod 262144): B = 1280887570 (mod 4831838208), clock 29, endpoint 34234184 + 129140163 z. -/
def route325 : Chain :=
  ⟨⟨1280887570, 4831838208⟩, 29, [], 29⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1280887570 4831838208 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 69673 (mod 262144): B = 1284223762 (mod 4831838208), clock 29, endpoint 102970046 + 387420489 z. -/
def route326 : Chain :=
  ⟨⟨1284223762, 4831838208⟩, 29, [], 29⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1284223762 4831838208 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 69763 (mod 262144): B = 1285882642 (mod 4831838208), clock 29, endpoint 103103057 + 387420489 z. -/
def route327 : Chain :=
  ⟨⟨1285882642, 4831838208⟩, 29, [], 29⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1285882642 4831838208 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 70661 (mod 262144): B = 1302434578 (mod 4831838208), clock 29, endpoint 104430203 + 387420489 z. -/
def route328 : Chain :=
  ⟨⟨1302434578, 4831838208⟩, 29, [], 29⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1302434578 4831838208 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 70692 (mod 262144): B = 1303005970 (mod 4831838208), clock 29, endpoint 34825340 + 129140163 z. -/
def route329 : Chain :=
  ⟨⟨1303005970, 4831838208⟩, 29, [], 29⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1303005970 4831838208 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 70732 (mod 262144): B = 1303743250 (mod 4831838208), clock 29, endpoint 104535137 + 387420489 z. -/
def route330 : Chain :=
  ⟨⟨1303743250, 4831838208⟩, 29, [], 29⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1303743250 4831838208 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 71233 (mod 262144): B = 1312977682 (mod 4831838208), clock 29, endpoint 105275558 + 387420489 z. -/
def route331 : Chain :=
  ⟨⟨1312977682, 4831838208⟩, 29, [], 29⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1312977682 4831838208 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 71534 (mod 262144): B = 1318525714 (mod 4831838208), clock 29, endpoint 11746712 + 43046721 z. -/
def route332 : Chain :=
  ⟨⟨1318525714, 4831838208⟩, 29, [], 29⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1318525714 4831838208 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 71736 (mod 262144): B = 1322248978 (mod 4831838208), clock 29, endpoint 106018937 + 387420489 z. -/
def route333 : Chain :=
  ⟨⟨1322248978, 4831838208⟩, 29, [], 29⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1322248978 4831838208 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 72100 (mod 262144): B = 1328958226 (mod 4831838208), clock 29, endpoint 11839655 + 43046721 z. -/
def route334 : Chain :=
  ⟨⟨1328958226, 4831838208⟩, 29, [], 29⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1328958226 4831838208 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 72272 (mod 262144): B = 1332128530 (mod 4831838208), clock 29, endpoint 35603696 + 129140163 z. -/
def route335 : Chain :=
  ⟨⟨1332128530, 4831838208⟩, 29, [], 29⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1332128530 4831838208 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 72629 (mod 262144): B = 1338708754 (mod 4831838208), clock 29, endpoint 35779565 + 129140163 z. -/
def route336 : Chain :=
  ⟨⟨1338708754, 4831838208⟩, 29, [], 29⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1338708754 4831838208 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 72656 (mod 262144): B = 1339206418 (mod 4831838208), clock 29, endpoint 35792867 + 129140163 z. -/
def route337 : Chain :=
  ⟨⟨1339206418, 4831838208⟩, 29, [], 29⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1339206418 4831838208 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 72780 (mod 262144): B = 1341491986 (mod 4831838208), clock 29, endpoint 11951318 + 43046721 z. -/
def route338 : Chain :=
  ⟨⟨1341491986, 4831838208⟩, 29, [], 29⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1341491986 4831838208 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 72876 (mod 262144): B = 1343261458 (mod 4831838208), clock 29, endpoint 323111207 + 1162261467 z. -/
def route339 : Chain :=
  ⟨⟨1343261458, 4831838208⟩, 29, [], 29⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1343261458 4831838208 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 73102 (mod 262144): B = 1347427090 (mod 4831838208), clock 29, endpoint 108037739 + 387420489 z. -/
def route340 : Chain :=
  ⟨⟨1347427090, 4831838208⟩, 29, [], 29⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1347427090 4831838208 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 73156 (mod 262144): B = 1348422418 (mod 4831838208), clock 29, endpoint 4004354 + 14348907 z. -/
def route341 : Chain :=
  ⟨⟨1348422418, 4831838208⟩, 29, [], 29⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1348422418 4831838208 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 73572 (mod 262144): B = 1356090130 (mod 4831838208), clock 29, endpoint 36244118 + 129140163 z. -/
def route342 : Chain :=
  ⟨⟨1356090130, 4831838208⟩, 29, [], 29⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1356090130 4831838208 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 73590 (mod 262144): B = 1356421906 (mod 4831838208), clock 29, endpoint 12084329 + 43046721 z. -/
def route343 : Chain :=
  ⟨⟨1356421906, 4831838208⟩, 29, [], 29⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1356421906 4831838208 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 73593 (mod 262144): B = 1356477202 (mod 4831838208), clock 29, endpoint 108763382 + 387420489 z. -/
def route344 : Chain :=
  ⟨⟨1356477202, 4831838208⟩, 29, [], 29⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1356477202 4831838208 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 73613 (mod 262144): B = 1356845842 (mod 4831838208), clock 29, endpoint 36264314 + 129140163 z. -/
def route345 : Chain :=
  ⟨⟨1356845842, 4831838208⟩, 29, [], 29⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1356845842 4831838208 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 74136 (mod 262144): B = 1366485778 (mod 4831838208), clock 29, endpoint 12173987 + 43046721 z. -/
def route346 : Chain :=
  ⟨⟨1366485778, 4831838208⟩, 29, [], 29⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1366485778 4831838208 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 74174 (mod 262144): B = 1367186194 (mod 4831838208), clock 29, endpoint 1353359 + 4782969 z. -/
def route347 : Chain :=
  ⟨⟨1367186194, 4831838208⟩, 29, [], 29⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1367186194 4831838208 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 74233 (mod 262144): B = 1368273682 (mod 4831838208), clock 29, endpoint 329127698 + 1162261467 z. -/
def route348 : Chain :=
  ⟨⟨1368273682, 4831838208⟩, 29, [], 29⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1368273682 4831838208 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 74236 (mod 262144): B = 1368328978 (mod 4831838208), clock 29, endpoint 36571223 + 129140163 z. -/
def route349 : Chain :=
  ⟨⟨1368328978, 4831838208⟩, 29, [], 29⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1368328978 4831838208 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 74292 (mod 262144): B = 1369361170 (mod 4831838208), clock 29, endpoint 4066535 + 14348907 z. -/
def route350 : Chain :=
  ⟨⟨1369361170, 4831838208⟩, 29, [], 29⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1369361170 4831838208 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 74372 (mod 262144): B = 1370835730 (mod 4831838208), clock 29, endpoint 12212741 + 43046721 z. -/
def route351 : Chain :=
  ⟨⟨1370835730, 4831838208⟩, 29, [], 29⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1370835730 4831838208 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 74812 (mod 262144): B = 1378945810 (mod 4831838208), clock 29, endpoint 12284993 + 43046721 z. -/
def route352 : Chain :=
  ⟨⟨1378945810, 4831838208⟩, 29, [], 29⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1378945810 4831838208 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 75001 (mod 262144): B = 1382429458 (mod 4831838208), clock 29, endpoint 110844254 + 387420489 z. -/
def route353 : Chain :=
  ⟨⟨1382429458, 4831838208⟩, 29, [], 29⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1382429458 4831838208 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 75245 (mod 262144): B = 1386926866 (mod 4831838208), clock 29, endpoint 4118699 + 14348907 z. -/
def route354 : Chain :=
  ⟨⟨1386926866, 4831838208⟩, 29, [], 29⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1386926866 4831838208 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 75350 (mod 262144): B = 1388862226 (mod 4831838208), clock 29, endpoint 37120013 + 129140163 z. -/
def route355 : Chain :=
  ⟨⟨1388862226, 4831838208⟩, 29, [], 29⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1388862226 4831838208 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 75637 (mod 262144): B = 1394152210 (mod 4831838208), clock 29, endpoint 111784193 + 387420489 z. -/
def route356 : Chain :=
  ⟨⟨1394152210, 4831838208⟩, 29, [], 29⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1394152210 4831838208 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 75641 (mod 262144): B = 1394225938 (mod 4831838208), clock 29, endpoint 335370314 + 1162261467 z. -/
def route357 : Chain :=
  ⟨⟨1394225938, 4831838208⟩, 29, [], 29⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1394225938 4831838208 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 76054 (mod 262144): B = 1401838354 (mod 4831838208), clock 29, endpoint 12488942 + 43046721 z. -/
def route358 : Chain :=
  ⟨⟨1401838354, 4831838208⟩, 29, [], 29⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1401838354 4831838208 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 76089 (mod 262144): B = 1402483474 (mod 4831838208), clock 29, endpoint 112452200 + 387420489 z. -/
def route359 : Chain :=
  ⟨⟨1402483474, 4831838208⟩, 29, [], 29⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1402483474 4831838208 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 76281 (mod 262144): B = 1406022418 (mod 4831838208), clock 29, endpoint 1014623597 + 3486784401 z. -/
def route360 : Chain :=
  ⟨⟨1406022418, 4831838208⟩, 29, [], 29⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1406022418 4831838208 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 76344 (mod 262144): B = 1407183634 (mod 4831838208), clock 29, endpoint 37609688 + 129140163 z. -/
def route361 : Chain :=
  ⟨⟨1407183634, 4831838208⟩, 29, [], 29⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1407183634 4831838208 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 76632 (mod 262144): B = 1412492050 (mod 4831838208), clock 29, endpoint 12583856 + 43046721 z. -/
def route362 : Chain :=
  ⟨⟨1412492050, 4831838208⟩, 29, [], 29⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1412492050 4831838208 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 76777 (mod 262144): B = 1415164690 (mod 4831838208), clock 29, endpoint 37822997 + 129140163 z. -/
def route363 : Chain :=
  ⟨⟨1415164690, 4831838208⟩, 29, [], 29⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1415164690 4831838208 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 76796 (mod 262144): B = 1415514898 (mod 4831838208), clock 29, endpoint 37832357 + 129140163 z. -/
def route364 : Chain :=
  ⟨⟨1415514898, 4831838208⟩, 29, [], 29⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1415514898 4831838208 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 77137 (mod 262144): B = 1421800210 (mod 4831838208), clock 29, endpoint 114001031 + 387420489 z. -/
def route365 : Chain :=
  ⟨⟨1421800210, 4831838208⟩, 29, [], 29⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1421800210 4831838208 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 77300 (mod 262144): B = 1424804626 (mod 4831838208), clock 29, endpoint 12693548 + 43046721 z. -/
def route366 : Chain :=
  ⟨⟨1424804626, 4831838208⟩, 29, [], 29⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1424804626 4831838208 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 77512 (mod 262144): B = 1428712210 (mod 4831838208), clock 29, endpoint 114555242 + 387420489 z. -/
def route367 : Chain :=
  ⟨⟨1428712210, 4831838208⟩, 29, [], 29⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1428712210 4831838208 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 77628 (mod 262144): B = 1430850322 (mod 4831838208), clock 29, endpoint 38242226 + 129140163 z. -/
def route368 : Chain :=
  ⟨⟨1430850322, 4831838208⟩, 29, [], 29⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1430850322 4831838208 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 77822 (mod 262144): B = 1434426130 (mod 4831838208), clock 29, endpoint 4259756 + 14348907 z. -/
def route369 : Chain :=
  ⟨⟨1434426130, 4831838208⟩, 29, [], 29⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1434426130 4831838208 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 78193 (mod 262144): B = 1441264402 (mod 4831838208), clock 29, endpoint 115561685 + 387420489 z. -/
def route370 : Chain :=
  ⟨⟨1441264402, 4831838208⟩, 29, [], 29⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1441264402 4831838208 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 78380 (mod 262144): B = 1444711186 (mod 4831838208), clock 29, endpoint 38612684 + 129140163 z. -/
def route371 : Chain :=
  ⟨⟨1444711186, 4831838208⟩, 29, [], 29⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1444711186 4831838208 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 78569 (mod 262144): B = 1448194834 (mod 4831838208), clock 29, endpoint 116117372 + 387420489 z. -/
def route372 : Chain :=
  ⟨⟨1448194834, 4831838208⟩, 29, [], 29⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1448194834 4831838208 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 78697 (mod 262144): B = 1450554130 (mod 4831838208), clock 29, endpoint 116306543 + 387420489 z. -/
def route373 : Chain :=
  ⟨⟨1450554130, 4831838208⟩, 29, [], 29⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1450554130 4831838208 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 78937 (mod 262144): B = 1454977810 (mod 4831838208), clock 29, endpoint 12962360 + 43046721 z. -/
def route374 : Chain :=
  ⟨⟨1454977810, 4831838208⟩, 29, [], 29⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1454977810 4831838208 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 79073 (mod 262144): B = 1457484562 (mod 4831838208), clock 29, endpoint 116862230 + 387420489 z. -/
def route375 : Chain :=
  ⟨⟨1457484562, 4831838208⟩, 29, [], 29⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1457484562 4831838208 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 79279 (mod 262144): B = 1461281554 (mod 4831838208), clock 29, endpoint 13018520 + 43046721 z. -/
def route376 : Chain :=
  ⟨⟨1461281554, 4831838208⟩, 29, [], 29⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1461281554 4831838208 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 79393 (mod 262144): B = 1463382802 (mod 4831838208), clock 29, endpoint 13037240 + 43046721 z. -/
def route377 : Chain :=
  ⟨⟨1463382802, 4831838208⟩, 29, [], 29⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1463382802 4831838208 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 79436 (mod 262144): B = 1464175378 (mod 4831838208), clock 29, endpoint 352196120 + 1162261467 z. -/
def route378 : Chain :=
  ⟨⟨1464175378, 4831838208⟩, 29, [], 29⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1464175378 4831838208 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 79560 (mod 262144): B = 1466460946 (mod 4831838208), clock 29, endpoint 13064663 + 43046721 z. -/
def route379 : Chain :=
  ⟨⟨1466460946, 4831838208⟩, 29, [], 29⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1466460946 4831838208 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 79561 (mod 262144): B = 1466479378 (mod 4831838208), clock 29, endpoint 352750322 + 1162261467 z. -/
def route380 : Chain :=
  ⟨⟨1466479378, 4831838208⟩, 29, [], 29⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1466479378 4831838208 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 79716 (mod 262144): B = 1469336338 (mod 4831838208), clock 29, endpoint 4363427 + 14348907 z. -/
def route381 : Chain :=
  ⟨⟨1469336338, 4831838208⟩, 29, [], 29⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1469336338 4831838208 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 79793 (mod 262144): B = 1470755602 (mod 4831838208), clock 29, endpoint 39308771 + 129140163 z. -/
def route382 : Chain :=
  ⟨⟨1470755602, 4831838208⟩, 29, [], 29⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1470755602 4831838208 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 79936 (mod 262144): B = 1473391378 (mod 4831838208), clock 29, endpoint 4375469 + 14348907 z. -/
def route383 : Chain :=
  ⟨⟨1473391378, 4831838208⟩, 29, [], 29⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1473391378 4831838208 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 80173 (mod 262144): B = 1477759762 (mod 4831838208), clock 29, endpoint 39495971 + 129140163 z. -/
def route384 : Chain :=
  ⟨⟨1477759762, 4831838208⟩, 29, [], 29⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1477759762 4831838208 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 80697 (mod 262144): B = 1487418130 (mod 4831838208), clock 29, endpoint 39754109 + 129140163 z. -/
def route385 : Chain :=
  ⟨⟨1487418130, 4831838208⟩, 29, [], 29⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1487418130 4831838208 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 80975 (mod 262144): B = 1492542226 (mod 4831838208), clock 29, endpoint 39891062 + 129140163 z. -/
def route386 : Chain :=
  ⟨⟨1492542226, 4831838208⟩, 29, [], 29⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1492542226 4831838208 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 81058 (mod 262144): B = 1494072082 (mod 4831838208), clock 29, endpoint 39931949 + 129140163 z. -/
def route387 : Chain :=
  ⟨⟨1494072082, 4831838208⟩, 29, [], 29⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1494072082 4831838208 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 81140 (mod 262144): B = 1495583506 (mod 4831838208), clock 29, endpoint 119917037 + 387420489 z. -/
def route388 : Chain :=
  ⟨⟨1495583506, 4831838208⟩, 29, [], 29⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1495583506 4831838208 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 81182 (mod 262144): B = 1496357650 (mod 4831838208), clock 29, endpoint 4443671 + 14348907 z. -/
def route389 : Chain :=
  ⟨⟨1496357650, 4831838208⟩, 29, [], 29⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1496357650 4831838208 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 82213 (mod 262144): B = 1515361042 (mod 4831838208), clock 29, endpoint 121502810 + 387420489 z. -/
def route390 : Chain :=
  ⟨⟨1515361042, 4831838208⟩, 29, [], 29⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1515361042 4831838208 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 82281 (mod 262144): B = 1516614418 (mod 4831838208), clock 29, endpoint 40534436 + 129140163 z. -/
def route391 : Chain :=
  ⟨⟨1516614418, 4831838208⟩, 29, [], 29⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1516614418 4831838208 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 82532 (mod 262144): B = 1521240850 (mod 4831838208), clock 29, endpoint 13552697 + 43046721 z. -/
def route392 : Chain :=
  ⟨⟨1521240850, 4831838208⟩, 29, [], 29⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1521240850 4831838208 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 82614 (mod 262144): B = 1522752274 (mod 4831838208), clock 29, endpoint 13566161 + 43046721 z. -/
def route393 : Chain :=
  ⟨⟨1522752274, 4831838208⟩, 29, [], 29⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1522752274 4831838208 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 82657 (mod 262144): B = 1523544850 (mod 4831838208), clock 29, endpoint 40719665 + 129140163 z. -/
def route394 : Chain :=
  ⟨⟨1523544850, 4831838208⟩, 29, [], 29⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1523544850 4831838208 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 82785 (mod 262144): B = 1525904146 (mod 4831838208), clock 29, endpoint 13594241 + 43046721 z. -/
def route395 : Chain :=
  ⟨⟨1525904146, 4831838208⟩, 29, [], 29⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1525904146 4831838208 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 82936 (mod 262144): B = 1528687378 (mod 4831838208), clock 29, endpoint 1103141936 + 3486784401 z. -/
def route396 : Chain :=
  ⟨⟨1528687378, 4831838208⟩, 29, [], 29⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1528687378 4831838208 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 82990 (mod 262144): B = 1529682706 (mod 4831838208), clock 29, endpoint 4542635 + 14348907 z. -/
def route397 : Chain :=
  ⟨⟨1529682706, 4831838208⟩, 29, [], 29⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1529682706 4831838208 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 83170 (mod 262144): B = 1533000466 (mod 4831838208), clock 29, endpoint 40972385 + 129140163 z. -/
def route398 : Chain :=
  ⟨⟨1533000466, 4831838208⟩, 29, [], 29⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1533000466 4831838208 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 83808 (mod 262144): B = 1544760082 (mod 4831838208), clock 29, endpoint 41286683 + 129140163 z. -/
def route399 : Chain :=
  ⟨⟨1544760082, 4831838208⟩, 29, [], 29⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1544760082 4831838208 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 83973 (mod 262144): B = 1547801362 (mod 4831838208), clock 29, endpoint 124103900 + 387420489 z. -/
def route400 : Chain :=
  ⟨⟨1547801362, 4831838208⟩, 29, [], 29⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1547801362 4831838208 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 84108 (mod 262144): B = 1550289682 (mod 4831838208), clock 29, endpoint 13811492 + 43046721 z. -/
def route401 : Chain :=
  ⟨⟨1550289682, 4831838208⟩, 29, [], 29⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1550289682 4831838208 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 84131 (mod 262144): B = 1550713618 (mod 4831838208), clock 29, endpoint 41445803 + 129140163 z. -/
def route402 : Chain :=
  ⟨⟨1550713618, 4831838208⟩, 29, [], 29⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1550713618 4831838208 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 84236 (mod 262144): B = 1552648978 (mod 4831838208), clock 29, endpoint 4610837 + 14348907 z. -/
def route403 : Chain :=
  ⟨⟨1552648978, 4831838208⟩, 29, [], 29⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1552648978 4831838208 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 84469 (mod 262144): B = 1556943634 (mod 4831838208), clock 29, endpoint 41612312 + 129140163 z. -/
def route404 : Chain :=
  ⟨⟨1556943634, 4831838208⟩, 29, [], 29⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1556943634 4831838208 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 84524 (mod 262144): B = 1557957394 (mod 4831838208), clock 29, endpoint 124918220 + 387420489 z. -/
def route405 : Chain :=
  ⟨⟨1557957394, 4831838208⟩, 29, [], 29⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1557957394 4831838208 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 84953 (mod 262144): B = 1565864722 (mod 4831838208), clock 29, endpoint 125552234 + 387420489 z. -/
def route406 : Chain :=
  ⟨⟨1565864722, 4831838208⟩, 29, [], 29⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1565864722 4831838208 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 85048 (mod 262144): B = 1567615762 (mod 4831838208), clock 29, endpoint 125692634 + 387420489 z. -/
def route407 : Chain :=
  ⟨⟨1567615762, 4831838208⟩, 29, [], 29⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1567615762 4831838208 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 85153 (mod 262144): B = 1569551122 (mod 4831838208), clock 29, endpoint 41949272 + 129140163 z. -/
def route408 : Chain :=
  ⟨⟨1569551122, 4831838208⟩, 29, [], 29⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1569551122 4831838208 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 85880 (mod 262144): B = 1582951186 (mod 4831838208), clock 29, endpoint 126922241 + 387420489 z. -/
def route409 : Chain :=
  ⟨⟨1582951186, 4831838208⟩, 29, [], 29⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1582951186 4831838208 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 86182 (mod 262144): B = 1588517650 (mod 4831838208), clock 29, endpoint 42456188 + 129140163 z. -/
def route410 : Chain :=
  ⟨⟨1588517650, 4831838208⟩, 29, [], 29⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1588517650 4831838208 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 87119 (mod 262144): B = 1605788434 (mod 4831838208), clock 29, endpoint 4768643 + 14348907 z. -/
def route411 : Chain :=
  ⟨⟨1605788434, 4831838208⟩, 29, [], 29⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1605788434 4831838208 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 87132 (mod 262144): B = 1606028050 (mod 4831838208), clock 29, endpoint 42924188 + 129140163 z. -/
def route412 : Chain :=
  ⟨⟨1606028050, 4831838208⟩, 29, [], 29⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1606028050 4831838208 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 87185 (mod 262144): B = 1607004946 (mod 4831838208), clock 29, endpoint 42950297 + 129140163 z. -/
def route413 : Chain :=
  ⟨⟨1607004946, 4831838208⟩, 29, [], 29⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1607004946 4831838208 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 87208 (mod 262144): B = 1607428882 (mod 4831838208), clock 29, endpoint 128884880 + 387420489 z. -/
def route414 : Chain :=
  ⟨⟨1607428882, 4831838208⟩, 29, [], 29⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1607428882 4831838208 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 87294 (mod 262144): B = 1609014034 (mod 4831838208), clock 29, endpoint 1592741 + 4782969 z. -/
def route415 : Chain :=
  ⟨⟨1609014034, 4831838208⟩, 29, [], 29⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1609014034 4831838208 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 87492 (mod 262144): B = 1612663570 (mod 4831838208), clock 29, endpoint 14367179 + 43046721 z. -/
def route416 : Chain :=
  ⟨⟨1612663570, 4831838208⟩, 29, [], 29⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1612663570 4831838208 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 87612 (mod 262144): B = 1614875410 (mod 4831838208), clock 29, endpoint 129481949 + 387420489 z. -/
def route417 : Chain :=
  ⟨⟨1614875410, 4831838208⟩, 29, [], 29⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1614875410 4831838208 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 87745 (mod 262144): B = 1617326866 (mod 4831838208), clock 29, endpoint 129678509 + 387420489 z. -/
def route418 : Chain :=
  ⟨⟨1617326866, 4831838208⟩, 29, [], 29⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1617326866 4831838208 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 87828 (mod 262144): B = 1618856722 (mod 4831838208), clock 29, endpoint 43267061 + 129140163 z. -/
def route419 : Chain :=
  ⟨⟨1618856722, 4831838208⟩, 29, [], 29⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1618856722 4831838208 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 88145 (mod 262144): B = 1624699666 (mod 4831838208), clock 29, endpoint 130269665 + 387420489 z. -/
def route420 : Chain :=
  ⟨⟨1624699666, 4831838208⟩, 29, [], 29⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1624699666 4831838208 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 88161 (mod 262144): B = 1624994578 (mod 4831838208), clock 29, endpoint 43431104 + 129140163 z. -/
def route421 : Chain :=
  ⟨⟨1624994578, 4831838208⟩, 29, [], 29⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1624994578 4831838208 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 88335 (mod 262144): B = 1628201746 (mod 4831838208), clock 29, endpoint 14505608 + 43046721 z. -/
def route422 : Chain :=
  ⟨⟨1628201746, 4831838208⟩, 29, [], 29⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1628201746 4831838208 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 88521 (mod 262144): B = 1631630098 (mod 4831838208), clock 29, endpoint 130825352 + 387420489 z. -/
def route423 : Chain :=
  ⟨⟨1631630098, 4831838208⟩, 29, [], 29⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1631630098 4831838208 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 88712 (mod 262144): B = 1635150610 (mod 4831838208), clock 29, endpoint 43702544 + 129140163 z. -/
def route424 : Chain :=
  ⟨⟨1635150610, 4831838208⟩, 29, [], 29⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1635150610 4831838208 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 88949 (mod 262144): B = 1639518994 (mod 4831838208), clock 29, endpoint 131457890 + 387420489 z. -/
def route425 : Chain :=
  ⟨⟨1639518994, 4831838208⟩, 29, [], 29⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1639518994 4831838208 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 88958 (mod 262144): B = 1639684882 (mod 4831838208), clock 29, endpoint 14607911 + 43046721 z. -/
def route426 : Chain :=
  ⟨⟨1639684882, 4831838208⟩, 29, [], 29⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1639684882 4831838208 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 89025 (mod 262144): B = 1640919826 (mod 4831838208), clock 29, endpoint 131570210 + 387420489 z. -/
def route427 : Chain :=
  ⟨⟨1640919826, 4831838208⟩, 29, [], 29⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1640919826 4831838208 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 89441 (mod 262144): B = 1648587538 (mod 4831838208), clock 29, endpoint 396555041 + 1162261467 z. -/
def route428 : Chain :=
  ⟨⟨1648587538, 4831838208⟩, 29, [], 29⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1648587538 4831838208 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 89455 (mod 262144): B = 1648845586 (mod 4831838208), clock 29, endpoint 14689523 + 43046721 z. -/
def route429 : Chain :=
  ⟨⟨1648845586, 4831838208⟩, 29, [], 29⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1648845586 4831838208 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 89574 (mod 262144): B = 1651038994 (mod 4831838208), clock 29, endpoint 44127191 + 129140163 z. -/
def route430 : Chain :=
  ⟨⟨1651038994, 4831838208⟩, 29, [], 29⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1651038994 4831838208 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 89581 (mod 262144): B = 1651168018 (mod 4831838208), clock 29, endpoint 14710214 + 43046721 z. -/
def route431 : Chain :=
  ⟨⟨1651168018, 4831838208⟩, 29, [], 29⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1651168018 4831838208 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 89905 (mod 262144): B = 1657139986 (mod 4831838208), clock 29, endpoint 44290253 + 129140163 z. -/
def route432 : Chain :=
  ⟨⟨1657139986, 4831838208⟩, 29, [], 29⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1657139986 4831838208 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 89929 (mod 262144): B = 1657582354 (mod 4831838208), clock 29, endpoint 132906224 + 387420489 z. -/
def route433 : Chain :=
  ⟨⟨1657582354, 4831838208⟩, 29, [], 29⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1657582354 4831838208 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 90057 (mod 262144): B = 1659941650 (mod 4831838208), clock 29, endpoint 399286181 + 1162261467 z. -/
def route434 : Chain :=
  ⟨⟨1659941650, 4831838208⟩, 29, [], 29⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1659941650 4831838208 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 90140 (mod 262144): B = 1661471506 (mod 4831838208), clock 29, endpoint 44406020 + 129140163 z. -/
def route435 : Chain :=
  ⟨⟨1661471506, 4831838208⟩, 29, [], 29⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1661471506 4831838208 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 90254 (mod 262144): B = 1663572754 (mod 4831838208), clock 29, endpoint 44462180 + 129140163 z. -/
def route436 : Chain :=
  ⟨⟨1663572754, 4831838208⟩, 29, [], 29⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1663572754 4831838208 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 90609 (mod 262144): B = 1670116114 (mod 4831838208), clock 29, endpoint 133911191 + 387420489 z. -/
def route437 : Chain :=
  ⟨⟨1670116114, 4831838208⟩, 29, [], 29⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1670116114 4831838208 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 91096 (mod 262144): B = 1679092498 (mod 4831838208), clock 29, endpoint 14958992 + 43046721 z. -/
def route438 : Chain :=
  ⟨⟨1679092498, 4831838208⟩, 29, [], 29⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1679092498 4831838208 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 91324 (mod 262144): B = 1683294994 (mod 4831838208), clock 29, endpoint 14996432 + 43046721 z. -/
def route439 : Chain :=
  ⟨⟨1683294994, 4831838208⟩, 29, [], 29⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1683294994 4831838208 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 92609 (mod 262144): B = 1706980114 (mod 4831838208), clock 29, endpoint 45622325 + 129140163 z. -/
def route440 : Chain :=
  ⟨⟨1706980114, 4831838208⟩, 29, [], 29⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1706980114 4831838208 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 93008 (mod 262144): B = 1714334482 (mod 4831838208), clock 29, endpoint 45818885 + 129140163 z. -/
def route441 : Chain :=
  ⟨⟨1714334482, 4831838208⟩, 29, [], 29⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1714334482 4831838208 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 93069 (mod 262144): B = 1715458834 (mod 4831838208), clock 29, endpoint 45848936 + 129140163 z. -/
def route442 : Chain :=
  ⟨⟨1715458834, 4831838208⟩, 29, [], 29⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1715458834 4831838208 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 93574 (mod 262144): B = 1724766994 (mod 4831838208), clock 29, endpoint 46097714 + 129140163 z. -/
def route443 : Chain :=
  ⟨⟨1724766994, 4831838208⟩, 29, [], 29⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1724766994 4831838208 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 93589 (mod 262144): B = 1725043474 (mod 4831838208), clock 29, endpoint 46105103 + 129140163 z. -/
def route444 : Chain :=
  ⟨⟨1725043474, 4831838208⟩, 29, [], 29⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1725043474 4831838208 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 93745 (mod 262144): B = 1727918866 (mod 4831838208), clock 29, endpoint 46181954 + 129140163 z. -/
def route445 : Chain :=
  ⟨⟨1727918866, 4831838208⟩, 29, [], 29⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1727918866 4831838208 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 93857 (mod 262144): B = 1729983250 (mod 4831838208), clock 29, endpoint 138711386 + 387420489 z. -/
def route446 : Chain :=
  ⟨⟨1729983250, 4831838208⟩, 29, [], 29⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1729983250 4831838208 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 93972 (mod 262144): B = 1732102930 (mod 4831838208), clock 29, endpoint 5143754 + 14348907 z. -/
def route447 : Chain :=
  ⟨⟨1732102930, 4831838208⟩, 29, [], 29⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1732102930 4831838208 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 94052 (mod 262144): B = 1733577490 (mod 4831838208), clock 29, endpoint 15444398 + 43046721 z. -/
def route448 : Chain :=
  ⟨⟨1733577490, 4831838208⟩, 29, [], 29⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1733577490 4831838208 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 94260 (mod 262144): B = 1737411346 (mod 4831838208), clock 29, endpoint 139306979 + 387420489 z. -/
def route449 : Chain :=
  ⟨⟨1737411346, 4831838208⟩, 29, [], 29⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1737411346 4831838208 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 94388 (mod 262144): B = 1739770642 (mod 4831838208), clock 29, endpoint 46498718 + 129140163 z. -/
def route450 : Chain :=
  ⟨⟨1739770642, 4831838208⟩, 29, [], 29⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1739770642 4831838208 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 94453 (mod 262144): B = 1740968722 (mod 4831838208), clock 29, endpoint 139592207 + 387420489 z. -/
def route451 : Chain :=
  ⟨⟨1740968722, 4831838208⟩, 29, [], 29⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1740968722 4831838208 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 94480 (mod 262144): B = 1741466386 (mod 4831838208), clock 29, endpoint 139632113 + 387420489 z. -/
def route452 : Chain :=
  ⟨⟨1741466386, 4831838208⟩, 29, [], 29⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1741466386 4831838208 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 94905 (mod 262144): B = 1749299986 (mod 4831838208), clock 29, endpoint 140260214 + 387420489 z. -/
def route453 : Chain :=
  ⟨⟨1749299986, 4831838208⟩, 29, [], 29⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1749299986 4831838208 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 95518 (mod 262144): B = 1760598802 (mod 4831838208), clock 29, endpoint 15685130 + 43046721 z. -/
def route454 : Chain :=
  ⟨⟨1760598802, 4831838208⟩, 29, [], 29⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1760598802 4831838208 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 95724 (mod 262144): B = 1764395794 (mod 4831838208), clock 29, endpoint 47156870 + 129140163 z. -/
def route455 : Chain :=
  ⟨⟨1764395794, 4831838208⟩, 29, [], 29⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1764395794 4831838208 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 95734 (mod 262144): B = 1764580114 (mod 4831838208), clock 29, endpoint 15720599 + 43046721 z. -/
def route456 : Chain :=
  ⟨⟨1764580114, 4831838208⟩, 29, [], 29⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1764580114 4831838208 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 95836 (mod 262144): B = 1766460178 (mod 4831838208), clock 29, endpoint 141636134 + 387420489 z. -/
def route457 : Chain :=
  ⟨⟨1766460178, 4831838208⟩, 29, [], 29⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1766460178 4831838208 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 95905 (mod 262144): B = 1767731986 (mod 4831838208), clock 29, endpoint 15748679 + 43046721 z. -/
def route458 : Chain :=
  ⟨⟨1767731986, 4831838208⟩, 29, [], 29⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1767731986 4831838208 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 95982 (mod 262144): B = 1769151250 (mod 4831838208), clock 29, endpoint 15761324 + 43046721 z. -/
def route459 : Chain :=
  ⟨⟨1769151250, 4831838208⟩, 29, [], 29⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1769151250 4831838208 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 96077 (mod 262144): B = 1770902290 (mod 4831838208), clock 29, endpoint 47330768 + 129140163 z. -/
def route460 : Chain :=
  ⟨⟨1770902290, 4831838208⟩, 29, [], 29⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1770902290 4831838208 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 96489 (mod 262144): B = 1778496274 (mod 4831838208), clock 29, endpoint 142601195 + 387420489 z. -/
def route461 : Chain :=
  ⟨⟨1778496274, 4831838208⟩, 29, [], 29⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1778496274 4831838208 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 96528 (mod 262144): B = 1779215122 (mod 4831838208), clock 29, endpoint 15850982 + 43046721 z. -/
def route462 : Chain :=
  ⟨⟨1779215122, 4831838208⟩, 29, [], 29⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1779215122 4831838208 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 96667 (mod 262144): B = 1781777170 (mod 4831838208), clock 29, endpoint 47621420 + 129140163 z. -/
def route463 : Chain :=
  ⟨⟨1781777170, 4831838208⟩, 29, [], 29⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1781777170 4831838208 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 97017 (mod 262144): B = 1788228370 (mod 4831838208), clock 29, endpoint 143381522 + 387420489 z. -/
def route464 : Chain :=
  ⟨⟨1788228370, 4831838208⟩, 29, [], 29⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1788228370 4831838208 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 97095 (mod 262144): B = 1789666066 (mod 4831838208), clock 29, endpoint 47832266 + 129140163 z. -/
def route465 : Chain :=
  ⟨⟨1789666066, 4831838208⟩, 29, [], 29⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1789666066 4831838208 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 97246 (mod 262144): B = 1792449298 (mod 4831838208), clock 29, endpoint 5322962 + 14348907 z. -/
def route466 : Chain :=
  ⟨⟨1792449298, 4831838208⟩, 29, [], 29⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1792449298 4831838208 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 97261 (mod 262144): B = 1792725778 (mod 4831838208), clock 29, endpoint 15971348 + 43046721 z. -/
def route467 : Chain :=
  ⟨⟨1792725778, 4831838208⟩, 29, [], 29⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1792725778 4831838208 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 97393 (mod 262144): B = 1795158802 (mod 4831838208), clock 29, endpoint 143937209 + 387420489 z. -/
def route468 : Chain :=
  ⟨⟨1795158802, 4831838208⟩, 29, [], 29⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1795158802 4831838208 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 97512 (mod 262144): B = 1797352210 (mod 4831838208), clock 29, endpoint 144113078 + 387420489 z. -/
def route469 : Chain :=
  ⟨⟨1797352210, 4831838208⟩, 29, [], 29⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1797352210 4831838208 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 97646 (mod 262144): B = 1799822098 (mod 4831838208), clock 29, endpoint 48103706 + 129140163 z. -/
def route470 : Chain :=
  ⟨⟨1799822098, 4831838208⟩, 29, [], 29⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1799822098 4831838208 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 97813 (mod 262144): B = 1802900242 (mod 4831838208), clock 29, endpoint 48185975 + 129140163 z. -/
def route471 : Chain :=
  ⟨⟨1802900242, 4831838208⟩, 29, [], 29⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1802900242 4831838208 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 97884 (mod 262144): B = 1804208914 (mod 4831838208), clock 29, endpoint 16073651 + 43046721 z. -/
def route472 : Chain :=
  ⟨⟨1804208914, 4831838208⟩, 29, [], 29⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1804208914 4831838208 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 97937 (mod 262144): B = 1805185810 (mod 4831838208), clock 29, endpoint 16082354 + 43046721 z. -/
def route473 : Chain :=
  ⟨⟨1805185810, 4831838208⟩, 29, [], 29⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1805185810 4831838208 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 97980 (mod 262144): B = 1805978386 (mod 4831838208), clock 29, endpoint 434414198 + 1162261467 z. -/
def route474 : Chain :=
  ⟨⟨1805978386, 4831838208⟩, 29, [], 29⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1805978386 4831838208 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 98037 (mod 262144): B = 1807029010 (mod 4831838208), clock 29, endpoint 48296324 + 129140163 z. -/
def route475 : Chain :=
  ⟨⟨1807029010, 4831838208⟩, 29, [], 29⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1807029010 4831838208 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 98284 (mod 262144): B = 1811581714 (mod 4831838208), clock 29, endpoint 48418004 + 129140163 z. -/
def route476 : Chain :=
  ⟨⟨1811581714, 4831838208⟩, 29, [], 29⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1811581714 4831838208 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 98945 (mod 262144): B = 1823765266 (mod 4831838208), clock 29, endpoint 48743633 + 129140163 z. -/
def route477 : Chain :=
  ⟨⟨1823765266, 4831838208⟩, 29, [], 29⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1823765266 4831838208 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 99000 (mod 262144): B = 1824779026 (mod 4831838208), clock 29, endpoint 146312183 + 387420489 z. -/
def route478 : Chain :=
  ⟨⟨1824779026, 4831838208⟩, 29, [], 29⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1824779026 4831838208 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 99396 (mod 262144): B = 1832078098 (mod 4831838208), clock 29, endpoint 5440646 + 14348907 z. -/
def route479 : Chain :=
  ⟨⟨1832078098, 4831838208⟩, 29, [], 29⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1832078098 4831838208 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 99507 (mod 262144): B = 1834124050 (mod 4831838208), clock 29, endpoint 49020491 + 129140163 z. -/
def route480 : Chain :=
  ⟨⟨1834124050, 4831838208⟩, 29, [], 29⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1834124050 4831838208 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 99692 (mod 262144): B = 1837533970 (mod 4831838208), clock 29, endpoint 16370543 + 43046721 z. -/
def route481 : Chain :=
  ⟨⟨1837533970, 4831838208⟩, 29, [], 29⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1837533970 4831838208 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 99702 (mod 262144): B = 1837718290 (mod 4831838208), clock 29, endpoint 49116557 + 129140163 z. -/
def route482 : Chain :=
  ⟨⟨1837718290, 4831838208⟩, 29, [], 29⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1837718290 4831838208 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 99800 (mod 262144): B = 1839524626 (mod 4831838208), clock 29, endpoint 49164833 + 129140163 z. -/
def route483 : Chain :=
  ⟨⟨1839524626, 4831838208⟩, 29, [], 29⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1839524626 4831838208 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 99881 (mod 262144): B = 1841017618 (mod 4831838208), clock 29, endpoint 147614204 + 387420489 z. -/
def route484 : Chain :=
  ⟨⟨1841017618, 4831838208⟩, 29, [], 29⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1841017618 4831838208 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 100065 (mod 262144): B = 1844409106 (mod 4831838208), clock 29, endpoint 147886136 + 387420489 z. -/
def route485 : Chain :=
  ⟨⟨1844409106, 4831838208⟩, 29, [], 29⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1844409106 4831838208 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 100372 (mod 262144): B = 1850067730 (mod 4831838208), clock 29, endpoint 16482206 + 43046721 z. -/
def route486 : Chain :=
  ⟨⟨1850067730, 4831838208⟩, 29, [], 29⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1850067730 4831838208 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 100532 (mod 262144): B = 1853016850 (mod 4831838208), clock 29, endpoint 5502827 + 14348907 z. -/
def route487 : Chain :=
  ⟨⟨1853016850, 4831838208⟩, 29, [], 29⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1853016850 4831838208 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 101048 (mod 262144): B = 1862527762 (mod 4831838208), clock 29, endpoint 16593212 + 43046721 z. -/
def route488 : Chain :=
  ⟨⟨1862527762, 4831838208⟩, 29, [], 29⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1862527762 4831838208 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 101296 (mod 262144): B = 1867098898 (mod 4831838208), clock 29, endpoint 16633937 + 43046721 z. -/
def route489 : Chain :=
  ⟨⟨1867098898, 4831838208⟩, 29, [], 29⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1867098898 4831838208 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 101455 (mod 262144): B = 1870029586 (mod 4831838208), clock 29, endpoint 16660046 + 43046721 z. -/
def route490 : Chain :=
  ⟨⟨1870029586, 4831838208⟩, 29, [], 29⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1870029586 4831838208 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 101773 (mod 262144): B = 1875890962 (mod 4831838208), clock 29, endpoint 150410378 + 387420489 z. -/
def route491 : Chain :=
  ⟨⟨1875890962, 4831838208⟩, 29, [], 29⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1875890962 4831838208 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 102185 (mod 262144): B = 1883484946 (mod 4831838208), clock 29, endpoint 50339756 + 129140163 z. -/
def route492 : Chain :=
  ⟨⟨1883484946, 4831838208⟩, 29, [], 29⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1883484946 4831838208 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 102188 (mod 262144): B = 1883540242 (mod 4831838208), clock 29, endpoint 16780412 + 43046721 z. -/
def route493 : Chain :=
  ⟨⟨1883540242, 4831838208⟩, 29, [], 29⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1883540242 4831838208 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 103151 (mod 262144): B = 1901290258 (mod 4831838208), clock 29, endpoint 50815637 + 129140163 z. -/
def route494 : Chain :=
  ⟨⟨1901290258, 4831838208⟩, 29, [], 29⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1901290258 4831838208 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 103184 (mod 262144): B = 1901898514 (mod 4831838208), clock 29, endpoint 457487048 + 1162261467 z. -/
def route495 : Chain :=
  ⟨⟨1901898514, 4831838208⟩, 29, [], 29⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1901898514 4831838208 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 103469 (mod 262144): B = 1907151634 (mod 4831838208), clock 29, endpoint 50972294 + 129140163 z. -/
def route496 : Chain :=
  ⟨⟨1907151634, 4831838208⟩, 29, [], 29⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1907151634 4831838208 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 103561 (mod 262144): B = 1908847378 (mod 4831838208), clock 29, endpoint 459158537 + 1162261467 z. -/
def route497 : Chain :=
  ⟨⟨1908847378, 4831838208⟩, 29, [], 29⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1908847378 4831838208 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 103656 (mod 262144): B = 1910598418 (mod 4831838208), clock 29, endpoint 459579737 + 1162261467 z. -/
def route498 : Chain :=
  ⟨⟨1910598418, 4831838208⟩, 29, [], 29⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1910598418 4831838208 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 103821 (mod 262144): B = 1913639698 (mod 4831838208), clock 29, endpoint 17048567 + 43046721 z. -/
def route499 : Chain :=
  ⟨⟨1913639698, 4831838208⟩, 29, [], 29⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1913639698 4831838208 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 104200 (mod 262144): B = 1920625426 (mod 4831838208), clock 29, endpoint 153997220 + 387420489 z. -/
def route500 : Chain :=
  ⟨⟨1920625426, 4831838208⟩, 29, [], 29⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1920625426 4831838208 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 104326 (mod 262144): B = 1922947858 (mod 4831838208), clock 29, endpoint 17131493 + 43046721 z. -/
def route501 : Chain :=
  ⟨⟨1922947858, 4831838208⟩, 29, [], 29⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1922947858 4831838208 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 104441 (mod 262144): B = 1925067538 (mod 4831838208), clock 29, endpoint 463060172 + 1162261467 z. -/
def route502 : Chain :=
  ⟨⟨1925067538, 4831838208⟩, 29, [], 29⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1925067538 4831838208 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 104497 (mod 262144): B = 1926099730 (mod 4831838208), clock 29, endpoint 17159573 + 43046721 z. -/
def route503 : Chain :=
  ⟨⟨1926099730, 4831838208⟩, 29, [], 29⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1926099730 4831838208 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 104544 (mod 262144): B = 1926966034 (mod 4831838208), clock 29, endpoint 51501872 + 129140163 z. -/
def route504 : Chain :=
  ⟨⟨1926966034, 4831838208⟩, 29, [], 29⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1926966034 4831838208 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 104673 (mod 262144): B = 1929343762 (mod 4831838208), clock 29, endpoint 51565421 + 129140163 z. -/
def route505 : Chain :=
  ⟨⟨1929343762, 4831838208⟩, 29, [], 29⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1929343762 4831838208 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 104996 (mod 262144): B = 1935297298 (mod 4831838208), clock 29, endpoint 51724541 + 129140163 z. -/
def route506 : Chain :=
  ⟨⟨1935297298, 4831838208⟩, 29, [], 29⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1935297298 4831838208 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 105480 (mod 262144): B = 1944218386 (mod 4831838208), clock 29, endpoint 155888921 + 387420489 z. -/
def route507 : Chain :=
  ⟨⟨1944218386, 4831838208⟩, 29, [], 29⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1944218386 4831838208 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 105560 (mod 262144): B = 1945692946 (mod 4831838208), clock 29, endpoint 156007154 + 387420489 z. -/
def route508 : Chain :=
  ⟨⟨1945692946, 4831838208⟩, 29, [], 29⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1945692946 4831838208 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 105587 (mod 262144): B = 1946190610 (mod 4831838208), clock 29, endpoint 468141164 + 1162261467 z. -/
def route509 : Chain :=
  ⟨⟨1946190610, 4831838208⟩, 29, [], 29⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1946190610 4831838208 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 105694 (mod 262144): B = 1948162834 (mod 4831838208), clock 29, endpoint 17356133 + 43046721 z. -/
def route510 : Chain :=
  ⟨⟨1948162834, 4831838208⟩, 29, [], 29⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1948162834 4831838208 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 105846 (mod 262144): B = 1950964498 (mod 4831838208), clock 29, endpoint 5793698 + 14348907 z. -/
def route511 : Chain :=
  ⟨⟨1950964498, 4831838208⟩, 29, [], 29⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1950964498 4831838208 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 106177 (mod 262144): B = 1957065490 (mod 4831838208), clock 29, endpoint 470757035 + 1162261467 z. -/
def route512 : Chain :=
  ⟨⟨1957065490, 4831838208⟩, 29, [], 29⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1957065490 4831838208 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 106338 (mod 262144): B = 1960033042 (mod 4831838208), clock 29, endpoint 52385651 + 129140163 z. -/
def route513 : Chain :=
  ⟨⟨1960033042, 4831838208⟩, 29, [], 29⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1960033042 4831838208 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 106628 (mod 262144): B = 1965378322 (mod 4831838208), clock 29, endpoint 5836502 + 14348907 z. -/
def route514 : Chain :=
  ⟨⟨1965378322, 4831838208⟩, 29, [], 29⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1965378322 4831838208 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 106940 (mod 262144): B = 1971129106 (mod 4831838208), clock 29, endpoint 17560739 + 43046721 z. -/
def route515 : Chain :=
  ⟨⟨1971129106, 4831838208⟩, 29, [], 29⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1971129106 4831838208 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 107104 (mod 262144): B = 1974151954 (mod 4831838208), clock 29, endpoint 52763006 + 129140163 z. -/
def route516 : Chain :=
  ⟨⟨1974151954, 4831838208⟩, 29, [], 29⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1974151954 4831838208 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 107608 (mod 262144): B = 1983441682 (mod 4831838208), clock 29, endpoint 17670431 + 43046721 z. -/
def route517 : Chain :=
  ⟨⟨1983441682, 4831838208⟩, 29, [], 29⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1983441682 4831838208 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 107716 (mod 262144): B = 1985432338 (mod 4831838208), clock 29, endpoint 53064497 + 129140163 z. -/
def route518 : Chain :=
  ⟨⟨1985432338, 4831838208⟩, 29, [], 29⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1985432338 4831838208 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 107948 (mod 262144): B = 1989708562 (mod 4831838208), clock 29, endpoint 53178788 + 129140163 z. -/
def route519 : Chain :=
  ⟨⟨1989708562, 4831838208⟩, 29, [], 29⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1989708562 4831838208 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 108006 (mod 262144): B = 1990777618 (mod 4831838208), clock 29, endpoint 159622076 + 387420489 z. -/
def route520 : Chain :=
  ⟨⟨1990777618, 4831838208⟩, 29, [], 29⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1990777618 4831838208 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 108008 (mod 262144): B = 1990814482 (mod 4831838208), clock 29, endpoint 53208344 + 129140163 z. -/
def route521 : Chain :=
  ⟨⟨1990814482, 4831838208⟩, 29, [], 29⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1990814482 4831838208 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 108168 (mod 262144): B = 1993763602 (mod 4831838208), clock 29, endpoint 53287166 + 129140163 z. -/
def route522 : Chain :=
  ⟨⟨1993763602, 4831838208⟩, 29, [], 29⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1993763602 4831838208 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 108331 (mod 262144): B = 1996768018 (mod 4831838208), clock 29, endpoint 53367464 + 129140163 z. -/
def route523 : Chain :=
  ⟨⟨1996768018, 4831838208⟩, 29, [], 29⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1996768018 4831838208 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 108502 (mod 262144): B = 1999919890 (mod 4831838208), clock 29, endpoint 53451704 + 129140163 z. -/
def route524 : Chain :=
  ⟨⟨1999919890, 4831838208⟩, 29, [], 29⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1999919890 4831838208 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 108686 (mod 262144): B = 2003311378 (mod 4831838208), clock 29, endpoint 160627043 + 387420489 z. -/
def route525 : Chain :=
  ⟨⟨2003311378, 4831838208⟩, 29, [], 29⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2003311378 4831838208 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 108688 (mod 262144): B = 2003348242 (mod 4831838208), clock 29, endpoint 53543333 + 129140163 z. -/
def route526 : Chain :=
  ⟨⟨2003348242, 4831838208⟩, 29, [], 29⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2003348242 4831838208 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 109064 (mod 262144): B = 2010278674 (mod 4831838208), clock 29, endpoint 53728562 + 129140163 z. -/
def route527 : Chain :=
  ⟨⟨2010278674, 4831838208⟩, 29, [], 29⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2010278674 4831838208 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 109135 (mod 262144): B = 2011587346 (mod 4831838208), clock 29, endpoint 17921180 + 43046721 z. -/
def route528 : Chain :=
  ⟨⟨2011587346, 4831838208⟩, 29, [], 29⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2011587346 4831838208 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 109233 (mod 262144): B = 2013393682 (mod 4831838208), clock 29, endpoint 161435450 + 387420489 z. -/
def route529 : Chain :=
  ⟨⟨2013393682, 4831838208⟩, 29, [], 29⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2013393682 4831838208 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 109619 (mod 262144): B = 2020508434 (mod 4831838208), clock 29, endpoint 162005915 + 387420489 z. -/
def route530 : Chain :=
  ⟨⟨2020508434, 4831838208⟩, 29, [], 29⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2020508434 4831838208 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 109649 (mod 262144): B = 2021061394 (mod 4831838208), clock 29, endpoint 54016751 + 129140163 z. -/
def route531 : Chain :=
  ⟨⟨2021061394, 4831838208⟩, 29, [], 29⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2021061394 4831838208 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 109961 (mod 262144): B = 2026812178 (mod 4831838208), clock 29, endpoint 487534061 + 1162261467 z. -/
def route532 : Chain :=
  ⟨⟨2026812178, 4831838208⟩, 29, [], 29⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2026812178 4831838208 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 110204 (mod 262144): B = 2031291154 (mod 4831838208), clock 29, endpoint 162870482 + 387420489 z. -/
def route533 : Chain :=
  ⟨⟨2031291154, 4831838208⟩, 29, [], 29⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2031291154 4831838208 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 110481 (mod 262144): B = 2036396818 (mod 4831838208), clock 29, endpoint 54426620 + 129140163 z. -/
def route534 : Chain :=
  ⟨⟨2036396818, 4831838208⟩, 29, [], 29⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2036396818 4831838208 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 110513 (mod 262144): B = 2036986642 (mod 4831838208), clock 29, endpoint 163327151 + 387420489 z. -/
def route535 : Chain :=
  ⟨⟨2036986642, 4831838208⟩, 29, [], 29⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2036986642 4831838208 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 110553 (mod 262144): B = 2037723922 (mod 4831838208), clock 29, endpoint 54462089 + 129140163 z. -/
def route536 : Chain :=
  ⟨⟨2037723922, 4831838208⟩, 29, [], 29⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2037723922 4831838208 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 110913 (mod 262144): B = 2044359442 (mod 4831838208), clock 29, endpoint 163918307 + 387420489 z. -/
def route537 : Chain :=
  ⟨⟨2044359442, 4831838208⟩, 29, [], 29⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2044359442 4831838208 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 111041 (mod 262144): B = 2046718738 (mod 4831838208), clock 29, endpoint 164107478 + 387420489 z. -/
def route538 : Chain :=
  ⟨⟨2046718738, 4831838208⟩, 29, [], 29⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2046718738 4831838208 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 111143 (mod 262144): B = 2048598802 (mod 4831838208), clock 29, endpoint 54752741 + 129140163 z. -/
def route539 : Chain :=
  ⟨⟨2048598802, 4831838208⟩, 29, [], 29⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2048598802 4831838208 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 111729 (mod 262144): B = 2059399954 (mod 4831838208), clock 29, endpoint 495372800 + 1162261467 z. -/
def route540 : Chain :=
  ⟨⟨2059399954, 4831838208⟩, 29, [], 29⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2059399954 4831838208 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 111945 (mod 262144): B = 2063381266 (mod 4831838208), clock 29, endpoint 165443492 + 387420489 z. -/
def route541 : Chain :=
  ⟨⟨2063381266, 4831838208⟩, 29, [], 29⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2063381266 4831838208 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 112407 (mod 262144): B = 2071896850 (mod 4831838208), clock 29, endpoint 55375427 + 129140163 z. -/
def route542 : Chain :=
  ⟨⟨2071896850, 4831838208⟩, 29, [], 29⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2071896850 4831838208 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 112568 (mod 262144): B = 2074864402 (mod 4831838208), clock 29, endpoint 166364219 + 387420489 z. -/
def route543 : Chain :=
  ⟨⟨2074864402, 4831838208⟩, 29, [], 29⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2074864402 4831838208 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 112969 (mod 262144): B = 2082255634 (mod 4831838208), clock 29, endpoint 55652285 + 129140163 z. -/
def route544 : Chain :=
  ⟨⟨2082255634, 4831838208⟩, 29, [], 29⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2082255634 4831838208 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 113012 (mod 262144): B = 2083048210 (mod 4831838208), clock 29, endpoint 55673468 + 129140163 z. -/
def route545 : Chain :=
  ⟨⟨2083048210, 4831838208⟩, 29, [], 29⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2083048210 4831838208 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 113212 (mod 262144): B = 2086734610 (mod 4831838208), clock 29, endpoint 55771994 + 129140163 z. -/
def route546 : Chain :=
  ⟨⟨2086734610, 4831838208⟩, 29, [], 29⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2086734610 4831838208 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 113377 (mod 262144): B = 2089775890 (mod 4831838208), clock 29, endpoint 167559833 + 387420489 z. -/
def route547 : Chain :=
  ⟨⟨2089775890, 4831838208⟩, 29, [], 29⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2089775890 4831838208 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 113960 (mod 262144): B = 2100521746 (mod 4831838208), clock 29, endpoint 505264331 + 1162261467 z. -/
def route548 : Chain :=
  ⟨⟨2100521746, 4831838208⟩, 29, [], 29⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2100521746 4831838208 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 114092 (mod 262144): B = 2102954770 (mod 4831838208), clock 29, endpoint 6245057 + 14348907 z. -/
def route549 : Chain :=
  ⟨⟨2102954770, 4831838208⟩, 29, [], 29⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2102954770 4831838208 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 114097 (mod 262144): B = 2103046930 (mod 4831838208), clock 29, endpoint 56207972 + 129140163 z. -/
def route550 : Chain :=
  ⟨⟨2103046930, 4831838208⟩, 29, [], 29⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2103046930 4831838208 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 114508 (mod 262144): B = 2110622482 (mod 4831838208), clock 29, endpoint 56410445 + 129140163 z. -/
def route551 : Chain :=
  ⟨⟨2110622482, 4831838208⟩, 29, [], 29⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2110622482 4831838208 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 114832 (mod 262144): B = 2116594450 (mod 4831838208), clock 29, endpoint 169710167 + 387420489 z. -/
def route552 : Chain :=
  ⟨⟨2116594450, 4831838208⟩, 29, [], 29⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2116594450 4831838208 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 114963 (mod 262144): B = 2119009042 (mod 4831838208), clock 29, endpoint 56634590 + 129140163 z. -/
def route553 : Chain :=
  ⟨⟨2119009042, 4831838208⟩, 29, [], 29⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2119009042 4831838208 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 114966 (mod 262144): B = 2119064338 (mod 4831838208), clock 29, endpoint 18878690 + 43046721 z. -/
def route554 : Chain :=
  ⟨⟨2119064338, 4831838208⟩, 29, [], 29⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2119064338 4831838208 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 115113 (mod 262144): B = 2121773842 (mod 4831838208), clock 29, endpoint 170125454 + 387420489 z. -/
def route555 : Chain :=
  ⟨⟨2121773842, 4831838208⟩, 29, [], 29⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2121773842 4831838208 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 115400 (mod 262144): B = 2127063826 (mod 4831838208), clock 29, endpoint 56849870 + 129140163 z. -/
def route556 : Chain :=
  ⟨⟨2127063826, 4831838208⟩, 29, [], 29⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2127063826 4831838208 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 115445 (mod 262144): B = 2127893266 (mod 4831838208), clock 29, endpoint 170616113 + 387420489 z. -/
def route557 : Chain :=
  ⟨⟨2127893266, 4831838208⟩, 29, [], 29⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2127893266 4831838208 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 116212 (mod 262144): B = 2142030610 (mod 4831838208), clock 29, endpoint 19083296 + 43046721 z. -/
def route558 : Chain :=
  ⟨⟨2142030610, 4831838208⟩, 29, [], 29⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2142030610 4831838208 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 116318 (mod 262144): B = 2143984402 (mod 4831838208), clock 29, endpoint 19100702 + 43046721 z. -/
def route559 : Chain :=
  ⟨⟨2143984402, 4831838208⟩, 29, [], 29⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2143984402 4831838208 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 116915 (mod 262144): B = 2154988306 (mod 4831838208), clock 29, endpoint 172788614 + 387420489 z. -/
def route560 : Chain :=
  ⟨⟨2154988306, 4831838208⟩, 29, [], 29⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2154988306 4831838208 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 117057 (mod 262144): B = 2157605650 (mod 4831838208), clock 29, endpoint 518995424 + 1162261467 z. -/
def route561 : Chain :=
  ⟨⟨2157605650, 4831838208⟩, 29, [], 29⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2157605650 4831838208 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 117182 (mod 262144): B = 2159909650 (mod 4831838208), clock 29, endpoint 6414194 + 14348907 z. -/
def route562 : Chain :=
  ⟨⟨2159909650, 4831838208⟩, 29, [], 29⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2159909650 4831838208 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 117416 (mod 262144): B = 2164222738 (mod 4831838208), clock 29, endpoint 173529038 + 387420489 z. -/
def route563 : Chain :=
  ⟨⟨2164222738, 4831838208⟩, 29, [], 29⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2164222738 4831838208 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 118326 (mod 262144): B = 2180995858 (mod 4831838208), clock 29, endpoint 58291307 + 129140163 z. -/
def route564 : Chain :=
  ⟨⟨2180995858, 4831838208⟩, 29, [], 29⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2180995858 4831838208 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 118377 (mod 262144): B = 2181935890 (mod 4831838208), clock 29, endpoint 174949292 + 387420489 z. -/
def route565 : Chain :=
  ⟨⟨2181935890, 4831838208⟩, 29, [], 29⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2181935890 4831838208 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 118583 (mod 262144): B = 2185732882 (mod 4831838208), clock 29, endpoint 58417913 + 129140163 z. -/
def route566 : Chain :=
  ⟨⟨2185732882, 4831838208⟩, 29, [], 29⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2185732882 4831838208 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 118824 (mod 262144): B = 2190174994 (mod 4831838208), clock 29, endpoint 175609910 + 387420489 z. -/
def route567 : Chain :=
  ⟨⟨2190174994, 4831838208⟩, 29, [], 29⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2190174994 4831838208 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 119369 (mod 262144): B = 2200220434 (mod 4831838208), clock 29, endpoint 529246082 + 1162261467 z. -/
def route568 : Chain :=
  ⟨⟨2200220434, 4831838208⟩, 29, [], 29⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2200220434 4831838208 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 119409 (mod 262144): B = 2200957714 (mod 4831838208), clock 29, endpoint 176474477 + 387420489 z. -/
def route569 : Chain :=
  ⟨⟨2200957714, 4831838208⟩, 29, [], 29⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2200957714 4831838208 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 119464 (mod 262144): B = 2201971474 (mod 4831838208), clock 29, endpoint 529667282 + 1162261467 z. -/
def route570 : Chain :=
  ⟨⟨2201971474, 4831838208⟩, 29, [], 29⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2201971474 4831838208 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 119633 (mod 262144): B = 2205086482 (mod 4831838208), clock 29, endpoint 1591249718 + 3486784401 z. -/
def route571 : Chain :=
  ⟨⟨2205086482, 4831838208⟩, 29, [], 29⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2205086482 4831838208 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 119721 (mod 262144): B = 2206708498 (mod 4831838208), clock 29, endpoint 530806736 + 1162261467 z. -/
def route572 : Chain :=
  ⟨⟨2206708498, 4831838208⟩, 29, [], 29⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2206708498 4831838208 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 119748 (mod 262144): B = 2207206162 (mod 4831838208), clock 29, endpoint 6554648 + 14348907 z. -/
def route573 : Chain :=
  ⟨⟨2207206162, 4831838208⟩, 29, [], 29⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2207206162 4831838208 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 119785 (mod 262144): B = 2207888146 (mod 4831838208), clock 29, endpoint 177030164 + 387420489 z. -/
def route574 : Chain :=
  ⟨⟨2207888146, 4831838208⟩, 29, [], 29⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2207888146 4831838208 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 119871 (mod 262144): B = 2209473298 (mod 4831838208), clock 29, endpoint 59052422 + 129140163 z. -/
def route575 : Chain :=
  ⟨⟨2209473298, 4831838208⟩, 29, [], 29⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2209473298 4831838208 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 119939 (mod 262144): B = 2210726674 (mod 4831838208), clock 29, endpoint 59085920 + 129140163 z. -/
def route576 : Chain :=
  ⟨⟨2210726674, 4831838208⟩, 29, [], 29⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2210726674 4831838208 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 120053 (mod 262144): B = 2212827922 (mod 4831838208), clock 29, endpoint 59142080 + 129140163 z. -/
def route577 : Chain :=
  ⟨⟨2212827922, 4831838208⟩, 29, [], 29⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2212827922 4831838208 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 120215 (mod 262144): B = 2215813906 (mod 4831838208), clock 29, endpoint 19740629 + 43046721 z. -/
def route578 : Chain :=
  ⟨⟨2215813906, 4831838208⟩, 29, [], 29⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2215813906 4831838208 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 120425 (mod 262144): B = 2219684626 (mod 4831838208), clock 29, endpoint 533928044 + 1162261467 z. -/
def route579 : Chain :=
  ⟨⟨2219684626, 4831838208⟩, 29, [], 29⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2219684626 4831838208 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 120505 (mod 262144): B = 2221159186 (mod 4831838208), clock 29, endpoint 59364749 + 129140163 z. -/
def route580 : Chain :=
  ⟨⟨2221159186, 4831838208⟩, 29, [], 29⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2221159186 4831838208 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 120652 (mod 262144): B = 2223868690 (mod 4831838208), clock 29, endpoint 6604130 + 14348907 z. -/
def route581 : Chain :=
  ⟨⟨2223868690, 4831838208⟩, 29, [], 29⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2223868690 4831838208 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 120847 (mod 262144): B = 2227462930 (mod 4831838208), clock 29, endpoint 6614804 + 14348907 z. -/
def route582 : Chain :=
  ⟨⟨2227462930, 4831838208⟩, 29, [], 29⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2227462930 4831838208 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 121041 (mod 262144): B = 2231038738 (mod 4831838208), clock 29, endpoint 178886396 + 387420489 z. -/
def route583 : Chain :=
  ⟨⟨2231038738, 4831838208⟩, 29, [], 29⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2231038738 4831838208 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 121140 (mod 262144): B = 2232863506 (mod 4831838208), clock 29, endpoint 6630842 + 14348907 z. -/
def route584 : Chain :=
  ⟨⟨2232863506, 4831838208⟩, 29, [], 29⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2232863506 4831838208 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 121371 (mod 262144): B = 2237121298 (mod 4831838208), clock 29, endpoint 59791367 + 129140163 z. -/
def route585 : Chain :=
  ⟨⟨2237121298, 4831838208⟩, 29, [], 29⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2237121298 4831838208 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 121526 (mod 262144): B = 2239978258 (mod 4831838208), clock 29, endpoint 19955909 + 43046721 z. -/
def route586 : Chain :=
  ⟨⟨2239978258, 4831838208⟩, 29, [], 29⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2239978258 4831838208 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 121709 (mod 262144): B = 2243351314 (mod 4831838208), clock 29, endpoint 19985960 + 43046721 z. -/
def route587 : Chain :=
  ⟨⟨2243351314, 4831838208⟩, 29, [], 29⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2243351314 4831838208 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 121992 (mod 262144): B = 2248567570 (mod 4831838208), clock 29, endpoint 180291872 + 387420489 z. -/
def route588 : Chain :=
  ⟨⟨2248567570, 4831838208⟩, 29, [], 29⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2248567570 4831838208 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 122255 (mod 262144): B = 2253415186 (mod 4831838208), clock 29, endpoint 20075618 + 43046721 z. -/
def route589 : Chain :=
  ⟨⟨2253415186, 4831838208⟩, 29, [], 29⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2253415186 4831838208 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 122296 (mod 262144): B = 2254170898 (mod 4831838208), clock 29, endpoint 180741152 + 387420489 z. -/
def route590 : Chain :=
  ⟨⟨2254170898, 4831838208⟩, 29, [], 29⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2254170898 4831838208 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 122366 (mod 262144): B = 2255461138 (mod 4831838208), clock 29, endpoint 2232650 + 4782969 z. -/
def route591 : Chain :=
  ⟨⟨2255461138, 4831838208⟩, 29, [], 29⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2255461138 4831838208 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 122632 (mod 262144): B = 2260364050 (mod 4831838208), clock 29, endpoint 543713168 + 1162261467 z. -/
def route592 : Chain :=
  ⟨⟨2260364050, 4831838208⟩, 29, [], 29⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2260364050 4831838208 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 122925 (mod 262144): B = 2265764626 (mod 4831838208), clock 29, endpoint 60556916 + 129140163 z. -/
def route593 : Chain :=
  ⟨⟨2265764626, 4831838208⟩, 29, [], 29⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2265764626 4831838208 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 123353 (mod 262144): B = 2273653522 (mod 4831838208), clock 29, endpoint 182303282 + 387420489 z. -/
def route594 : Chain :=
  ⟨⟨2273653522, 4831838208⟩, 29, [], 29⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2273653522 4831838208 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 123652 (mod 262144): B = 2279164690 (mod 4831838208), clock 29, endpoint 1644706559 + 3486784401 z. -/
def route595 : Chain :=
  ⟨⟨2279164690, 4831838208⟩, 29, [], 29⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2279164690 4831838208 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 124344 (mod 262144): B = 2291919634 (mod 4831838208), clock 29, endpoint 20418653 + 43046721 z. -/
def route596 : Chain :=
  ⟨⟨2291919634, 4831838208⟩, 29, [], 29⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2291919634 4831838208 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 124440 (mod 262144): B = 2293689106 (mod 4831838208), clock 29, endpoint 4965563270 + 10460353203 z. -/
def route597 : Chain :=
  ⟨⟨2293689106, 4831838208⟩, 29, [], 29⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2293689106 4831838208 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 124720 (mod 262144): B = 2298850066 (mod 4831838208), clock 29, endpoint 6826799 + 14348907 z. -/
def route598 : Chain :=
  ⟨⟨2298850066, 4831838208⟩, 29, [], 29⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2298850066 4831838208 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 124727 (mod 262144): B = 2298979090 (mod 4831838208), clock 29, endpoint 184333907 + 387420489 z. -/
def route599 : Chain :=
  ⟨⟨2298979090, 4831838208⟩, 29, [], 29⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2298979090 4831838208 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 124788 (mod 262144): B = 2300103442 (mod 4831838208), clock 29, endpoint 184424060 + 387420489 z. -/
def route600 : Chain :=
  ⟨⟨2300103442, 4831838208⟩, 29, [], 29⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2300103442 4831838208 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 125370 (mod 262144): B = 2310830866 (mod 4831838208), clock 29, endpoint 2287460 + 4782969 z. -/
def route601 : Chain :=
  ⟨⟨2310830866, 4831838208⟩, 29, [], 29⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2310830866 4831838208 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 125401 (mod 262144): B = 2311402258 (mod 4831838208), clock 29, endpoint 555990014 + 1162261467 z. -/
def route602 : Chain :=
  ⟨⟨2311402258, 4831838208⟩, 29, [], 29⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2311402258 4831838208 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 126032 (mod 262144): B = 2323032850 (mod 4831838208), clock 29, endpoint 62087519 + 129140163 z. -/
def route603 : Chain :=
  ⟨⟨2323032850, 4831838208⟩, 29, [], 29⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2323032850 4831838208 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 126042 (mod 262144): B = 2323217170 (mod 4831838208), clock 29, endpoint 20697482 + 43046721 z. -/
def route604 : Chain :=
  ⟨⟨2323217170, 4831838208⟩, 29, [], 29⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2323217170 4831838208 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 126308 (mod 262144): B = 2328120082 (mod 4831838208), clock 29, endpoint 6913721 + 14348907 z. -/
def route605 : Chain :=
  ⟨⟨2328120082, 4831838208⟩, 29, [], 29⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2328120082 4831838208 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 126313 (mod 262144): B = 2328212242 (mod 4831838208), clock 29, endpoint 62225948 + 129140163 z. -/
def route606 : Chain :=
  ⟨⟨2328212242, 4831838208⟩, 29, [], 29⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2328212242 4831838208 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 126564 (mod 262144): B = 2332838674 (mod 4831838208), clock 29, endpoint 6927734 + 14348907 z. -/
def route607 : Chain :=
  ⟨⟨2332838674, 4831838208⟩, 29, [], 29⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2332838674 4831838208 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 126836 (mod 262144): B = 2337852178 (mod 4831838208), clock 29, endpoint 20827865 + 43046721 z. -/
def route608 : Chain :=
  ⟨⟨2337852178, 4831838208⟩, 29, [], 29⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2337852178 4831838208 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 126936 (mod 262144): B = 2339695378 (mod 4831838208), clock 29, endpoint 62532857 + 129140163 z. -/
def route609 : Chain :=
  ⟨⟨2339695378, 4831838208⟩, 29, [], 29⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2339695378 4831838208 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 126993 (mod 262144): B = 2340746002 (mod 4831838208), clock 29, endpoint 62560937 + 129140163 z. -/
def route610 : Chain :=
  ⟨⟨2340746002, 4831838208⟩, 29, [], 29⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2340746002 4831838208 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 127329 (mod 262144): B = 2346939154 (mod 4831838208), clock 29, endpoint 188179382 + 387420489 z. -/
def route611 : Chain :=
  ⟨⟨2346939154, 4831838208⟩, 29, [], 29⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2346939154 4831838208 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 127396 (mod 262144): B = 2348174098 (mod 4831838208), clock 29, endpoint 62759468 + 129140163 z. -/
def route612 : Chain :=
  ⟨⟨2348174098, 4831838208⟩, 29, [], 29⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2348174098 4831838208 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 127441 (mod 262144): B = 2349003538 (mod 4831838208), clock 29, endpoint 62781635 + 129140163 z. -/
def route613 : Chain :=
  ⟨⟨2349003538, 4831838208⟩, 29, [], 29⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2349003538 4831838208 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 127496 (mod 262144): B = 2350017298 (mod 4831838208), clock 29, endpoint 188426189 + 387420489 z. -/
def route614 : Chain :=
  ⟨⟨2350017298, 4831838208⟩, 29, [], 29⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2350017298 4831838208 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 127628 (mod 262144): B = 2352450322 (mod 4831838208), clock 29, endpoint 62873759 + 129140163 z. -/
def route615 : Chain :=
  ⟨⟨2352450322, 4831838208⟩, 29, [], 29⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2352450322 4831838208 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 127665 (mod 262144): B = 2353132306 (mod 4831838208), clock 29, endpoint 566027858 + 1162261467 z. -/
def route616 : Chain :=
  ⟨⟨2353132306, 4831838208⟩, 29, [], 29⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2353132306 4831838208 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 127725 (mod 262144): B = 2354238226 (mod 4831838208), clock 29, endpoint 6991283 + 14348907 z. -/
def route617 : Chain :=
  ⟨⟨2354238226, 4831838208⟩, 29, [], 29⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2354238226 4831838208 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 128053 (mod 262144): B = 2360283922 (mod 4831838208), clock 29, endpoint 189249374 + 387420489 z. -/
def route618 : Chain :=
  ⟨⟨2360283922, 4831838208⟩, 29, [], 29⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2360283922 4831838208 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 128428 (mod 262144): B = 2367195922 (mod 4831838208), clock 29, endpoint 21089288 + 43046721 z. -/
def route619 : Chain :=
  ⟨⟨2367195922, 4831838208⟩, 29, [], 29⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2367195922 4831838208 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 128592 (mod 262144): B = 2370218770 (mod 4831838208), clock 29, endpoint 63348653 + 129140163 z. -/
def route620 : Chain :=
  ⟨⟨2370218770, 4831838208⟩, 29, [], 29⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2370218770 4831838208 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 128644 (mod 262144): B = 2371177234 (mod 4831838208), clock 29, endpoint 21124757 + 43046721 z. -/
def route621 : Chain :=
  ⟨⟨2371177234, 4831838208⟩, 29, [], 29⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2371177234 4831838208 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 128757 (mod 262144): B = 2373260050 (mod 4831838208), clock 29, endpoint 190289810 + 387420489 z. -/
def route622 : Chain :=
  ⟨⟨2373260050, 4831838208⟩, 29, [], 29⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2373260050 4831838208 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 129317 (mod 262144): B = 2383581970 (mod 4831838208), clock 29, endpoint 191117429 + 387420489 z. -/
def route623 : Chain :=
  ⟨⟨2383581970, 4831838208⟩, 29, [], 29⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2383581970 4831838208 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 129377 (mod 262144): B = 2384687890 (mod 4831838208), clock 29, endpoint 21245123 + 43046721 z. -/
def route624 : Chain :=
  ⟨⟨2384687890, 4831838208⟩, 29, [], 29⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2384687890 4831838208 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 129737 (mod 262144): B = 2391323410 (mod 4831838208), clock 29, endpoint 191738144 + 387420489 z. -/
def route625 : Chain :=
  ⟨⟨2391323410, 4831838208⟩, 29, [], 29⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2391323410 4831838208 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 129990 (mod 262144): B = 2395986706 (mod 4831838208), clock 29, endpoint 64037351 + 129140163 z. -/
def route626 : Chain :=
  ⟨⟨2395986706, 4831838208⟩, 29, [], 29⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2395986706 4831838208 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 130000 (mod 262144): B = 2396171026 (mod 4831838208), clock 29, endpoint 21347426 + 43046721 z. -/
def route627 : Chain :=
  ⟨⟨2396171026, 4831838208⟩, 29, [], 29⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2396171026 4831838208 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 130227 (mod 262144): B = 2400355090 (mod 4831838208), clock 29, endpoint 192462311 + 387420489 z. -/
def route628 : Chain :=
  ⟨⟨2400355090, 4831838208⟩, 29, [], 29⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2400355090 4831838208 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 130302 (mod 262144): B = 2401737490 (mod 4831838208), clock 29, endpoint 7132340 + 14348907 z. -/
def route629 : Chain :=
  ⟨⟨2401737490, 4831838208⟩, 29, [], 29⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2401737490 4831838208 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 131140 (mod 262144): B = 2417183506 (mod 4831838208), clock 29, endpoint 21534626 + 43046721 z. -/
def route630 : Chain :=
  ⟨⟨2417183506, 4831838208⟩, 29, [], 29⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2417183506 4831838208 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 131667 (mod 262144): B = 2426897170 (mod 4831838208), clock 29, endpoint 194590475 + 387420489 z. -/
def route631 : Chain :=
  ⟨⟨2426897170, 4831838208⟩, 29, [], 29⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2426897170 4831838208 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 131973 (mod 262144): B = 2432537362 (mod 4831838208), clock 29, endpoint 195042710 + 387420489 z. -/
def route632 : Chain :=
  ⟨⟨2432537362, 4831838208⟩, 29, [], 29⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2432537362 4831838208 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 132496 (mod 262144): B = 2442177298 (mod 4831838208), clock 29, endpoint 21757295 + 43046721 z. -/
def route633 : Chain :=
  ⟨⟨2442177298, 4831838208⟩, 29, [], 29⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2442177298 4831838208 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 132867 (mod 262144): B = 2449015570 (mod 4831838208), clock 29, endpoint 196363946 + 387420489 z. -/
def route634 : Chain :=
  ⟨⟨2449015570, 4831838208⟩, 29, [], 29⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2449015570 4831838208 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 132945 (mod 262144): B = 2450453266 (mod 4831838208), clock 29, endpoint 65493074 + 129140163 z. -/
def route635 : Chain :=
  ⟨⟨2450453266, 4831838208⟩, 29, [], 29⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2450453266 4831838208 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 133039 (mod 262144): B = 2452185874 (mod 4831838208), clock 29, endpoint 7282154 + 14348907 z. -/
def route636 : Chain :=
  ⟨⟨2452185874, 4831838208⟩, 29, [], 29⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2452185874 4831838208 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 133305 (mod 262144): B = 2457088786 (mod 4831838208), clock 29, endpoint 197011262 + 387420489 z. -/
def route637 : Chain :=
  ⟨⟨2457088786, 4831838208⟩, 29, [], 29⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2457088786 4831838208 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 133397 (mod 262144): B = 2458784530 (mod 4831838208), clock 29, endpoint 65715743 + 129140163 z. -/
def route638 : Chain :=
  ⟨⟨2458784530, 4831838208⟩, 29, [], 29⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2458784530 4831838208 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 133496 (mod 262144): B = 2460609298 (mod 4831838208), clock 29, endpoint 65764514 + 129140163 z. -/
def route639 : Chain :=
  ⟨⟨2460609298, 4831838208⟩, 29, [], 29⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2460609298 4831838208 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 133730 (mod 262144): B = 2464922386 (mod 4831838208), clock 29, endpoint 21959930 + 43046721 z. -/
def route640 : Chain :=
  ⟨⟨2464922386, 4831838208⟩, 29, [], 29⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2464922386 4831838208 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 133772 (mod 262144): B = 2465696530 (mod 4831838208), clock 29, endpoint 7322276 + 14348907 z. -/
def route641 : Chain :=
  ⟨⟨2465696530, 4831838208⟩, 29, [], 29⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2465696530 4831838208 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 133864 (mod 262144): B = 2467392274 (mod 4831838208), clock 29, endpoint 593512211 + 1162261467 z. -/
def route642 : Chain :=
  ⟨⟨2467392274, 4831838208⟩, 29, [], 29⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2467392274 4831838208 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 133882 (mod 262144): B = 2467724050 (mod 4831838208), clock 29, endpoint 7328297 + 14348907 z. -/
def route643 : Chain :=
  ⟨⟨2467724050, 4831838208⟩, 29, [], 29⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2467724050 4831838208 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 133948 (mod 262144): B = 2468940562 (mod 4831838208), clock 29, endpoint 65987183 + 129140163 z. -/
def route644 : Chain :=
  ⟨⟨2468940562, 4831838208⟩, 29, [], 29⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2468940562 4831838208 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 133958 (mod 262144): B = 2469124882 (mod 4831838208), clock 29, endpoint 21997370 + 43046721 z. -/
def route645 : Chain :=
  ⟨⟨2469124882, 4831838208⟩, 29, [], 29⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2469124882 4831838208 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 134590 (mod 262144): B = 2480773906 (mod 4831838208), clock 29, endpoint 7367051 + 14348907 z. -/
def route646 : Chain :=
  ⟨⟨2480773906, 4831838208⟩, 29, [], 29⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2480773906 4831838208 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 134988 (mod 262144): B = 2488109842 (mod 4831838208), clock 29, endpoint 22166507 + 43046721 z. -/
def route647 : Chain :=
  ⟨⟨2488109842, 4831838208⟩, 29, [], 29⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2488109842 4831838208 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 135353 (mod 262144): B = 2494837522 (mod 4831838208), clock 29, endpoint 600113954 + 1162261467 z. -/
def route648 : Chain :=
  ⟨⟨2494837522, 4831838208⟩, 29, [], 29⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2494837522 4831838208 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 135646 (mod 262144): B = 2500238098 (mod 4831838208), clock 29, endpoint 66823670 + 129140163 z. -/
def route649 : Chain :=
  ⟨⟨2500238098, 4831838208⟩, 29, [], 29⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2500238098 4831838208 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 135868 (mod 262144): B = 2504330002 (mod 4831838208), clock 29, endpoint 200799101 + 387420489 z. -/
def route650 : Chain :=
  ⟨⟨2504330002, 4831838208⟩, 29, [], 29⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2504330002 4831838208 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 136489 (mod 262144): B = 2515776274 (mod 4831838208), clock 29, endpoint 67238957 + 129140163 z. -/
def route651 : Chain :=
  ⟨⟨2515776274, 4831838208⟩, 29, [], 29⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2515776274 4831838208 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 136508 (mod 262144): B = 2516126482 (mod 4831838208), clock 29, endpoint 67248317 + 129140163 z. -/
def route652 : Chain :=
  ⟨⟨2516126482, 4831838208⟩, 29, [], 29⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2516126482 4831838208 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 136900 (mod 262144): B = 2523351826 (mod 4831838208), clock 29, endpoint 67441430 + 129140163 z. -/
def route653 : Chain :=
  ⟨⟨2523351826, 4831838208⟩, 29, [], 29⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2523351826 4831838208 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 137201 (mod 262144): B = 2528899858 (mod 4831838208), clock 29, endpoint 202769129 + 387420489 z. -/
def route654 : Chain :=
  ⟨⟨2528899858, 4831838208⟩, 29, [], 29⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2528899858 4831838208 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 137916 (mod 262144): B = 2542078738 (mod 4831838208), clock 29, endpoint 22647314 + 43046721 z. -/
def route655 : Chain :=
  ⟨⟨2542078738, 4831838208⟩, 29, [], 29⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2542078738 4831838208 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 138197 (mod 262144): B = 2547258130 (mod 4831838208), clock 29, endpoint 22693457 + 43046721 z. -/
def route656 : Chain :=
  ⟨⟨2547258130, 4831838208⟩, 29, [], 29⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2547258130 4831838208 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 138256 (mod 262144): B = 2548345618 (mod 4831838208), clock 29, endpoint 68109437 + 129140163 z. -/
def route657 : Chain :=
  ⟨⟨2548345618, 4831838208⟩, 29, [], 29⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2548345618 4831838208 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 138281 (mod 262144): B = 2548806418 (mod 4831838208), clock 29, endpoint 204365252 + 387420489 z. -/
def route658 : Chain :=
  ⟨⟨2548806418, 4831838208⟩, 29, [], 29⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2548806418 4831838208 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 138529 (mod 262144): B = 2553377554 (mod 4831838208), clock 29, endpoint 68243924 + 129140163 z. -/
def route659 : Chain :=
  ⟨⟨2553377554, 4831838208⟩, 29, [], 29⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2553377554 4831838208 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 138728 (mod 262144): B = 2557045522 (mod 4831838208), clock 29, endpoint 205025870 + 387420489 z. -/
def route660 : Chain :=
  ⟨⟨2557045522, 4831838208⟩, 29, [], 29⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2557045522 4831838208 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 138756 (mod 262144): B = 2557561618 (mod 4831838208), clock 29, endpoint 7595084 + 14348907 z. -/
def route661 : Chain :=
  ⟨⟨2557561618, 4831838208⟩, 29, [], 29⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2557561618 4831838208 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 139215 (mod 262144): B = 2566021906 (mod 4831838208), clock 29, endpoint 22860623 + 43046721 z. -/
def route662 : Chain :=
  ⟨⟨2566021906, 4831838208⟩, 29, [], 29⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2566021906 4831838208 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 139502 (mod 262144): B = 2571311890 (mod 4831838208), clock 29, endpoint 68723255 + 129140163 z. -/
def route663 : Chain :=
  ⟨⟨2571311890, 4831838208⟩, 29, [], 29⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2571311890 4831838208 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 139900 (mod 262144): B = 2578647826 (mod 4831838208), clock 29, endpoint 68919320 + 129140163 z. -/
def route664 : Chain :=
  ⟨⟨2578647826, 4831838208⟩, 29, [], 29⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2578647826 4831838208 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 140056 (mod 262144): B = 2581523218 (mod 4831838208), clock 29, endpoint 68996171 + 129140163 z. -/
def route665 : Chain :=
  ⟨⟨2581523218, 4831838208⟩, 29, [], 29⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2581523218 4831838208 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 140222 (mod 262144): B = 2584582930 (mod 4831838208), clock 29, endpoint 7675328 + 14348907 z. -/
def route666 : Chain :=
  ⟨⟨2584582930, 4831838208⟩, 29, [], 29⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2584582930 4831838208 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 140512 (mod 262144): B = 2589928210 (mod 4831838208), clock 29, endpoint 207662429 + 387420489 z. -/
def route667 : Chain :=
  ⟨⟨2589928210, 4831838208⟩, 29, [], 29⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2589928210 4831838208 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 140632 (mod 262144): B = 2592140050 (mod 4831838208), clock 29, endpoint 23093309 + 43046721 z. -/
def route668 : Chain :=
  ⟨⟨2592140050, 4831838208⟩, 29, [], 29⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2592140050 4831838208 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 140742 (mod 262144): B = 2594167570 (mod 4831838208), clock 29, endpoint 23111372 + 43046721 z. -/
def route669 : Chain :=
  ⟨⟨2594167570, 4831838208⟩, 29, [], 29⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2594167570 4831838208 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 140897 (mod 262144): B = 2597024530 (mod 4831838208), clock 29, endpoint 208231418 + 387420489 z. -/
def route670 : Chain :=
  ⟨⟨2597024530, 4831838208⟩, 29, [], 29⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2597024530 4831838208 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 141801 (mod 262144): B = 2613687058 (mod 4831838208), clock 29, endpoint 209567432 + 387420489 z. -/
def route671 : Chain :=
  ⟨⟨2613687058, 4831838208⟩, 29, [], 29⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2613687058 4831838208 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 142312 (mod 262144): B = 2623105810 (mod 4831838208), clock 29, endpoint 70107545 + 129140163 z. -/
def route672 : Chain :=
  ⟨⟨2623105810, 4831838208⟩, 29, [], 29⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2623105810 4831838208 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 142316 (mod 262144): B = 2623179538 (mod 4831838208), clock 29, endpoint 70109516 + 129140163 z. -/
def route673 : Chain :=
  ⟨⟨2623179538, 4831838208⟩, 29, [], 29⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2623179538 4831838208 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 142326 (mod 262144): B = 2623363858 (mod 4831838208), clock 29, endpoint 23371481 + 43046721 z. -/
def route674 : Chain :=
  ⟨⟨2623363858, 4831838208⟩, 29, [], 29⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2623363858 4831838208 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 142391 (mod 262144): B = 2624561938 (mod 4831838208), clock 29, endpoint 23382155 + 43046721 z. -/
def route675 : Chain :=
  ⟨⟨2624561938, 4831838208⟩, 29, [], 29⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2624561938 4831838208 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 142497 (mod 262144): B = 2626515730 (mod 4831838208), clock 29, endpoint 23399561 + 43046721 z. -/
def route676 : Chain :=
  ⟨⟨2626515730, 4831838208⟩, 29, [], 29⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2626515730 4831838208 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 142629 (mod 262144): B = 2628948754 (mod 4831838208), clock 29, endpoint 210791126 + 387420489 z. -/
def route677 : Chain :=
  ⟨⟨2628948754, 4831838208⟩, 29, [], 29⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2628948754 4831838208 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 142825 (mod 262144): B = 2632561426 (mod 4831838208), clock 29, endpoint 70360265 + 129140163 z. -/
def route678 : Chain :=
  ⟨⟨2632561426, 4831838208⟩, 29, [], 29⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2632561426 4831838208 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 143044 (mod 262144): B = 2636598034 (mod 4831838208), clock 29, endpoint 7829795 + 14348907 z. -/
def route679 : Chain :=
  ⟨⟨2636598034, 4831838208⟩, 29, [], 29⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2636598034 4831838208 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 143345 (mod 262144): B = 2642146066 (mod 4831838208), clock 29, endpoint 635547890 + 1162261467 z. -/
def route680 : Chain :=
  ⟨⟨2642146066, 4831838208⟩, 29, [], 29⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2642146066 4831838208 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 143763 (mod 262144): B = 2649850642 (mod 4831838208), clock 29, endpoint 70822352 + 129140163 z. -/
def route681 : Chain :=
  ⟨⟨2649850642, 4831838208⟩, 29, [], 29⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2649850642 4831838208 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 143801 (mod 262144): B = 2650551058 (mod 4831838208), clock 29, endpoint 70841072 + 129140163 z. -/
def route682 : Chain :=
  ⟨⟨2650551058, 4831838208⟩, 29, [], 29⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2650551058 4831838208 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 143853 (mod 262144): B = 2651509522 (mod 4831838208), clock 29, endpoint 23622230 + 43046721 z. -/
def route683 : Chain :=
  ⟨⟨2651509522, 4831838208⟩, 29, [], 29⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2651509522 4831838208 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 143953 (mod 262144): B = 2653352722 (mod 4831838208), clock 29, endpoint 70915952 + 129140163 z. -/
def route684 : Chain :=
  ⟨⟨2653352722, 4831838208⟩, 29, [], 29⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2653352722 4831838208 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 144124 (mod 262144): B = 2656504594 (mod 4831838208), clock 29, endpoint 71000192 + 129140163 z. -/
def route685 : Chain :=
  ⟨⟨2656504594, 4831838208⟩, 29, [], 29⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2656504594 4831838208 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 144260 (mod 262144): B = 2659011346 (mod 4831838208), clock 29, endpoint 23689064 + 43046721 z. -/
def route686 : Chain :=
  ⟨⟨2659011346, 4831838208⟩, 29, [], 29⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2659011346 4831838208 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 144400 (mod 262144): B = 2661591826 (mod 4831838208), clock 29, endpoint 7904018 + 14348907 z. -/
def route687 : Chain :=
  ⟨⟨2661591826, 4831838208⟩, 29, [], 29⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2661591826 4831838208 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 144424 (mod 262144): B = 2662034194 (mod 4831838208), clock 29, endpoint 71147981 + 129140163 z. -/
def route688 : Chain :=
  ⟨⟨2662034194, 4831838208⟩, 29, [], 29⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2662034194 4831838208 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 144476 (mod 262144): B = 2662992658 (mod 4831838208), clock 29, endpoint 23724533 + 43046721 z. -/
def route689 : Chain :=
  ⟨⟨2662992658, 4831838208⟩, 29, [], 29⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2662992658 4831838208 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 145201 (mod 262144): B = 2676355858 (mod 4831838208), clock 29, endpoint 214592267 + 387420489 z. -/
def route690 : Chain :=
  ⟨⟨2676355858, 4831838208⟩, 29, [], 29⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2676355858 4831838208 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 145646 (mod 262144): B = 2684558098 (mod 4831838208), clock 29, endpoint 7972220 + 14348907 z. -/
def route691 : Chain :=
  ⟨⟨2684558098, 4831838208⟩, 29, [], 29⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2684558098 4831838208 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 145745 (mod 262144): B = 2686382866 (mod 4831838208), clock 29, endpoint 215396237 + 387420489 z. -/
def route692 : Chain :=
  ⟨⟨2686382866, 4831838208⟩, 29, [], 29⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2686382866 4831838208 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 145873 (mod 262144): B = 2688742162 (mod 4831838208), clock 29, endpoint 215585408 + 387420489 z. -/
def route693 : Chain :=
  ⟨⟨2688742162, 4831838208⟩, 29, [], 29⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2688742162 4831838208 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 146392 (mod 262144): B = 2698308370 (mod 4831838208), clock 29, endpoint 72117479 + 129140163 z. -/
def route694 : Chain :=
  ⟨⟨2698308370, 4831838208⟩, 29, [], 29⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2698308370 4831838208 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 146460 (mod 262144): B = 2699561746 (mod 4831838208), clock 29, endpoint 72150977 + 129140163 z. -/
def route695 : Chain :=
  ⟨⟨2699561746, 4831838208⟩, 29, [], 29⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2699561746 4831838208 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 146703 (mod 262144): B = 2704040722 (mod 4831838208), clock 29, endpoint 24090230 + 43046721 z. -/
def route696 : Chain :=
  ⟨⟨2704040722, 4831838208⟩, 29, [], 29⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2704040722 4831838208 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 146988 (mod 262144): B = 2709293842 (mod 4831838208), clock 29, endpoint 72411086 + 129140163 z. -/
def route697 : Chain :=
  ⟨⟨2709293842, 4831838208⟩, 29, [], 29⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2709293842 4831838208 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 147110 (mod 262144): B = 2711542546 (mod 4831838208), clock 29, endpoint 217413560 + 387420489 z. -/
def route698 : Chain :=
  ⟨⟨2711542546, 4831838208⟩, 29, [], 29⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2711542546 4831838208 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 147249 (mod 262144): B = 2714104594 (mod 4831838208), clock 29, endpoint 24179888 + 43046721 z. -/
def route699 : Chain :=
  ⟨⟨2714104594, 4831838208⟩, 29, [], 29⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2714104594 4831838208 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 147326 (mod 262144): B = 2715523858 (mod 4831838208), clock 29, endpoint 24192533 + 43046721 z. -/
def route700 : Chain :=
  ⟨⟨2715523858, 4831838208⟩, 29, [], 29⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2715523858 4831838208 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 147592 (mod 262144): B = 2720426770 (mod 4831838208), clock 29, endpoint 72708635 + 129140163 z. -/
def route701 : Chain :=
  ⟨⟨2720426770, 4831838208⟩, 29, [], 29⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2720426770 4831838208 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 147693 (mod 262144): B = 2722288402 (mod 4831838208), clock 29, endpoint 218275175 + 387420489 z. -/
def route702 : Chain :=
  ⟨⟨2722288402, 4831838208⟩, 29, [], 29⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2722288402 4831838208 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 147710 (mod 262144): B = 2722601746 (mod 4831838208), clock 29, endpoint 8085197 + 14348907 z. -/
def route703 : Chain :=
  ⟨⟨2722601746, 4831838208⟩, 29, [], 29⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2722601746 4831838208 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 148108 (mod 262144): B = 2729937682 (mod 4831838208), clock 29, endpoint 24320945 + 43046721 z. -/
def route704 : Chain :=
  ⟨⟨2729937682, 4831838208⟩, 29, [], 29⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2729937682 4831838208 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 148218 (mod 262144): B = 2731965202 (mod 4831838208), clock 29, endpoint 24339008 + 43046721 z. -/
def route705 : Chain :=
  ⟨⟨2731965202, 4831838208⟩, 29, [], 29⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2731965202 4831838208 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 148324 (mod 262144): B = 2733918994 (mod 4831838208), clock 29, endpoint 24356414 + 43046721 z. -/
def route706 : Chain :=
  ⟨⟨2733918994, 4831838208⟩, 29, [], 29⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2733918994 4831838208 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 148392 (mod 262144): B = 2735172370 (mod 4831838208), clock 29, endpoint 657924650 + 1162261467 z. -/
def route707 : Chain :=
  ⟨⟨2735172370, 4831838208⟩, 29, [], 29⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2735172370 4831838208 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 148424 (mod 262144): B = 2735762194 (mod 4831838208), clock 29, endpoint 73118504 + 129140163 z. -/
def route708 : Chain :=
  ⟨⟨2735762194, 4831838208⟩, 29, [], 29⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2735762194 4831838208 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 148463 (mod 262144): B = 2736481042 (mod 4831838208), clock 29, endpoint 73137716 + 129140163 z. -/
def route709 : Chain :=
  ⟨⟨2736481042, 4831838208⟩, 29, [], 29⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2736481042 4831838208 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 148521 (mod 262144): B = 2737550098 (mod 4831838208), clock 29, endpoint 658496594 + 1162261467 z. -/
def route710 : Chain :=
  ⟨⟨2737550098, 4831838208⟩, 29, [], 29⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2737550098 4831838208 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 148984 (mod 262144): B = 2746084114 (mod 4831838208), clock 29, endpoint 220183130 + 387420489 z. -/
def route711 : Chain :=
  ⟨⟨2746084114, 4831838208⟩, 29, [], 29⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2746084114 4831838208 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 149167 (mod 262144): B = 2749457170 (mod 4831838208), clock 29, endpoint 24494843 + 43046721 z. -/
def route712 : Chain :=
  ⟨⟨2749457170, 4831838208⟩, 29, [], 29⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2749457170 4831838208 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 149225 (mod 262144): B = 2750526226 (mod 4831838208), clock 29, endpoint 661617902 + 1162261467 z. -/
def route713 : Chain :=
  ⟨⟨2750526226, 4831838208⟩, 29, [], 29⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2750526226 4831838208 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 149281 (mod 262144): B = 2751558418 (mod 4831838208), clock 29, endpoint 24513563 + 43046721 z. -/
def route714 : Chain :=
  ⟨⟨2751558418, 4831838208⟩, 29, [], 29⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2751558418 4831838208 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 149384 (mod 262144): B = 2753456914 (mod 4831838208), clock 29, endpoint 220774286 + 387420489 z. -/
def route715 : Chain :=
  ⟨⟨2753456914, 4831838208⟩, 29, [], 29⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2753456914 4831838208 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 149457 (mod 262144): B = 2754802450 (mod 4831838208), clock 29, endpoint 73627391 + 129140163 z. -/
def route716 : Chain :=
  ⟨⟨2754802450, 4831838208⟩, 29, [], 29⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2754802450 4831838208 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 149909 (mod 262144): B = 2763133714 (mod 4831838208), clock 29, endpoint 73850060 + 129140163 z. -/
def route717 : Chain :=
  ⟨⟨2763133714, 4831838208⟩, 29, [], 29⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2763133714 4831838208 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 150038 (mod 262144): B = 2765511442 (mod 4831838208), clock 29, endpoint 24637871 + 43046721 z. -/
def route718 : Chain :=
  ⟨⟨2765511442, 4831838208⟩, 29, [], 29⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2765511442 4831838208 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 150242 (mod 262144): B = 2769271570 (mod 4831838208), clock 29, endpoint 24671369 + 43046721 z. -/
def route719 : Chain :=
  ⟨⟨2769271570, 4831838208⟩, 29, [], 29⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2769271570 4831838208 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 150247 (mod 262144): B = 2769363730 (mod 4831838208), clock 29, endpoint 74016569 + 129140163 z. -/
def route720 : Chain :=
  ⟨⟨2769363730, 4831838208⟩, 29, [], 29⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2769363730 4831838208 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 150264 (mod 262144): B = 2769677074 (mod 4831838208), clock 29, endpoint 222074831 + 387420489 z. -/
def route721 : Chain :=
  ⟨⟨2769677074, 4831838208⟩, 29, [], 29⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2769677074 4831838208 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 150413 (mod 262144): B = 2772423442 (mod 4831838208), clock 29, endpoint 24699449 + 43046721 z. -/
def route722 : Chain :=
  ⟨⟨2772423442, 4831838208⟩, 29, [], 29⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2772423442 4831838208 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 150625 (mod 262144): B = 2776331026 (mod 4831838208), clock 29, endpoint 222608351 + 387420489 z. -/
def route723 : Chain :=
  ⟨⟨2776331026, 4831838208⟩, 29, [], 29⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2776331026 4831838208 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 151068 (mod 262144): B = 2784496402 (mod 4831838208), clock 29, endpoint 223263056 + 387420489 z. -/
def route724 : Chain :=
  ⟨⟨2784496402, 4831838208⟩, 29, [], 29⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2784496402 4831838208 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 151284 (mod 262144): B = 2788477714 (mod 4831838208), clock 29, endpoint 24842477 + 43046721 z. -/
def route725 : Chain :=
  ⟨⟨2788477714, 4831838208⟩, 29, [], 29⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2788477714 4831838208 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 151720 (mod 262144): B = 2796514066 (mod 4831838208), clock 29, endpoint 224226641 + 387420489 z. -/
def route726 : Chain :=
  ⟨⟨2796514066, 4831838208⟩, 29, [], 29⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2796514066 4831838208 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 152129 (mod 262144): B = 2804052754 (mod 4831838208), clock 29, endpoint 224831099 + 387420489 z. -/
def route727 : Chain :=
  ⟨⟨2804052754, 4831838208⟩, 29, [], 29⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2804052754 4831838208 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 152397 (mod 262144): B = 2808992530 (mod 4831838208), clock 29, endpoint 75075725 + 129140163 z. -/
def route728 : Chain :=
  ⟨⟨2808992530, 4831838208⟩, 29, [], 29⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2808992530 4831838208 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 152433 (mod 262144): B = 2809656082 (mod 4831838208), clock 29, endpoint 225280379 + 387420489 z. -/
def route729 : Chain :=
  ⟨⟨2809656082, 4831838208⟩, 29, [], 29⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2809656082 4831838208 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 152673 (mod 262144): B = 2814079762 (mod 4831838208), clock 29, endpoint 25070564 + 43046721 z. -/
def route730 : Chain :=
  ⟨⟨2814079762, 4831838208⟩, 29, [], 29⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2814079762 4831838208 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 152948 (mod 262144): B = 2819148562 (mod 4831838208), clock 29, endpoint 75347165 + 129140163 z. -/
def route731 : Chain :=
  ⟨⟨2819148562, 4831838208⟩, 29, [], 29⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2819148562 4831838208 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 152952 (mod 262144): B = 2819222290 (mod 4831838208), clock 29, endpoint 75349136 + 129140163 z. -/
def route732 : Chain :=
  ⟨⟨2819222290, 4831838208⟩, 29, [], 29⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2819222290 4831838208 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 153134 (mod 262144): B = 2822576914 (mod 4831838208), clock 29, endpoint 8382089 + 14348907 z. -/
def route733 : Chain :=
  ⟨⟨2822576914, 4831838208⟩, 29, [], 29⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2822576914 4831838208 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 153209 (mod 262144): B = 2823959314 (mod 4831838208), clock 29, endpoint 226427222 + 387420489 z. -/
def route734 : Chain :=
  ⟨⟨2823959314, 4831838208⟩, 29, [], 29⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2823959314 4831838208 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 153286 (mod 262144): B = 2825378578 (mod 4831838208), clock 29, endpoint 75513674 + 129140163 z. -/
def route735 : Chain :=
  ⟨⟨2825378578, 4831838208⟩, 29, [], 29⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2825378578 4831838208 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 153848 (mod 262144): B = 2835737362 (mod 4831838208), clock 29, endpoint 75790532 + 129140163 z. -/
def route736 : Chain :=
  ⟨⟨2835737362, 4831838208⟩, 29, [], 29⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2835737362 4831838208 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 154617 (mod 262144): B = 2849911570 (mod 4831838208), clock 29, endpoint 228508094 + 387420489 z. -/
def route737 : Chain :=
  ⟨⟨2849911570, 4831838208⟩, 29, [], 29⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2849911570 4831838208 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 154745 (mod 262144): B = 2852270866 (mod 4831838208), clock 29, endpoint 686091791 + 1162261467 z. -/
def route738 : Chain :=
  ⟨⟨2852270866, 4831838208⟩, 29, [], 29⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2852270866 4831838208 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 154884 (mod 262144): B = 2854832914 (mod 4831838208), clock 29, endpoint 25433633 + 43046721 z. -/
def route739 : Chain :=
  ⟨⟨2854832914, 4831838208⟩, 29, [], 29⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2854832914 4831838208 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 155096 (mod 262144): B = 2858740498 (mod 4831838208), clock 29, endpoint 229216007 + 387420489 z. -/
def route740 : Chain :=
  ⟨⟨2858740498, 4831838208⟩, 29, [], 29⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2858740498 4831838208 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 155102 (mod 262144): B = 2858851090 (mod 4831838208), clock 29, endpoint 76408292 + 129140163 z. -/
def route741 : Chain :=
  ⟨⟨2858851090, 4831838208⟩, 29, [], 29⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2858851090 4831838208 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 155265 (mod 262144): B = 2861855506 (mod 4831838208), clock 29, endpoint 76488590 + 129140163 z. -/
def route742 : Chain :=
  ⟨⟨2861855506, 4831838208⟩, 29, [], 29⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2861855506 4831838208 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 155432 (mod 262144): B = 2864933650 (mod 4831838208), clock 29, endpoint 76570859 + 129140163 z. -/
def route743 : Chain :=
  ⟨⟨2864933650, 4831838208⟩, 29, [], 29⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2864933650 4831838208 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 155727 (mod 262144): B = 2870371090 (mod 4831838208), clock 29, endpoint 25572062 + 43046721 z. -/
def route744 : Chain :=
  ⟨⟨2870371090, 4831838208⟩, 29, [], 29⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2870371090 4831838208 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 155841 (mod 262144): B = 2872472338 (mod 4831838208), clock 29, endpoint 25590782 + 43046721 z. -/
def route745 : Chain :=
  ⟨⟨2872472338, 4831838208⟩, 29, [], 29⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2872472338 4831838208 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 156049 (mod 262144): B = 2876306194 (mod 4831838208), clock 29, endpoint 2075619917 + 3486784401 z. -/
def route746 : Chain :=
  ⟨⟨2876306194, 4831838208⟩, 29, [], 29⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2876306194 4831838208 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 156067 (mod 262144): B = 2876637970 (mod 4831838208), clock 29, endpoint 76883681 + 129140163 z. -/
def route747 : Chain :=
  ⟨⟨2876637970, 4831838208⟩, 29, [], 29⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2876637970 4831838208 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 156580 (mod 262144): B = 2886093586 (mod 4831838208), clock 29, endpoint 77136401 + 129140163 z. -/
def route748 : Chain :=
  ⟨⟨2886093586, 4831838208⟩, 29, [], 29⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2886093586 4831838208 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 156692 (mod 262144): B = 2888157970 (mod 4831838208), clock 29, endpoint 25730525 + 43046721 z. -/
def route749 : Chain :=
  ⟨⟨2888157970, 4831838208⟩, 29, [], 29⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2888157970 4831838208 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 157005 (mod 262144): B = 2893927186 (mod 4831838208), clock 29, endpoint 232037300 + 387420489 z. -/
def route750 : Chain :=
  ⟨⟨2893927186, 4831838208⟩, 29, [], 29⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2893927186 4831838208 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 157041 (mod 262144): B = 2894590738 (mod 4831838208), clock 29, endpoint 696271511 + 1162261467 z. -/
def route751 : Chain :=
  ⟨⟨2894590738, 4831838208⟩, 29, [], 29⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2894590738 4831838208 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 157144 (mod 262144): B = 2896489234 (mod 4831838208), clock 29, endpoint 25804748 + 43046721 z. -/
def route752 : Chain :=
  ⟨⟨2896489234, 4831838208⟩, 29, [], 29⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2896489234 4831838208 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 157224 (mod 262144): B = 2897963794 (mod 4831838208), clock 29, endpoint 232360958 + 387420489 z. -/
def route753 : Chain :=
  ⟨⟨2897963794, 4831838208⟩, 29, [], 29⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2897963794 4831838208 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 157380 (mod 262144): B = 2900839186 (mod 4831838208), clock 29, endpoint 25843502 + 43046721 z. -/
def route754 : Chain :=
  ⟨⟨2900839186, 4831838208⟩, 29, [], 29⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2900839186 4831838208 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 157768 (mod 262144): B = 2907990802 (mod 4831838208), clock 29, endpoint 77721644 + 129140163 z. -/
def route755 : Chain :=
  ⟨⟨2907990802, 4831838208⟩, 29, [], 29⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2907990802 4831838208 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 157825 (mod 262144): B = 2909041426 (mod 4831838208), clock 29, endpoint 77749724 + 129140163 z. -/
def route756 : Chain :=
  ⟨⟨2909041426, 4831838208⟩, 29, [], 29⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2909041426 4831838208 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 157864 (mod 262144): B = 2909760274 (mod 4831838208), clock 29, endpoint 699920426 + 1162261467 z. -/
def route757 : Chain :=
  ⟨⟨2909760274, 4831838208⟩, 29, [], 29⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2909760274 4831838208 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 157972 (mod 262144): B = 2911750930 (mod 4831838208), clock 29, endpoint 8646905 + 14348907 z. -/
def route758 : Chain :=
  ⟨⟨2911750930, 4831838208⟩, 29, [], 29⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2911750930 4831838208 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 158262 (mod 262144): B = 2917096210 (mod 4831838208), clock 29, endpoint 77965004 + 129140163 z. -/
def route759 : Chain :=
  ⟨⟨2917096210, 4831838208⟩, 29, [], 29⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2917096210 4831838208 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 158691 (mod 262144): B = 2925003538 (mod 4831838208), clock 29, endpoint 78176342 + 129140163 z. -/
def route760 : Chain :=
  ⟨⟨2925003538, 4831838208⟩, 29, [], 29⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2925003538 4831838208 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 158736 (mod 262144): B = 2925832978 (mod 4831838208), clock 29, endpoint 26066171 + 43046721 z. -/
def route761 : Chain :=
  ⟨⟨2925832978, 4831838208⟩, 29, [], 29⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2925832978 4831838208 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 158862 (mod 262144): B = 2928155410 (mod 4831838208), clock 29, endpoint 78260582 + 129140163 z. -/
def route762 : Chain :=
  ⟨⟨2928155410, 4831838208⟩, 29, [], 29⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2928155410 4831838208 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 159108 (mod 262144): B = 2932689682 (mod 4831838208), clock 29, endpoint 8709086 + 14348907 z. -/
def route763 : Chain :=
  ⟨⟨2932689682, 4831838208⟩, 29, [], 29⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2932689682 4831838208 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 159176 (mod 262144): B = 2933943058 (mod 4831838208), clock 29, endpoint 26138423 + 43046721 z. -/
def route764 : Chain :=
  ⟨⟨2933943058, 4831838208⟩, 29, [], 29⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2933943058 4831838208 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 159223 (mod 262144): B = 2934809362 (mod 4831838208), clock 29, endpoint 78438422 + 129140163 z. -/
def route765 : Chain :=
  ⟨⟨2934809362, 4831838208⟩, 29, [], 29⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2934809362 4831838208 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 159272 (mod 262144): B = 2935712530 (mod 4831838208), clock 29, endpoint 706163042 + 1162261467 z. -/
def route766 : Chain :=
  ⟨⟨2935712530, 4831838208⟩, 29, [], 29⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2935712530 4831838208 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 159512 (mod 262144): B = 2940136210 (mod 4831838208), clock 29, endpoint 78580793 + 129140163 z. -/
def route767 : Chain :=
  ⟨⟨2940136210, 4831838208⟩, 29, [], 29⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2940136210 4831838208 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 159593 (mod 262144): B = 2941629202 (mod 4831838208), clock 29, endpoint 235862084 + 387420489 z. -/
def route768 : Chain :=
  ⟨⟨2941629202, 4831838208⟩, 29, [], 29⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2941629202 4831838208 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 159982 (mod 262144): B = 2948799250 (mod 4831838208), clock 29, endpoint 26270777 + 43046721 z. -/
def route769 : Chain :=
  ⟨⟨2948799250, 4831838208⟩, 29, [], 29⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2948799250 4831838208 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 160012 (mod 262144): B = 2949352210 (mod 4831838208), clock 29, endpoint 8758568 + 14348907 z. -/
def route770 : Chain :=
  ⟨⟨2949352210, 4831838208⟩, 29, [], 29⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2949352210 4831838208 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 160184 (mod 262144): B = 2952522514 (mod 4831838208), clock 29, endpoint 78911840 + 129140163 z. -/
def route771 : Chain :=
  ⟨⟨2952522514, 4831838208⟩, 29, [], 29⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2952522514 4831838208 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 160684 (mod 262144): B = 2961738514 (mod 4831838208), clock 29, endpoint 8795351 + 14348907 z. -/
def route772 : Chain :=
  ⟨⟨2961738514, 4831838208⟩, 29, [], 29⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2961738514 4831838208 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 162211 (mod 262144): B = 2989884178 (mod 4831838208), clock 29, endpoint 8878934 + 14348907 z. -/
def route773 : Chain :=
  ⟨⟨2989884178, 4831838208⟩, 29, [], 29⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2989884178 4831838208 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 162724 (mod 262144): B = 2999339794 (mod 4831838208), clock 29, endpoint 8907014 + 14348907 z. -/
def route774 : Chain :=
  ⟨⟨2999339794, 4831838208⟩, 29, [], 29⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2999339794 4831838208 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 162837 (mod 262144): B = 3001422610 (mod 4831838208), clock 29, endpoint 240656366 + 387420489 z. -/
def route775 : Chain :=
  ⟨⟨3001422610, 4831838208⟩, 29, [], 29⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3001422610 4831838208 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 162910 (mod 262144): B = 3002768146 (mod 4831838208), clock 29, endpoint 26751584 + 43046721 z. -/
def route776 : Chain :=
  ⟨⟨3002768146, 4831838208⟩, 29, [], 29⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3002768146 4831838208 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 163621 (mod 262144): B = 3015873298 (mod 4831838208), clock 29, endpoint 241815032 + 387420489 z. -/
def route777 : Chain :=
  ⟨⟨3015873298, 4831838208⟩, 29, [], 29⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3015873298 4831838208 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 163665 (mod 262144): B = 3016684306 (mod 4831838208), clock 29, endpoint 241880060 + 387420489 z. -/
def route778 : Chain :=
  ⟨⟨3016684306, 4831838208⟩, 29, [], 29⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3016684306 4831838208 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 164404 (mod 262144): B = 3030305554 (mod 4831838208), clock 29, endpoint 26996915 + 43046721 z. -/
def route779 : Chain :=
  ⟨⟨3030305554, 4831838208⟩, 29, [], 29⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3030305554 4831838208 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 164532 (mod 262144): B = 3032664850 (mod 4831838208), clock 29, endpoint 9005978 + 14348907 z. -/
def route780 : Chain :=
  ⟨⟨3032664850, 4831838208⟩, 29, [], 29⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3032664850 4831838208 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 164718 (mod 262144): B = 3036093202 (mod 4831838208), clock 29, endpoint 27048476 + 43046721 z. -/
def route781 : Chain :=
  ⟨⟨3036093202, 4831838208⟩, 29, [], 29⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3036093202 4831838208 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 165060 (mod 262144): B = 3042396946 (mod 4831838208), clock 29, endpoint 27104636 + 43046721 z. -/
def route782 : Chain :=
  ⟨⟨3042396946, 4831838208⟩, 29, [], 29⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3042396946 4831838208 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 165512 (mod 262144): B = 3050728210 (mod 4831838208), clock 29, endpoint 27178859 + 43046721 z. -/
def route783 : Chain :=
  ⟨⟨3050728210, 4831838208⟩, 29, [], 29⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3050728210 4831838208 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 166188 (mod 262144): B = 3063188242 (mod 4831838208), clock 29, endpoint 27289865 + 43046721 z. -/
def route784 : Chain :=
  ⟨⟨3063188242, 4831838208⟩, 29, [], 29⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3063188242 4831838208 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 166776 (mod 262144): B = 3074026258 (mod 4831838208), clock 29, endpoint 246477782 + 387420489 z. -/
def route785 : Chain :=
  ⟨⟨3074026258, 4831838208⟩, 29, [], 29⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3074026258 4831838208 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 166978 (mod 262144): B = 3077749522 (mod 4831838208), clock 29, endpoint 27419591 + 43046721 z. -/
def route786 : Chain :=
  ⟨⟨3077749522, 4831838208⟩, 29, [], 29⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3077749522 4831838208 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 167244 (mod 262144): B = 3082652434 (mod 4831838208), clock 29, endpoint 9154424 + 14348907 z. -/
def route787 : Chain :=
  ⟨⟨3082652434, 4831838208⟩, 29, [], 29⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3082652434 4831838208 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 167310 (mod 262144): B = 3083868946 (mod 4831838208), clock 29, endpoint 82422326 + 129140163 z. -/
def route788 : Chain :=
  ⟨⟨3083868946, 4831838208⟩, 29, [], 29⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3083868946 4831838208 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 167416 (mod 262144): B = 3085822738 (mod 4831838208), clock 29, endpoint 742270898 + 1162261467 z. -/
def route789 : Chain :=
  ⟨⟨3085822738, 4831838208⟩, 29, [], 29⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3085822738 4831838208 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 167556 (mod 262144): B = 3088403218 (mod 4831838208), clock 29, endpoint 27514505 + 43046721 z. -/
def route790 : Chain :=
  ⟨⟨3088403218, 4831838208⟩, 29, [], 29⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3088403218 4831838208 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 167699 (mod 262144): B = 3091038994 (mod 4831838208), clock 29, endpoint 247841876 + 387420489 z. -/
def route791 : Chain :=
  ⟨⟨3091038994, 4831838208⟩, 29, [], 29⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3091038994 4831838208 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 168332 (mod 262144): B = 3102706450 (mod 4831838208), clock 29, endpoint 82925795 + 129140163 z. -/
def route792 : Chain :=
  ⟨⟨3102706450, 4831838208⟩, 29, [], 29⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3102706450 4831838208 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 168679 (mod 262144): B = 3109102354 (mod 4831838208), clock 29, endpoint 249290210 + 387420489 z. -/
def route793 : Chain :=
  ⟨⟨3109102354, 4831838208⟩, 29, [], 29⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3109102354 4831838208 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 168847 (mod 262144): B = 3112198930 (mod 4831838208), clock 29, endpoint 27726500 + 43046721 z. -/
def route794 : Chain :=
  ⟨⟨3112198930, 4831838208⟩, 29, [], 29⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3112198930 4831838208 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 169545 (mod 262144): B = 3125064466 (mod 4831838208), clock 29, endpoint 250570064 + 387420489 z. -/
def route795 : Chain :=
  ⟨⟨3125064466, 4831838208⟩, 29, [], 29⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3125064466 4831838208 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 169751 (mod 262144): B = 3128861458 (mod 4831838208), clock 29, endpoint 27874946 + 43046721 z. -/
def route796 : Chain :=
  ⟨⟨3128861458, 4831838208⟩, 29, [], 29⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3128861458 4831838208 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 169846 (mod 262144): B = 3130612498 (mod 4831838208), clock 29, endpoint 9296849 + 14348907 z. -/
def route797 : Chain :=
  ⟨⟨3130612498, 4831838208⟩, 29, [], 29⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3130612498 4831838208 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 170208 (mod 262144): B = 3137284882 (mod 4831838208), clock 29, endpoint 83849969 + 129140163 z. -/
def route798 : Chain :=
  ⟨⟨3137284882, 4831838208⟩, 29, [], 29⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3137284882 4831838208 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 170500 (mod 262144): B = 3142667026 (mod 4831838208), clock 29, endpoint 27997940 + 43046721 z. -/
def route799 : Chain :=
  ⟨⟨3142667026, 4831838208⟩, 29, [], 29⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3142667026 4831838208 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 170620 (mod 262144): B = 3144878866 (mod 4831838208), clock 29, endpoint 252158798 + 387420489 z. -/
def route800 : Chain :=
  ⟨⟨3144878866, 4831838208⟩, 29, [], 29⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3144878866 4831838208 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 170888 (mod 262144): B = 3149818642 (mod 4831838208), clock 29, endpoint 84184958 + 129140163 z. -/
def route801 : Chain :=
  ⟨⟨3149818642, 4831838208⟩, 29, [], 29⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3149818642 4831838208 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 170940 (mod 262144): B = 3150777106 (mod 4831838208), clock 29, endpoint 28070192 + 43046721 z. -/
def route802 : Chain :=
  ⟨⟨3150777106, 4831838208⟩, 29, [], 29⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3150777106 4831838208 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 171044 (mod 262144): B = 3152694034 (mod 4831838208), clock 29, endpoint 84261809 + 129140163 z. -/
def route803 : Chain :=
  ⟨⟨3152694034, 4831838208⟩, 29, [], 29⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3152694034 4831838208 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 171720 (mod 262144): B = 3165154066 (mod 4831838208), clock 29, endpoint 84594827 + 129140163 z. -/
def route804 : Chain :=
  ⟨⟨3165154066, 4831838208⟩, 29, [], 29⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3165154066 4831838208 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 172280 (mod 262144): B = 3175475986 (mod 4831838208), clock 29, endpoint 254612099 + 387420489 z. -/
def route805 : Chain :=
  ⟨⟨3175475986, 4831838208⟩, 29, [], 29⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3175475986 4831838208 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 172296 (mod 262144): B = 3175770898 (mod 4831838208), clock 29, endpoint 28292861 + 43046721 z. -/
def route806 : Chain :=
  ⟨⟨3175770898, 4831838208⟩, 29, [], 29⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3175770898 4831838208 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 172624 (mod 262144): B = 3181816594 (mod 4831838208), clock 29, endpoint 85040165 + 129140163 z. -/
def route807 : Chain :=
  ⟨⟨3181816594, 4831838208⟩, 29, [], 29⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3181816594 4831838208 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 172634 (mod 262144): B = 3182000914 (mod 4831838208), clock 29, endpoint 28348364 + 43046721 z. -/
def route808 : Chain :=
  ⟨⟨3182000914, 4831838208⟩, 29, [], 29⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3182000914 4831838208 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 172815 (mod 262144): B = 3185337106 (mod 4831838208), clock 29, endpoint 85134260 + 129140163 z. -/
def route809 : Chain :=
  ⟨⟨3185337106, 4831838208⟩, 29, [], 29⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3185337106 4831838208 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 172852 (mod 262144): B = 3186019090 (mod 4831838208), clock 29, endpoint 766372367 + 1162261467 z. -/
def route810 : Chain :=
  ⟨⟨3186019090, 4831838208⟩, 29, [], 29⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3186019090 4831838208 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 173438 (mod 262144): B = 3196820242 (mod 4831838208), clock 29, endpoint 85441169 + 129140163 z. -/
def route811 : Chain :=
  ⟨⟨3196820242, 4831838208⟩, 29, [], 29⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3196820242 4831838208 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 173462 (mod 262144): B = 3197262610 (mod 4831838208), clock 29, endpoint 9494777 + 14348907 z. -/
def route812 : Chain :=
  ⟨⟨3197262610, 4831838208⟩, 29, [], 29⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3197262610 4831838208 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 173538 (mod 262144): B = 3198663442 (mod 4831838208), clock 29, endpoint 28496810 + 43046721 z. -/
def route813 : Chain :=
  ⟨⟨3198663442, 4831838208⟩, 29, [], 29⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3198663442 4831838208 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 173809 (mod 262144): B = 3203658514 (mod 4831838208), clock 29, endpoint 85623932 + 129140163 z. -/
def route814 : Chain :=
  ⟨⟨3203658514, 4831838208⟩, 29, [], 29⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3203658514 4831838208 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 174280 (mod 262144): B = 3212339986 (mod 4831838208), clock 29, endpoint 85855961 + 129140163 z. -/
def route815 : Chain :=
  ⟨⟨3212339986, 4831838208⟩, 29, [], 29⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3212339986 4831838208 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 174316 (mod 262144): B = 3213003538 (mod 4831838208), clock 29, endpoint 257621087 + 387420489 z. -/
def route816 : Chain :=
  ⟨⟨3213003538, 4831838208⟩, 29, [], 29⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3213003538 4831838208 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 174432 (mod 262144): B = 3215141650 (mod 4831838208), clock 29, endpoint 85930841 + 129140163 z. -/
def route817 : Chain :=
  ⟨⟨3215141650, 4831838208⟩, 29, [], 29⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3215141650 4831838208 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 174521 (mod 262144): B = 3216782098 (mod 4831838208), clock 29, endpoint 257924054 + 387420489 z. -/
def route818 : Chain :=
  ⟨⟨3216782098, 4831838208⟩, 29, [], 29⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3216782098 4831838208 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 174892 (mod 262144): B = 3223620370 (mod 4831838208), clock 29, endpoint 86157452 + 129140163 z. -/
def route819 : Chain :=
  ⟨⟨3223620370, 4831838208⟩, 29, [], 29⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3223620370 4831838208 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 175124 (mod 262144): B = 3227896594 (mod 4831838208), clock 29, endpoint 86271743 + 129140163 z. -/
def route820 : Chain :=
  ⟨⟨3227896594, 4831838208⟩, 29, [], 29⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3227896594 4831838208 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 175130 (mod 262144): B = 3228007186 (mod 4831838208), clock 29, endpoint 28758233 + 43046721 z. -/
def route821 : Chain :=
  ⟨⟨3228007186, 4831838208⟩, 29, [], 29⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3228007186 4831838208 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 175157 (mod 262144): B = 3228504850 (mod 4831838208), clock 29, endpoint 258863993 + 387420489 z. -/
def route822 : Chain :=
  ⟨⟨3228504850, 4831838208⟩, 29, [], 29⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3228504850 4831838208 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 176259 (mod 262144): B = 3248816914 (mod 4831838208), clock 29, endpoint 86830877 + 129140163 z. -/
def route823 : Chain :=
  ⟨⟨3248816914, 4831838208⟩, 29, [], 29⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3248816914 4831838208 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 176547 (mod 262144): B = 3254125330 (mod 4831838208), clock 29, endpoint 28990919 + 43046721 z. -/
def route824 : Chain :=
  ⟨⟨3254125330, 4831838208⟩, 29, [], 29⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3254125330 4831838208 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 176582 (mod 262144): B = 3254770450 (mod 4831838208), clock 29, endpoint 86989997 + 129140163 z. -/
def route825 : Chain :=
  ⟨⟨3254770450, 4831838208⟩, 29, [], 29⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3254770450 4831838208 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 176930 (mod 262144): B = 3261184786 (mod 4831838208), clock 29, endpoint 29053811 + 43046721 z. -/
def route826 : Chain :=
  ⟨⟨3261184786, 4831838208⟩, 29, [], 29⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3261184786 4831838208 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 176987 (mod 262144): B = 3262235410 (mod 4831838208), clock 29, endpoint 29063171 + 43046721 z. -/
def route827 : Chain :=
  ⟨⟨3262235410, 4831838208⟩, 29, [], 29⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3262235410 4831838208 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 177033 (mod 262144): B = 3263083282 (mod 4831838208), clock 29, endpoint 261636518 + 387420489 z. -/
def route828 : Chain :=
  ⟨⟨3263083282, 4831838208⟩, 29, [], 29⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3263083282 4831838208 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 177060 (mod 262144): B = 3263580946 (mod 4831838208), clock 29, endpoint 29075159 + 43046721 z. -/
def route829 : Chain :=
  ⟨⟨3263580946, 4831838208⟩, 29, [], 29⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3263580946 4831838208 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 177215 (mod 262144): B = 3266437906 (mod 4831838208), clock 29, endpoint 29100611 + 43046721 z. -/
def route830 : Chain :=
  ⟨⟨3266437906, 4831838208⟩, 29, [], 29⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3266437906 4831838208 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 177296 (mod 262144): B = 3267930898 (mod 4831838208), clock 29, endpoint 87341735 + 129140163 z. -/
def route831 : Chain :=
  ⟨⟨3267930898, 4831838208⟩, 29, [], 29⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3267930898 4831838208 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 177427 (mod 262144): B = 3270345490 (mod 4831838208), clock 29, endpoint 262218809 + 387420489 z. -/
def route832 : Chain :=
  ⟨⟨3270345490, 4831838208⟩, 29, [], 29⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3270345490 4831838208 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 177729 (mod 262144): B = 3275911954 (mod 4831838208), clock 29, endpoint 87555044 + 129140163 z. -/
def route833 : Chain :=
  ⟨⟨3275911954, 4831838208⟩, 29, [], 29⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3275911954 4831838208 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 178062 (mod 262144): B = 3282049810 (mod 4831838208), clock 29, endpoint 29239697 + 43046721 z. -/
def route834 : Chain :=
  ⟨⟨3282049810, 4831838208⟩, 29, [], 29⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3282049810 4831838208 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 178732 (mod 262144): B = 3294399250 (mod 4831838208), clock 29, endpoint 88049153 + 129140163 z. -/
def route835 : Chain :=
  ⟨⟨3294399250, 4831838208⟩, 29, [], 29⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3294399250 4831838208 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 178959 (mod 262144): B = 3298583314 (mod 4831838208), clock 29, endpoint 9795665 + 14348907 z. -/
def route836 : Chain :=
  ⟨⟨3298583314, 4831838208⟩, 29, [], 29⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3298583314 4831838208 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 179077 (mod 262144): B = 3300758290 (mod 4831838208), clock 29, endpoint 264657329 + 387420489 z. -/
def route837 : Chain :=
  ⟨⟨3300758290, 4831838208⟩, 29, [], 29⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3300758290 4831838208 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 179104 (mod 262144): B = 3301255954 (mod 4831838208), clock 29, endpoint 88232411 + 129140163 z. -/
def route838 : Chain :=
  ⟨⟨3301255954, 4831838208⟩, 29, [], 29⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3301255954 4831838208 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 179121 (mod 262144): B = 3301569298 (mod 4831838208), clock 29, endpoint 264722357 + 387420489 z. -/
def route839 : Chain :=
  ⟨⟨3301569298, 4831838208⟩, 29, [], 29⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3301569298 4831838208 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 179475 (mod 262144): B = 3308094226 (mod 4831838208), clock 29, endpoint 29471726 + 43046721 z. -/
def route840 : Chain :=
  ⟨⟨3308094226, 4831838208⟩, 29, [], 29⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3308094226 4831838208 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 179582 (mod 262144): B = 3310066450 (mod 4831838208), clock 29, endpoint 9829766 + 14348907 z. -/
def route841 : Chain :=
  ⟨⟨3310066450, 4831838208⟩, 29, [], 29⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3310066450 4831838208 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 179708 (mod 262144): B = 3312388882 (mod 4831838208), clock 29, endpoint 88529960 + 129140163 z. -/
def route842 : Chain :=
  ⟨⟨3312388882, 4831838208⟩, 29, [], 29⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3312388882 4831838208 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 180137 (mod 262144): B = 3320296210 (mod 4831838208), clock 29, endpoint 798671684 + 1162261467 z. -/
def route843 : Chain :=
  ⟨⟨3320296210, 4831838208⟩, 29, [], 29⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3320296210 4831838208 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 180206 (mod 262144): B = 3321568018 (mod 4831838208), clock 29, endpoint 88775291 + 129140163 z. -/
def route844 : Chain :=
  ⟨⟨3321568018, 4831838208⟩, 29, [], 29⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3321568018 4831838208 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 180269 (mod 262144): B = 3322729234 (mod 4831838208), clock 29, endpoint 29602109 + 43046721 z. -/
def route845 : Chain :=
  ⟨⟨3322729234, 4831838208⟩, 29, [], 29⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3322729234 4831838208 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 180364 (mod 262144): B = 3324480274 (mod 4831838208), clock 29, endpoint 9872570 + 14348907 z. -/
def route846 : Chain :=
  ⟨⟨3324480274, 4831838208⟩, 29, [], 29⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3324480274 4831838208 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 180474 (mod 262144): B = 3326507794 (mod 4831838208), clock 29, endpoint 9878591 + 14348907 z. -/
def route847 : Chain :=
  ⟨⟨3326507794, 4831838208⟩, 29, [], 29⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3326507794 4831838208 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 181238 (mod 262144): B = 3340589842 (mod 4831838208), clock 29, endpoint 29761229 + 43046721 z. -/
def route848 : Chain :=
  ⟨⟨3340589842, 4831838208⟩, 29, [], 29⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3340589842 4831838208 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 181269 (mod 262144): B = 3341161234 (mod 4831838208), clock 29, endpoint 803690606 + 1162261467 z. -/
def route849 : Chain :=
  ⟨⟨3341161234, 4831838208⟩, 29, [], 29⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3341161234 4831838208 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 181615 (mod 262144): B = 3347538706 (mod 4831838208), clock 29, endpoint 89469407 + 129140163 z. -/
def route850 : Chain :=
  ⟨⟨3347538706, 4831838208⟩, 29, [], 29⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3347538706 4831838208 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 181687 (mod 262144): B = 3348865810 (mod 4831838208), clock 29, endpoint 89504876 + 129140163 z. -/
def route851 : Chain :=
  ⟨⟨3348865810, 4831838208⟩, 29, [], 29⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3348865810 4831838208 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 182120 (mod 262144): B = 3356846866 (mod 4831838208), clock 29, endpoint 89718185 + 129140163 z. -/
def route852 : Chain :=
  ⟨⟨3356846866, 4831838208⟩, 29, [], 29⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3356846866 4831838208 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 182700 (mod 262144): B = 3367537426 (mod 4831838208), clock 29, endpoint 30001304 + 43046721 z. -/
def route853 : Chain :=
  ⟨⟨3367537426, 4831838208⟩, 29, [], 29⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3367537426 4831838208 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 182765 (mod 262144): B = 3368735506 (mod 4831838208), clock 29, endpoint 30011978 + 43046721 z. -/
def route854 : Chain :=
  ⟨⟨3368735506, 4831838208⟩, 29, [], 29⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3368735506 4831838208 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 183720 (mod 262144): B = 3386338066 (mod 4831838208), clock 29, endpoint 271519181 + 387420489 z. -/
def route855 : Chain :=
  ⟨⟨3386338066, 4831838208⟩, 29, [], 29⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3386338066 4831838208 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 184084 (mod 262144): B = 3393047314 (mod 4831838208), clock 29, endpoint 30228572 + 43046721 z. -/
def route856 : Chain :=
  ⟨⟨3393047314, 4831838208⟩, 29, [], 29⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3393047314 4831838208 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 184259 (mod 262144): B = 3396272914 (mod 4831838208), clock 29, endpoint 272315765 + 387420489 z. -/
def route857 : Chain :=
  ⟨⟨3396272914, 4831838208⟩, 29, [], 29⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3396272914 4831838208 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 184268 (mod 262144): B = 3396438802 (mod 4831838208), clock 29, endpoint 2450961605 + 3486784401 z. -/
def route858 : Chain :=
  ⟨⟨3396438802, 4831838208⟩, 29, [], 29⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3396438802 4831838208 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 184740 (mod 262144): B = 3405138706 (mod 4831838208), clock 29, endpoint 30336293 + 43046721 z. -/
def route859 : Chain :=
  ⟨⟨3405138706, 4831838208⟩, 29, [], 29⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3405138706 4831838208 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 185193 (mod 262144): B = 3413488402 (mod 4831838208), clock 29, endpoint 91232039 + 129140163 z. -/
def route860 : Chain :=
  ⟨⟨3413488402, 4831838208⟩, 29, [], 29⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3413488402 4831838208 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 185553 (mod 262144): B = 3420123922 (mod 4831838208), clock 29, endpoint 274228157 + 387420489 z. -/
def route861 : Chain :=
  ⟨⟨3420123922, 4831838208⟩, 29, [], 29⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3420123922 4831838208 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 185954 (mod 262144): B = 3427515154 (mod 4831838208), clock 29, endpoint 91606931 + 129140163 z. -/
def route862 : Chain :=
  ⟨⟨3427515154, 4831838208⟩, 29, [], 29⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3427515154 4831838208 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 185982 (mod 262144): B = 3428031250 (mod 4831838208), clock 29, endpoint 30540242 + 43046721 z. -/
def route863 : Chain :=
  ⟨⟨3428031250, 4831838208⟩, 29, [], 29⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3428031250 4831838208 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 186133 (mod 262144): B = 3430814482 (mod 4831838208), clock 29, endpoint 275085335 + 387420489 z. -/
def route864 : Chain :=
  ⟨⟨3430814482, 4831838208⟩, 29, [], 29⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3430814482 4831838208 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 186961 (mod 262144): B = 3446076178 (mod 4831838208), clock 29, endpoint 276309029 + 387420489 z. -/
def route865 : Chain :=
  ⟨⟨3446076178, 4831838208⟩, 29, [], 29⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3446076178 4831838208 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 187191 (mod 262144): B = 3450315538 (mod 4831838208), clock 29, endpoint 92216315 + 129140163 z. -/
def route866 : Chain :=
  ⟨⟨3450315538, 4831838208⟩, 29, [], 29⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3450315538 4831838208 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 187208 (mod 262144): B = 3450628882 (mod 4831838208), clock 29, endpoint 276674069 + 387420489 z. -/
def route867 : Chain :=
  ⟨⟨3450628882, 4831838208⟩, 29, [], 29⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3450628882 4831838208 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 187236 (mod 262144): B = 3451144978 (mod 4831838208), clock 29, endpoint 30746162 + 43046721 z. -/
def route868 : Chain :=
  ⟨⟨3451144978, 4831838208⟩, 29, [], 29⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3451144978 4831838208 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 187601 (mod 262144): B = 3457872658 (mod 4831838208), clock 29, endpoint 831764639 + 1162261467 z. -/
def route869 : Chain :=
  ⟨⟨3457872658, 4831838208⟩, 29, [], 29⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3457872658 4831838208 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 187828 (mod 262144): B = 3462056722 (mod 4831838208), clock 29, endpoint 10281125 + 14348907 z. -/
def route870 : Chain :=
  ⟨⟨3462056722, 4831838208⟩, 29, [], 29⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3462056722 4831838208 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 188014 (mod 262144): B = 3465485074 (mod 4831838208), clock 29, endpoint 30873917 + 43046721 z. -/
def route871 : Chain :=
  ⟨⟨3465485074, 4831838208⟩, 29, [], 29⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3465485074 4831838208 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 188079 (mod 262144): B = 3466683154 (mod 4831838208), clock 29, endpoint 30884591 + 43046721 z. -/
def route872 : Chain :=
  ⟨⟨3466683154, 4831838208⟩, 29, [], 29⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3466683154 4831838208 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 188513 (mod 262144): B = 3474682642 (mod 4831838208), clock 29, endpoint 92867573 + 129140163 z. -/
def route873 : Chain :=
  ⟨⟨3474682642, 4831838208⟩, 29, [], 29⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3474682642 4831838208 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 189094 (mod 262144): B = 3485391634 (mod 4831838208), clock 29, endpoint 93153791 + 129140163 z. -/
def route874 : Chain :=
  ⟨⟨3485391634, 4831838208⟩, 29, [], 29⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3485391634 4831838208 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 189260 (mod 262144): B = 3488451346 (mod 4831838208), clock 29, endpoint 31078523 + 43046721 z. -/
def route875 : Chain :=
  ⟨⟨3488451346, 4831838208⟩, 29, [], 29⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3488451346 4831838208 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 189484 (mod 262144): B = 3492580114 (mod 4831838208), clock 29, endpoint 31115306 + 43046721 z. -/
def route876 : Chain :=
  ⟨⟨3492580114, 4831838208⟩, 29, [], 29⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3492580114 4831838208 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 189508 (mod 262144): B = 3493022482 (mod 4831838208), clock 29, endpoint 31119248 + 43046721 z. -/
def route877 : Chain :=
  ⟨⟨3493022482, 4831838208⟩, 29, [], 29⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3493022482 4831838208 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 190492 (mod 262144): B = 3511159570 (mod 4831838208), clock 29, endpoint 93842489 + 129140163 z. -/
def route878 : Chain :=
  ⟨⟨3511159570, 4831838208⟩, 29, [], 29⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3511159570 4831838208 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 190529 (mod 262144): B = 3511841554 (mod 4831838208), clock 29, endpoint 281582147 + 387420489 z. -/
def route879 : Chain :=
  ⟨⟨3511841554, 4831838208⟩, 29, [], 29⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3511841554 4831838208 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 190644 (mod 262144): B = 3513961234 (mod 4831838208), clock 29, endpoint 31305791 + 43046721 z. -/
def route880 : Chain :=
  ⟨⟨3513961234, 4831838208⟩, 29, [], 29⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3513961234 4831838208 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 190992 (mod 262144): B = 3520375570 (mod 4831838208), clock 29, endpoint 10454312 + 14348907 z. -/
def route881 : Chain :=
  ⟨⟨3520375570, 4831838208⟩, 29, [], 29⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3520375570 4831838208 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 190993 (mod 262144): B = 3520394002 (mod 4831838208), clock 29, endpoint 7621232996 + 10460353203 z. -/
def route882 : Chain :=
  ⟨⟨3520394002, 4831838208⟩, 29, [], 29⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3520394002 4831838208 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 191439 (mod 262144): B = 3528614674 (mod 4831838208), clock 29, endpoint 94309010 + 129140163 z. -/
def route883 : Chain :=
  ⟨⟨3528614674, 4831838208⟩, 29, [], 29⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3528614674 4831838208 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 191612 (mod 262144): B = 3531803410 (mod 4831838208), clock 29, endpoint 283182704 + 387420489 z. -/
def route884 : Chain :=
  ⟨⟨3531803410, 4831838208⟩, 29, [], 29⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3531803410 4831838208 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 191756 (mod 262144): B = 3534457618 (mod 4831838208), clock 29, endpoint 31488392 + 43046721 z. -/
def route885 : Chain :=
  ⟨⟨3534457618, 4831838208⟩, 29, [], 29⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3534457618 4831838208 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 191937 (mod 262144): B = 3537793810 (mod 4831838208), clock 29, endpoint 283663019 + 387420489 z. -/
def route886 : Chain :=
  ⟨⟨3537793810, 4831838208⟩, 29, [], 29⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3537793810 4831838208 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 192238 (mod 262144): B = 3543341842 (mod 4831838208), clock 29, endpoint 10522514 + 14348907 z. -/
def route887 : Chain :=
  ⟨⟨3543341842, 4831838208⟩, 29, [], 29⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3543341842 4831838208 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 192241 (mod 262144): B = 3543397138 (mod 4831838208), clock 29, endpoint 284112299 + 387420489 z. -/
def route888 : Chain :=
  ⟨⟨3543397138, 4831838208⟩, 29, [], 29⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3543397138 4831838208 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 192376 (mod 262144): B = 3545885458 (mod 4831838208), clock 29, endpoint 94770605 + 129140163 z. -/
def route889 : Chain :=
  ⟨⟨3545885458, 4831838208⟩, 29, [], 29⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3545885458 4831838208 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 192389 (mod 262144): B = 3546125074 (mod 4831838208), clock 29, endpoint 284331026 + 387420489 z. -/
def route890 : Chain :=
  ⟨⟨3546125074, 4831838208⟩, 29, [], 29⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3546125074 4831838208 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 192577 (mod 262144): B = 3549590290 (mod 4831838208), clock 29, endpoint 853826609 + 1162261467 z. -/
def route891 : Chain :=
  ⟨⟨3549590290, 4831838208⟩, 29, [], 29⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3549590290 4831838208 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 192657 (mod 262144): B = 3551064850 (mod 4831838208), clock 29, endpoint 94909034 + 129140163 z. -/
def route892 : Chain :=
  ⟨⟨3551064850, 4831838208⟩, 29, [], 29⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3551064850 4831838208 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 193142 (mod 262144): B = 3560004370 (mod 4831838208), clock 29, endpoint 10571996 + 14348907 z. -/
def route893 : Chain :=
  ⟨⟨3560004370, 4831838208⟩, 29, [], 29⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3560004370 4831838208 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 193208 (mod 262144): B = 3561220882 (mod 4831838208), clock 29, endpoint 95180474 + 129140163 z. -/
def route894 : Chain :=
  ⟨⟨3561220882, 4831838208⟩, 29, [], 29⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3561220882 4831838208 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 193489 (mod 262144): B = 3566400274 (mod 4831838208), clock 29, endpoint 95318903 + 129140163 z. -/
def route895 : Chain :=
  ⟨⟨3566400274, 4831838208⟩, 29, [], 29⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3566400274 4831838208 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 193796 (mod 262144): B = 3572058898 (mod 4831838208), clock 29, endpoint 31823381 + 43046721 z. -/
def route896 : Chain :=
  ⟨⟨3572058898, 4831838208⟩, 29, [], 29⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3572058898 4831838208 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 193941 (mod 262144): B = 3574731538 (mod 4831838208), clock 29, endpoint 95541572 + 129140163 z. -/
def route897 : Chain :=
  ⟨⟨3574731538, 4831838208⟩, 29, [], 29⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3574731538 4831838208 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 194168 (mod 262144): B = 3578915602 (mod 4831838208), clock 29, endpoint 286960196 + 387420489 z. -/
def route898 : Chain :=
  ⟨⟨3578915602, 4831838208⟩, 29, [], 29⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3578915602 4831838208 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 194241 (mod 262144): B = 3580261138 (mod 4831838208), clock 29, endpoint 95689361 + 129140163 z. -/
def route899 : Chain :=
  ⟨⟨3580261138, 4831838208⟩, 29, [], 29⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3580261138 4831838208 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 194425 (mod 262144): B = 3583652626 (mod 4831838208), clock 29, endpoint 287340014 + 387420489 z. -/
def route900 : Chain :=
  ⟨⟨3583652626, 4831838208⟩, 29, [], 29⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3583652626 4831838208 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 194639 (mod 262144): B = 3587597074 (mod 4831838208), clock 29, endpoint 31961810 + 43046721 z. -/
def route901 : Chain :=
  ⟨⟨3587597074, 4831838208⟩, 29, [], 29⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3587597074 4831838208 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 194804 (mod 262144): B = 3590638354 (mod 4831838208), clock 29, endpoint 95966714 + 129140163 z. -/
def route902 : Chain :=
  ⟨⟨3590638354, 4831838208⟩, 29, [], 29⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3590638354 4831838208 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 195107 (mod 262144): B = 3596223250 (mod 4831838208), clock 29, endpoint 96115979 + 129140163 z. -/
def route903 : Chain :=
  ⟨⟨3596223250, 4831838208⟩, 29, [], 29⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3596223250 4831838208 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 195524 (mod 262144): B = 3603909394 (mod 4831838208), clock 29, endpoint 10702379 + 14348907 z. -/
def route904 : Chain :=
  ⟨⟨3603909394, 4831838208⟩, 29, [], 29⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3603909394 4831838208 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 195604 (mod 262144): B = 3605383954 (mod 4831838208), clock 29, endpoint 32120273 + 43046721 z. -/
def route905 : Chain :=
  ⟨⟨3605383954, 4831838208⟩, 29, [], 29⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3605383954 4831838208 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 195854 (mod 262144): B = 3609991954 (mod 4831838208), clock 29, endpoint 10720442 + 14348907 z. -/
def route906 : Chain :=
  ⟨⟨3609991954, 4831838208⟩, 29, [], 29⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3609991954 4831838208 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 195861 (mod 262144): B = 3610120978 (mod 4831838208), clock 29, endpoint 289462268 + 387420489 z. -/
def route907 : Chain :=
  ⟨⟨3610120978, 4831838208⟩, 29, [], 29⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3610120978 4831838208 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 195958 (mod 262144): B = 3611908882 (mod 4831838208), clock 29, endpoint 32178404 + 43046721 z. -/
def route908 : Chain :=
  ⟨⟨3611908882, 4831838208⟩, 29, [], 29⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3611908882 4831838208 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 196009 (mod 262144): B = 3612848914 (mod 4831838208), clock 29, endpoint 289680995 + 387420489 z. -/
def route909 : Chain :=
  ⟨⟨3612848914, 4831838208⟩, 29, [], 29⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3612848914 4831838208 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 196038 (mod 262144): B = 3613383442 (mod 4831838208), clock 29, endpoint 96574619 + 129140163 z. -/
def route910 : Chain :=
  ⟨⟨3613383442, 4831838208⟩, 29, [], 29⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3613383442 4831838208 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 196233 (mod 262144): B = 3616977682 (mod 4831838208), clock 29, endpoint 290012042 + 387420489 z. -/
def route911 : Chain :=
  ⟨⟨3616977682, 4831838208⟩, 29, [], 29⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3616977682 4831838208 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 196429 (mod 262144): B = 3620590354 (mod 4831838208), clock 29, endpoint 96767237 + 129140163 z. -/
def route912 : Chain :=
  ⟨⟨3620590354, 4831838208⟩, 29, [], 29⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3620590354 4831838208 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 196496 (mod 262144): B = 3621825298 (mod 4831838208), clock 29, endpoint 32266748 + 43046721 z. -/
def route913 : Chain :=
  ⟨⟨3621825298, 4831838208⟩, 29, [], 29⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3621825298 4831838208 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 196837 (mod 262144): B = 3628110610 (mod 4831838208), clock 29, endpoint 290904689 + 387420489 z. -/
def route914 : Chain :=
  ⟨⟨3628110610, 4831838208⟩, 29, [], 29⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3628110610 4831838208 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 197262 (mod 262144): B = 3635944210 (mod 4831838208), clock 29, endpoint 97177598 + 129140163 z. -/
def route915 : Chain :=
  ⟨⟨3635944210, 4831838208⟩, 29, [], 29⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3635944210 4831838208 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 197516 (mod 262144): B = 3640625938 (mod 4831838208), clock 29, endpoint 97302728 + 129140163 z. -/
def route916 : Chain :=
  ⟨⟨3640625938, 4831838208⟩, 29, [], 29⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3640625938 4831838208 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 197552 (mod 262144): B = 3641289490 (mod 4831838208), clock 29, endpoint 10813385 + 14348907 z. -/
def route917 : Chain :=
  ⟨⟨3641289490, 4831838208⟩, 29, [], 29⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3641289490 4831838208 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 197909 (mod 262144): B = 3647869714 (mod 4831838208), clock 29, endpoint 32498777 + 43046721 z. -/
def route918 : Chain :=
  ⟨⟨3647869714, 4831838208⟩, 29, [], 29⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3647869714 4831838208 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 197990 (mod 262144): B = 3649362706 (mod 4831838208), clock 29, endpoint 97536233 + 129140163 z. -/
def route919 : Chain :=
  ⟨⟨3649362706, 4831838208⟩, 29, [], 29⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3649362706 4831838208 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 198009 (mod 262144): B = 3649712914 (mod 4831838208), clock 29, endpoint 97545593 + 129140163 z. -/
def route920 : Chain :=
  ⟨⟨3649712914, 4831838208⟩, 29, [], 29⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3649712914 4831838208 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 198316 (mod 262144): B = 3655371538 (mod 4831838208), clock 29, endpoint 32565611 + 43046721 z. -/
def route921 : Chain :=
  ⟨⟨3655371538, 4831838208⟩, 29, [], 29⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3655371538 4831838208 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 198440 (mod 262144): B = 3657657106 (mod 4831838208), clock 29, endpoint 293273750 + 387420489 z. -/
def route922 : Chain :=
  ⟨⟨3657657106, 4831838208⟩, 29, [], 29⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3657657106 4831838208 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 199187 (mod 262144): B = 3671425810 (mod 4831838208), clock 29, endpoint 294377735 + 387420489 z. -/
def route923 : Chain :=
  ⟨⟨3671425810, 4831838208⟩, 29, [], 29⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3671425810 4831838208 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 199217 (mod 262144): B = 3671978770 (mod 4831838208), clock 29, endpoint 98140691 + 129140163 z. -/
def route924 : Chain :=
  ⟨⟨3671978770, 4831838208⟩, 29, [], 29⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3671978770 4831838208 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 199372 (mod 262144): B = 3674835730 (mod 4831838208), clock 29, endpoint 10913006 + 14348907 z. -/
def route925 : Chain :=
  ⟨⟨3674835730, 4831838208⟩, 29, [], 29⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3674835730 4831838208 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 199401 (mod 262144): B = 3675370258 (mod 4831838208), clock 29, endpoint 294694004 + 387420489 z. -/
def route926 : Chain :=
  ⟨⟨3675370258, 4831838208⟩, 29, [], 29⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3675370258 4831838208 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 199528 (mod 262144): B = 3677711122 (mod 4831838208), clock 29, endpoint 294881696 + 387420489 z. -/
def route927 : Chain :=
  ⟨⟨3677711122, 4831838208⟩, 29, [], 29⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3677711122 4831838208 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 199678 (mod 262144): B = 3680475922 (mod 4831838208), clock 29, endpoint 98367797 + 129140163 z. -/
def route928 : Chain :=
  ⟨⟨3680475922, 4831838208⟩, 29, [], 29⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3680475922 4831838208 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 199768 (mod 262144): B = 3682134802 (mod 4831838208), clock 29, endpoint 98412131 + 129140163 z. -/
def route929 : Chain :=
  ⟨⟨3682134802, 4831838208⟩, 29, [], 29⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3682134802 4831838208 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 200928 (mod 262144): B = 3703515922 (mod 4831838208), clock 29, endpoint 296950745 + 387420489 z. -/
def route930 : Chain :=
  ⟨⟨3703515922, 4831838208⟩, 29, [], 29⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3703515922 4831838208 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 200948 (mod 262144): B = 3703884562 (mod 4831838208), clock 29, endpoint 10999271 + 14348907 z. -/
def route931 : Chain :=
  ⟨⟨3703884562, 4831838208⟩, 29, [], 29⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3703884562 4831838208 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 201969 (mod 262144): B = 3722703634 (mod 4831838208), clock 29, endpoint 298489232 + 387420489 z. -/
def route932 : Chain :=
  ⟨⟨3722703634, 4831838208⟩, 29, [], 29⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3722703634 4831838208 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 202028 (mod 262144): B = 3723791122 (mod 4831838208), clock 29, endpoint 99525476 + 129140163 z. -/
def route933 : Chain :=
  ⟨⟨3723791122, 4831838208⟩, 29, [], 29⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3723791122 4831838208 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 202441 (mod 262144): B = 3731403538 (mod 4831838208), clock 29, endpoint 299186795 + 387420489 z. -/
def route934 : Chain :=
  ⟨⟨3731403538, 4831838208⟩, 29, [], 29⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3731403538 4831838208 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 202537 (mod 262144): B = 3733173010 (mod 4831838208), clock 29, endpoint 99776225 + 129140163 z. -/
def route935 : Chain :=
  ⟨⟨3733173010, 4831838208⟩, 29, [], 29⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3733173010 4831838208 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 202552 (mod 262144): B = 3733449490 (mod 4831838208), clock 29, endpoint 99783614 + 129140163 z. -/
def route936 : Chain :=
  ⟨⟨3733449490, 4831838208⟩, 29, [], 29⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3733449490 4831838208 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 203660 (mod 262144): B = 3753872146 (mod 4831838208), clock 29, endpoint 11147717 + 14348907 z. -/
def route937 : Chain :=
  ⟨⟨3753872146, 4831838208⟩, 29, [], 29⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3753872146 4831838208 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 203736 (mod 262144): B = 3755272978 (mod 4831838208), clock 29, endpoint 33455630 + 43046721 z. -/
def route938 : Chain :=
  ⟨⟨3755272978, 4831838208⟩, 29, [], 29⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3755272978 4831838208 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 203836 (mod 262144): B = 3757116178 (mod 4831838208), clock 29, endpoint 100416152 + 129140163 z. -/
def route939 : Chain :=
  ⟨⟨3757116178, 4831838208⟩, 29, [], 29⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3757116178 4831838208 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 203960 (mod 262144): B = 3759401746 (mod 4831838208), clock 29, endpoint 33492413 + 43046721 z. -/
def route940 : Chain :=
  ⟨⟨3759401746, 4831838208⟩, 29, [], 29⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3759401746 4831838208 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 204017 (mod 262144): B = 3760452370 (mod 4831838208), clock 29, endpoint 33501773 + 43046721 z. -/
def route941 : Chain :=
  ⟨⟨3760452370, 4831838208⟩, 29, [], 29⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3760452370 4831838208 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 204577 (mod 262144): B = 3770774290 (mod 4831838208), clock 29, endpoint 100781192 + 129140163 z. -/
def route942 : Chain :=
  ⟨⟨3770774290, 4831838208⟩, 29, [], 29⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3770774290 4831838208 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 204624 (mod 262144): B = 3771640594 (mod 4831838208), clock 29, endpoint 302413034 + 387420489 z. -/
def route943 : Chain :=
  ⟨⟨3771640594, 4831838208⟩, 29, [], 29⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3771640594 4831838208 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 204876 (mod 262144): B = 3776285458 (mod 4831838208), clock 29, endpoint 33642830 + 43046721 z. -/
def route944 : Chain :=
  ⟨⟨3776285458, 4831838208⟩, 29, [], 29⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3776285458 4831838208 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 204924 (mod 262144): B = 3777170194 (mod 4831838208), clock 29, endpoint 302856401 + 387420489 z. -/
def route945 : Chain :=
  ⟨⟨3777170194, 4831838208⟩, 29, [], 29⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3777170194 4831838208 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 205192 (mod 262144): B = 3782109970 (mod 4831838208), clock 29, endpoint 101084159 + 129140163 z. -/
def route946 : Chain :=
  ⟨⟨3782109970, 4831838208⟩, 29, [], 29⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3782109970 4831838208 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 205200 (mod 262144): B = 3782257426 (mod 4831838208), clock 29, endpoint 101088101 + 129140163 z. -/
def route947 : Chain :=
  ⟨⟨3782257426, 4831838208⟩, 29, [], 29⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3782257426 4831838208 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 205640 (mod 262144): B = 3790367506 (mod 4831838208), clock 29, endpoint 911743715 + 1162261467 z. -/
def route948 : Chain :=
  ⟨⟨3790367506, 4831838208⟩, 29, [], 29⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3790367506 4831838208 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 205822 (mod 262144): B = 3793722130 (mod 4831838208), clock 29, endpoint 11266058 + 14348907 z. -/
def route949 : Chain :=
  ⟨⟨3793722130, 4831838208⟩, 29, [], 29⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3793722130 4831838208 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 206172 (mod 262144): B = 3800173330 (mod 4831838208), clock 29, endpoint 101566937 + 129140163 z. -/
def route950 : Chain :=
  ⟨⟨3800173330, 4831838208⟩, 29, [], 29⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3800173330 4831838208 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 206391 (mod 262144): B = 3804209938 (mod 4831838208), clock 29, endpoint 33891608 + 43046721 z. -/
def route951 : Chain :=
  ⟨⟨3804209938, 4831838208⟩, 29, [], 29⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3804209938 4831838208 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 206449 (mod 262144): B = 3805278994 (mod 4831838208), clock 29, endpoint 915330557 + 1162261467 z. -/
def route952 : Chain :=
  ⟨⟨3805278994, 4831838208⟩, 29, [], 29⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3805278994 4831838208 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 206609 (mod 262144): B = 3808228114 (mod 4831838208), clock 29, endpoint 101782217 + 129140163 z. -/
def route953 : Chain :=
  ⟨⟨3808228114, 4831838208⟩, 29, [], 29⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3808228114 4831838208 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 207393 (mod 262144): B = 3822678802 (mod 4831838208), clock 29, endpoint 2758547846 + 3486784401 z. -/
def route954 : Chain :=
  ⟨⟨3822678802, 4831838208⟩, 29, [], 29⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3822678802 4831838208 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 207526 (mod 262144): B = 3825130258 (mod 4831838208), clock 29, endpoint 306701876 + 387420489 z. -/
def route955 : Chain :=
  ⟨⟨3825130258, 4831838208⟩, 29, [], 29⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3825130258 4831838208 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 207924 (mod 262144): B = 3832466194 (mod 4831838208), clock 29, endpoint 102430028 + 129140163 z. -/
def route956 : Chain :=
  ⟨⟨3832466194, 4831838208⟩, 29, [], 29⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3832466194 4831838208 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 208392 (mod 262144): B = 3841092370 (mod 4831838208), clock 29, endpoint 307981730 + 387420489 z. -/
def route957 : Chain :=
  ⟨⟨3841092370, 4831838208⟩, 29, [], 29⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3841092370 4831838208 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 208803 (mod 262144): B = 3848667922 (mod 4831838208), clock 29, endpoint 11429228 + 14348907 z. -/
def route958 : Chain :=
  ⟨⟨3848667922, 4831838208⟩, 29, [], 29⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3848667922 4831838208 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 208937 (mod 262144): B = 3851137810 (mod 4831838208), clock 29, endpoint 926361542 + 1162261467 z. -/
def route959 : Chain :=
  ⟨⟨3851137810, 4831838208⟩, 29, [], 29⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3851137810 4831838208 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 208977 (mod 262144): B = 3851875090 (mod 4831838208), clock 29, endpoint 308846297 + 387420489 z. -/
def route960 : Chain :=
  ⟨⟨3851875090, 4831838208⟩, 29, [], 29⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3851875090 4831838208 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 209040 (mod 262144): B = 3853036306 (mod 4831838208), clock 29, endpoint 102979802 + 129140163 z. -/
def route961 : Chain :=
  ⟨⟨3853036306, 4831838208⟩, 29, [], 29⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3853036306 4831838208 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 209148 (mod 262144): B = 3855026962 (mod 4831838208), clock 29, endpoint 309099017 + 387420489 z. -/
def route962 : Chain :=
  ⟨⟨3855026962, 4831838208⟩, 29, [], 29⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3855026962 4831838208 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 209390 (mod 262144): B = 3859487506 (mod 4831838208), clock 29, endpoint 103152224 + 129140163 z. -/
def route963 : Chain :=
  ⟨⟨3859487506, 4831838208⟩, 29, [], 29⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3859487506 4831838208 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 209502 (mod 262144): B = 3861551890 (mod 4831838208), clock 29, endpoint 34402466 + 43046721 z. -/
def route964 : Chain :=
  ⟨⟨3861551890, 4831838208⟩, 29, [], 29⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3861551890 4831838208 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 209993 (mod 262144): B = 3870602002 (mod 4831838208), clock 29, endpoint 931043504 + 1162261467 z. -/
def route965 : Chain :=
  ⟨⟨3870602002, 4831838208⟩, 29, [], 29⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3870602002 4831838208 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 210001 (mod 262144): B = 3870749458 (mod 4831838208), clock 29, endpoint 103453220 + 129140163 z. -/
def route966 : Chain :=
  ⟨⟨3870749458, 4831838208⟩, 29, [], 29⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3870749458 4831838208 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 210016 (mod 262144): B = 3871025938 (mod 4831838208), clock 29, endpoint 103460609 + 129140163 z. -/
def route967 : Chain :=
  ⟨⟨3871025938, 4831838208⟩, 29, [], 29⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3871025938 4831838208 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 210296 (mod 262144): B = 3876186898 (mod 4831838208), clock 29, endpoint 34532849 + 43046721 z. -/
def route968 : Chain :=
  ⟨⟨3876186898, 4831838208⟩, 29, [], 29⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3876186898 4831838208 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 210398 (mod 262144): B = 3878066962 (mod 4831838208), clock 29, endpoint 310946384 + 387420489 z. -/
def route969 : Chain :=
  ⟨⟨3878066962, 4831838208⟩, 29, [], 29⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3878066962 4831838208 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 210520 (mod 262144): B = 3880315666 (mod 4831838208), clock 29, endpoint 34569632 + 43046721 z. -/
def route970 : Chain :=
  ⟨⟨3880315666, 4831838208⟩, 29, [], 29⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3880315666 4831838208 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 210696 (mod 262144): B = 3883559698 (mod 4831838208), clock 29, endpoint 103795598 + 129140163 z. -/
def route971 : Chain :=
  ⟨⟨3883559698, 4831838208⟩, 29, [], 29⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3883559698 4831838208 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 211209 (mod 262144): B = 3893015314 (mod 4831838208), clock 29, endpoint 936434852 + 1162261467 z. -/
def route972 : Chain :=
  ⟨⟨3893015314, 4831838208⟩, 29, [], 29⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3893015314 4831838208 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 211337 (mod 262144): B = 3895374610 (mod 4831838208), clock 29, endpoint 312334121 + 387420489 z. -/
def route973 : Chain :=
  ⟨⟨3895374610, 4831838208⟩, 29, [], 29⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3895374610 4831838208 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 211348 (mod 262144): B = 3895577362 (mod 4831838208), clock 29, endpoint 3856178 + 4782969 z. -/
def route974 : Chain :=
  ⟨⟨3895577362, 4831838208⟩, 29, [], 29⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3895577362 4831838208 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 211513 (mod 262144): B = 3898618642 (mod 4831838208), clock 29, endpoint 312594230 + 387420489 z. -/
def route975 : Chain :=
  ⟨⟨3898618642, 4831838208⟩, 29, [], 29⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3898618642 4831838208 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 211652 (mod 262144): B = 3901180690 (mod 4831838208), clock 29, endpoint 34755518 + 43046721 z. -/
def route976 : Chain :=
  ⟨⟨3901180690, 4831838208⟩, 29, [], 29⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3901180690 4831838208 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 211977 (mod 262144): B = 3907171090 (mod 4831838208), clock 29, endpoint 939839915 + 1162261467 z. -/
def route977 : Chain :=
  ⟨⟨3907171090, 4831838208⟩, 29, [], 29⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3907171090 4831838208 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 212109 (mod 262144): B = 3909604114 (mod 4831838208), clock 29, endpoint 104491685 + 129140163 z. -/
def route978 : Chain :=
  ⟨⟨3909604114, 4831838208⟩, 29, [], 29⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3909604114 4831838208 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 212316 (mod 262144): B = 3913419538 (mod 4831838208), clock 29, endpoint 313780979 + 387420489 z. -/
def route979 : Chain :=
  ⟨⟨3913419538, 4831838208⟩, 29, [], 29⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3913419538 4831838208 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 212385 (mod 262144): B = 3914691346 (mod 4831838208), clock 29, endpoint 34875884 + 43046721 z. -/
def route980 : Chain :=
  ⟨⟨3914691346, 4831838208⟩, 29, [], 29⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3914691346 4831838208 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 212446 (mod 262144): B = 3915815698 (mod 4831838208), clock 29, endpoint 34885901 + 43046721 z. -/
def route981 : Chain :=
  ⟨⟨3915815698, 4831838208⟩, 29, [], 29⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3915815698 4831838208 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 212450 (mod 262144): B = 3915889426 (mod 4831838208), clock 29, endpoint 34886558 + 43046721 z. -/
def route982 : Chain :=
  ⟨⟨3915889426, 4831838208⟩, 29, [], 29⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3915889426 4831838208 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 212827 (mod 262144): B = 3922838290 (mod 4831838208), clock 29, endpoint 104845394 + 129140163 z. -/
def route983 : Chain :=
  ⟨⟨3922838290, 4831838208⟩, 29, [], 29⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3922838290 4831838208 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 212840 (mod 262144): B = 3923077906 (mod 4831838208), clock 29, endpoint 314555393 + 387420489 z. -/
def route984 : Chain :=
  ⟨⟨3923077906, 4831838208⟩, 29, [], 29⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3923077906 4831838208 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 213008 (mod 262144): B = 3926174482 (mod 4831838208), clock 29, endpoint 34978187 + 43046721 z. -/
def route985 : Chain :=
  ⟨⟨3926174482, 4831838208⟩, 29, [], 29⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3926174482 4831838208 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 213013 (mod 262144): B = 3926266642 (mod 4831838208), clock 29, endpoint 104937023 + 129140163 z. -/
def route986 : Chain :=
  ⟨⟨3926266642, 4831838208⟩, 29, [], 29⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3926266642 4831838208 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 213164 (mod 262144): B = 3929049874 (mod 4831838208), clock 29, endpoint 11667935 + 14348907 z. -/
def route987 : Chain :=
  ⟨⟨3929049874, 4831838208⟩, 29, [], 29⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3929049874 4831838208 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 213902 (mod 262144): B = 3942652690 (mod 4831838208), clock 29, endpoint 105374972 + 129140163 z. -/
def route988 : Chain :=
  ⟨⟨3942652690, 4831838208⟩, 29, [], 29⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3942652690 4831838208 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 214068 (mod 262144): B = 3945712402 (mod 4831838208), clock 29, endpoint 11717417 + 14348907 z. -/
def route989 : Chain :=
  ⟨⟨3945712402, 4831838208⟩, 29, [], 29⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3945712402 4831838208 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 214307 (mod 262144): B = 3950117650 (mod 4831838208), clock 29, endpoint 35191496 + 43046721 z. -/
def route990 : Chain :=
  ⟨⟨3950117650, 4831838208⟩, 29, [], 29⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3950117650 4831838208 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 214472 (mod 262144): B = 3953158930 (mod 4831838208), clock 29, endpoint 105655772 + 129140163 z. -/
def route991 : Chain :=
  ⟨⟨3953158930, 4831838208⟩, 29, [], 29⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3953158930 4831838208 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 215081 (mod 262144): B = 3964384018 (mod 4831838208), clock 29, endpoint 2860806134 + 3486784401 z. -/
def route992 : Chain :=
  ⟨⟨3964384018, 4831838208⟩, 29, [], 29⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3964384018 4831838208 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 215095 (mod 262144): B = 3964642066 (mod 4831838208), clock 29, endpoint 105962681 + 129140163 z. -/
def route993 : Chain :=
  ⟨⟨3964642066, 4831838208⟩, 29, [], 29⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3964642066 4831838208 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 215284 (mod 262144): B = 3968125714 (mod 4831838208), clock 29, endpoint 35351930 + 43046721 z. -/
def route994 : Chain :=
  ⟨⟨3968125714, 4831838208⟩, 29, [], 29⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3968125714 4831838208 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 215315 (mod 262144): B = 3968697106 (mod 4831838208), clock 29, endpoint 106071059 + 129140163 z. -/
def route995 : Chain :=
  ⟨⟨3968697106, 4831838208⟩, 29, [], 29⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3968697106 4831838208 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 215439 (mod 262144): B = 3970982674 (mod 4831838208), clock 29, endpoint 35377382 + 43046721 z. -/
def route996 : Chain :=
  ⟨⟨3970982674, 4831838208⟩, 29, [], 29⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3970982674 4831838208 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 215492 (mod 262144): B = 3971959570 (mod 4831838208), clock 29, endpoint 318474767 + 387420489 z. -/
def route997 : Chain :=
  ⟨⟨3971959570, 4831838208⟩, 29, [], 29⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3971959570 4831838208 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 215500 (mod 262144): B = 3972107026 (mod 4831838208), clock 29, endpoint 35387399 + 43046721 z. -/
def route998 : Chain :=
  ⟨⟨3972107026, 4831838208⟩, 29, [], 29⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3972107026 4831838208 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 215534 (mod 262144): B = 3972733714 (mod 4831838208), clock 29, endpoint 11797661 + 14348907 z. -/
def route999 : Chain :=
  ⟨⟨3972733714, 4831838208⟩, 29, [], 29⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3972733714 4831838208 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 215672 (mod 262144): B = 3975277330 (mod 4831838208), clock 29, endpoint 106246928 + 129140163 z. -/
def route1000 : Chain :=
  ⟨⟨3975277330, 4831838208⟩, 29, [], 29⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3975277330 4831838208 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 215729 (mod 262144): B = 3976327954 (mod 4831838208), clock 29, endpoint 106275008 + 129140163 z. -/
def route1001 : Chain :=
  ⟨⟨3976327954, 4831838208⟩, 29, [], 29⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3976327954 4831838208 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 216401 (mod 262144): B = 3988714258 (mod 4831838208), clock 29, endpoint 959454497 + 1162261467 z. -/
def route1002 : Chain :=
  ⟨⟨3988714258, 4831838208⟩, 29, [], 29⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3988714258 4831838208 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 216504 (mod 262144): B = 3990612754 (mod 4831838208), clock 29, endpoint 106656797 + 129140163 z. -/
def route1003 : Chain :=
  ⟨⟨3990612754, 4831838208⟩, 29, [], 29⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3990612754 4831838208 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 216856 (mod 262144): B = 3997100818 (mod 4831838208), clock 29, endpoint 35610068 + 43046721 z. -/
def route1004 : Chain :=
  ⟨⟨3997100818, 4831838208⟩, 29, [], 29⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3997100818 4831838208 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 216964 (mod 262144): B = 3999091474 (mod 4831838208), clock 29, endpoint 106883408 + 129140163 z. -/
def route1005 : Chain :=
  ⟨⟨3999091474, 4831838208⟩, 29, [], 29⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3999091474 4831838208 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 217080 (mod 262144): B = 4001229586 (mod 4831838208), clock 29, endpoint 35646851 + 43046721 z. -/
def route1006 : Chain :=
  ⟨⟨4001229586, 4831838208⟩, 29, [], 29⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4001229586 4831838208 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 217381 (mod 262144): B = 4006777618 (mod 4831838208), clock 29, endpoint 963799499 + 1162261467 z. -/
def route1007 : Chain :=
  ⟨⟨4006777618, 4831838208⟩, 29, [], 29⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4006777618 4831838208 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 217457 (mod 262144): B = 4008178450 (mod 4831838208), clock 29, endpoint 964136459 + 1162261467 z. -/
def route1008 : Chain :=
  ⟨⟨4008178450, 4831838208⟩, 29, [], 29⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4008178450 4831838208 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 217481 (mod 262144): B = 4008620818 (mod 4831838208), clock 29, endpoint 964242866 + 1162261467 z. -/
def route1009 : Chain :=
  ⟨⟨4008620818, 4831838208⟩, 29, [], 29⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4008620818 4831838208 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 217537 (mod 262144): B = 4009653010 (mod 4831838208), clock 29, endpoint 107165684 + 129140163 z. -/
def route1010 : Chain :=
  ⟨⟨4009653010, 4831838208⟩, 29, [], 29⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4009653010 4831838208 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 217837 (mod 262144): B = 4015182610 (mod 4831838208), clock 29, endpoint 35771159 + 43046721 z. -/
def route1011 : Chain :=
  ⟨⟨4015182610, 4831838208⟩, 29, [], 29⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4015182610 4831838208 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 217913 (mod 262144): B = 4016583442 (mod 4831838208), clock 29, endpoint 107350913 + 129140163 z. -/
def route1012 : Chain :=
  ⟨⟨4016583442, 4831838208⟩, 29, [], 29⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4016583442 4831838208 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 217965 (mod 262144): B = 4017541906 (mod 4831838208), clock 29, endpoint 11930726 + 14348907 z. -/
def route1013 : Chain :=
  ⟨⟨4017541906, 4831838208⟩, 29, [], 29⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4017541906 4831838208 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 217996 (mod 262144): B = 4018113298 (mod 4831838208), clock 29, endpoint 35797268 + 43046721 z. -/
def route1014 : Chain :=
  ⟨⟨4018113298, 4831838208⟩, 29, [], 29⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4018113298 4831838208 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 218253 (mod 262144): B = 4022850322 (mod 4831838208), clock 29, endpoint 322555223 + 387420489 z. -/
def route1015 : Chain :=
  ⟨⟨4022850322, 4831838208⟩, 29, [], 29⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4022850322 4831838208 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 218669 (mod 262144): B = 4030518034 (mod 4831838208), clock 29, endpoint 107723342 + 129140163 z. -/
def route1016 : Chain :=
  ⟨⟨4030518034, 4831838208⟩, 29, [], 29⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4030518034 4831838208 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 218935 (mod 262144): B = 4035420946 (mod 4831838208), clock 29, endpoint 107854382 + 129140163 z. -/
def route1017 : Chain :=
  ⟨⟨4035420946, 4831838208⟩, 29, [], 29⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4035420946 4831838208 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 219064 (mod 262144): B = 4037798674 (mod 4831838208), clock 29, endpoint 107917931 + 129140163 z. -/
def route1018 : Chain :=
  ⟨⟨4037798674, 4831838208⟩, 29, [], 29⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4037798674 4831838208 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 219359 (mod 262144): B = 4043236114 (mod 4831838208), clock 29, endpoint 36021086 + 43046721 z. -/
def route1019 : Chain :=
  ⟨⟨4043236114, 4831838208⟩, 29, [], 29⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4043236114 4831838208 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 219568 (mod 262144): B = 4047088402 (mod 4831838208), clock 29, endpoint 36055406 + 43046721 z. -/
def route1020 : Chain :=
  ⟨⟨4047088402, 4831838208⟩, 29, [], 29⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4047088402 4831838208 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 219724 (mod 262144): B = 4049963794 (mod 4831838208), clock 29, endpoint 12027008 + 14348907 z. -/
def route1021 : Chain :=
  ⟨⟨4049963794, 4831838208⟩, 29, [], 29⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4049963794 4831838208 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 219792 (mod 262144): B = 4051217170 (mod 4831838208), clock 29, endpoint 36092189 + 43046721 z. -/
def route1022 : Chain :=
  ⟨⟨4051217170, 4831838208⟩, 29, [], 29⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4051217170 4831838208 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 220020 (mod 262144): B = 4055419666 (mod 4831838208), clock 29, endpoint 36129629 + 43046721 z. -/
def route1023 : Chain :=
  ⟨⟨4055419666, 4831838208⟩, 29, [], 29⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4055419666 4831838208 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 220291 (mod 262144): B = 4060414738 (mod 4831838208), clock 29, endpoint 108522389 + 129140163 z. -/
def route1024 : Chain :=
  ⟨⟨4060414738, 4831838208⟩, 29, [], 29⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4060414738 4831838208 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 221381 (mod 262144): B = 4080505618 (mod 4831838208), clock 29, endpoint 109059356 + 129140163 z. -/
def route1025 : Chain :=
  ⟨⟨4080505618, 4831838208⟩, 29, [], 29⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4080505618 4831838208 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 221484 (mod 262144): B = 4082404114 (mod 4831838208), clock 29, endpoint 109110098 + 129140163 z. -/
def route1026 : Chain :=
  ⟨⟨4082404114, 4831838208⟩, 29, [], 29⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4082404114 4831838208 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 221537 (mod 262144): B = 4083381010 (mod 4831838208), clock 29, endpoint 109136207 + 129140163 z. -/
def route1027 : Chain :=
  ⟨⟨4083381010, 4831838208⟩, 29, [], 29⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4083381010 4831838208 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 221609 (mod 262144): B = 4084708114 (mod 4831838208), clock 29, endpoint 109171676 + 129140163 z. -/
def route1028 : Chain :=
  ⟨⟨4084708114, 4831838208⟩, 29, [], 29⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4084708114 4831838208 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 221612 (mod 262144): B = 4084763410 (mod 4831838208), clock 29, endpoint 36391052 + 43046721 z. -/
def route1029 : Chain :=
  ⟨⟨4084763410, 4831838208⟩, 29, [], 29⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4084763410 4831838208 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 221920 (mod 262144): B = 4090440466 (mod 4831838208), clock 29, endpoint 327974651 + 387420489 z. -/
def route1030 : Chain :=
  ⟨⟨4090440466, 4831838208⟩, 29, [], 29⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4090440466 4831838208 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 222097 (mod 262144): B = 4093702930 (mod 4831838208), clock 29, endpoint 328236239 + 387420489 z. -/
def route1031 : Chain :=
  ⟨⟨4093702930, 4831838208⟩, 29, [], 29⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4093702930 4831838208 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 222174 (mod 262144): B = 4095122194 (mod 4831838208), clock 29, endpoint 36483338 + 43046721 z. -/
def route1032 : Chain :=
  ⟨⟨4095122194, 4831838208⟩, 29, [], 29⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4095122194 4831838208 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 222232 (mod 262144): B = 4096191250 (mod 4831838208), clock 29, endpoint 109478585 + 129140163 z. -/
def route1033 : Chain :=
  ⟨⟨4096191250, 4831838208⟩, 29, [], 29⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4096191250 4831838208 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 222370 (mod 262144): B = 4098734866 (mod 4831838208), clock 29, endpoint 109546568 + 129140163 z. -/
def route1034 : Chain :=
  ⟨⟨4098734866, 4831838208⟩, 29, [], 29⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4098734866 4831838208 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 223151 (mod 262144): B = 4113130258 (mod 4831838208), clock 29, endpoint 36643772 + 43046721 z. -/
def route1035 : Chain :=
  ⟨⟨4113130258, 4831838208⟩, 29, [], 29⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4113130258 4831838208 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 223640 (mod 262144): B = 4122143506 (mod 4831838208), clock 29, endpoint 36724070 + 43046721 z. -/
def route1036 : Chain :=
  ⟨⟨4122143506, 4831838208⟩, 29, [], 29⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4122143506 4831838208 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 223861 (mod 262144): B = 4126216978 (mod 4831838208), clock 29, endpoint 330843239 + 387420489 z. -/
def route1037 : Chain :=
  ⟨⟨4126216978, 4831838208⟩, 29, [], 29⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4126216978 4831838208 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 224124 (mod 262144): B = 4131064594 (mod 4831838208), clock 29, endpoint 331231925 + 387420489 z. -/
def route1038 : Chain :=
  ⟨⟨4131064594, 4831838208⟩, 29, [], 29⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4131064594 4831838208 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 224492 (mod 262144): B = 4137847570 (mod 4831838208), clock 29, endpoint 110591930 + 129140163 z. -/
def route1039 : Chain :=
  ⟨⟨4137847570, 4831838208⟩, 29, [], 29⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4137847570 4831838208 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 224813 (mod 262144): B = 4143764242 (mod 4831838208), clock 29, endpoint 332250194 + 387420489 z. -/
def route1040 : Chain :=
  ⟨⟨4143764242, 4831838208⟩, 29, [], 29⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4143764242 4831838208 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 224990 (mod 262144): B = 4147026706 (mod 4831838208), clock 29, endpoint 110837261 + 129140163 z. -/
def route1041 : Chain :=
  ⟨⟨4147026706, 4831838208⟩, 29, [], 29⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4147026706 4831838208 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 225676 (mod 262144): B = 4159671058 (mod 4831838208), clock 29, endpoint 37058402 + 43046721 z. -/
def route1042 : Chain :=
  ⟨⟨4159671058, 4831838208⟩, 29, [], 29⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4159671058 4831838208 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 225772 (mod 262144): B = 4161440530 (mod 4831838208), clock 29, endpoint 1001002475 + 1162261467 z. -/
def route1043 : Chain :=
  ⟨⟨4161440530, 4831838208⟩, 29, [], 29⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4161440530 4831838208 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 225790 (mod 262144): B = 4161772306 (mod 4831838208), clock 29, endpoint 333694100 + 387420489 z. -/
def route1044 : Chain :=
  ⟨⟨4161772306, 4831838208⟩, 29, [], 29⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4161772306 4831838208 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 225890 (mod 262144): B = 4163615506 (mod 4831838208), clock 29, endpoint 111280628 + 129140163 z. -/
def route1045 : Chain :=
  ⟨⟨4163615506, 4831838208⟩, 29, [], 29⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4163615506 4831838208 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 226065 (mod 262144): B = 4166841106 (mod 4831838208), clock 29, endpoint 111366839 + 129140163 z. -/
def route1046 : Chain :=
  ⟨⟨4166841106, 4831838208⟩, 29, [], 29⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4166841106 4831838208 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 226769 (mod 262144): B = 4179817234 (mod 4831838208), clock 29, endpoint 335140949 + 387420489 z. -/
def route1047 : Chain :=
  ⟨⟨4179817234, 4831838208⟩, 29, [], 29⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4179817234 4831838208 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 226926 (mod 262144): B = 4182711058 (mod 4831838208), clock 29, endpoint 37263665 + 43046721 z. -/
def route1048 : Chain :=
  ⟨⟨4182711058, 4831838208⟩, 29, [], 29⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4182711058 4831838208 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 227070 (mod 262144): B = 4185365266 (mod 4831838208), clock 29, endpoint 4143035 + 4782969 z. -/
def route1049 : Chain :=
  ⟨⟨4185365266, 4831838208⟩, 29, [], 29⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4185365266 4831838208 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 227321 (mod 262144): B = 4189991698 (mod 4831838208), clock 29, endpoint 335956745 + 387420489 z. -/
def route1050 : Chain :=
  ⟨⟨4189991698, 4831838208⟩, 29, [], 29⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4189991698 4831838208 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 227580 (mod 262144): B = 4194765586 (mod 4831838208), clock 29, endpoint 1009018559 + 1162261467 z. -/
def route1051 : Chain :=
  ⟨⟨4194765586, 4831838208⟩, 29, [], 29⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4194765586 4831838208 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 227785 (mod 262144): B = 4198544146 (mod 4831838208), clock 29, endpoint 1009927460 + 1162261467 z. -/
def route1052 : Chain :=
  ⟨⟨4198544146, 4831838208⟩, 29, [], 29⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4198544146 4831838208 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 227860 (mod 262144): B = 4199926546 (mod 4831838208), clock 29, endpoint 12472346 + 14348907 z. -/
def route1053 : Chain :=
  ⟨⟨4199926546, 4831838208⟩, 29, [], 29⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4199926546 4831838208 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 227930 (mod 262144): B = 4201216786 (mod 4831838208), clock 29, endpoint 112285595 + 129140163 z. -/
def route1054 : Chain :=
  ⟨⟨4201216786, 4831838208⟩, 29, [], 29⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4201216786 4831838208 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 228001 (mod 262144): B = 4202525458 (mod 4831838208), clock 29, endpoint 37440191 + 43046721 z. -/
def route1055 : Chain :=
  ⟨⟨4202525458, 4831838208⟩, 29, [], 29⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4202525458 4831838208 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 228116 (mod 262144): B = 4204645138 (mod 4831838208), clock 29, endpoint 12486359 + 14348907 z. -/
def route1056 : Chain :=
  ⟨⟨4204645138, 4831838208⟩, 29, [], 29⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4204645138 4831838208 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 228172 (mod 262144): B = 4205677330 (mod 4831838208), clock 29, endpoint 37468271 + 43046721 z. -/
def route1057 : Chain :=
  ⟨⟨4205677330, 4831838208⟩, 29, [], 29⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4205677330 4831838208 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 228404 (mod 262144): B = 4209953554 (mod 4831838208), clock 29, endpoint 37506368 + 43046721 z. -/
def route1058 : Chain :=
  ⟨⟨4209953554, 4831838208⟩, 29, [], 29⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4209953554 4831838208 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 228624 (mod 262144): B = 4214008594 (mod 4831838208), clock 29, endpoint 37542494 + 43046721 z. -/
def route1059 : Chain :=
  ⟨⟨4214008594, 4831838208⟩, 29, [], 29⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4214008594 4831838208 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 228868 (mod 262144): B = 4218506002 (mod 4831838208), clock 29, endpoint 37582562 + 43046721 z. -/
def route1060 : Chain :=
  ⟨⟨4218506002, 4831838208⟩, 29, [], 29⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4218506002 4831838208 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 229687 (mod 262144): B = 4233601810 (mod 4831838208), clock 29, endpoint 37717049 + 43046721 z. -/
def route1061 : Chain :=
  ⟨⟨4233601810, 4831838208⟩, 29, [], 29⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4233601810 4831838208 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 229870 (mod 262144): B = 4236974866 (mod 4831838208), clock 29, endpoint 37747100 + 43046721 z. -/
def route1062 : Chain :=
  ⟨⟨4236974866, 4831838208⟩, 29, [], 29⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4236974866 4831838208 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 229980 (mod 262144): B = 4239002386 (mod 4831838208), clock 29, endpoint 37765163 + 43046721 z. -/
def route1063 : Chain :=
  ⟨⟨4239002386, 4831838208⟩, 29, [], 29⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4239002386 4831838208 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 229996 (mod 262144): B = 4239297298 (mod 4831838208), clock 29, endpoint 113303369 + 129140163 z. -/
def route1064 : Chain :=
  ⟨⟨4239297298, 4831838208⟩, 29, [], 29⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4239297298 4831838208 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 230009 (mod 262144): B = 4239536914 (mod 4831838208), clock 29, endpoint 3059363864 + 3486784401 z. -/
def route1065 : Chain :=
  ⟨⟨4239536914, 4831838208⟩, 29, [], 29⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4239536914 4831838208 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 230076 (mod 262144): B = 4240771858 (mod 4831838208), clock 29, endpoint 113342780 + 129140163 z. -/
def route1066 : Chain :=
  ⟨⟨4240771858, 4831838208⟩, 29, [], 29⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4240771858 4831838208 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 230139 (mod 262144): B = 4241933074 (mod 4831838208), clock 29, endpoint 37791272 + 43046721 z. -/
def route1067 : Chain :=
  ⟨⟨4241933074, 4831838208⟩, 29, [], 29⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4241933074 4831838208 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 230188 (mod 262144): B = 4242836242 (mod 4831838208), clock 29, endpoint 340193864 + 387420489 z. -/
def route1068 : Chain :=
  ⟨⟨4242836242, 4831838208⟩, 29, [], 29⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4242836242 4831838208 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 230334 (mod 262144): B = 4245527314 (mod 4831838208), clock 29, endpoint 37823294 + 43046721 z. -/
def route1069 : Chain :=
  ⟨⟨4245527314, 4831838208⟩, 29, [], 29⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4245527314 4831838208 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 230337 (mod 262144): B = 4245582610 (mod 4831838208), clock 29, endpoint 340414067 + 387420489 z. -/
def route1070 : Chain :=
  ⟨⟨4245582610, 4831838208⟩, 29, [], 29⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4245582610 4831838208 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 230357 (mod 262144): B = 4245951250 (mod 4831838208), clock 29, endpoint 113481209 + 129140163 z. -/
def route1071 : Chain :=
  ⟨⟨4245951250, 4831838208⟩, 29, [], 29⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4245951250 4831838208 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 230789 (mod 262144): B = 4253913874 (mod 4831838208), clock 29, endpoint 341082074 + 387420489 z. -/
def route1072 : Chain :=
  ⟨⟨4253913874, 4831838208⟩, 29, [], 29⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4253913874 4831838208 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 230819 (mod 262144): B = 4254466834 (mod 4831838208), clock 29, endpoint 37902935 + 43046721 z. -/
def route1073 : Chain :=
  ⟨⟨4254466834, 4831838208⟩, 29, [], 29⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4254466834 4831838208 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 230881 (mod 262144): B = 4255609618 (mod 4831838208), clock 29, endpoint 113739347 + 129140163 z. -/
def route1074 : Chain :=
  ⟨⟨4255609618, 4831838208⟩, 29, [], 29⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4255609618 4831838208 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 230933 (mod 262144): B = 4256568082 (mod 4831838208), clock 29, endpoint 37921655 + 43046721 z. -/
def route1075 : Chain :=
  ⟨⟨4256568082, 4831838208⟩, 29, [], 29⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4256568082 4831838208 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 231116 (mod 262144): B = 4259941138 (mod 4831838208), clock 29, endpoint 37951706 + 43046721 z. -/
def route1076 : Chain :=
  ⟨⟨4259941138, 4831838208⟩, 29, [], 29⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4259941138 4831838208 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 231363 (mod 262144): B = 4264493842 (mod 4831838208), clock 29, endpoint 341930384 + 387420489 z. -/
def route1077 : Chain :=
  ⟨⟨4264493842, 4831838208⟩, 29, [], 29⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4264493842 4831838208 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 231375 (mod 262144): B = 4264715026 (mod 4831838208), clock 29, endpoint 113982707 + 129140163 z. -/
def route1078 : Chain :=
  ⟨⟨4264715026, 4831838208⟩, 29, [], 29⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4264715026 4831838208 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 231992 (mod 262144): B = 4276087570 (mod 4831838208), clock 29, endpoint 342859979 + 387420489 z. -/
def route1079 : Chain :=
  ⟨⟨4276087570, 4831838208⟩, 29, [], 29⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4276087570 4831838208 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 232236 (mod 262144): B = 4280584978 (mod 4831838208), clock 29, endpoint 38135621 + 43046721 z. -/
def route1080 : Chain :=
  ⟨⟨4280584978, 4831838208⟩, 29, [], 29⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4280584978 4831838208 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 232283 (mod 262144): B = 4281451282 (mod 4831838208), clock 29, endpoint 114430016 + 129140163 z. -/
def route1081 : Chain :=
  ⟨⟨4281451282, 4831838208⟩, 29, [], 29⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4281451282 4831838208 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 232289 (mod 262144): B = 4281561874 (mod 4831838208), clock 29, endpoint 38144324 + 43046721 z. -/
def route1082 : Chain :=
  ⟨⟨4281561874, 4831838208⟩, 29, [], 29⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4281561874 4831838208 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 232336 (mod 262144): B = 4282428178 (mod 4831838208), clock 29, endpoint 114456125 + 129140163 z. -/
def route1083 : Chain :=
  ⟨⟨4282428178, 4831838208⟩, 29, [], 29⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4282428178 4831838208 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 232385 (mod 262144): B = 4283331346 (mod 4831838208), clock 29, endpoint 1030322369 + 1162261467 z. -/
def route1084 : Chain :=
  ⟨⟨4283331346, 4831838208⟩, 29, [], 29⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4283331346 4831838208 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 232444 (mod 262144): B = 4284418834 (mod 4831838208), clock 29, endpoint 343527986 + 387420489 z. -/
def route1085 : Chain :=
  ⟨⟨4284418834, 4831838208⟩, 29, [], 29⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4284418834 4831838208 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 232713 (mod 262144): B = 4289377042 (mod 4831838208), clock 29, endpoint 1031776613 + 1162261467 z. -/
def route1086 : Chain :=
  ⟨⟨4289377042, 4831838208⟩, 29, [], 29⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4289377042 4831838208 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 233315 (mod 262144): B = 4300473106 (mod 4831838208), clock 29, endpoint 38312804 + 43046721 z. -/
def route1087 : Chain :=
  ⟨⟨4300473106, 4831838208⟩, 29, [], 29⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4300473106 4831838208 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 233329 (mod 262144): B = 4300731154 (mod 4831838208), clock 29, endpoint 344835920 + 387420489 z. -/
def route1088 : Chain :=
  ⟨⟨4300731154, 4831838208⟩, 29, [], 29⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4300731154 4831838208 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 233358 (mod 262144): B = 4301265682 (mod 4831838208), clock 29, endpoint 114959594 + 129140163 z. -/
def route1089 : Chain :=
  ⟨⟨4301265682, 4831838208⟩, 29, [], 29⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4301265682 4831838208 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 233481 (mod 262144): B = 4303532818 (mod 4831838208), clock 29, endpoint 1035181676 + 1162261467 z. -/
def route1090 : Chain :=
  ⟨⟨4303532818, 4831838208⟩, 29, [], 29⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4303532818 4831838208 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 233748 (mod 262144): B = 4308454162 (mod 4831838208), clock 29, endpoint 12794636 + 14348907 z. -/
def route1091 : Chain :=
  ⟨⟨4308454162, 4831838208⟩, 29, [], 29⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4308454162 4831838208 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 233749 (mod 262144): B = 4308472594 (mod 4831838208), clock 29, endpoint 115152212 + 129140163 z. -/
def route1092 : Chain :=
  ⟨⟨4308472594, 4831838208⟩, 29, [], 29⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4308472594 4831838208 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 233969 (mod 262144): B = 4312527634 (mod 4831838208), clock 29, endpoint 1037345312 + 1162261467 z. -/
def route1093 : Chain :=
  ⟨⟨4312527634, 4831838208⟩, 29, [], 29⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4312527634 4831838208 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 233992 (mod 262144): B = 4312951570 (mod 4831838208), clock 29, endpoint 115271921 + 129140163 z. -/
def route1094 : Chain :=
  ⟨⟨4312951570, 4831838208⟩, 29, [], 29⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4312951570 4831838208 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 234387 (mod 262144): B = 4320232210 (mod 4831838208), clock 29, endpoint 115466510 + 129140163 z. -/
def route1095 : Chain :=
  ⟨⟨4320232210, 4831838208⟩, 29, [], 29⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4320232210 4831838208 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 234406 (mod 262144): B = 4320582418 (mod 4831838208), clock 29, endpoint 115475870 + 129140163 z. -/
def route1096 : Chain :=
  ⟨⟨4320582418, 4831838208⟩, 29, [], 29⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4320582418 4831838208 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 234676 (mod 262144): B = 4325559058 (mod 4831838208), clock 29, endpoint 12845432 + 14348907 z. -/
def route1097 : Chain :=
  ⟨⟨4325559058, 4831838208⟩, 29, [], 29⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4325559058 4831838208 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 234710 (mod 262144): B = 4326185746 (mod 4831838208), clock 29, endpoint 115625630 + 129140163 z. -/
def route1098 : Chain :=
  ⟨⟨4326185746, 4831838208⟩, 29, [], 29⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4326185746 4831838208 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 235044 (mod 262144): B = 4332342034 (mod 4831838208), clock 29, endpoint 9379003628 + 10460353203 z. -/
def route1099 : Chain :=
  ⟨⟨4332342034, 4831838208⟩, 29, [], 29⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4332342034 4831838208 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 235232 (mod 262144): B = 4335807250 (mod 4831838208), clock 29, endpoint 347648348 + 387420489 z. -/
def route1100 : Chain :=
  ⟨⟨4335807250, 4831838208⟩, 29, [], 29⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4335807250 4831838208 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 235508 (mod 262144): B = 4340894482 (mod 4831838208), clock 29, endpoint 116018750 + 129140163 z. -/
def route1101 : Chain :=
  ⟨⟨4340894482, 4831838208⟩, 29, [], 29⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4340894482 4831838208 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 235917 (mod 262144): B = 4348433170 (mod 4831838208), clock 29, endpoint 38740079 + 43046721 z. -/
def route1102 : Chain :=
  ⟨⟨4348433170, 4831838208⟩, 29, [], 29⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4348433170 4831838208 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 236345 (mod 262144): B = 4356322066 (mod 4831838208), clock 29, endpoint 349293242 + 387420489 z. -/
def route1103 : Chain :=
  ⟨⟨4356322066, 4831838208⟩, 29, [], 29⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4356322066 4831838208 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 236840 (mod 262144): B = 4365445906 (mod 4831838208), clock 29, endpoint 350024798 + 387420489 z. -/
def route1104 : Chain :=
  ⟨⟨4365445906, 4831838208⟩, 29, [], 29⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4365445906 4831838208 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 236933 (mod 262144): B = 4367160082 (mod 4831838208), clock 29, endpoint 1050486725 + 1162261467 z. -/
def route1105 : Chain :=
  ⟨⟨4367160082, 4831838208⟩, 29, [], 29⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4367160082 4831838208 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 237384 (mod 262144): B = 4375472914 (mod 4831838208), clock 29, endpoint 116942924 + 129140163 z. -/
def route1106 : Chain :=
  ⟨⟨4375472914, 4831838208⟩, 29, [], 29⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4375472914 4831838208 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 237550 (mod 262144): B = 4378532626 (mod 4831838208), clock 29, endpoint 39008234 + 43046721 z. -/
def route1107 : Chain :=
  ⟨⟨4378532626, 4831838208⟩, 29, [], 29⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4378532626 4831838208 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 237733 (mod 262144): B = 4381905682 (mod 4831838208), clock 29, endpoint 351344555 + 387420489 z. -/
def route1108 : Chain :=
  ⟨⟨4381905682, 4831838208⟩, 29, [], 29⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4381905682 4831838208 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 237929 (mod 262144): B = 4385518354 (mod 4831838208), clock 29, endpoint 351634223 + 387420489 z. -/
def route1109 : Chain :=
  ⟨⟨4385518354, 4831838208⟩, 29, [], 29⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4385518354 4831838208 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 238248 (mod 262144): B = 4391398162 (mod 4831838208), clock 29, endpoint 352105670 + 387420489 z. -/
def route1110 : Chain :=
  ⟨⟨4391398162, 4831838208⟩, 29, [], 29⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4391398162 4831838208 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 238273 (mod 262144): B = 4391858962 (mod 4831838208), clock 29, endpoint 117380873 + 129140163 z. -/
def route1111 : Chain :=
  ⟨⟨4391858962, 4831838208⟩, 29, [], 29⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4391858962 4831838208 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 238329 (mod 262144): B = 4392891154 (mod 4831838208), clock 29, endpoint 352225379 + 387420489 z. -/
def route1112 : Chain :=
  ⟨⟨4392891154, 4831838208⟩, 29, [], 29⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4392891154 4831838208 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 238625 (mod 262144): B = 4398347026 (mod 4831838208), clock 29, endpoint 39184760 + 43046721 z. -/
def route1113 : Chain :=
  ⟨⟨4398347026, 4831838208⟩, 29, [], 29⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4398347026 4831838208 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 239209 (mod 262144): B = 4409111314 (mod 4831838208), clock 29, endpoint 353525924 + 387420489 z. -/
def route1114 : Chain :=
  ⟨⟨4409111314, 4831838208⟩, 29, [], 29⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4409111314 4831838208 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 239363 (mod 262144): B = 4411949842 (mod 4831838208), clock 29, endpoint 117917840 + 129140163 z. -/
def route1115 : Chain :=
  ⟨⟨4411949842, 4831838208⟩, 29, [], 29⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4411949842 4831838208 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 239420 (mod 262144): B = 4413000466 (mod 4831838208), clock 29, endpoint 117945920 + 129140163 z. -/
def route1116 : Chain :=
  ⟨⟨4413000466, 4831838208⟩, 29, [], 29⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4413000466 4831838208 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 239456 (mod 262144): B = 4413664018 (mod 4831838208), clock 29, endpoint 353890964 + 387420489 z. -/
def route1117 : Chain :=
  ⟨⟨4413664018, 4831838208⟩, 29, [], 29⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4413664018 4831838208 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 239849 (mod 262144): B = 4420907794 (mod 4831838208), clock 29, endpoint 1063415324 + 1162261467 z. -/
def route1118 : Chain :=
  ⟨⟨4420907794, 4831838208⟩, 29, [], 29⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4420907794 4831838208 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 239990 (mod 262144): B = 4423506706 (mod 4831838208), clock 29, endpoint 13136303 + 14348907 z. -/
def route1119 : Chain :=
  ⟨⟨4423506706, 4831838208⟩, 29, [], 29⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4423506706 4831838208 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 240091 (mod 262144): B = 4425368338 (mod 4831838208), clock 29, endpoint 39425492 + 43046721 z. -/
def route1120 : Chain :=
  ⟨⟨4425368338, 4831838208⟩, 29, [], 29⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4425368338 4831838208 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 240186 (mod 262144): B = 4427119378 (mod 4831838208), clock 29, endpoint 13147031 + 14348907 z. -/
def route1121 : Chain :=
  ⟨⟨4427119378, 4831838208⟩, 29, [], 29⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4427119378 4831838208 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 240308 (mod 262144): B = 4429368082 (mod 4831838208), clock 29, endpoint 13153709 + 14348907 z. -/
def route1122 : Chain :=
  ⟨⟨4429368082, 4831838208⟩, 29, [], 29⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4429368082 4831838208 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 240529 (mod 262144): B = 4433441554 (mod 4831838208), clock 29, endpoint 1066430225 + 1162261467 z. -/
def route1123 : Chain :=
  ⟨⟨4433441554, 4831838208⟩, 29, [], 29⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4433441554 4831838208 :=
  path (face J) hinv route1123 (by decide +kernel)

/-- n = 240822 (mod 262144): B = 4438842130 (mod 4831838208), clock 29, endpoint 118636589 + 129140163 z. -/
def route1124 : Chain :=
  ⟨⟨4438842130, 4831838208⟩, 29, [], 29⟩

theorem line1124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4438842130 4831838208 :=
  path (face J) hinv route1124 (by decide +kernel)

/-- n = 240828 (mod 262144): B = 4438952722 (mod 4831838208), clock 29, endpoint 39546515 + 43046721 z. -/
def route1125 : Chain :=
  ⟨⟨4438952722, 4831838208⟩, 29, [], 29⟩

theorem line1125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4438952722 4831838208 :=
  path (face J) hinv route1125 (by decide +kernel)

/-- n = 241090 (mod 262144): B = 4443781906 (mod 4831838208), clock 29, endpoint 13196513 + 14348907 z. -/
def route1126 : Chain :=
  ⟨⟨4443781906, 4831838208⟩, 29, [], 29⟩

theorem line1126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4443781906 4831838208 :=
  path (face J) hinv route1126 (by decide +kernel)

/-- n = 241285 (mod 262144): B = 4447376146 (mod 4831838208), clock 29, endpoint 118864676 + 129140163 z. -/
def route1127 : Chain :=
  ⟨⟨4447376146, 4831838208⟩, 29, [], 29⟩

theorem line1127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4447376146 4831838208 :=
  path (face J) hinv route1127 (by decide +kernel)

/-- n = 241369 (mod 262144): B = 4448924434 (mod 4831838208), clock 29, endpoint 356718170 + 387420489 z. -/
def route1128 : Chain :=
  ⟨⟨4448924434, 4831838208⟩, 29, [], 29⟩

theorem line1128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4448924434 4831838208 :=
  path (face J) hinv route1128 (by decide +kernel)

/-- n = 242172 (mod 262144): B = 4463725330 (mod 4831838208), clock 29, endpoint 357904919 + 387420489 z. -/
def route1129 : Chain :=
  ⟨⟨4463725330, 4831838208⟩, 29, [], 29⟩

theorem line1129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4463725330 4831838208 :=
  path (face J) hinv route1129 (by decide +kernel)

/-- n = 242231 (mod 262144): B = 4464812818 (mod 4831838208), clock 29, endpoint 119330705 + 129140163 z. -/
def route1130 : Chain :=
  ⟨⟨4464812818, 4831838208⟩, 29, [], 29⟩

theorem line1130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4464812818 4831838208 :=
  path (face J) hinv route1130 (by decide +kernel)

/-- n = 242249 (mod 262144): B = 4465144594 (mod 4831838208), clock 29, endpoint 358018715 + 387420489 z. -/
def route1131 : Chain :=
  ⟨⟨4465144594, 4831838208⟩, 29, [], 29⟩

theorem line1131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4465144594 4831838208 :=
  path (face J) hinv route1131 (by decide +kernel)

/-- n = 242302 (mod 262144): B = 4466121490 (mod 4831838208), clock 29, endpoint 39788561 + 43046721 z. -/
def route1132 : Chain :=
  ⟨⟨4466121490, 4831838208⟩, 29, [], 29⟩

theorem line1132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4466121490 4831838208 :=
  path (face J) hinv route1132 (by decide +kernel)

/-- n = 242402 (mod 262144): B = 4467964690 (mod 4831838208), clock 29, endpoint 119414945 + 129140163 z. -/
def route1133 : Chain :=
  ⟨⟨4467964690, 4831838208⟩, 29, [], 29⟩

theorem line1133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4467964690 4831838208 :=
  path (face J) hinv route1133 (by decide +kernel)

/-- n = 242615 (mod 262144): B = 4471890706 (mod 4831838208), clock 29, endpoint 358559624 + 387420489 z. -/
def route1134 : Chain :=
  ⟨⟨4471890706, 4831838208⟩, 29, [], 29⟩

theorem line1134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4471890706 4831838208 :=
  path (face J) hinv route1134 (by decide +kernel)

/-- n = 242793 (mod 262144): B = 4475171602 (mod 4831838208), clock 29, endpoint 119607563 + 129140163 z. -/
def route1135 : Chain :=
  ⟨⟨4475171602, 4831838208⟩, 29, [], 29⟩

theorem line1135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4475171602 4831838208 :=
  path (face J) hinv route1135 (by decide +kernel)

/-- n = 242959 (mod 262144): B = 4478231314 (mod 4831838208), clock 29, endpoint 13298816 + 14348907 z. -/
def route1136 : Chain :=
  ⟨⟨4478231314, 4831838208⟩, 29, [], 29⟩

theorem line1136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4478231314 4831838208 :=
  path (face J) hinv route1136 (by decide +kernel)

/-- n = 243316 (mod 262144): B = 4484811538 (mod 4831838208), clock 29, endpoint 39955070 + 43046721 z. -/
def route1137 : Chain :=
  ⟨⟨4484811538, 4831838208⟩, 29, [], 29⟩

theorem line1137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4484811538 4831838208 :=
  path (face J) hinv route1137 (by decide +kernel)

/-- n = 243472 (mod 262144): B = 4487686930 (mod 4831838208), clock 29, endpoint 13326896 + 14348907 z. -/
def route1138 : Chain :=
  ⟨⟨4487686930, 4831838208⟩, 29, [], 29⟩

theorem line1138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4487686930 4831838208 :=
  path (face J) hinv route1138 (by decide +kernel)

/-- n = 243582 (mod 262144): B = 4489714450 (mod 4831838208), clock 29, endpoint 13332917 + 14348907 z. -/
def route1139 : Chain :=
  ⟨⟨4489714450, 4831838208⟩, 29, [], 29⟩

theorem line1139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4489714450 4831838208 :=
  path (face J) hinv route1139 (by decide +kernel)

/-- n = 243733 (mod 262144): B = 4492497682 (mod 4831838208), clock 29, endpoint 360211907 + 387420489 z. -/
def route1140 : Chain :=
  ⟨⟨4492497682, 4831838208⟩, 29, [], 29⟩

theorem line1140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4492497682 4831838208 :=
  path (face J) hinv route1140 (by decide +kernel)

/-- n = 244185 (mod 262144): B = 4500828946 (mod 4831838208), clock 29, endpoint 360879914 + 387420489 z. -/
def route1141 : Chain :=
  ⟨⟨4500828946, 4831838208⟩, 29, [], 29⟩

theorem line1141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4500828946 4831838208 :=
  path (face J) hinv route1141 (by decide +kernel)

/-- n = 244220 (mod 262144): B = 4501474066 (mod 4831838208), clock 29, endpoint 40103516 + 43046721 z. -/
def route1142 : Chain :=
  ⟨⟨4501474066, 4831838208⟩, 29, [], 29⟩

theorem line1142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4501474066 4831838208 :=
  path (face J) hinv route1142 (by decide +kernel)

/-- n = 244358 (mod 262144): B = 4504017682 (mod 4831838208), clock 29, endpoint 120378530 + 129140163 z. -/
def route1143 : Chain :=
  ⟨⟨4504017682, 4831838208⟩, 29, [], 29⟩

theorem line1143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4504017682 4831838208 :=
  path (face J) hinv route1143 (by decide +kernel)

/-- n = 244833 (mod 262144): B = 4512772882 (mod 4831838208), clock 29, endpoint 120612530 + 129140163 z. -/
def route1144 : Chain :=
  ⟨⟨4512772882, 4831838208⟩, 29, [], 29⟩

theorem line1144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4512772882 4831838208 :=
  path (face J) hinv route1144 (by decide +kernel)

/-- n = 245372 (mod 262144): B = 4522707730 (mod 4831838208), clock 29, endpoint 1087902515 + 1162261467 z. -/
def route1145 : Chain :=
  ⟨⟨4522707730, 4831838208⟩, 29, [], 29⟩

theorem line1145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4522707730 4831838208 :=
  path (face J) hinv route1145 (by decide +kernel)

/-- n = 245622 (mod 262144): B = 4527315730 (mod 4831838208), clock 29, endpoint 13444580 + 14348907 z. -/
def route1146 : Chain :=
  ⟨⟨4527315730, 4831838208⟩, 29, [], 29⟩

theorem line1146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4527315730 4831838208 :=
  path (face J) hinv route1146 (by decide +kernel)

/-- n = 246261 (mod 262144): B = 4539093778 (mod 4831838208), clock 29, endpoint 121316006 + 129140163 z. -/
def route1147 : Chain :=
  ⟨⟨4539093778, 4831838208⟩, 29, [], 29⟩

theorem line1147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4539093778 4831838208 :=
  path (face J) hinv route1147 (by decide +kernel)

/-- n = 246291 (mod 262144): B = 4539646738 (mod 4831838208), clock 29, endpoint 363992354 + 387420489 z. -/
def route1148 : Chain :=
  ⟨⟨4539646738, 4831838208⟩, 29, [], 29⟩

theorem line1148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4539646738 4831838208 :=
  path (face J) hinv route1148 (by decide +kernel)

/-- n = 246294 (mod 262144): B = 4539702034 (mod 4831838208), clock 29, endpoint 13481363 + 14348907 z. -/
def route1149 : Chain :=
  ⟨⟨4539702034, 4831838208⟩, 29, [], 29⟩

theorem line1149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4539702034 4831838208 :=
  path (face J) hinv route1149 (by decide +kernel)

/-- n = 246575 (mod 262144): B = 4544881426 (mod 4831838208), clock 29, endpoint 13496744 + 14348907 z. -/
def route1150 : Chain :=
  ⟨⟨4544881426, 4831838208⟩, 29, [], 29⟩

theorem line1150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4544881426 4831838208 :=
  path (face J) hinv route1150 (by decide +kernel)

/-- n = 246792 (mod 262144): B = 4548881170 (mod 4831838208), clock 29, endpoint 364732778 + 387420489 z. -/
def route1151 : Chain :=
  ⟨⟨4548881170, 4831838208⟩, 29, [], 29⟩

theorem line1151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4548881170 4831838208 :=
  path (face J) hinv route1151 (by decide +kernel)

/-- n = 247393 (mod 262144): B = 4559958802 (mod 4831838208), clock 29, endpoint 121873664 + 129140163 z. -/
def route1152 : Chain :=
  ⟨⟨4559958802, 4831838208⟩, 29, [], 29⟩

theorem line1152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4559958802 4831838208 :=
  path (face J) hinv route1152 (by decide +kernel)

/-- n = 247540 (mod 262144): B = 4562668306 (mod 4831838208), clock 29, endpoint 13549565 + 14348907 z. -/
def route1153 : Chain :=
  ⟨⟨4562668306, 4831838208⟩, 29, [], 29⟩

theorem line1153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4562668306 4831838208 :=
  path (face J) hinv route1153 (by decide +kernel)

/-- n = 247769 (mod 262144): B = 4566889234 (mod 4831838208), clock 29, endpoint 122058893 + 129140163 z. -/
def route1154 : Chain :=
  ⟨⟨4566889234, 4831838208⟩, 29, [], 29⟩

theorem line1154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4566889234 4831838208 :=
  path (face J) hinv route1154 (by decide +kernel)

/-- n = 248200 (mod 262144): B = 4574833426 (mod 4831838208), clock 29, endpoint 366813650 + 387420489 z. -/
def route1155 : Chain :=
  ⟨⟨4574833426, 4831838208⟩, 29, [], 29⟩

theorem line1155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4574833426 4831838208 :=
  path (face J) hinv route1155 (by decide +kernel)

/-- n = 248232 (mod 262144): B = 4575423250 (mod 4831838208), clock 29, endpoint 366860942 + 387420489 z. -/
def route1156 : Chain :=
  ⟨⟨4575423250, 4831838208⟩, 29, [], 29⟩

theorem line1156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4575423250 4831838208 :=
  path (face J) hinv route1156 (by decide +kernel)

/-- n = 248414 (mod 262144): B = 4578777874 (mod 4831838208), clock 29, endpoint 40792214 + 43046721 z. -/
def route1157 : Chain :=
  ⟨⟨4578777874, 4831838208⟩, 29, [], 29⟩

theorem line1157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4578777874 4831838208 :=
  path (face J) hinv route1157 (by decide +kernel)

/-- n = 248420 (mod 262144): B = 4578888466 (mod 4831838208), clock 29, endpoint 122379599 + 129140163 z. -/
def route1158 : Chain :=
  ⟨⟨4578888466, 4831838208⟩, 29, [], 29⟩

theorem line1158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4578888466 4831838208 :=
  path (face J) hinv route1158 (by decide +kernel)

/-- n = 248840 (mod 262144): B = 4586629906 (mod 4831838208), clock 29, endpoint 1103278502 + 1162261467 z. -/
def route1159 : Chain :=
  ⟨⟨4586629906, 4831838208⟩, 29, [], 29⟩

theorem line1159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4586629906 4831838208 :=
  path (face J) hinv route1159 (by decide +kernel)

/-- n = 249196 (mod 262144): B = 4593191698 (mod 4831838208), clock 29, endpoint 40920626 + 43046721 z. -/
def route1160 : Chain :=
  ⟨⟨4593191698, 4831838208⟩, 29, [], 29⟩

theorem line1160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4593191698 4831838208 :=
  path (face J) hinv route1160 (by decide +kernel)

/-- n = 249315 (mod 262144): B = 4595385106 (mod 4831838208), clock 29, endpoint 122820500 + 129140163 z. -/
def route1161 : Chain :=
  ⟨⟨4595385106, 4831838208⟩, 29, [], 29⟩

theorem line1161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4595385106 4831838208 :=
  path (face J) hinv route1161 (by decide +kernel)

/-- n = 249976 (mod 262144): B = 4607568658 (mod 4831838208), clock 29, endpoint 123146129 + 129140163 z. -/
def route1162 : Chain :=
  ⟨⟨4607568658, 4831838208⟩, 29, [], 29⟩

theorem line1162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4607568658 4831838208 :=
  path (face J) hinv route1162 (by decide +kernel)

/-- n = 250124 (mod 262144): B = 4610296594 (mod 4831838208), clock 29, endpoint 41073014 + 43046721 z. -/
def route1163 : Chain :=
  ⟨⟨4610296594, 4831838208⟩, 29, [], 29⟩

theorem line1163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4610296594 4831838208 :=
  path (face J) hinv route1163 (by decide +kernel)

/-- n = 250147 (mod 262144): B = 4610720530 (mod 4831838208), clock 29, endpoint 123230369 + 129140163 z. -/
def route1164 : Chain :=
  ⟨⟨4610720530, 4831838208⟩, 29, [], 29⟩

theorem line1164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4610720530 4831838208 :=
  path (face J) hinv route1164 (by decide +kernel)

/-- n = 250157 (mod 262144): B = 4610904850 (mod 4831838208), clock 29, endpoint 41078432 + 43046721 z. -/
def route1165 : Chain :=
  ⟨⟨4610904850, 4831838208⟩, 29, [], 29⟩

theorem line1165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4610904850 4831838208 :=
  path (face J) hinv route1165 (by decide +kernel)

/-- n = 250424 (mod 262144): B = 4615826194 (mod 4831838208), clock 29, endpoint 1110301445 + 1162261467 z. -/
def route1166 : Chain :=
  ⟨⟨4615826194, 4831838208⟩, 29, [], 29⟩

theorem line1166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4615826194 4831838208 :=
  path (face J) hinv route1166 (by decide +kernel)

/-- n = 250564 (mod 262144): B = 4618406674 (mod 4831838208), clock 29, endpoint 41145266 + 43046721 z. -/
def route1167 : Chain :=
  ⟨⟨4618406674, 4831838208⟩, 29, [], 29⟩

theorem line1167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4618406674 4831838208 :=
  path (face J) hinv route1167 (by decide +kernel)

/-- n = 250660 (mod 262144): B = 4620176146 (mod 4831838208), clock 29, endpoint 123483089 + 129140163 z. -/
def route1168 : Chain :=
  ⟨⟨4620176146, 4831838208⟩, 29, [], 29⟩

theorem line1168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4620176146 4831838208 :=
  path (face J) hinv route1168 (by decide +kernel)

/-- n = 251297 (mod 262144): B = 4631917330 (mod 4831838208), clock 29, endpoint 41265632 + 43046721 z. -/
def route1169 : Chain :=
  ⟨⟨4631917330, 4831838208⟩, 29, [], 29⟩

theorem line1169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4631917330 4831838208 :=
  path (face J) hinv route1169 (by decide +kernel)

/-- n = 251792 (mod 262144): B = 4641041170 (mod 4831838208), clock 29, endpoint 124040747 + 129140163 z. -/
def route1170 : Chain :=
  ⟨⟨4641041170, 4831838208⟩, 29, [], 29⟩

theorem line1170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4641041170 4831838208 :=
  path (face J) hinv route1170 (by decide +kernel)

/-- n = 251920 (mod 262144): B = 4643400466 (mod 4831838208), clock 29, endpoint 41367935 + 43046721 z. -/
def route1171 : Chain :=
  ⟨⟨4643400466, 4831838208⟩, 29, [], 29⟩

theorem line1171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4643400466 4831838208 :=
  path (face J) hinv route1171 (by decide +kernel)

/-- n = 252369 (mod 262144): B = 4651676434 (mod 4831838208), clock 29, endpoint 124324994 + 129140163 z. -/
def route1172 : Chain :=
  ⟨⟨4651676434, 4831838208⟩, 29, [], 29⟩

theorem line1172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4651676434 4831838208 :=
  path (face J) hinv route1172 (by decide +kernel)

/-- n = 252743 (mod 262144): B = 4658570002 (mod 4831838208), clock 29, endpoint 373527713 + 387420489 z. -/
def route1173 : Chain :=
  ⟨⟨4658570002, 4831838208⟩, 29, [], 29⟩

theorem line1173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4658570002 4831838208 :=
  path (face J) hinv route1173 (by decide +kernel)

/-- n = 252821 (mod 262144): B = 4660007698 (mod 4831838208), clock 29, endpoint 124547663 + 129140163 z. -/
def route1174 : Chain :=
  ⟨⟨4660007698, 4831838208⟩, 29, [], 29⟩

theorem line1174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4660007698 4831838208 :=
  path (face J) hinv route1174 (by decide +kernel)

/-- n = 253154 (mod 262144): B = 4666145554 (mod 4831838208), clock 29, endpoint 41570570 + 43046721 z. -/
def route1175 : Chain :=
  ⟨⟨4666145554, 4831838208⟩, 29, [], 29⟩

theorem line1175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4666145554 4831838208 :=
  path (face J) hinv route1175 (by decide +kernel)

/-- n = 253176 (mod 262144): B = 4666551058 (mod 4831838208), clock 29, endpoint 374167640 + 387420489 z. -/
def route1176 : Chain :=
  ⟨⟨4666551058, 4831838208⟩, 29, [], 29⟩

theorem line1176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4666551058 4831838208 :=
  path (face J) hinv route1176 (by decide +kernel)

/-- n = 253257 (mod 262144): B = 4668044050 (mod 4831838208), clock 29, endpoint 374287349 + 387420489 z. -/
def route1177 : Chain :=
  ⟨⟨4668044050, 4831838208⟩, 29, [], 29⟩

theorem line1177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4668044050 4831838208 :=
  path (face J) hinv route1177 (by decide +kernel)

/-- n = 253382 (mod 262144): B = 4670348050 (mod 4831838208), clock 29, endpoint 41608010 + 43046721 z. -/
def route1178 : Chain :=
  ⟨⟨4670348050, 4831838208⟩, 29, [], 29⟩

theorem line1178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4670348050 4831838208 :=
  path (face J) hinv route1178 (by decide +kernel)

/-- n = 253385 (mod 262144): B = 4670403346 (mod 4831838208), clock 29, endpoint 1123429556 + 1162261467 z. -/
def route1179 : Chain :=
  ⟨⟨4670403346, 4831838208⟩, 29, [], 29⟩

theorem line1179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4670403346 4831838208 :=
  path (face J) hinv route1179 (by decide +kernel)

/-- n = 253553 (mod 262144): B = 4673499922 (mod 4831838208), clock 29, endpoint 1124174414 + 1162261467 z. -/
def route1180 : Chain :=
  ⟨⟨4673499922, 4831838208⟩, 29, [], 29⟩

theorem line1180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4673499922 4831838208 :=
  path (face J) hinv route1180 (by decide +kernel)

/-- n = 253728 (mod 262144): B = 4676725522 (mod 4831838208), clock 29, endpoint 41664827 + 43046721 z. -/
def route1181 : Chain :=
  ⟨⟨4676725522, 4831838208⟩, 29, [], 29⟩

theorem line1181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4676725522 4831838208 :=
  path (face J) hinv route1181 (by decide +kernel)

/-- n = 253873 (mod 262144): B = 4679398162 (mod 4831838208), clock 29, endpoint 1125593192 + 1162261467 z. -/
def route1182 : Chain :=
  ⟨⟨4679398162, 4831838208⟩, 29, [], 29⟩

theorem line1182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4679398162 4831838208 :=
  path (face J) hinv route1182 (by decide +kernel)

/-- n = 253932 (mod 262144): B = 4680485650 (mod 4831838208), clock 29, endpoint 375284927 + 387420489 z. -/
def route1183 : Chain :=
  ⟨⟨4680485650, 4831838208⟩, 29, [], 29⟩

theorem line1183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4680485650 4831838208 :=
  path (face J) hinv route1183 (by decide +kernel)

/-- n = 253942 (mod 262144): B = 4680669970 (mod 4831838208), clock 29, endpoint 125099903 + 129140163 z. -/
def route1184 : Chain :=
  ⟨⟨4680669970, 4831838208⟩, 29, [], 29⟩

theorem line1184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4680669970 4831838208 :=
  path (face J) hinv route1184 (by decide +kernel)

/-- n = 254115 (mod 262144): B = 4683858706 (mod 4831838208), clock 29, endpoint 41728376 + 43046721 z. -/
def route1185 : Chain :=
  ⟨⟨4683858706, 4831838208⟩, 29, [], 29⟩

theorem line1185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4683858706 4831838208 :=
  path (face J) hinv route1185 (by decide +kernel)

/-- n = 254137 (mod 262144): B = 4684264210 (mod 4831838208), clock 29, endpoint 375587894 + 387420489 z. -/
def route1186 : Chain :=
  ⟨⟨4684264210, 4831838208⟩, 29, [], 29⟩

theorem line1186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4684264210 4831838208 :=
  path (face J) hinv route1186 (by decide +kernel)

/-- n = 254169 (mod 262144): B = 4684854034 (mod 4831838208), clock 29, endpoint 375635186 + 387420489 z. -/
def route1187 : Chain :=
  ⟨⟨4684854034, 4831838208⟩, 29, [], 29⟩

theorem line1187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4684854034 4831838208 :=
  path (face J) hinv route1187 (by decide +kernel)

/-- n = 254174 (mod 262144): B = 4684946194 (mod 4831838208), clock 29, endpoint 125214194 + 129140163 z. -/
def route1188 : Chain :=
  ⟨⟨4684946194, 4831838208⟩, 29, [], 29⟩

theorem line1188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4684946194 4831838208 :=
  path (face J) hinv route1188 (by decide +kernel)

/-- n = 254351 (mod 262144): B = 4688208658 (mod 4831838208), clock 29, endpoint 41767130 + 43046721 z. -/
def route1189 : Chain :=
  ⟨⟨4688208658, 4831838208⟩, 29, [], 29⟩

theorem line1189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4688208658 4831838208 :=
  path (face J) hinv route1189 (by decide +kernel)

/-- n = 254412 (mod 262144): B = 4689333010 (mod 4831838208), clock 29, endpoint 41777147 + 43046721 z. -/
def route1190 : Chain :=
  ⟨⟨4689333010, 4831838208⟩, 29, [], 29⟩

theorem line1190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4689333010 4831838208 :=
  path (face J) hinv route1190 (by decide +kernel)

/-- n = 254432 (mod 262144): B = 4689701650 (mod 4831838208), clock 29, endpoint 376023872 + 387420489 z. -/
def route1191 : Chain :=
  ⟨⟨4689701650, 4831838208⟩, 29, [], 29⟩

theorem line1191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4689701650 4831838208 :=
  path (face J) hinv route1191 (by decide +kernel)

/-- n = 254564 (mod 262144): B = 4692134674 (mod 4831838208), clock 29, endpoint 13934036 + 14348907 z. -/
def route1192 : Chain :=
  ⟨⟨4692134674, 4831838208⟩, 29, [], 29⟩

theorem line1192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4692134674 4831838208 :=
  path (face J) hinv route1192 (by decide +kernel)

/-- n = 254728 (mod 262144): B = 4695157522 (mod 4831838208), clock 29, endpoint 125487110 + 129140163 z. -/
def route1193 : Chain :=
  ⟨⟨4695157522, 4831838208⟩, 29, [], 29⟩

theorem line1193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4695157522 4831838208 :=
  path (face J) hinv route1193 (by decide +kernel)

/-- n = 254800 (mod 262144): B = 4696484626 (mod 4831838208), clock 29, endpoint 125522579 + 129140163 z. -/
def route1194 : Chain :=
  ⟨⟨4696484626, 4831838208⟩, 29, [], 29⟩

theorem line1194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4696484626 4831838208 :=
  path (face J) hinv route1194 (by decide +kernel)

/-- n = 255121 (mod 262144): B = 4702401298 (mod 4831838208), clock 29, endpoint 377042141 + 387420489 z. -/
def route1195 : Chain :=
  ⟨⟨4702401298, 4831838208⟩, 29, [], 29⟩

theorem line1195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4702401298 4831838208 :=
  path (face J) hinv route1195 (by decide +kernel)

/-- n = 255233 (mod 262144): B = 4704465682 (mod 4831838208), clock 29, endpoint 125735888 + 129140163 z. -/
def route1196 : Chain :=
  ⟨⟨4704465682, 4831838208⟩, 29, [], 29⟩

theorem line1196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4704465682 4831838208 :=
  path (face J) hinv route1196 (by decide +kernel)

/-- n = 255366 (mod 262144): B = 4706917138 (mod 4831838208), clock 29, endpoint 125801408 + 129140163 z. -/
def route1197 : Chain :=
  ⟨⟨4706917138, 4831838208⟩, 29, [], 29⟩

theorem line1197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4706917138 4831838208 :=
  path (face J) hinv route1197 (by decide +kernel)

/-- n = 255480 (mod 262144): B = 4709018386 (mod 4831838208), clock 29, endpoint 125857568 + 129140163 z. -/
def route1198 : Chain :=
  ⟨⟨4709018386, 4831838208⟩, 29, [], 29⟩

theorem line1198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4709018386 4831838208 :=
  path (face J) hinv route1198 (by decide +kernel)

/-- n = 256080 (mod 262144): B = 4720077586 (mod 4831838208), clock 29, endpoint 1135378316 + 1162261467 z. -/
def route1199 : Chain :=
  ⟨⟨4720077586, 4831838208⟩, 29, [], 29⟩

theorem line1199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4720077586 4831838208 :=
  path (face J) hinv route1199 (by decide +kernel)

/-- n = 256121 (mod 262144): B = 4720833298 (mod 4831838208), clock 29, endpoint 378520031 + 387420489 z. -/
def route1200 : Chain :=
  ⟨⟨4720833298, 4831838208⟩, 29, [], 29⟩

theorem line1200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4720833298 4831838208 :=
  path (face J) hinv route1200 (by decide +kernel)

/-- n = 256124 (mod 262144): B = 4720888594 (mod 4831838208), clock 29, endpoint 378524465 + 387420489 z. -/
def route1201 : Chain :=
  ⟨⟨4720888594, 4831838208⟩, 29, [], 29⟩

theorem line1201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4720888594 4831838208 :=
  path (face J) hinv route1201 (by decide +kernel)

/-- n = 256140 (mod 262144): B = 4721183506 (mod 4831838208), clock 29, endpoint 14020301 + 14348907 z. -/
def route1202 : Chain :=
  ⟨⟨4721183506, 4831838208⟩, 29, [], 29⟩

theorem line1202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4721183506 4831838208 :=
  path (face J) hinv route1202 (by decide +kernel)

/-- n = 256361 (mod 262144): B = 4725256978 (mod 4831838208), clock 29, endpoint 1136624177 + 1162261467 z. -/
def route1203 : Chain :=
  ⟨⟨4725256978, 4831838208⟩, 29, [], 29⟩

theorem line1203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4725256978 4831838208 :=
  path (face J) hinv route1203 (by decide +kernel)

/-- n = 256536 (mod 262144): B = 4728482578 (mod 4831838208), clock 29, endpoint 126377786 + 129140163 z. -/
def route1204 : Chain :=
  ⟨⟨4728482578, 4831838208⟩, 29, [], 29⟩

theorem line1204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4728482578 4831838208 :=
  path (face J) hinv route1204 (by decide +kernel)

/-- n = 256878 (mod 262144): B = 4734786322 (mod 4831838208), clock 29, endpoint 126546266 + 129140163 z. -/
def route1205 : Chain :=
  ⟨⟨4734786322, 4831838208⟩, 29, [], 29⟩

theorem line1205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4734786322 4831838208 :=
  path (face J) hinv route1205 (by decide +kernel)

/-- n = 257169 (mod 262144): B = 4740150034 (mod 4831838208), clock 29, endpoint 42229874 + 43046721 z. -/
def route1206 : Chain :=
  ⟨⟨4740150034, 4831838208⟩, 29, [], 29⟩

theorem line1206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4740150034 4831838208 :=
  path (face J) hinv route1206 (by decide +kernel)

/-- n = 257721 (mod 262144): B = 4750324498 (mod 4831838208), clock 29, endpoint 126961553 + 129140163 z. -/
def route1207 : Chain :=
  ⟨⟨4750324498, 4831838208⟩, 29, [], 29⟩

theorem line1207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4750324498 4831838208 :=
  path (face J) hinv route1207 (by decide +kernel)

/-- n = 257796 (mod 262144): B = 4751706898 (mod 4831838208), clock 29, endpoint 42332834 + 43046721 z. -/
def route1208 : Chain :=
  ⟨⟨4751706898, 4831838208⟩, 29, [], 29⟩

theorem line1208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4751706898 4831838208 :=
  path (face J) hinv route1208 (by decide +kernel)

/-- n = 257888 (mod 262144): B = 4753402642 (mod 4831838208), clock 29, endpoint 1143394400 + 1162261467 z. -/
def route1209 : Chain :=
  ⟨⟨4753402642, 4831838208⟩, 29, [], 29⟩

theorem line1209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4753402642 4831838208 :=
  path (face J) hinv route1209 (by decide +kernel)

/-- n = 258120 (mod 262144): B = 4757678866 (mod 4831838208), clock 29, endpoint 127158113 + 129140163 z. -/
def route1210 : Chain :=
  ⟨⟨4757678866, 4831838208⟩, 29, [], 29⟩

theorem line1210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4757678866 4831838208 :=
  path (face J) hinv route1210 (by decide +kernel)

/-- n = 258929 (mod 262144): B = 4772590354 (mod 4831838208), clock 29, endpoint 127556651 + 129140163 z. -/
def route1211 : Chain :=
  ⟨⟨4772590354, 4831838208⟩, 29, [], 29⟩

theorem line1211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4772590354 4831838208 :=
  path (face J) hinv route1211 (by decide +kernel)

/-- n = 259256 (mod 262144): B = 4778617618 (mod 4831838208), clock 29, endpoint 127717742 + 129140163 z. -/
def route1212 : Chain :=
  ⟨⟨4778617618, 4831838208⟩, 29, [], 29⟩

theorem line1212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4778617618 4831838208 :=
  path (face J) hinv route1212 (by decide +kernel)

/-- n = 259324 (mod 262144): B = 4779870994 (mod 4831838208), clock 29, endpoint 127751240 + 129140163 z. -/
def route1213 : Chain :=
  ⟨⟨4779870994, 4831838208⟩, 29, [], 29⟩

theorem line1213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4779870994 4831838208 :=
  path (face J) hinv route1213 (by decide +kernel)

/-- n = 259761 (mod 262144): B = 4787925778 (mod 4831838208), clock 29, endpoint 127966520 + 129140163 z. -/
def route1214 : Chain :=
  ⟨⟨4787925778, 4831838208⟩, 29, [], 29⟩

theorem line1214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4787925778 4831838208 :=
  path (face J) hinv route1214 (by decide +kernel)

/-- n = 260304 (mod 262144): B = 4797934354 (mod 4831838208), clock 29, endpoint 128234018 + 129140163 z. -/
def route1215 : Chain :=
  ⟨⟨4797934354, 4831838208⟩, 29, [], 29⟩

theorem line1215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4797934354 4831838208 :=
  path (face J) hinv route1215 (by decide +kernel)

/-- n = 260318 (mod 262144): B = 4798192402 (mod 4831838208), clock 29, endpoint 14248991 + 14348907 z. -/
def route1216 : Chain :=
  ⟨⟨4798192402, 4831838208⟩, 29, [], 29⟩

theorem line1216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4798192402 4831838208 :=
  path (face J) hinv route1216 (by decide +kernel)

/-- n = 260321 (mod 262144): B = 4798247698 (mod 4831838208), clock 29, endpoint 384727178 + 387420489 z. -/
def route1217 : Chain :=
  ⟨⟨4798247698, 4831838208⟩, 29, [], 29⟩

theorem line1217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4798247698 4831838208 :=
  path (face J) hinv route1217 (by decide +kernel)

/-- n = 260496 (mod 262144): B = 4801473298 (mod 4831838208), clock 29, endpoint 384985811 + 387420489 z. -/
def route1218 : Chain :=
  ⟨⟨4801473298, 4831838208⟩, 29, [], 29⟩

theorem line1218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4801473298 4831838208 :=
  path (face J) hinv route1218 (by decide +kernel)

/-- n = 260660 (mod 262144): B = 4804496146 (mod 4831838208), clock 29, endpoint 14267711 + 14348907 z. -/
def route1219 : Chain :=
  ⟨⟨4804496146, 4831838208⟩, 29, [], 29⟩

theorem line1219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4804496146 4831838208 :=
  path (face J) hinv route1219 (by decide +kernel)

/-- n = 260721 (mod 262144): B = 4805620498 (mod 4831838208), clock 29, endpoint 385318334 + 387420489 z. -/
def route1220 : Chain :=
  ⟨⟨4805620498, 4831838208⟩, 29, [], 29⟩

theorem line1220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4805620498 4831838208 :=
  path (face J) hinv route1220 (by decide +kernel)

/-- n = 260734 (mod 262144): B = 4805860114 (mod 4831838208), clock 29, endpoint 128445851 + 129140163 z. -/
def route1221 : Chain :=
  ⟨⟨4805860114, 4831838208⟩, 29, [], 29⟩

theorem line1221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4805860114 4831838208 :=
  path (face J) hinv route1221 (by decide +kernel)

/-- n = 260737 (mod 262144): B = 4805915410 (mod 4831838208), clock 29, endpoint 128447327 + 129140163 z. -/
def route1222 : Chain :=
  ⟨⟨4805915410, 4831838208⟩, 29, [], 29⟩

theorem line1222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4805915410 4831838208 :=
  path (face J) hinv route1222 (by decide +kernel)

/-- n = 260840 (mod 262144): B = 4807813906 (mod 4831838208), clock 29, endpoint 385494203 + 387420489 z. -/
def route1223 : Chain :=
  ⟨⟨4807813906, 4831838208⟩, 29, [], 29⟩

theorem line1223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4807813906 4831838208 :=
  path (face J) hinv route1223 (by decide +kernel)

/-- n = 261235 (mod 262144): B = 4815094546 (mod 4831838208), clock 29, endpoint 386077970 + 387420489 z. -/
def route1224 : Chain :=
  ⟨⟨4815094546, 4831838208⟩, 29, [], 29⟩

theorem line1224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4815094546 4831838208 :=
  path (face J) hinv route1224 (by decide +kernel)

/-- n = 261357 (mod 262144): B = 4817343250 (mod 4831838208), clock 29, endpoint 128752760 + 129140163 z. -/
def route1225 : Chain :=
  ⟨⟨4817343250, 4831838208⟩, 29, [], 29⟩

theorem line1225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4817343250 4831838208 :=
  path (face J) hinv route1225 (by decide +kernel)

/-- n = 261510 (mod 262144): B = 4820163346 (mod 4831838208), clock 29, endpoint 386484392 + 387420489 z. -/
def route1226 : Chain :=
  ⟨⟨4820163346, 4831838208⟩, 29, [], 29⟩

theorem line1226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4820163346 4831838208 :=
  path (face J) hinv route1226 (by decide +kernel)

/-- n = 261681 (mod 262144): B = 4823315218 (mod 4831838208), clock 29, endpoint 386737112 + 387420489 z. -/
def route1227 : Chain :=
  ⟨⟨4823315218, 4831838208⟩, 29, [], 29⟩

theorem line1227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4823315218 4831838208 :=
  path (face J) hinv route1227 (by decide +kernel)

/-- n = 261687 (mod 262144): B = 4823425810 (mod 4831838208), clock 29, endpoint 128915327 + 129140163 z. -/
def route1228 : Chain :=
  ⟨⟨4823425810, 4831838208⟩, 29, [], 29⟩

theorem line1228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4823425810 4831838208 :=
  path (face J) hinv route1228 (by decide +kernel)

/-- n = 261858 (mod 262144): B = 4826577682 (mod 4831838208), clock 29, endpoint 128999567 + 129140163 z. -/
def route1229 : Chain :=
  ⟨⟨4826577682, 4831838208⟩, 29, [], 29⟩

theorem line1229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4826577682 4831838208 :=
  path (face J) hinv route1229 (by decide +kernel)

/-- n = 261921 (mod 262144): B = 4827738898 (mod 4831838208), clock 29, endpoint 43010201 + 43046721 z. -/
def route1230 : Chain :=
  ⟨⟨4827738898, 4831838208⟩, 29, [], 29⟩

theorem line1230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4827738898 4831838208 :=
  path (face J) hinv route1230 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow5Depth18
