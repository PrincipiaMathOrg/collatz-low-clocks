import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,5) depth 17: 623 merged classes

Row (2,5) is `B = 11026 + 18432 n` (mali's V J map n-70e7a5cbda).
Depth <= 16 merged classes were formalized separately
(UnifiedMergedRow5, UnifiedMergedRow5Deep, UnifiedMergedRow5Depth13,
UnifiedMergedRow5Depth14, UnifiedMergedRow5Depth15,
UnifiedMergedRow5Depth16); these are the
minimal equal-clock merged classes at depth 17, excluding largest
subclasses:
n = 494, 604, 633, 696, 812, 958, 1212, 1265, 1740, 2616, 2992, 3068, 3151, 3469, 3470, 3576, 3884, 3939, 3953, 4492, 4600, 4657, 5793, 5856, 5896, 6416, 6541, 6969, 7149, 7176, 7204, 7256, 7390, 7772, 7880, 7992, 8553, 8636, 8784, 8872, 8975, 9012, 9580, 9598, 9652, 9702, 9833, 10080, 10382, 10929, 11052, 11176, 11284, 11315, 11612, 12113, 12209, 12737, 12742, 12796, 12911, 13208, 13239, 13641, 13709, 13914, 14264, 14357, 14809, 14892, 14966, 15073, 15456, 16297, 16366, 16528, 16585, 16662, 16809, 17113, 17268, 17429, 17549, 17775, 17908, 18191, 18814, 19023, 19038, 20432, 20520, 20748, 21105, 21112, 21124, 21188, 21329, 21921, 22544, 23222, 23367, 23405, 23688, 23761, 23800, 23992, 24109, 24352, 24556, 24673, 24761, 24975, 25036, 25056, 25348, 25745, 26206, 26423, 26484, 26652, 26821, 27066, 27153, 27672, 28344, 28625, 28737, 29025, 29192, 29368, 29649, 29749, 29932, 30101, 30124, 30453, 30945, 30964, 31120, 31433, 31923, 32134, 32143, 32198, 32305, 32589, 32836, 32929, 33376, 33676, 34192, 34244, 34284, 34563, 34904, 34908, 35838, 35928, 36116, 36321, 36333, 36684, 36724, 36825, 37201, 37564, 38188, 38697, 38728, 39256, 39484, 39695, 39888, 40108, 40318, 40355, 40424, 40737, 40804, 40840, 40845, 41015, 41360, 41465, 41468, 41800, 42593, 42609, 42629, 42676, 42769, 42873, 42884, 43104, 43497, 44084, 44087, 44325, 44860, 45054, 45097, 45200, 45278, 45550, 45956, 46153, 46161, 46325, 46668, 46732, 46777, 46793, 46897, 47405, 47569, 47990, 48137, 48161, 48207, 48290, 48399, 48680, 48806, 48987, 49022, 49389, 49804, 49914, 49969, 50062, 50402, 50632, 50680, 51255, 51363, 51475, 51701, 51734, 51838, 51960, 52321, 52385, 52461, 52561, 52664, 52764, 52852, 52980, 53124, 53541, 53617, 53641, 53825, 54129, 54364, 54417, 54465, 54864, 55060, 55095, 55369, 55796, 55944, 56044, 56260, 56313, 56451, 56577, 56673, 56792, 57137, 57289, 57644, 57697, 57745, 58606, 58701, 59076, 59864, 60108, 60240, 60301, 60432, 60668, 60806, 60977, 61110, 61150, 61289, 61620, 61678, 61932, 62050, 62225, 62780, 62956, 63299, 63740, 63945, 64090, 64265, 64276, 64533, 64592, 64878, 65212, 65361, 66100, 66177, 66236, 66517, 66558, 66934, 67032, 67535, 68443, 68472, 68496, 68545, 68550, 69252, 69395, 69518, 69564, 69641, 69909, 70129, 70375, 70416, 70696, 70701, 70793, 70836, 70870, 70888, 70920, 71204, 71241, 71668, 71673, 71776, 72196, 72316, 72508, 72732, 73032, 73093, 73409, 73655, 73864, 73976, 74433, 74948, 75180, 75400, 75563, 75729, 75734, 76009, 76012, 76150, 76181, 76217, 76689, 76826, 76982, 77009, 77089, 77193, 77713, 78243, 78391, 78562, 78669, 78756, 78931, 79123, 79639, 80201, 80817, 80993, 81192, 81532, 81740, 81804, 81985, 82632, 82934, 83160, 83512, 84097, 84169, 84264, 84289, 84414, 84461, 84580, 85000, 85225, 85624, 85780, 85955, 85964, 86307, 86352, 86584, 86601, 86696, 86820, 86953, 86984, 87103, 87657, 87778, 87829, 87865, 87952, 88079, 88372, 88510, 88904, 88932, 89545, 89775, 89864, 90033, 90102, 90157, 90334, 90888, 90976, 91204, 91672, 91880, 92240, 92340, 92521, 92633, 93038, 93264, 93452, 93545, 93633, 93678, 93796, 93825, 93937, 94048, 94085, 94168, 94225, 94280, 94484, 94628, 94860, 94897, 95416, 95492, 95921, 96109, 96121, 96335, 96894, 96940, 97222, 97300, 97517, 97534, 97557, 97654, 97705, 97847, 98018, 98425, 98533, 98992, 99224, 99401, 100012, 100552, 100728, 100852, 100883, 101044, 101096, 101097, 101180, 101385, 101630, 101822, 101976, 102254, 102531, 102585, 102624, 102697, 102878, 103301, 103500, 103665, 104001, 104132, 104737, 105488, 105761, 105763, 105870, 106166, 106276, 106320, 106358, 106572, 106620, 106734, 107140, 107180, 107288, 107400, 107795, 109049, 109089, 109222, 109400, 109548, 110057, 110088, 110280, 110577, 110673, 110844, 111465, 111840, 111841, 112094, 112494, 113624, 113740, 113908, 114012, 114146, 114536, 114632, 114913, 114942, 115096, 115300, 115656, 115704, 115753, 116220, 116457, 116741, 116777, 116876, 116980, 117124, 117188, 117292, 117721, 117816, 118648, 119533, 119692, 119949, 120180, 120184, 120260, 120366, 120380, 120513, 120518, 121103, 121196, 121591, 121717, 121726, 121793, 121977, 122334, 122349, 122497, 123299, 123308, 123377, 123452, 123745, 123793, 123812, 124273, 124847, 125096, 125494, 125820, 126229, 126455, 126504, 126509, 126625, 126744, 126820, 127028, 127221, 127248, 127416, 127486, 127673, 127753, 128286, 128465, 128604, 128622, 128633, 128750, 129169, 129257, 129697, 129784, 129785, 129868, 130100, 130293, 130320, 130564 (mod 131072).
Arms `B` and `9B-1` meet at equal clock 28, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 623/131072 of row parameter,
pairwise disjoint, disjoint from depth <= 16 classes and from mali's
largest paid row-5 class `n = 29 (mod 32)`; the 12 further depth-17
minimal classes n = 2621, 7709, 14557, 29501, 37213, 37565, 53789, 57021, 74557, 86269, 116893, 122685 (mod 131072) are largest subclasses and were
excluded. Ternary overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow5Depth17
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 494 (mod 131072): B = 9116434 (mod 2415919104), clock 28, endpoint 54146 + 14348907 z. -/
def route0 : Chain :=
  ⟨⟨9116434, 2415919104⟩, 28, [], 28⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9116434 2415919104 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 604 (mod 131072): B = 11143954 (mod 2415919104), clock 28, endpoint 66188 + 14348907 z. -/
def route1 : Chain :=
  ⟨⟨11143954, 2415919104⟩, 28, [], 28⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11143954 2415919104 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 633 (mod 131072): B = 11678482 (mod 2415919104), clock 28, endpoint 5618342 + 1162261467 z. -/
def route2 : Chain :=
  ⟨⟨11678482, 2415919104⟩, 28, [], 28⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11678482 2415919104 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 696 (mod 131072): B = 12839698 (mod 2415919104), clock 28, endpoint 686333 + 129140163 z. -/
def route3 : Chain :=
  ⟨⟨12839698, 2415919104⟩, 28, [], 28⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12839698 2415919104 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 812 (mod 131072): B = 14977810 (mod 2415919104), clock 28, endpoint 800624 + 129140163 z. -/
def route4 : Chain :=
  ⟨⟨14977810, 2415919104⟩, 28, [], 28⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14977810 2415919104 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 958 (mod 131072): B = 17668882 (mod 2415919104), clock 28, endpoint 104942 + 14348907 z. -/
def route5 : Chain :=
  ⟨⟨17668882, 2415919104⟩, 28, [], 28⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17668882 2415919104 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1212 (mod 131072): B = 22350610 (mod 2415919104), clock 28, endpoint 398243 + 43046721 z. -/
def route6 : Chain :=
  ⟨⟨22350610, 2415919104⟩, 28, [], 28⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22350610 2415919104 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1265 (mod 131072): B = 23327506 (mod 2415919104), clock 28, endpoint 415649 + 43046721 z. -/
def route7 : Chain :=
  ⟨⟨23327506, 2415919104⟩, 28, [], 28⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23327506 2415919104 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1740 (mod 131072): B = 32082706 (mod 2415919104), clock 28, endpoint 190550 + 14348907 z. -/
def route8 : Chain :=
  ⟨⟨32082706, 2415919104⟩, 28, [], 28⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32082706 2415919104 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 2616 (mod 131072): B = 48229138 (mod 2415919104), clock 28, endpoint 2578034 + 129140163 z. -/
def route9 : Chain :=
  ⟨⟨48229138, 2415919104⟩, 28, [], 28⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48229138 2415919104 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 2992 (mod 131072): B = 55159570 (mod 2415919104), clock 28, endpoint 327611 + 14348907 z. -/
def route10 : Chain :=
  ⟨⟨55159570, 2415919104⟩, 28, [], 28⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55159570 2415919104 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 3068 (mod 131072): B = 56560402 (mod 2415919104), clock 28, endpoint 3023372 + 129140163 z. -/
def route11 : Chain :=
  ⟨⟨56560402, 2415919104⟩, 28, [], 28⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56560402 2415919104 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 3151 (mod 131072): B = 58090258 (mod 2415919104), clock 28, endpoint 345017 + 14348907 z. -/
def route12 : Chain :=
  ⟨⟨58090258, 2415919104⟩, 28, [], 28⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58090258 2415919104 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 3469 (mod 131072): B = 63951634 (mod 2415919104), clock 28, endpoint 3418463 + 129140163 z. -/
def route13 : Chain :=
  ⟨⟨63951634, 2415919104⟩, 28, [], 28⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63951634 2415919104 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 3470 (mod 131072): B = 63970066 (mod 2415919104), clock 28, endpoint 1139816 + 43046721 z. -/
def route14 : Chain :=
  ⟨⟨63970066, 2415919104⟩, 28, [], 28⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63970066 2415919104 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 3576 (mod 131072): B = 65923858 (mod 2415919104), clock 28, endpoint 10571654 + 387420489 z. -/
def route15 : Chain :=
  ⟨⟨65923858, 2415919104⟩, 28, [], 28⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65923858 2415919104 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 3884 (mod 131072): B = 71600914 (mod 2415919104), clock 28, endpoint 425261 + 14348907 z. -/
def route16 : Chain :=
  ⟨⟨71600914, 2415919104⟩, 28, [], 28⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71600914 2415919104 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 3939 (mod 131072): B = 72614674 (mod 2415919104), clock 28, endpoint 431282 + 14348907 z. -/
def route17 : Chain :=
  ⟨⟨72614674, 2415919104⟩, 28, [], 28⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72614674 2415919104 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 3953 (mod 131072): B = 72872722 (mod 2415919104), clock 28, endpoint 3895328 + 129140163 z. -/
def route18 : Chain :=
  ⟨⟨72872722, 2415919104⟩, 28, [], 28⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72872722 2415919104 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 4492 (mod 131072): B = 82807570 (mod 2415919104), clock 28, endpoint 1475462 + 43046721 z. -/
def route19 : Chain :=
  ⟨⟨82807570, 2415919104⟩, 28, [], 28⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82807570 2415919104 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 4600 (mod 131072): B = 84798226 (mod 2415919104), clock 28, endpoint 1510931 + 43046721 z. -/
def route20 : Chain :=
  ⟨⟨84798226, 2415919104⟩, 28, [], 28⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84798226 2415919104 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 4657 (mod 131072): B = 85848850 (mod 2415919104), clock 28, endpoint 1529651 + 43046721 z. -/
def route21 : Chain :=
  ⟨⟨85848850, 2415919104⟩, 28, [], 28⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85848850 2415919104 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 5793 (mod 131072): B = 106787602 (mod 2415919104), clock 28, endpoint 1902737 + 43046721 z. -/
def route22 : Chain :=
  ⟨⟨106787602, 2415919104⟩, 28, [], 28⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106787602 2415919104 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 5856 (mod 131072): B = 107948818 (mod 2415919104), clock 28, endpoint 5770280 + 129140163 z. -/
def route23 : Chain :=
  ⟨⟨107948818, 2415919104⟩, 28, [], 28⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107948818 2415919104 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 5896 (mod 131072): B = 108686098 (mod 2415919104), clock 28, endpoint 5809691 + 129140163 z. -/
def route24 : Chain :=
  ⟨⟨108686098, 2415919104⟩, 28, [], 28⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108686098 2415919104 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 6416 (mod 131072): B = 118270738 (mod 2415919104), clock 28, endpoint 2107343 + 43046721 z. -/
def route25 : Chain :=
  ⟨⟨118270738, 2415919104⟩, 28, [], 28⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118270738 2415919104 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 6541 (mod 131072): B = 120574738 (mod 2415919104), clock 28, endpoint 716132 + 14348907 z. -/
def route26 : Chain :=
  ⟨⟨120574738, 2415919104⟩, 28, [], 28⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 120574738 2415919104 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 6969 (mod 131072): B = 128463634 (mod 2415919104), clock 28, endpoint 6866876 + 129140163 z. -/
def route27 : Chain :=
  ⟨⟨128463634, 2415919104⟩, 28, [], 28⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128463634 2415919104 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 7149 (mod 131072): B = 131781394 (mod 2415919104), clock 28, endpoint 2348075 + 43046721 z. -/
def route28 : Chain :=
  ⟨⟨131781394, 2415919104⟩, 28, [], 28⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131781394 2415919104 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 7176 (mod 131072): B = 132279058 (mod 2415919104), clock 28, endpoint 7070825 + 129140163 z. -/
def route29 : Chain :=
  ⟨⟨132279058, 2415919104⟩, 28, [], 28⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132279058 2415919104 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 7204 (mod 131072): B = 132795154 (mod 2415919104), clock 28, endpoint 2366138 + 43046721 z. -/
def route30 : Chain :=
  ⟨⟨132795154, 2415919104⟩, 28, [], 28⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132795154 2415919104 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 7256 (mod 131072): B = 133753618 (mod 2415919104), clock 28, endpoint 7149647 + 129140163 z. -/
def route31 : Chain :=
  ⟨⟨133753618, 2415919104⟩, 28, [], 28⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133753618 2415919104 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 7390 (mod 131072): B = 136223506 (mod 2415919104), clock 28, endpoint 809075 + 14348907 z. -/
def route32 : Chain :=
  ⟨⟨136223506, 2415919104⟩, 28, [], 28⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136223506 2415919104 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 7772 (mod 131072): B = 143264530 (mod 2415919104), clock 28, endpoint 2552681 + 43046721 z. -/
def route33 : Chain :=
  ⟨⟨143264530, 2415919104⟩, 28, [], 28⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143264530 2415919104 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 7880 (mod 131072): B = 145255186 (mod 2415919104), clock 28, endpoint 2588150 + 43046721 z. -/
def route34 : Chain :=
  ⟨⟨145255186, 2415919104⟩, 28, [], 28⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145255186 2415919104 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 7992 (mod 131072): B = 147319570 (mod 2415919104), clock 28, endpoint 2624933 + 43046721 z. -/
def route35 : Chain :=
  ⟨⟨147319570, 2415919104⟩, 28, [], 28⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147319570 2415919104 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 8553 (mod 131072): B = 157659922 (mod 2415919104), clock 28, endpoint 8427530 + 129140163 z. -/
def route36 : Chain :=
  ⟨⟨157659922, 2415919104⟩, 28, [], 28⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 157659922 2415919104 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 8636 (mod 131072): B = 159189778 (mod 2415919104), clock 28, endpoint 945479 + 14348907 z. -/
def route37 : Chain :=
  ⟨⟨159189778, 2415919104⟩, 28, [], 28⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 159189778 2415919104 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 8784 (mod 131072): B = 161917714 (mod 2415919104), clock 28, endpoint 2885042 + 43046721 z. -/
def route38 : Chain :=
  ⟨⟨161917714, 2415919104⟩, 28, [], 28⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 161917714 2415919104 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 8872 (mod 131072): B = 163539730 (mod 2415919104), clock 28, endpoint 8741828 + 129140163 z. -/
def route39 : Chain :=
  ⟨⟨163539730, 2415919104⟩, 28, [], 28⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 163539730 2415919104 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 8975 (mod 131072): B = 165438226 (mod 2415919104), clock 28, endpoint 2947772 + 43046721 z. -/
def route40 : Chain :=
  ⟨⟨165438226, 2415919104⟩, 28, [], 28⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 165438226 2415919104 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 9012 (mod 131072): B = 166120210 (mod 2415919104), clock 28, endpoint 26639300 + 387420489 z. -/
def route41 : Chain :=
  ⟨⟨166120210, 2415919104⟩, 28, [], 28⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 166120210 2415919104 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 9580 (mod 131072): B = 176589586 (mod 2415919104), clock 28, endpoint 3146465 + 43046721 z. -/
def route42 : Chain :=
  ⟨⟨176589586, 2415919104⟩, 28, [], 28⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 176589586 2415919104 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 9598 (mod 131072): B = 176921362 (mod 2415919104), clock 28, endpoint 3152378 + 43046721 z. -/
def route43 : Chain :=
  ⟨⟨176921362, 2415919104⟩, 28, [], 28⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 176921362 2415919104 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 9652 (mod 131072): B = 177916690 (mod 2415919104), clock 28, endpoint 352235 + 4782969 z. -/
def route44 : Chain :=
  ⟨⟨177916690, 2415919104⟩, 28, [], 28⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 177916690 2415919104 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 9702 (mod 131072): B = 178838290 (mod 2415919104), clock 28, endpoint 9559595 + 129140163 z. -/
def route45 : Chain :=
  ⟨⟨178838290, 2415919104⟩, 28, [], 28⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 178838290 2415919104 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 9833 (mod 131072): B = 181252882 (mod 2415919104), clock 28, endpoint 9688664 + 129140163 z. -/
def route46 : Chain :=
  ⟨⟨181252882, 2415919104⟩, 28, [], 28⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 181252882 2415919104 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 10080 (mod 131072): B = 185805586 (mod 2415919104), clock 28, endpoint 9932024 + 129140163 z. -/
def route47 : Chain :=
  ⟨⟨185805586, 2415919104⟩, 28, [], 28⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 185805586 2415919104 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 10382 (mod 131072): B = 191372050 (mod 2415919104), clock 28, endpoint 10229573 + 129140163 z. -/
def route48 : Chain :=
  ⟨⟨191372050, 2415919104⟩, 28, [], 28⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 191372050 2415919104 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 10929 (mod 131072): B = 201454354 (mod 2415919104), clock 28, endpoint 10768511 + 129140163 z. -/
def route49 : Chain :=
  ⟨⟨201454354, 2415919104⟩, 28, [], 28⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 201454354 2415919104 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 11052 (mod 131072): B = 203721490 (mod 2415919104), clock 28, endpoint 3629900 + 43046721 z. -/
def route50 : Chain :=
  ⟨⟨203721490, 2415919104⟩, 28, [], 28⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 203721490 2415919104 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 11176 (mod 131072): B = 206007058 (mod 2415919104), clock 28, endpoint 33035609 + 387420489 z. -/
def route51 : Chain :=
  ⟨⟨206007058, 2415919104⟩, 28, [], 28⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 206007058 2415919104 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 11284 (mod 131072): B = 207997714 (mod 2415919104), clock 28, endpoint 3706094 + 43046721 z. -/
def route52 : Chain :=
  ⟨⟨207997714, 2415919104⟩, 28, [], 28⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 207997714 2415919104 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 11315 (mod 131072): B = 208569106 (mod 2415919104), clock 28, endpoint 11148821 + 129140163 z. -/
def route53 : Chain :=
  ⟨⟨208569106, 2415919104⟩, 28, [], 28⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 208569106 2415919104 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 11612 (mod 131072): B = 214043410 (mod 2415919104), clock 28, endpoint 3813815 + 43046721 z. -/
def route54 : Chain :=
  ⟨⟨214043410, 2415919104⟩, 28, [], 28⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 214043410 2415919104 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 12113 (mod 131072): B = 223277842 (mod 2415919104), clock 28, endpoint 35805179 + 387420489 z. -/
def route55 : Chain :=
  ⟨⟨223277842, 2415919104⟩, 28, [], 28⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 223277842 2415919104 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 12209 (mod 131072): B = 225047314 (mod 2415919104), clock 28, endpoint 12029645 + 129140163 z. -/
def route56 : Chain :=
  ⟨⟨225047314, 2415919104⟩, 28, [], 28⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 225047314 2415919104 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 12737 (mod 131072): B = 234779410 (mod 2415919104), clock 28, endpoint 12549863 + 129140163 z. -/
def route57 : Chain :=
  ⟨⟨234779410, 2415919104⟩, 28, [], 28⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 234779410 2415919104 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 12742 (mod 131072): B = 234871570 (mod 2415919104), clock 28, endpoint 4184930 + 43046721 z. -/
def route58 : Chain :=
  ⟨⟨234871570, 2415919104⟩, 28, [], 28⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 234871570 2415919104 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 12796 (mod 131072): B = 235866898 (mod 2415919104), clock 28, endpoint 12607994 + 129140163 z. -/
def route59 : Chain :=
  ⟨⟨235866898, 2415919104⟩, 28, [], 28⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 235866898 2415919104 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 12911 (mod 131072): B = 237986578 (mod 2415919104), clock 28, endpoint 4240433 + 43046721 z. -/
def route60 : Chain :=
  ⟨⟨237986578, 2415919104⟩, 28, [], 28⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 237986578 2415919104 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 13208 (mod 131072): B = 243460882 (mod 2415919104), clock 28, endpoint 4337975 + 43046721 z. -/
def route61 : Chain :=
  ⟨⟨243460882, 2415919104⟩, 28, [], 28⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 243460882 2415919104 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 13239 (mod 131072): B = 244032274 (mod 2415919104), clock 28, endpoint 13044464 + 129140163 z. -/
def route62 : Chain :=
  ⟨⟨244032274, 2415919104⟩, 28, [], 28⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 244032274 2415919104 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 13641 (mod 131072): B = 251441938 (mod 2415919104), clock 28, endpoint 13440539 + 129140163 z. -/
def route63 : Chain :=
  ⟨⟨251441938, 2415919104⟩, 28, [], 28⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 251441938 2415919104 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 13709 (mod 131072): B = 252695314 (mod 2415919104), clock 28, endpoint 4502513 + 43046721 z. -/
def route64 : Chain :=
  ⟨⟨252695314, 2415919104⟩, 28, [], 28⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 252695314 2415919104 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 13914 (mod 131072): B = 256473874 (mod 2415919104), clock 28, endpoint 4569839 + 43046721 z. -/
def route65 : Chain :=
  ⟨⟨256473874, 2415919104⟩, 28, [], 28⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 256473874 2415919104 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 14264 (mod 131072): B = 262925074 (mod 2415919104), clock 28, endpoint 14054357 + 129140163 z. -/
def route66 : Chain :=
  ⟨⟨262925074, 2415919104⟩, 28, [], 28⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 262925074 2415919104 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 14357 (mod 131072): B = 264639250 (mod 2415919104), clock 28, endpoint 14145986 + 129140163 z. -/
def route67 : Chain :=
  ⟨⟨264639250, 2415919104⟩, 28, [], 28⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 264639250 2415919104 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 14809 (mod 131072): B = 272970514 (mod 2415919104), clock 28, endpoint 14591324 + 129140163 z. -/
def route68 : Chain :=
  ⟨⟨272970514, 2415919104⟩, 28, [], 28⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 272970514 2415919104 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 14892 (mod 131072): B = 274500370 (mod 2415919104), clock 28, endpoint 4891034 + 43046721 z. -/
def route69 : Chain :=
  ⟨⟨274500370, 2415919104⟩, 28, [], 28⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 274500370 2415919104 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 14966 (mod 131072): B = 275864338 (mod 2415919104), clock 28, endpoint 546149 + 4782969 z. -/
def route70 : Chain :=
  ⟨⟨275864338, 2415919104⟩, 28, [], 28⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 275864338 2415919104 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 15073 (mod 131072): B = 277836562 (mod 2415919104), clock 28, endpoint 14851433 + 129140163 z. -/
def route71 : Chain :=
  ⟨⟨277836562, 2415919104⟩, 28, [], 28⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 277836562 2415919104 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 15456 (mod 131072): B = 284896018 (mod 2415919104), clock 28, endpoint 5076263 + 43046721 z. -/
def route72 : Chain :=
  ⟨⟨284896018, 2415919104⟩, 28, [], 28⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 284896018 2415919104 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 16297 (mod 131072): B = 300397330 (mod 2415919104), clock 28, endpoint 48172178 + 387420489 z. -/
def route73 : Chain :=
  ⟨⟨300397330, 2415919104⟩, 28, [], 28⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 300397330 2415919104 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 16366 (mod 131072): B = 301669138 (mod 2415919104), clock 28, endpoint 5375126 + 43046721 z. -/
def route74 : Chain :=
  ⟨⟨301669138, 2415919104⟩, 28, [], 28⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 301669138 2415919104 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 16528 (mod 131072): B = 304655122 (mod 2415919104), clock 28, endpoint 16284989 + 129140163 z. -/
def route75 : Chain :=
  ⟨⟨304655122, 2415919104⟩, 28, [], 28⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 304655122 2415919104 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 16585 (mod 131072): B = 305705746 (mod 2415919104), clock 28, endpoint 49023443 + 387420489 z. -/
def route76 : Chain :=
  ⟨⟨305705746, 2415919104⟩, 28, [], 28⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 305705746 2415919104 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 16662 (mod 131072): B = 307125010 (mod 2415919104), clock 28, endpoint 1824113 + 14348907 z. -/
def route77 : Chain :=
  ⟨⟨307125010, 2415919104⟩, 28, [], 28⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 307125010 2415919104 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 16809 (mod 131072): B = 309834514 (mod 2415919104), clock 28, endpoint 16561847 + 129140163 z. -/
def route78 : Chain :=
  ⟨⟨309834514, 2415919104⟩, 28, [], 28⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 309834514 2415919104 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 17113 (mod 131072): B = 315437842 (mod 2415919104), clock 28, endpoint 50584097 + 387420489 z. -/
def route79 : Chain :=
  ⟨⟨315437842, 2415919104⟩, 28, [], 28⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 315437842 2415919104 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 17268 (mod 131072): B = 318294802 (mod 2415919104), clock 28, endpoint 5671361 + 43046721 z. -/
def route80 : Chain :=
  ⟨⟨318294802, 2415919104⟩, 28, [], 28⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 318294802 2415919104 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 17429 (mod 131072): B = 321262354 (mod 2415919104), clock 28, endpoint 51518126 + 387420489 z. -/
def route81 : Chain :=
  ⟨⟨321262354, 2415919104⟩, 28, [], 28⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 321262354 2415919104 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 17549 (mod 131072): B = 323474194 (mod 2415919104), clock 28, endpoint 5763647 + 43046721 z. -/
def route82 : Chain :=
  ⟨⟨323474194, 2415919104⟩, 28, [], 28⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 323474194 2415919104 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 17775 (mod 131072): B = 327639826 (mod 2415919104), clock 28, endpoint 5837870 + 43046721 z. -/
def route83 : Chain :=
  ⟨⟨327639826, 2415919104⟩, 28, [], 28⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 327639826 2415919104 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 17908 (mod 131072): B = 330091282 (mod 2415919104), clock 28, endpoint 1960517 + 14348907 z. -/
def route84 : Chain :=
  ⟨⟨330091282, 2415919104⟩, 28, [], 28⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 330091282 2415919104 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 18191 (mod 131072): B = 335307538 (mod 2415919104), clock 28, endpoint 663833 + 4782969 z. -/
def route85 : Chain :=
  ⟨⟨335307538, 2415919104⟩, 28, [], 28⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 335307538 2415919104 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 18814 (mod 131072): B = 346790674 (mod 2415919104), clock 28, endpoint 686567 + 4782969 z. -/
def route86 : Chain :=
  ⟨⟨346790674, 2415919104⟩, 28, [], 28⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 346790674 2415919104 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 19023 (mod 131072): B = 350642962 (mod 2415919104), clock 28, endpoint 6247739 + 43046721 z. -/
def route87 : Chain :=
  ⟨⟨350642962, 2415919104⟩, 28, [], 28⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 350642962 2415919104 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 19038 (mod 131072): B = 350919442 (mod 2415919104), clock 28, endpoint 2084222 + 14348907 z. -/
def route88 : Chain :=
  ⟨⟨350919442, 2415919104⟩, 28, [], 28⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 350919442 2415919104 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 20432 (mod 131072): B = 376613650 (mod 2415919104), clock 28, endpoint 6710483 + 43046721 z. -/
def route89 : Chain :=
  ⟨⟨376613650, 2415919104⟩, 28, [], 28⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 376613650 2415919104 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 20520 (mod 131072): B = 378235666 (mod 2415919104), clock 28, endpoint 20218151 + 129140163 z. -/
def route90 : Chain :=
  ⟨⟨378235666, 2415919104⟩, 28, [], 28⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 378235666 2415919104 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 20748 (mod 131072): B = 382438162 (mod 2415919104), clock 28, endpoint 2271422 + 14348907 z. -/
def route91 : Chain :=
  ⟨⟨382438162, 2415919104⟩, 28, [], 28⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 382438162 2415919104 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 21105 (mod 131072): B = 389018386 (mod 2415919104), clock 28, endpoint 20794529 + 129140163 z. -/
def route92 : Chain :=
  ⟨⟨389018386, 2415919104⟩, 28, [], 28⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 389018386 2415919104 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 21112 (mod 131072): B = 389147410 (mod 2415919104), clock 28, endpoint 6933809 + 43046721 z. -/
def route93 : Chain :=
  ⟨⟨389147410, 2415919104⟩, 28, [], 28⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 389147410 2415919104 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 21124 (mod 131072): B = 389368594 (mod 2415919104), clock 28, endpoint 6937751 + 43046721 z. -/
def route94 : Chain :=
  ⟨⟨389368594, 2415919104⟩, 28, [], 28⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 389368594 2415919104 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 21188 (mod 131072): B = 390548242 (mod 2415919104), clock 28, endpoint 2319590 + 14348907 z. -/
def route95 : Chain :=
  ⟨⟨390548242, 2415919104⟩, 28, [], 28⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 390548242 2415919104 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 21329 (mod 131072): B = 393147154 (mod 2415919104), clock 28, endpoint 189137045 + 1162261467 z. -/
def route96 : Chain :=
  ⟨⟨393147154, 2415919104⟩, 28, [], 28⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 393147154 2415919104 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 21921 (mod 131072): B = 404058898 (mod 2415919104), clock 28, endpoint 2399834 + 14348907 z. -/
def route97 : Chain :=
  ⟨⟨404058898, 2415919104⟩, 28, [], 28⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 404058898 2415919104 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 22544 (mod 131072): B = 415542034 (mod 2415919104), clock 28, endpoint 2468036 + 14348907 z. -/
def route98 : Chain :=
  ⟨⟨415542034, 2415919104⟩, 28, [], 28⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 415542034 2415919104 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 23222 (mod 131072): B = 428038930 (mod 2415919104), clock 28, endpoint 2542259 + 14348907 z. -/
def route99 : Chain :=
  ⟨⟨428038930, 2415919104⟩, 28, [], 28⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 428038930 2415919104 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 23367 (mod 131072): B = 430711570 (mod 2415919104), clock 28, endpoint 23023190 + 129140163 z. -/
def route100 : Chain :=
  ⟨⟨430711570, 2415919104⟩, 28, [], 28⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 430711570 2415919104 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 23405 (mod 131072): B = 431411986 (mod 2415919104), clock 28, endpoint 2562293 + 14348907 z. -/
def route101 : Chain :=
  ⟨⟨431411986, 2415919104⟩, 28, [], 28⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 431411986 2415919104 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 23688 (mod 131072): B = 436628242 (mod 2415919104), clock 28, endpoint 23339459 + 129140163 z. -/
def route102 : Chain :=
  ⟨⟨436628242, 2415919104⟩, 28, [], 28⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 436628242 2415919104 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 23761 (mod 131072): B = 437973778 (mod 2415919104), clock 28, endpoint 70234148 + 387420489 z. -/
def route103 : Chain :=
  ⟨⟨437973778, 2415919104⟩, 28, [], 28⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 437973778 2415919104 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 23800 (mod 131072): B = 438692626 (mod 2415919104), clock 28, endpoint 23449808 + 129140163 z. -/
def route104 : Chain :=
  ⟨⟨438692626, 2415919104⟩, 28, [], 28⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 438692626 2415919104 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 23992 (mod 131072): B = 442231570 (mod 2415919104), clock 28, endpoint 23638979 + 129140163 z. -/
def route105 : Chain :=
  ⟨⟨442231570, 2415919104⟩, 28, [], 28⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 442231570 2415919104 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 24109 (mod 131072): B = 444388114 (mod 2415919104), clock 28, endpoint 7918085 + 43046721 z. -/
def route106 : Chain :=
  ⟨⟨444388114, 2415919104⟩, 28, [], 28⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 444388114 2415919104 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 24352 (mod 131072): B = 448867090 (mod 2415919104), clock 28, endpoint 2665964 + 14348907 z. -/
def route107 : Chain :=
  ⟨⟨448867090, 2415919104⟩, 28, [], 28⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 448867090 2415919104 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 24556 (mod 131072): B = 452627218 (mod 2415919104), clock 28, endpoint 24194666 + 129140163 z. -/
def route108 : Chain :=
  ⟨⟨452627218, 2415919104⟩, 28, [], 28⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 452627218 2415919104 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 24673 (mod 131072): B = 454783762 (mod 2415919104), clock 28, endpoint 8103314 + 43046721 z. -/
def route109 : Chain :=
  ⟨⟨454783762, 2415919104⟩, 28, [], 28⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 454783762 2415919104 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 24761 (mod 131072): B = 456405778 (mod 2415919104), clock 28, endpoint 24396644 + 129140163 z. -/
def route110 : Chain :=
  ⟨⟨456405778, 2415919104⟩, 28, [], 28⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 456405778 2415919104 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 24975 (mod 131072): B = 460350226 (mod 2415919104), clock 28, endpoint 2734166 + 14348907 z. -/
def route111 : Chain :=
  ⟨⟨460350226, 2415919104⟩, 28, [], 28⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 460350226 2415919104 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 25036 (mod 131072): B = 461474578 (mod 2415919104), clock 28, endpoint 2740844 + 14348907 z. -/
def route112 : Chain :=
  ⟨⟨461474578, 2415919104⟩, 28, [], 28⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 461474578 2415919104 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 25056 (mod 131072): B = 461843218 (mod 2415919104), clock 28, endpoint 24687296 + 129140163 z. -/
def route113 : Chain :=
  ⟨⟨461843218, 2415919104⟩, 28, [], 28⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 461843218 2415919104 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 25348 (mod 131072): B = 467225362 (mod 2415919104), clock 28, endpoint 224774939 + 1162261467 z. -/
def route114 : Chain :=
  ⟨⟨467225362, 2415919104⟩, 28, [], 28⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 467225362 2415919104 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 25745 (mod 131072): B = 474542866 (mod 2415919104), clock 28, endpoint 25366142 + 129140163 z. -/
def route115 : Chain :=
  ⟨⟨474542866, 2415919104⟩, 28, [], 28⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 474542866 2415919104 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 26206 (mod 131072): B = 483040018 (mod 2415919104), clock 28, endpoint 8606783 + 43046721 z. -/
def route116 : Chain :=
  ⟨⟨483040018, 2415919104⟩, 28, [], 28⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 483040018 2415919104 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 26423 (mod 131072): B = 487039762 (mod 2415919104), clock 28, endpoint 26034149 + 129140163 z. -/
def route117 : Chain :=
  ⟨⟨487039762, 2415919104⟩, 28, [], 28⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 487039762 2415919104 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 26484 (mod 131072): B = 488164114 (mod 2415919104), clock 28, endpoint 26094251 + 129140163 z. -/
def route118 : Chain :=
  ⟨⟨488164114, 2415919104⟩, 28, [], 28⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 488164114 2415919104 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 26652 (mod 131072): B = 491260690 (mod 2415919104), clock 28, endpoint 8753258 + 43046721 z. -/
def route119 : Chain :=
  ⟨⟨491260690, 2415919104⟩, 28, [], 28⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 491260690 2415919104 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 26821 (mod 131072): B = 494375698 (mod 2415919104), clock 28, endpoint 8808761 + 43046721 z. -/
def route120 : Chain :=
  ⟨⟨494375698, 2415919104⟩, 28, [], 28⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 494375698 2415919104 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 27066 (mod 131072): B = 498891538 (mod 2415919104), clock 28, endpoint 329231 + 1594323 z. -/
def route121 : Chain :=
  ⟨⟨498891538, 2415919104⟩, 28, [], 28⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 498891538 2415919104 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 27153 (mod 131072): B = 500495122 (mod 2415919104), clock 28, endpoint 722341496 + 3486784401 z. -/
def route122 : Chain :=
  ⟨⟨500495122, 2415919104⟩, 28, [], 28⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 500495122 2415919104 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 27672 (mod 131072): B = 510061330 (mod 2415919104), clock 28, endpoint 9088247 + 43046721 z. -/
def route123 : Chain :=
  ⟨⟨510061330, 2415919104⟩, 28, [], 28⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 510061330 2415919104 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 28344 (mod 131072): B = 522447634 (mod 2415919104), clock 28, endpoint 83780507 + 387420489 z. -/
def route124 : Chain :=
  ⟨⟨522447634, 2415919104⟩, 28, [], 28⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 522447634 2415919104 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 28625 (mod 131072): B = 527627026 (mod 2415919104), clock 28, endpoint 84611081 + 387420489 z. -/
def route125 : Chain :=
  ⟨⟨527627026, 2415919104⟩, 28, [], 28⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 527627026 2415919104 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 28737 (mod 131072): B = 529691410 (mod 2415919104), clock 28, endpoint 84942128 + 387420489 z. -/
def route126 : Chain :=
  ⟨⟨529691410, 2415919104⟩, 28, [], 28⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 529691410 2415919104 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 29025 (mod 131072): B = 534999826 (mod 2415919104), clock 28, endpoint 28597799 + 129140163 z. -/
def route127 : Chain :=
  ⟨⟨534999826, 2415919104⟩, 28, [], 28⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 534999826 2415919104 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 29192 (mod 131072): B = 538077970 (mod 2415919104), clock 28, endpoint 28762337 + 129140163 z. -/
def route128 : Chain :=
  ⟨⟨538077970, 2415919104⟩, 28, [], 28⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 538077970 2415919104 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 29368 (mod 131072): B = 541322002 (mod 2415919104), clock 28, endpoint 9645248 + 43046721 z. -/
def route129 : Chain :=
  ⟨⟨541322002, 2415919104⟩, 28, [], 28⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 541322002 2415919104 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 29649 (mod 131072): B = 546501394 (mod 2415919104), clock 28, endpoint 9737534 + 43046721 z. -/
def route130 : Chain :=
  ⟨⟨546501394, 2415919104⟩, 28, [], 28⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 546501394 2415919104 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 29749 (mod 131072): B = 548344594 (mod 2415919104), clock 28, endpoint 29311127 + 129140163 z. -/
def route131 : Chain :=
  ⟨⟨548344594, 2415919104⟩, 28, [], 28⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 548344594 2415919104 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 29932 (mod 131072): B = 551717650 (mod 2415919104), clock 28, endpoint 9830477 + 43046721 z. -/
def route132 : Chain :=
  ⟨⟨551717650, 2415919104⟩, 28, [], 28⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 551717650 2415919104 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 30101 (mod 131072): B = 554832658 (mod 2415919104), clock 28, endpoint 9885980 + 43046721 z. -/
def route133 : Chain :=
  ⟨⟨554832658, 2415919104⟩, 28, [], 28⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 554832658 2415919104 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 30124 (mod 131072): B = 555256594 (mod 2415919104), clock 28, endpoint 3297845 + 14348907 z. -/
def route134 : Chain :=
  ⟨⟨555256594, 2415919104⟩, 28, [], 28⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 555256594 2415919104 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 30453 (mod 131072): B = 561320722 (mod 2415919104), clock 28, endpoint 30004751 + 129140163 z. -/
def route135 : Chain :=
  ⟨⟨561320722, 2415919104⟩, 28, [], 28⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 561320722 2415919104 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 30945 (mod 131072): B = 570389266 (mod 2415919104), clock 28, endpoint 30489500 + 129140163 z. -/
def route136 : Chain :=
  ⟨⟨570389266, 2415919104⟩, 28, [], 28⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 570389266 2415919104 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 30964 (mod 131072): B = 570739474 (mod 2415919104), clock 28, endpoint 10169408 + 43046721 z. -/
def route137 : Chain :=
  ⟨⟨570739474, 2415919104⟩, 28, [], 28⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 570739474 2415919104 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 31120 (mod 131072): B = 573614866 (mod 2415919104), clock 28, endpoint 30661922 + 129140163 z. -/
def route138 : Chain :=
  ⟨⟨573614866, 2415919104⟩, 28, [], 28⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 573614866 2415919104 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 31433 (mod 131072): B = 579384082 (mod 2415919104), clock 28, endpoint 30970307 + 129140163 z. -/
def route139 : Chain :=
  ⟨⟨579384082, 2415919104⟩, 28, [], 28⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 579384082 2415919104 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 31923 (mod 131072): B = 588415762 (mod 2415919104), clock 28, endpoint 31453085 + 129140163 z. -/
def route140 : Chain :=
  ⟨⟨588415762, 2415919104⟩, 28, [], 28⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 588415762 2415919104 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 32134 (mod 131072): B = 592304914 (mod 2415919104), clock 28, endpoint 31660976 + 129140163 z. -/
def route141 : Chain :=
  ⟨⟨592304914, 2415919104⟩, 28, [], 28⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 592304914 2415919104 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 32143 (mod 131072): B = 592470802 (mod 2415919104), clock 28, endpoint 10556615 + 43046721 z. -/
def route142 : Chain :=
  ⟨⟨592470802, 2415919104⟩, 28, [], 28⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 592470802 2415919104 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 32198 (mod 131072): B = 593484562 (mod 2415919104), clock 28, endpoint 10574678 + 43046721 z. -/
def route143 : Chain :=
  ⟨⟨593484562, 2415919104⟩, 28, [], 28⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 593484562 2415919104 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 32305 (mod 131072): B = 595456786 (mod 2415919104), clock 28, endpoint 31829456 + 129140163 z. -/
def route144 : Chain :=
  ⟨⟨595456786, 2415919104⟩, 28, [], 28⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 595456786 2415919104 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 32589 (mod 131072): B = 600691474 (mod 2415919104), clock 28, endpoint 10703090 + 43046721 z. -/
def route145 : Chain :=
  ⟨⟨600691474, 2415919104⟩, 28, [], 28⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 600691474 2415919104 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 32836 (mod 131072): B = 605244178 (mod 2415919104), clock 28, endpoint 3594737 + 14348907 z. -/
def route146 : Chain :=
  ⟨⟨605244178, 2415919104⟩, 28, [], 28⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 605244178 2415919104 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 32929 (mod 131072): B = 606958354 (mod 2415919104), clock 28, endpoint 10814753 + 43046721 z. -/
def route147 : Chain :=
  ⟨⟨606958354, 2415919104⟩, 28, [], 28⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 606958354 2415919104 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 33376 (mod 131072): B = 615197458 (mod 2415919104), clock 28, endpoint 32884670 + 129140163 z. -/
def route148 : Chain :=
  ⟨⟨615197458, 2415919104⟩, 28, [], 28⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 615197458 2415919104 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 33676 (mod 131072): B = 620727058 (mod 2415919104), clock 28, endpoint 11060084 + 43046721 z. -/
def route149 : Chain :=
  ⟨⟨620727058, 2415919104⟩, 28, [], 28⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 620727058 2415919104 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 34192 (mod 131072): B = 630237970 (mod 2415919104), clock 28, endpoint 3743183 + 14348907 z. -/
def route150 : Chain :=
  ⟨⟨630237970, 2415919104⟩, 28, [], 28⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 630237970 2415919104 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 34244 (mod 131072): B = 631196434 (mod 2415919104), clock 28, endpoint 11246627 + 43046721 z. -/
def route151 : Chain :=
  ⟨⟨631196434, 2415919104⟩, 28, [], 28⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 631196434 2415919104 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 34284 (mod 131072): B = 631933714 (mod 2415919104), clock 28, endpoint 33779288 + 129140163 z. -/
def route152 : Chain :=
  ⟨⟨631933714, 2415919104⟩, 28, [], 28⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 631933714 2415919104 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 34563 (mod 131072): B = 637076242 (mod 2415919104), clock 28, endpoint 34054175 + 129140163 z. -/
def route153 : Chain :=
  ⟨⟨637076242, 2415919104⟩, 28, [], 28⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 637076242 2415919104 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 34904 (mod 131072): B = 643361554 (mod 2415919104), clock 28, endpoint 103170449 + 387420489 z. -/
def route154 : Chain :=
  ⟨⟨643361554, 2415919104⟩, 28, [], 28⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 643361554 2415919104 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 34908 (mod 131072): B = 643435282 (mod 2415919104), clock 28, endpoint 11464697 + 43046721 z. -/
def route155 : Chain :=
  ⟨⟨643435282, 2415919104⟩, 28, [], 28⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 643435282 2415919104 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 35838 (mod 131072): B = 660577042 (mod 2415919104), clock 28, endpoint 11770130 + 43046721 z. -/
def route156 : Chain :=
  ⟨⟨660577042, 2415919104⟩, 28, [], 28⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 660577042 2415919104 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 35928 (mod 131072): B = 662235922 (mod 2415919104), clock 28, endpoint 11799686 + 43046721 z. -/
def route157 : Chain :=
  ⟨⟨662235922, 2415919104⟩, 28, [], 28⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 662235922 2415919104 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 36116 (mod 131072): B = 665701138 (mod 2415919104), clock 28, endpoint 3953810 + 14348907 z. -/
def route158 : Chain :=
  ⟨⟨665701138, 2415919104⟩, 28, [], 28⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 665701138 2415919104 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 36321 (mod 131072): B = 669479698 (mod 2415919104), clock 28, endpoint 11928755 + 43046721 z. -/
def route159 : Chain :=
  ⟨⟨669479698, 2415919104⟩, 28, [], 28⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 669479698 2415919104 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 36333 (mod 131072): B = 669700882 (mod 2415919104), clock 28, endpoint 11932697 + 43046721 z. -/
def route160 : Chain :=
  ⟨⟨669700882, 2415919104⟩, 28, [], 28⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 669700882 2415919104 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 36684 (mod 131072): B = 676170514 (mod 2415919104), clock 28, endpoint 4015991 + 14348907 z. -/
def route161 : Chain :=
  ⟨⟨676170514, 2415919104⟩, 28, [], 28⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 676170514 2415919104 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 36724 (mod 131072): B = 676907794 (mod 2415919104), clock 28, endpoint 12061109 + 43046721 z. -/
def route162 : Chain :=
  ⟨⟨676907794, 2415919104⟩, 28, [], 28⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 676907794 2415919104 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 36825 (mod 131072): B = 678769426 (mod 2415919104), clock 28, endpoint 36282836 + 129140163 z. -/
def route163 : Chain :=
  ⟨⟨678769426, 2415919104⟩, 28, [], 28⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 678769426 2415919104 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 37201 (mod 131072): B = 685699858 (mod 2415919104), clock 28, endpoint 36653294 + 129140163 z. -/
def route164 : Chain :=
  ⟨⟨685699858, 2415919104⟩, 28, [], 28⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 685699858 2415919104 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 37564 (mod 131072): B = 692390674 (mod 2415919104), clock 28, endpoint 37010945 + 129140163 z. -/
def route165 : Chain :=
  ⟨⟨692390674, 2415919104⟩, 28, [], 28⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 692390674 2415919104 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 38188 (mod 131072): B = 703892242 (mod 2415919104), clock 28, endpoint 12541916 + 43046721 z. -/
def route166 : Chain :=
  ⟨⟨703892242, 2415919104⟩, 28, [], 28⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 703892242 2415919104 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 38697 (mod 131072): B = 713274130 (mod 2415919104), clock 28, endpoint 12709082 + 43046721 z. -/
def route167 : Chain :=
  ⟨⟨713274130, 2415919104⟩, 28, [], 28⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 713274130 2415919104 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 38728 (mod 131072): B = 713845522 (mod 2415919104), clock 28, endpoint 38157788 + 129140163 z. -/
def route168 : Chain :=
  ⟨⟨713845522, 2415919104⟩, 28, [], 28⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 713845522 2415919104 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 39256 (mod 131072): B = 723577618 (mod 2415919104), clock 28, endpoint 348102056 + 1162261467 z. -/
def route169 : Chain :=
  ⟨⟨723577618, 2415919104⟩, 28, [], 28⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 723577618 2415919104 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 39484 (mod 131072): B = 727780114 (mod 2415919104), clock 28, endpoint 38902646 + 129140163 z. -/
def route170 : Chain :=
  ⟨⟨727780114, 2415919104⟩, 28, [], 28⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 727780114 2415919104 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 39695 (mod 131072): B = 731669266 (mod 2415919104), clock 28, endpoint 4345616 + 14348907 z. -/
def route171 : Chain :=
  ⟨⟨731669266, 2415919104⟩, 28, [], 28⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 731669266 2415919104 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 39888 (mod 131072): B = 735226642 (mod 2415919104), clock 28, endpoint 13100231 + 43046721 z. -/
def route172 : Chain :=
  ⟨⟨735226642, 2415919104⟩, 28, [], 28⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 735226642 2415919104 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 40108 (mod 131072): B = 739281682 (mod 2415919104), clock 28, endpoint 118552349 + 387420489 z. -/
def route173 : Chain :=
  ⟨⟨739281682, 2415919104⟩, 28, [], 28⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 739281682 2415919104 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 40318 (mod 131072): B = 743152402 (mod 2415919104), clock 28, endpoint 4413818 + 14348907 z. -/
def route174 : Chain :=
  ⟨⟨743152402, 2415919104⟩, 28, [], 28⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 743152402 2415919104 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 40355 (mod 131072): B = 743834386 (mod 2415919104), clock 28, endpoint 4417868 + 14348907 z. -/
def route175 : Chain :=
  ⟨⟨743834386, 2415919104⟩, 28, [], 28⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 743834386 2415919104 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 40424 (mod 131072): B = 745106194 (mod 2415919104), clock 28, endpoint 39828791 + 129140163 z. -/
def route176 : Chain :=
  ⟨⟨745106194, 2415919104⟩, 28, [], 28⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 745106194 2415919104 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 40737 (mod 131072): B = 750875410 (mod 2415919104), clock 28, endpoint 13379060 + 43046721 z. -/
def route177 : Chain :=
  ⟨⟨750875410, 2415919104⟩, 28, [], 28⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 750875410 2415919104 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 40804 (mod 131072): B = 752110354 (mod 2415919104), clock 28, endpoint 13401065 + 43046721 z. -/
def route178 : Chain :=
  ⟨⟨752110354, 2415919104⟩, 28, [], 28⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 752110354 2415919104 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 40840 (mod 131072): B = 752773906 (mod 2415919104), clock 28, endpoint 40238660 + 129140163 z. -/
def route179 : Chain :=
  ⟨⟨752773906, 2415919104⟩, 28, [], 28⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 752773906 2415919104 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 40845 (mod 131072): B = 752866066 (mod 2415919104), clock 28, endpoint 13414529 + 43046721 z. -/
def route180 : Chain :=
  ⟨⟨752866066, 2415919104⟩, 28, [], 28⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 752866066 2415919104 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 41015 (mod 131072): B = 755999506 (mod 2415919104), clock 28, endpoint 40411082 + 129140163 z. -/
def route181 : Chain :=
  ⟨⟨755999506, 2415919104⟩, 28, [], 28⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 755999506 2415919104 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 41360 (mod 131072): B = 762358546 (mod 2415919104), clock 28, endpoint 13583666 + 43046721 z. -/
def route182 : Chain :=
  ⟨⟨762358546, 2415919104⟩, 28, [], 28⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 762358546 2415919104 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 41465 (mod 131072): B = 764293906 (mod 2415919104), clock 28, endpoint 122563343 + 387420489 z. -/
def route183 : Chain :=
  ⟨⟨764293906, 2415919104⟩, 28, [], 28⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 764293906 2415919104 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 41468 (mod 131072): B = 764349202 (mod 2415919104), clock 28, endpoint 13619135 + 43046721 z. -/
def route184 : Chain :=
  ⟨⟨764349202, 2415919104⟩, 28, [], 28⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 764349202 2415919104 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 41800 (mod 131072): B = 770468626 (mod 2415919104), clock 28, endpoint 123553532 + 387420489 z. -/
def route185 : Chain :=
  ⟨⟨770468626, 2415919104⟩, 28, [], 28⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 770468626 2415919104 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 42593 (mod 131072): B = 785085202 (mod 2415919104), clock 28, endpoint 41965823 + 129140163 z. -/
def route186 : Chain :=
  ⟨⟨785085202, 2415919104⟩, 28, [], 28⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 785085202 2415919104 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 42609 (mod 131072): B = 785380114 (mod 2415919104), clock 28, endpoint 125944760 + 387420489 z. -/
def route187 : Chain :=
  ⟨⟨785380114, 2415919104⟩, 28, [], 28⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 785380114 2415919104 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 42629 (mod 131072): B = 785748754 (mod 2415919104), clock 28, endpoint 42001292 + 129140163 z. -/
def route188 : Chain :=
  ⟨⟨785748754, 2415919104⟩, 28, [], 28⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 785748754 2415919104 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 42676 (mod 131072): B = 786615058 (mod 2415919104), clock 28, endpoint 4671956 + 14348907 z. -/
def route189 : Chain :=
  ⟨⟨786615058, 2415919104⟩, 28, [], 28⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 786615058 2415919104 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 42769 (mod 131072): B = 788329234 (mod 2415919104), clock 28, endpoint 14046410 + 43046721 z. -/
def route190 : Chain :=
  ⟨⟨788329234, 2415919104⟩, 28, [], 28⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 788329234 2415919104 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 42873 (mod 131072): B = 790246162 (mod 2415919104), clock 28, endpoint 126725087 + 387420489 z. -/
def route191 : Chain :=
  ⟨⟨790246162, 2415919104⟩, 28, [], 28⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 790246162 2415919104 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 42884 (mod 131072): B = 790448914 (mod 2415919104), clock 28, endpoint 42252536 + 129140163 z. -/
def route192 : Chain :=
  ⟨⟨790448914, 2415919104⟩, 28, [], 28⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 790448914 2415919104 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 43104 (mod 131072): B = 794503954 (mod 2415919104), clock 28, endpoint 42469292 + 129140163 z. -/
def route193 : Chain :=
  ⟨⟨794503954, 2415919104⟩, 28, [], 28⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 794503954 2415919104 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 43497 (mod 131072): B = 801747730 (mod 2415919104), clock 28, endpoint 42856499 + 129140163 z. -/
def route194 : Chain :=
  ⟨⟨801747730, 2415919104⟩, 28, [], 28⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 801747730 2415919104 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 44084 (mod 131072): B = 812567314 (mod 2415919104), clock 28, endpoint 14478284 + 43046721 z. -/
def route195 : Chain :=
  ⟨⟨812567314, 2415919104⟩, 28, [], 28⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 812567314 2415919104 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 44087 (mod 131072): B = 812622610 (mod 2415919104), clock 28, endpoint 4826423 + 14348907 z. -/
def route196 : Chain :=
  ⟨⟨812622610, 2415919104⟩, 28, [], 28⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 812622610 2415919104 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 44325 (mod 131072): B = 817009426 (mod 2415919104), clock 28, endpoint 43672295 + 129140163 z. -/
def route197 : Chain :=
  ⟨⟨817009426, 2415919104⟩, 28, [], 28⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 817009426 2415919104 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 44860 (mod 131072): B = 826870546 (mod 2415919104), clock 28, endpoint 14733137 + 43046721 z. -/
def route198 : Chain :=
  ⟨⟨826870546, 2415919104⟩, 28, [], 28⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 826870546 2415919104 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 45054 (mod 131072): B = 830446354 (mod 2415919104), clock 28, endpoint 1644095 + 4782969 z. -/
def route199 : Chain :=
  ⟨⟨830446354, 2415919104⟩, 28, [], 28⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 830446354 2415919104 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 45097 (mod 131072): B = 831238930 (mod 2415919104), clock 28, endpoint 133298750 + 387420489 z. -/
def route200 : Chain :=
  ⟨⟨831238930, 2415919104⟩, 28, [], 28⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 831238930 2415919104 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 45200 (mod 131072): B = 833137426 (mod 2415919104), clock 28, endpoint 14844800 + 43046721 z. -/
def route201 : Chain :=
  ⟨⟨833137426, 2415919104⟩, 28, [], 28⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 833137426 2415919104 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 45278 (mod 131072): B = 834575122 (mod 2415919104), clock 28, endpoint 4956806 + 14348907 z. -/
def route202 : Chain :=
  ⟨⟨834575122, 2415919104⟩, 28, [], 28⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 834575122 2415919104 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 45550 (mod 131072): B = 839588626 (mod 2415919104), clock 28, endpoint 14959748 + 43046721 z. -/
def route203 : Chain :=
  ⟨⟨839588626, 2415919104⟩, 28, [], 28⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 839588626 2415919104 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 45956 (mod 131072): B = 847072018 (mod 2415919104), clock 28, endpoint 5031029 + 14348907 z. -/
def route204 : Chain :=
  ⟨⟨847072018, 2415919104⟩, 28, [], 28⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 847072018 2415919104 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 46153 (mod 131072): B = 850703122 (mod 2415919104), clock 28, endpoint 136420058 + 387420489 z. -/
def route205 : Chain :=
  ⟨⟨850703122, 2415919104⟩, 28, [], 28⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 850703122 2415919104 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 46161 (mod 131072): B = 850850578 (mod 2415919104), clock 28, endpoint 15160412 + 43046721 z. -/
def route206 : Chain :=
  ⟨⟨850850578, 2415919104⟩, 28, [], 28⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 850850578 2415919104 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 46325 (mod 131072): B = 853873426 (mod 2415919104), clock 28, endpoint 45642818 + 129140163 z. -/
def route207 : Chain :=
  ⟨⟨853873426, 2415919104⟩, 28, [], 28⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 853873426 2415919104 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 46668 (mod 131072): B = 860195602 (mod 2415919104), clock 28, endpoint 137942291 + 387420489 z. -/
def route208 : Chain :=
  ⟨⟨860195602, 2415919104⟩, 28, [], 28⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 860195602 2415919104 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 46732 (mod 131072): B = 861375250 (mod 2415919104), clock 28, endpoint 46043822 + 129140163 z. -/
def route209 : Chain :=
  ⟨⟨861375250, 2415919104⟩, 28, [], 28⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 861375250 2415919104 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 46777 (mod 131072): B = 862204690 (mod 2415919104), clock 28, endpoint 46088156 + 129140163 z. -/
def route210 : Chain :=
  ⟨⟨862204690, 2415919104⟩, 28, [], 28⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 862204690 2415919104 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 46793 (mod 131072): B = 862499602 (mod 2415919104), clock 28, endpoint 138311759 + 387420489 z. -/
def route211 : Chain :=
  ⟨⟨862499602, 2415919104⟩, 28, [], 28⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 862499602 2415919104 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 46897 (mod 131072): B = 864416530 (mod 2415919104), clock 28, endpoint 46206389 + 129140163 z. -/
def route212 : Chain :=
  ⟨⟨864416530, 2415919104⟩, 28, [], 28⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 864416530 2415919104 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 47405 (mod 131072): B = 873779986 (mod 2415919104), clock 28, endpoint 15568967 + 43046721 z. -/
def route213 : Chain :=
  ⟨⟨873779986, 2415919104⟩, 28, [], 28⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 873779986 2415919104 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 47569 (mod 131072): B = 876802834 (mod 2415919104), clock 28, endpoint 46868483 + 129140163 z. -/
def route214 : Chain :=
  ⟨⟨876802834, 2415919104⟩, 28, [], 28⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 876802834 2415919104 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 47990 (mod 131072): B = 884562706 (mod 2415919104), clock 28, endpoint 5253698 + 14348907 z. -/
def route215 : Chain :=
  ⟨⟨884562706, 2415919104⟩, 28, [], 28⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 884562706 2415919104 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 48137 (mod 131072): B = 887272210 (mod 2415919104), clock 28, endpoint 142284332 + 387420489 z. -/
def route216 : Chain :=
  ⟨⟨887272210, 2415919104⟩, 28, [], 28⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 887272210 2415919104 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 48161 (mod 131072): B = 887714578 (mod 2415919104), clock 28, endpoint 5272418 + 14348907 z. -/
def route217 : Chain :=
  ⟨⟨887714578, 2415919104⟩, 28, [], 28⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 887714578 2415919104 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 48207 (mod 131072): B = 888562450 (mod 2415919104), clock 28, endpoint 15832361 + 43046721 z. -/
def route218 : Chain :=
  ⟨⟨888562450, 2415919104⟩, 28, [], 28⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 888562450 2415919104 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 48290 (mod 131072): B = 890092306 (mod 2415919104), clock 28, endpoint 15859619 + 43046721 z. -/
def route219 : Chain :=
  ⟨⟨890092306, 2415919104⟩, 28, [], 28⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 890092306 2415919104 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 48399 (mod 131072): B = 892101394 (mod 2415919104), clock 28, endpoint 5298473 + 14348907 z. -/
def route220 : Chain :=
  ⟨⟨892101394, 2415919104⟩, 28, [], 28⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 892101394 2415919104 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 48680 (mod 131072): B = 897280786 (mod 2415919104), clock 28, endpoint 47963108 + 129140163 z. -/
def route221 : Chain :=
  ⟨⟨897280786, 2415919104⟩, 28, [], 28⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 897280786 2415919104 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 48806 (mod 131072): B = 899603218 (mod 2415919104), clock 28, endpoint 48087251 + 129140163 z. -/
def route222 : Chain :=
  ⟨⟨899603218, 2415919104⟩, 28, [], 28⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 899603218 2415919104 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 48987 (mod 131072): B = 902939410 (mod 2415919104), clock 28, endpoint 16088528 + 43046721 z. -/
def route223 : Chain :=
  ⟨⟨902939410, 2415919104⟩, 28, [], 28⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 902939410 2415919104 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 49022 (mod 131072): B = 903584530 (mod 2415919104), clock 28, endpoint 5366675 + 14348907 z. -/
def route224 : Chain :=
  ⟨⟨903584530, 2415919104⟩, 28, [], 28⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 903584530 2415919104 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 49389 (mod 131072): B = 910349074 (mod 2415919104), clock 28, endpoint 48661661 + 129140163 z. -/
def route225 : Chain :=
  ⟨⟨910349074, 2415919104⟩, 28, [], 28⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 910349074 2415919104 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 49804 (mod 131072): B = 917998354 (mod 2415919104), clock 28, endpoint 5452283 + 14348907 z. -/
def route226 : Chain :=
  ⟨⟨917998354, 2415919104⟩, 28, [], 28⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 917998354 2415919104 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 49914 (mod 131072): B = 920025874 (mod 2415919104), clock 28, endpoint 5464325 + 14348907 z. -/
def route227 : Chain :=
  ⟨⟨920025874, 2415919104⟩, 28, [], 28⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 920025874 2415919104 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 49969 (mod 131072): B = 921039634 (mod 2415919104), clock 28, endpoint 5470346 + 14348907 z. -/
def route228 : Chain :=
  ⟨⟨921039634, 2415919104⟩, 28, [], 28⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 921039634 2415919104 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 50062 (mod 131072): B = 922753810 (mod 2415919104), clock 28, endpoint 16441580 + 43046721 z. -/
def route229 : Chain :=
  ⟨⟨922753810, 2415919104⟩, 28, [], 28⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 922753810 2415919104 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 50402 (mod 131072): B = 929020690 (mod 2415919104), clock 28, endpoint 16553243 + 43046721 z. -/
def route230 : Chain :=
  ⟨⟨929020690, 2415919104⟩, 28, [], 28⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 929020690 2415919104 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 50632 (mod 131072): B = 933260050 (mod 2415919104), clock 28, endpoint 16628780 + 43046721 z. -/
def route231 : Chain :=
  ⟨⟨933260050, 2415919104⟩, 28, [], 28⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 933260050 2415919104 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 50680 (mod 131072): B = 934144786 (mod 2415919104), clock 28, endpoint 49933631 + 129140163 z. -/
def route232 : Chain :=
  ⟨⟨934144786, 2415919104⟩, 28, [], 28⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 934144786 2415919104 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 51255 (mod 131072): B = 944743186 (mod 2415919104), clock 28, endpoint 16833386 + 43046721 z. -/
def route233 : Chain :=
  ⟨⟨944743186, 2415919104⟩, 28, [], 28⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 944743186 2415919104 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 51363 (mod 131072): B = 946733842 (mod 2415919104), clock 28, endpoint 16868855 + 43046721 z. -/
def route234 : Chain :=
  ⟨⟨946733842, 2415919104⟩, 28, [], 28⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 946733842 2415919104 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 51475 (mod 131072): B = 948798226 (mod 2415919104), clock 28, endpoint 16905638 + 43046721 z. -/
def route235 : Chain :=
  ⟨⟨948798226, 2415919104⟩, 28, [], 28⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 948798226 2415919104 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 51701 (mod 131072): B = 952963858 (mod 2415919104), clock 28, endpoint 16979861 + 43046721 z. -/
def route236 : Chain :=
  ⟨⟨952963858, 2415919104⟩, 28, [], 28⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 952963858 2415919104 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 51734 (mod 131072): B = 953572114 (mod 2415919104), clock 28, endpoint 5663567 + 14348907 z. -/
def route237 : Chain :=
  ⟨⟨953572114, 2415919104⟩, 28, [], 28⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 953572114 2415919104 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 51838 (mod 131072): B = 955489042 (mod 2415919104), clock 28, endpoint 5674952 + 14348907 z. -/
def route238 : Chain :=
  ⟨⟨955489042, 2415919104⟩, 28, [], 28⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 955489042 2415919104 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 51960 (mod 131072): B = 957737746 (mod 2415919104), clock 28, endpoint 51194765 + 129140163 z. -/
def route239 : Chain :=
  ⟨⟨957737746, 2415919104⟩, 28, [], 28⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 957737746 2415919104 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 52321 (mod 131072): B = 964391698 (mod 2415919104), clock 28, endpoint 51550445 + 129140163 z. -/
def route240 : Chain :=
  ⟨⟨964391698, 2415919104⟩, 28, [], 28⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 964391698 2415919104 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 52385 (mod 131072): B = 965571346 (mod 2415919104), clock 28, endpoint 17204501 + 43046721 z. -/
def route241 : Chain :=
  ⟨⟨965571346, 2415919104⟩, 28, [], 28⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 965571346 2415919104 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 52461 (mod 131072): B = 966972178 (mod 2415919104), clock 28, endpoint 5743154 + 14348907 z. -/
def route242 : Chain :=
  ⟨⟨966972178, 2415919104⟩, 28, [], 28⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 966972178 2415919104 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 52561 (mod 131072): B = 968815378 (mod 2415919104), clock 28, endpoint 155360720 + 387420489 z. -/
def route243 : Chain :=
  ⟨⟨968815378, 2415919104⟩, 28, [], 28⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 968815378 2415919104 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 52664 (mod 131072): B = 970713874 (mod 2415919104), clock 28, endpoint 17296130 + 43046721 z. -/
def route244 : Chain :=
  ⟨⟨970713874, 2415919104⟩, 28, [], 28⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 970713874 2415919104 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 52764 (mod 131072): B = 972557074 (mod 2415919104), clock 28, endpoint 51986915 + 129140163 z. -/
def route245 : Chain :=
  ⟨⟨972557074, 2415919104⟩, 28, [], 28⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 972557074 2415919104 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 52852 (mod 131072): B = 974179090 (mod 2415919104), clock 28, endpoint 5785958 + 14348907 z. -/
def route246 : Chain :=
  ⟨⟨974179090, 2415919104⟩, 28, [], 28⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 974179090 2415919104 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 52980 (mod 131072): B = 976538386 (mod 2415919104), clock 28, endpoint 5799971 + 14348907 z. -/
def route247 : Chain :=
  ⟨⟨976538386, 2415919104⟩, 28, [], 28⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 976538386 2415919104 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 53124 (mod 131072): B = 979192594 (mod 2415919104), clock 28, endpoint 17447204 + 43046721 z. -/
def route248 : Chain :=
  ⟨⟨979192594, 2415919104⟩, 28, [], 28⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 979192594 2415919104 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 53541 (mod 131072): B = 986878738 (mod 2415919104), clock 28, endpoint 158257388 + 387420489 z. -/
def route249 : Chain :=
  ⟨⟨986878738, 2415919104⟩, 28, [], 28⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 986878738 2415919104 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 53617 (mod 131072): B = 988279570 (mod 2415919104), clock 28, endpoint 158482028 + 387420489 z. -/
def route250 : Chain :=
  ⟨⟨988279570, 2415919104⟩, 28, [], 28⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 988279570 2415919104 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 53641 (mod 131072): B = 988721938 (mod 2415919104), clock 28, endpoint 158552966 + 387420489 z. -/
def route251 : Chain :=
  ⟨⟨988721938, 2415919104⟩, 28, [], 28⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 988721938 2415919104 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 53825 (mod 131072): B = 992113426 (mod 2415919104), clock 28, endpoint 53032277 + 129140163 z. -/
def route252 : Chain :=
  ⟨⟨992113426, 2415919104⟩, 28, [], 28⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 992113426 2415919104 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 54129 (mod 131072): B = 997716754 (mod 2415919104), clock 28, endpoint 53331797 + 129140163 z. -/
def route253 : Chain :=
  ⟨⟨997716754, 2415919104⟩, 28, [], 28⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 997716754 2415919104 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 54364 (mod 131072): B = 1002048274 (mod 2415919104), clock 28, endpoint 17854445 + 43046721 z. -/
def route254 : Chain :=
  ⟨⟨1002048274, 2415919104⟩, 28, [], 28⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1002048274 2415919104 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 54417 (mod 131072): B = 1003025170 (mod 2415919104), clock 28, endpoint 17871851 + 43046721 z. -/
def route255 : Chain :=
  ⟨⟨1003025170, 2415919104⟩, 28, [], 28⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1003025170 2415919104 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 54465 (mod 131072): B = 1003909906 (mod 2415919104), clock 28, endpoint 482965598 + 1162261467 z. -/
def route256 : Chain :=
  ⟨⟨1003909906, 2415919104⟩, 28, [], 28⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1003909906 2415919104 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 54864 (mod 131072): B = 1011264274 (mod 2415919104), clock 28, endpoint 54055964 + 129140163 z. -/
def route257 : Chain :=
  ⟨⟨1011264274, 2415919104⟩, 28, [], 28⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1011264274 2415919104 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 55060 (mod 131072): B = 1014876946 (mod 2415919104), clock 28, endpoint 18083027 + 43046721 z. -/
def route258 : Chain :=
  ⟨⟨1014876946, 2415919104⟩, 28, [], 28⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1014876946 2415919104 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 55095 (mod 131072): B = 1015522066 (mod 2415919104), clock 28, endpoint 18094520 + 43046721 z. -/
def route259 : Chain :=
  ⟨⟨1015522066, 2415919104⟩, 28, [], 28⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1015522066 2415919104 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 55369 (mod 131072): B = 1020572434 (mod 2415919104), clock 28, endpoint 490981682 + 1162261467 z. -/
def route260 : Chain :=
  ⟨⟨1020572434, 2415919104⟩, 28, [], 28⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1020572434 2415919104 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 55796 (mod 131072): B = 1028442898 (mod 2415919104), clock 28, endpoint 6108248 + 14348907 z. -/
def route261 : Chain :=
  ⟨⟨1028442898, 2415919104⟩, 28, [], 28⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1028442898 2415919104 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 55944 (mod 131072): B = 1031170834 (mod 2415919104), clock 28, endpoint 18373349 + 43046721 z. -/
def route262 : Chain :=
  ⟨⟨1031170834, 2415919104⟩, 28, [], 28⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1031170834 2415919104 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 56044 (mod 131072): B = 1033014034 (mod 2415919104), clock 28, endpoint 55218572 + 129140163 z. -/
def route263 : Chain :=
  ⟨⟨1033014034, 2415919104⟩, 28, [], 28⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1033014034 2415919104 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 56260 (mod 131072): B = 1036995346 (mod 2415919104), clock 28, endpoint 6159044 + 14348907 z. -/
def route264 : Chain :=
  ⟨⟨1036995346, 2415919104⟩, 28, [], 28⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1036995346 2415919104 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 56313 (mod 131072): B = 1037972242 (mod 2415919104), clock 28, endpoint 55483607 + 129140163 z. -/
def route265 : Chain :=
  ⟨⟨1037972242, 2415919104⟩, 28, [], 28⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1037972242 2415919104 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 56451 (mod 131072): B = 1040515858 (mod 2415919104), clock 28, endpoint 18539858 + 43046721 z. -/
def route266 : Chain :=
  ⟨⟨1040515858, 2415919104⟩, 28, [], 28⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1040515858 2415919104 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 56577 (mod 131072): B = 1042838290 (mod 2415919104), clock 28, endpoint 55743716 + 129140163 z. -/
def route267 : Chain :=
  ⟨⟨1042838290, 2415919104⟩, 28, [], 28⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1042838290 2415919104 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 56673 (mod 131072): B = 1044607762 (mod 2415919104), clock 28, endpoint 167514905 + 387420489 z. -/
def route268 : Chain :=
  ⟨⟨1044607762, 2415919104⟩, 28, [], 28⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1044607762 2415919104 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 56792 (mod 131072): B = 1046801170 (mod 2415919104), clock 28, endpoint 55955549 + 129140163 z. -/
def route269 : Chain :=
  ⟨⟨1046801170, 2415919104⟩, 28, [], 28⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1046801170 2415919104 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 57137 (mod 131072): B = 1053160210 (mod 2415919104), clock 28, endpoint 18765155 + 43046721 z. -/
def route270 : Chain :=
  ⟨⟨1053160210, 2415919104⟩, 28, [], 28⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1053160210 2415919104 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 57289 (mod 131072): B = 1055961874 (mod 2415919104), clock 28, endpoint 169335665 + 387420489 z. -/
def route271 : Chain :=
  ⟨⟨1055961874, 2415919104⟩, 28, [], 28⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1055961874 2415919104 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 57644 (mod 131072): B = 1062505234 (mod 2415919104), clock 28, endpoint 18931664 + 43046721 z. -/
def route272 : Chain :=
  ⟨⟨1062505234, 2415919104⟩, 28, [], 28⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1062505234 2415919104 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 57697 (mod 131072): B = 1063482130 (mod 2415919104), clock 28, endpoint 18949070 + 43046721 z. -/
def route273 : Chain :=
  ⟨⟨1063482130, 2415919104⟩, 28, [], 28⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1063482130 2415919104 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 57745 (mod 131072): B = 1064366866 (mod 2415919104), clock 28, endpoint 512050511 + 1162261467 z. -/
def route274 : Chain :=
  ⟨⟨1064366866, 2415919104⟩, 28, [], 28⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1064366866 2415919104 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 58606 (mod 131072): B = 1080236818 (mod 2415919104), clock 28, endpoint 57742814 + 129140163 z. -/
def route275 : Chain :=
  ⟨⟨1080236818, 2415919104⟩, 28, [], 28⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1080236818 2415919104 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 58701 (mod 131072): B = 1081987858 (mod 2415919104), clock 28, endpoint 57836411 + 129140163 z. -/
def route276 : Chain :=
  ⟨⟨1081987858, 2415919104⟩, 28, [], 28⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1081987858 2415919104 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 59076 (mod 131072): B = 1088899858 (mod 2415919104), clock 28, endpoint 6467321 + 14348907 z. -/
def route277 : Chain :=
  ⟨⟨1088899858, 2415919104⟩, 28, [], 28⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1088899858 2415919104 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 59864 (mod 131072): B = 1103424274 (mod 2415919104), clock 28, endpoint 6553586 + 14348907 z. -/
def route278 : Chain :=
  ⟨⟨1103424274, 2415919104⟩, 28, [], 28⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1103424274 2415919104 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 60108 (mod 131072): B = 1107921682 (mod 2415919104), clock 28, endpoint 6580298 + 14348907 z. -/
def route279 : Chain :=
  ⟨⟨1107921682, 2415919104⟩, 28, [], 28⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1107921682 2415919104 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 60240 (mod 131072): B = 1110354706 (mod 2415919104), clock 28, endpoint 19784243 + 43046721 z. -/
def route280 : Chain :=
  ⟨⟨1110354706, 2415919104⟩, 28, [], 28⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1110354706 2415919104 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 60301 (mod 131072): B = 1111479058 (mod 2415919104), clock 28, endpoint 19804277 + 43046721 z. -/
def route281 : Chain :=
  ⟨⟨1111479058, 2415919104⟩, 28, [], 28⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1111479058 2415919104 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 60432 (mod 131072): B = 1113893650 (mod 2415919104), clock 28, endpoint 6615767 + 14348907 z. -/
def route282 : Chain :=
  ⟨⟨1113893650, 2415919104⟩, 28, [], 28⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1113893650 2415919104 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 60668 (mod 131072): B = 1118243602 (mod 2415919104), clock 28, endpoint 59774420 + 129140163 z. -/
def route283 : Chain :=
  ⟨⟨1118243602, 2415919104⟩, 28, [], 28⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1118243602 2415919104 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 60806 (mod 131072): B = 1120787218 (mod 2415919104), clock 28, endpoint 19970129 + 43046721 z. -/
def route284 : Chain :=
  ⟨⟨1120787218, 2415919104⟩, 28, [], 28⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1120787218 2415919104 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 60977 (mod 131072): B = 1123939090 (mod 2415919104), clock 28, endpoint 20026289 + 43046721 z. -/
def route285 : Chain :=
  ⟨⟨1123939090, 2415919104⟩, 28, [], 28⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1123939090 2415919104 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 61110 (mod 131072): B = 1126390546 (mod 2415919104), clock 28, endpoint 6689990 + 14348907 z. -/
def route286 : Chain :=
  ⟨⟨1126390546, 2415919104⟩, 28, [], 28⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1126390546 2415919104 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 61150 (mod 131072): B = 1127127826 (mod 2415919104), clock 28, endpoint 20083106 + 43046721 z. -/
def route287 : Chain :=
  ⟨⟨1127127826, 2415919104⟩, 28, [], 28⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1127127826 2415919104 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 61289 (mod 131072): B = 1129689874 (mod 2415919104), clock 28, endpoint 60386267 + 129140163 z. -/
def route288 : Chain :=
  ⟨⟨1129689874, 2415919104⟩, 28, [], 28⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1129689874 2415919104 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 61620 (mod 131072): B = 1135790866 (mod 2415919104), clock 28, endpoint 20237465 + 43046721 z. -/
def route289 : Chain :=
  ⟨⟨1135790866, 2415919104⟩, 28, [], 28⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1135790866 2415919104 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 61678 (mod 131072): B = 1136859922 (mod 2415919104), clock 28, endpoint 6752171 + 14348907 z. -/
def route290 : Chain :=
  ⟨⟨1136859922, 2415919104⟩, 28, [], 28⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1136859922 2415919104 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 61932 (mod 131072): B = 1141541650 (mod 2415919104), clock 28, endpoint 183059372 + 387420489 z. -/
def route291 : Chain :=
  ⟨⟨1141541650, 2415919104⟩, 28, [], 28⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1141541650 2415919104 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 62050 (mod 131072): B = 1143716626 (mod 2415919104), clock 28, endpoint 20378684 + 43046721 z. -/
def route292 : Chain :=
  ⟨⟨1143716626, 2415919104⟩, 28, [], 28⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1143716626 2415919104 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 62225 (mod 131072): B = 1146942226 (mod 2415919104), clock 28, endpoint 20436158 + 43046721 z. -/
def route293 : Chain :=
  ⟨⟨1146942226, 2415919104⟩, 28, [], 28⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1146942226 2415919104 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 62780 (mod 131072): B = 1157171986 (mod 2415919104), clock 28, endpoint 61855292 + 129140163 z. -/
def route294 : Chain :=
  ⟨⟨1157171986, 2415919104⟩, 28, [], 28⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1157171986 2415919104 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 62956 (mod 131072): B = 1160416018 (mod 2415919104), clock 28, endpoint 20676233 + 43046721 z. -/
def route295 : Chain :=
  ⟨⟨1160416018, 2415919104⟩, 28, [], 28⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1160416018 2415919104 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 63299 (mod 131072): B = 1166738194 (mod 2415919104), clock 28, endpoint 62366642 + 129140163 z. -/
def route296 : Chain :=
  ⟨⟨1166738194, 2415919104⟩, 28, [], 28⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1166738194 2415919104 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 63740 (mod 131072): B = 1174866706 (mod 2415919104), clock 28, endpoint 188403428 + 387420489 z. -/
def route297 : Chain :=
  ⟨⟨1174866706, 2415919104⟩, 28, [], 28⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1174866706 2415919104 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 63945 (mod 131072): B = 1178645266 (mod 2415919104), clock 28, endpoint 189009362 + 387420489 z. -/
def route298 : Chain :=
  ⟨⟨1178645266, 2415919104⟩, 28, [], 28⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1178645266 2415919104 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 64090 (mod 131072): B = 1181317906 (mod 2415919104), clock 28, endpoint 21048662 + 43046721 z. -/
def route299 : Chain :=
  ⟨⟨1181317906, 2415919104⟩, 28, [], 28⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1181317906 2415919104 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 64265 (mod 131072): B = 1184543506 (mod 2415919104), clock 28, endpoint 569865638 + 1162261467 z. -/
def route300 : Chain :=
  ⟨⟨1184543506, 2415919104⟩, 28, [], 28⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1184543506 2415919104 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 64276 (mod 131072): B = 1184746258 (mod 2415919104), clock 28, endpoint 2345528 + 4782969 z. -/
def route301 : Chain :=
  ⟨⟨1184746258, 2415919104⟩, 28, [], 28⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1184746258 2415919104 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 64533 (mod 131072): B = 1189483282 (mod 2415919104), clock 28, endpoint 63582455 + 129140163 z. -/
def route302 : Chain :=
  ⟨⟨1189483282, 2415919104⟩, 28, [], 28⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1189483282 2415919104 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 64592 (mod 131072): B = 1190570770 (mod 2415919104), clock 28, endpoint 63640586 + 129140163 z. -/
def route303 : Chain :=
  ⟨⟨1190570770, 2415919104⟩, 28, [], 28⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1190570770 2415919104 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 64878 (mod 131072): B = 1195842322 (mod 2415919104), clock 28, endpoint 21307457 + 43046721 z. -/
def route304 : Chain :=
  ⟨⟨1195842322, 2415919104⟩, 28, [], 28⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1195842322 2415919104 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 65212 (mod 131072): B = 1201998610 (mod 2415919104), clock 28, endpoint 192754343 + 387420489 z. -/
def route305 : Chain :=
  ⟨⟨1201998610, 2415919104⟩, 28, [], 28⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1201998610 2415919104 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 65361 (mod 131072): B = 1204744978 (mod 2415919104), clock 28, endpoint 64398251 + 129140163 z. -/
def route306 : Chain :=
  ⟨⟨1204744978, 2415919104⟩, 28, [], 28⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1204744978 2415919104 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 66100 (mod 131072): B = 1218366226 (mod 2415919104), clock 28, endpoint 7236263 + 14348907 z. -/
def route307 : Chain :=
  ⟨⟨1218366226, 2415919104⟩, 28, [], 28⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1218366226 2415919104 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 66177 (mod 131072): B = 1219785490 (mod 2415919104), clock 28, endpoint 21734075 + 43046721 z. -/
def route308 : Chain :=
  ⟨⟨1219785490, 2415919104⟩, 28, [], 28⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1219785490 2415919104 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 66236 (mod 131072): B = 1220872978 (mod 2415919104), clock 28, endpoint 21753452 + 43046721 z. -/
def route309 : Chain :=
  ⟨⟨1220872978, 2415919104⟩, 28, [], 28⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1220872978 2415919104 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 66517 (mod 131072): B = 1226052370 (mod 2415919104), clock 28, endpoint 21845738 + 43046721 z. -/
def route310 : Chain :=
  ⟨⟨1226052370, 2415919104⟩, 28, [], 28⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1226052370 2415919104 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 66558 (mod 131072): B = 1226808082 (mod 2415919104), clock 28, endpoint 7286402 + 14348907 z. -/
def route311 : Chain :=
  ⟨⟨1226808082, 2415919104⟩, 28, [], 28⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1226808082 2415919104 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 66934 (mod 131072): B = 1233738514 (mod 2415919104), clock 28, endpoint 21982691 + 43046721 z. -/
def route312 : Chain :=
  ⟨⟨1233738514, 2415919104⟩, 28, [], 28⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1233738514 2415919104 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 67032 (mod 131072): B = 1235544850 (mod 2415919104), clock 28, endpoint 22014875 + 43046721 z. -/
def route313 : Chain :=
  ⟨⟨1235544850, 2415919104⟩, 28, [], 28⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1235544850 2415919104 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 67535 (mod 131072): B = 1244816146 (mod 2415919104), clock 28, endpoint 22180070 + 43046721 z. -/
def route314 : Chain :=
  ⟨⟨1244816146, 2415919104⟩, 28, [], 28⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1244816146 2415919104 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 68443 (mod 131072): B = 1261552402 (mod 2415919104), clock 28, endpoint 22478276 + 43046721 z. -/
def route315 : Chain :=
  ⟨⟨1261552402, 2415919104⟩, 28, [], 28⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1261552402 2415919104 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 68472 (mod 131072): B = 1262086930 (mod 2415919104), clock 28, endpoint 67463399 + 129140163 z. -/
def route316 : Chain :=
  ⟨⟨1262086930, 2415919104⟩, 28, [], 28⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1262086930 2415919104 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 68496 (mod 131072): B = 1262529298 (mod 2415919104), clock 28, endpoint 22495682 + 43046721 z. -/
def route317 : Chain :=
  ⟨⟨1262529298, 2415919104⟩, 28, [], 28⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1262529298 2415919104 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 68545 (mod 131072): B = 1263432466 (mod 2415919104), clock 28, endpoint 202605968 + 387420489 z. -/
def route318 : Chain :=
  ⟨⟨1263432466, 2415919104⟩, 28, [], 28⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1263432466 2415919104 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 68550 (mod 131072): B = 1263524626 (mod 2415919104), clock 28, endpoint 67540250 + 129140163 z. -/
def route319 : Chain :=
  ⟨⟨1263524626, 2415919104⟩, 28, [], 28⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1263524626 2415919104 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 69252 (mod 131072): B = 1276463890 (mod 2415919104), clock 28, endpoint 7581323 + 14348907 z. -/
def route320 : Chain :=
  ⟨⟨1276463890, 2415919104⟩, 28, [], 28⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1276463890 2415919104 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 69395 (mod 131072): B = 1279099666 (mod 2415919104), clock 28, endpoint 68372795 + 129140163 z. -/
def route321 : Chain :=
  ⟨⟨1279099666, 2415919104⟩, 28, [], 28⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1279099666 2415919104 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 69518 (mod 131072): B = 1281366802 (mod 2415919104), clock 28, endpoint 22831328 + 43046721 z. -/
def route322 : Chain :=
  ⟨⟨1281366802, 2415919104⟩, 28, [], 28⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1281366802 2415919104 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 69564 (mod 131072): B = 1282214674 (mod 2415919104), clock 28, endpoint 616853738 + 1162261467 z. -/
def route323 : Chain :=
  ⟨⟨1282214674, 2415919104⟩, 28, [], 28⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1282214674 2415919104 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 69641 (mod 131072): B = 1283633938 (mod 2415919104), clock 28, endpoint 205845506 + 387420489 z. -/
def route324 : Chain :=
  ⟨⟨1283633938, 2415919104⟩, 28, [], 28⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1283633938 2415919104 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 69909 (mod 131072): B = 1288573714 (mod 2415919104), clock 28, endpoint 22959740 + 43046721 z. -/
def route325 : Chain :=
  ⟨⟨1288573714, 2415919104⟩, 28, [], 28⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1288573714 2415919104 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 70129 (mod 131072): B = 1292628754 (mod 2415919104), clock 28, endpoint 207287930 + 387420489 z. -/
def route326 : Chain :=
  ⟨⟨1292628754, 2415919104⟩, 28, [], 28⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1292628754 2415919104 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 70375 (mod 131072): B = 1297163026 (mod 2415919104), clock 28, endpoint 69338351 + 129140163 z. -/
def route327 : Chain :=
  ⟨⟨1297163026, 2415919104⟩, 28, [], 28⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1297163026 2415919104 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 70416 (mod 131072): B = 1297918738 (mod 2415919104), clock 28, endpoint 208136243 + 387420489 z. -/
def route328 : Chain :=
  ⟨⟨1297918738, 2415919104⟩, 28, [], 28⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1297918738 2415919104 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 70696 (mod 131072): B = 1303079698 (mod 2415919104), clock 28, endpoint 69654620 + 129140163 z. -/
def route329 : Chain :=
  ⟨⟨1303079698, 2415919104⟩, 28, [], 28⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1303079698 2415919104 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 70701 (mod 131072): B = 1303171858 (mod 2415919104), clock 28, endpoint 23219849 + 43046721 z. -/
def route330 : Chain :=
  ⟨⟨1303171858, 2415919104⟩, 28, [], 28⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1303171858 2415919104 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 70793 (mod 131072): B = 1304867602 (mod 2415919104), clock 28, endpoint 209250569 + 387420489 z. -/
def route331 : Chain :=
  ⟨⟨1304867602, 2415919104⟩, 28, [], 28⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1304867602 2415919104 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 70836 (mod 131072): B = 1305660178 (mod 2415919104), clock 28, endpoint 2584910 + 4782969 z. -/
def route332 : Chain :=
  ⟨⟨1305660178, 2415919104⟩, 28, [], 28⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1305660178 2415919104 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 70870 (mod 131072): B = 1306286866 (mod 2415919104), clock 28, endpoint 23275352 + 43046721 z. -/
def route333 : Chain :=
  ⟨⟨1306286866, 2415919104⟩, 28, [], 28⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1306286866 2415919104 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 70888 (mod 131072): B = 1306618642 (mod 2415919104), clock 28, endpoint 209531369 + 387420489 z. -/
def route334 : Chain :=
  ⟨⟨1306618642, 2415919104⟩, 28, [], 28⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1306618642 2415919104 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 70920 (mod 131072): B = 1307208466 (mod 2415919104), clock 28, endpoint 628877864 + 1162261467 z. -/
def route335 : Chain :=
  ⟨⟨1307208466, 2415919104⟩, 28, [], 28⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1307208466 2415919104 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 71204 (mod 131072): B = 1312443154 (mod 2415919104), clock 28, endpoint 1894188584 + 3486784401 z. -/
def route336 : Chain :=
  ⟨⟨1312443154, 2415919104⟩, 28, [], 28⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1312443154 2415919104 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 71241 (mod 131072): B = 1313125138 (mod 2415919104), clock 28, endpoint 70191587 + 129140163 z. -/
def route337 : Chain :=
  ⟨⟨1313125138, 2415919104⟩, 28, [], 28⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1313125138 2415919104 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 71668 (mod 131072): B = 1320995602 (mod 2415919104), clock 28, endpoint 23537432 + 43046721 z. -/
def route338 : Chain :=
  ⟨⟨1320995602, 2415919104⟩, 28, [], 28⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1320995602 2415919104 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 71673 (mod 131072): B = 1321087762 (mod 2415919104), clock 28, endpoint 211851659 + 387420489 z. -/
def route339 : Chain :=
  ⟨⟨1321087762, 2415919104⟩, 28, [], 28⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1321087762 2415919104 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 71776 (mod 131072): B = 1322986258 (mod 2415919104), clock 28, endpoint 23572901 + 43046721 z. -/
def route340 : Chain :=
  ⟨⟨1322986258, 2415919104⟩, 28, [], 28⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1322986258 2415919104 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 72196 (mod 131072): B = 1330727698 (mod 2415919104), clock 28, endpoint 7903613 + 14348907 z. -/
def route341 : Chain :=
  ⟨⟨1330727698, 2415919104⟩, 28, [], 28⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1330727698 2415919104 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 72316 (mod 131072): B = 1332939538 (mod 2415919104), clock 28, endpoint 71250743 + 129140163 z. -/
def route342 : Chain :=
  ⟨⟨1332939538, 2415919104⟩, 28, [], 28⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1332939538 2415919104 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 72508 (mod 131072): B = 1336478482 (mod 2415919104), clock 28, endpoint 71439914 + 129140163 z. -/
def route343 : Chain :=
  ⟨⟨1336478482, 2415919104⟩, 28, [], 28⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1336478482 2415919104 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 72732 (mod 131072): B = 1340607250 (mod 2415919104), clock 28, endpoint 71660612 + 129140163 z. -/
def route344 : Chain :=
  ⟨⟨1340607250, 2415919104⟩, 28, [], 28⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1340607250 2415919104 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 73032 (mod 131072): B = 1346136850 (mod 2415919104), clock 28, endpoint 71956190 + 129140163 z. -/
def route345 : Chain :=
  ⟨⟨1346136850, 2415919104⟩, 28, [], 28⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1346136850 2415919104 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 73093 (mod 131072): B = 1347261202 (mod 2415919104), clock 28, endpoint 216048872 + 387420489 z. -/
def route346 : Chain :=
  ⟨⟨1347261202, 2415919104⟩, 28, [], 28⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1347261202 2415919104 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 73409 (mod 131072): B = 1353085714 (mod 2415919104), clock 28, endpoint 216982901 + 387420489 z. -/
def route347 : Chain :=
  ⟨⟨1353085714, 2415919104⟩, 28, [], 28⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1353085714 2415919104 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 73655 (mod 131072): B = 1357619986 (mod 2415919104), clock 28, endpoint 72570008 + 129140163 z. -/
def route348 : Chain :=
  ⟨⟨1357619986, 2415919104⟩, 28, [], 28⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1357619986 2415919104 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 73864 (mod 131072): B = 1361472274 (mod 2415919104), clock 28, endpoint 72775928 + 129140163 z. -/
def route349 : Chain :=
  ⟨⟨1361472274, 2415919104⟩, 28, [], 28⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1361472274 2415919104 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 73976 (mod 131072): B = 1363536658 (mod 2415919104), clock 28, endpoint 72886277 + 129140163 z. -/
def route350 : Chain :=
  ⟨⟨1363536658, 2415919104⟩, 28, [], 28⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1363536658 2415919104 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 74433 (mod 131072): B = 1371960082 (mod 2415919104), clock 28, endpoint 24445514 + 43046721 z. -/
def route351 : Chain :=
  ⟨⟨1371960082, 2415919104⟩, 28, [], 28⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1371960082 2415919104 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 74948 (mod 131072): B = 1381452562 (mod 2415919104), clock 28, endpoint 24614651 + 43046721 z. -/
def route352 : Chain :=
  ⟨⟨1381452562, 2415919104⟩, 28, [], 28⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1381452562 2415919104 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 75180 (mod 131072): B = 1385728786 (mod 2415919104), clock 28, endpoint 24690845 + 43046721 z. -/
def route353 : Chain :=
  ⟨⟨1385728786, 2415919104⟩, 28, [], 28⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1385728786 2415919104 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 75400 (mod 131072): B = 1389783826 (mod 2415919104), clock 28, endpoint 24763097 + 43046721 z. -/
def route354 : Chain :=
  ⟨⟨1389783826, 2415919104⟩, 28, [], 28⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1389783826 2415919104 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 75563 (mod 131072): B = 1392788242 (mod 2415919104), clock 28, endpoint 24816629 + 43046721 z. -/
def route355 : Chain :=
  ⟨⟨1392788242, 2415919104⟩, 28, [], 28⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1392788242 2415919104 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 75729 (mod 131072): B = 1395847954 (mod 2415919104), clock 28, endpoint 74613440 + 129140163 z. -/
def route356 : Chain :=
  ⟨⟨1395847954, 2415919104⟩, 28, [], 28⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1395847954 2415919104 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 75734 (mod 131072): B = 1395940114 (mod 2415919104), clock 28, endpoint 24872789 + 43046721 z. -/
def route357 : Chain :=
  ⟨⟨1395940114, 2415919104⟩, 28, [], 28⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1395940114 2415919104 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 76009 (mod 131072): B = 1401008914 (mod 2415919104), clock 28, endpoint 224667938 + 387420489 z. -/
def route358 : Chain :=
  ⟨⟨1401008914, 2415919104⟩, 28, [], 28⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1401008914 2415919104 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 76012 (mod 131072): B = 1401064210 (mod 2415919104), clock 28, endpoint 74892269 + 129140163 z. -/
def route359 : Chain :=
  ⟨⟨1401064210, 2415919104⟩, 28, [], 28⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1401064210 2415919104 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 76150 (mod 131072): B = 1403607826 (mod 2415919104), clock 28, endpoint 2778824 + 4782969 z. -/
def route360 : Chain :=
  ⟨⟨1403607826, 2415919104⟩, 28, [], 28⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1403607826 2415919104 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 76181 (mod 131072): B = 1404179218 (mod 2415919104), clock 28, endpoint 75058778 + 129140163 z. -/
def route361 : Chain :=
  ⟨⟨1404179218, 2415919104⟩, 28, [], 28⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1404179218 2415919104 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 76217 (mod 131072): B = 1404842770 (mod 2415919104), clock 28, endpoint 75094247 + 129140163 z. -/
def route362 : Chain :=
  ⟨⟨1404842770, 2415919104⟩, 28, [], 28⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1404842770 2415919104 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 76689 (mod 131072): B = 1413542674 (mod 2415919104), clock 28, endpoint 226677872 + 387420489 z. -/
def route363 : Chain :=
  ⟨⟨1413542674, 2415919104⟩, 28, [], 28⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1413542674 2415919104 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 76826 (mod 131072): B = 1416067858 (mod 2415919104), clock 28, endpoint 8410475 + 14348907 z. -/
def route364 : Chain :=
  ⟨⟨1416067858, 2415919104⟩, 28, [], 28⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1416067858 2415919104 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 76982 (mod 131072): B = 1418943250 (mod 2415919104), clock 28, endpoint 25282658 + 43046721 z. -/
def route365 : Chain :=
  ⟨⟨1418943250, 2415919104⟩, 28, [], 28⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1418943250 2415919104 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 77009 (mod 131072): B = 1419440914 (mod 2415919104), clock 28, endpoint 75874574 + 129140163 z. -/
def route366 : Chain :=
  ⟨⟨1419440914, 2415919104⟩, 28, [], 28⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1419440914 2415919104 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 77089 (mod 131072): B = 1420915474 (mod 2415919104), clock 28, endpoint 75953396 + 129140163 z. -/
def route367 : Chain :=
  ⟨⟨1420915474, 2415919104⟩, 28, [], 28⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1420915474 2415919104 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 77193 (mod 131072): B = 1422832402 (mod 2415919104), clock 28, endpoint 228167585 + 387420489 z. -/
def route368 : Chain :=
  ⟨⟨1422832402, 2415919104⟩, 28, [], 28⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1422832402 2415919104 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 77713 (mod 131072): B = 1432417042 (mod 2415919104), clock 28, endpoint 25522733 + 43046721 z. -/
def route369 : Chain :=
  ⟨⟨1432417042, 2415919104⟩, 28, [], 28⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1432417042 2415919104 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 78243 (mod 131072): B = 1442186002 (mod 2415919104), clock 28, endpoint 8565599 + 14348907 z. -/
def route370 : Chain :=
  ⟨⟨1442186002, 2415919104⟩, 28, [], 28⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1442186002 2415919104 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 78391 (mod 131072): B = 1444913938 (mod 2415919104), clock 28, endpoint 25745402 + 43046721 z. -/
def route371 : Chain :=
  ⟨⟨1444913938, 2415919104⟩, 28, [], 28⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1444913938 2415919104 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 78562 (mod 131072): B = 1448065810 (mod 2415919104), clock 28, endpoint 25801562 + 43046721 z. -/
def route372 : Chain :=
  ⟨⟨1448065810, 2415919104⟩, 28, [], 28⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1448065810 2415919104 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 78669 (mod 131072): B = 1450038034 (mod 2415919104), clock 28, endpoint 77510108 + 129140163 z. -/
def route373 : Chain :=
  ⟨⟨1450038034, 2415919104⟩, 28, [], 28⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1450038034 2415919104 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 78756 (mod 131072): B = 1451641618 (mod 2415919104), clock 28, endpoint 8621759 + 14348907 z. -/
def route374 : Chain :=
  ⟨⟨1451641618, 2415919104⟩, 28, [], 28⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1451641618 2415919104 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 78931 (mod 131072): B = 1454867218 (mod 2415919104), clock 28, endpoint 77768246 + 129140163 z. -/
def route375 : Chain :=
  ⟨⟨1454867218, 2415919104⟩, 28, [], 28⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1454867218 2415919104 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 79123 (mod 131072): B = 1458406162 (mod 2415919104), clock 28, endpoint 77957417 + 129140163 z. -/
def route376 : Chain :=
  ⟨⟨1458406162, 2415919104⟩, 28, [], 28⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1458406162 2415919104 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 79639 (mod 131072): B = 1467917074 (mod 2415919104), clock 28, endpoint 26155271 + 43046721 z. -/
def route377 : Chain :=
  ⟨⟨1467917074, 2415919104⟩, 28, [], 28⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1467917074 2415919104 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 80201 (mod 131072): B = 1478275858 (mod 2415919104), clock 28, endpoint 26339843 + 43046721 z. -/
def route378 : Chain :=
  ⟨⟨1478275858, 2415919104⟩, 28, [], 28⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1478275858 2415919104 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 80817 (mod 131072): B = 1489629970 (mod 2415919104), clock 28, endpoint 79626449 + 129140163 z. -/
def route379 : Chain :=
  ⟨⟨1489629970, 2415919104⟩, 28, [], 28⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1489629970 2415919104 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 80993 (mod 131072): B = 1492874002 (mod 2415919104), clock 28, endpoint 26599952 + 43046721 z. -/
def route380 : Chain :=
  ⟨⟨1492874002, 2415919104⟩, 28, [], 28⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1492874002 2415919104 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 81192 (mod 131072): B = 1496541970 (mod 2415919104), clock 28, endpoint 239987765 + 387420489 z. -/
def route381 : Chain :=
  ⟨⟨1496541970, 2415919104⟩, 28, [], 28⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1496541970 2415919104 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 81532 (mod 131072): B = 1502808850 (mod 2415919104), clock 28, endpoint 240992732 + 387420489 z. -/
def route382 : Chain :=
  ⟨⟨1502808850, 2415919104⟩, 28, [], 28⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1502808850 2415919104 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 81740 (mod 131072): B = 1506642706 (mod 2415919104), clock 28, endpoint 26845283 + 43046721 z. -/
def route383 : Chain :=
  ⟨⟨1506642706, 2415919104⟩, 28, [], 28⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1506642706 2415919104 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 81804 (mod 131072): B = 1507822354 (mod 2415919104), clock 28, endpoint 8955434 + 14348907 z. -/
def route384 : Chain :=
  ⟨⟨1507822354, 2415919104⟩, 28, [], 28⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1507822354 2415919104 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 81985 (mod 131072): B = 1511158546 (mod 2415919104), clock 28, endpoint 80777234 + 129140163 z. -/
def route385 : Chain :=
  ⟨⟨1511158546, 2415919104⟩, 28, [], 28⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1511158546 2415919104 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 82632 (mod 131072): B = 1523084050 (mod 2415919104), clock 28, endpoint 27138233 + 43046721 z. -/
def route386 : Chain :=
  ⟨⟨1523084050, 2415919104⟩, 28, [], 28⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1523084050 2415919104 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 82934 (mod 131072): B = 1528650514 (mod 2415919104), clock 28, endpoint 9079139 + 14348907 z. -/
def route387 : Chain :=
  ⟨⟨1528650514, 2415919104⟩, 28, [], 28⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1528650514 2415919104 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 83160 (mod 131072): B = 1532816146 (mod 2415919104), clock 28, endpoint 9103880 + 14348907 z. -/
def route388 : Chain :=
  ⟨⟨1532816146, 2415919104⟩, 28, [], 28⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1532816146 2415919104 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 83512 (mod 131072): B = 1539304210 (mod 2415919104), clock 28, endpoint 82281728 + 129140163 z. -/
def route389 : Chain :=
  ⟨⟨1539304210, 2415919104⟩, 28, [], 28⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1539304210 2415919104 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 84097 (mod 131072): B = 1550086930 (mod 2415919104), clock 28, endpoint 82858106 + 129140163 z. -/
def route390 : Chain :=
  ⟨⟨1550086930, 2415919104⟩, 28, [], 28⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1550086930 2415919104 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 84169 (mod 131072): B = 1551414034 (mod 2415919104), clock 28, endpoint 746361398 + 1162261467 z. -/
def route391 : Chain :=
  ⟨⟨1551414034, 2415919104⟩, 28, [], 28⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1551414034 2415919104 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 84264 (mod 131072): B = 1553165074 (mod 2415919104), clock 28, endpoint 747203798 + 1162261467 z. -/
def route392 : Chain :=
  ⟨⟨1553165074, 2415919104⟩, 28, [], 28⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1553165074 2415919104 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 84289 (mod 131072): B = 1553625874 (mod 2415919104), clock 28, endpoint 249141827 + 387420489 z. -/
def route393 : Chain :=
  ⟨⟨1553625874, 2415919104⟩, 28, [], 28⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1553625874 2415919104 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 84414 (mod 131072): B = 1555929874 (mod 2415919104), clock 28, endpoint 3080387 + 4782969 z. -/
def route394 : Chain :=
  ⟨⟨1555929874, 2415919104⟩, 28, [], 28⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1555929874 2415919104 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 84461 (mod 131072): B = 1556796178 (mod 2415919104), clock 28, endpoint 9246305 + 14348907 z. -/
def route395 : Chain :=
  ⟨⟨1556796178, 2415919104⟩, 28, [], 28⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1556796178 2415919104 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 84580 (mod 131072): B = 1558989586 (mod 2415919104), clock 28, endpoint 27777998 + 43046721 z. -/
def route396 : Chain :=
  ⟨⟨1558989586, 2415919104⟩, 28, [], 28⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1558989586 2415919104 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 85000 (mod 131072): B = 1566731026 (mod 2415919104), clock 28, endpoint 251243390 + 387420489 z. -/
def route397 : Chain :=
  ⟨⟨1566731026, 2415919104⟩, 28, [], 28⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1566731026 2415919104 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 85225 (mod 131072): B = 1570878226 (mod 2415919104), clock 28, endpoint 755725322 + 1162261467 z. -/
def route398 : Chain :=
  ⟨⟨1570878226, 2415919104⟩, 28, [], 28⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1570878226 2415919104 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 85624 (mod 131072): B = 1578232594 (mod 2415919104), clock 28, endpoint 84362600 + 129140163 z. -/
def route399 : Chain :=
  ⟨⟨1578232594, 2415919104⟩, 28, [], 28⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1578232594 2415919104 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 85780 (mod 131072): B = 1581107986 (mod 2415919104), clock 28, endpoint 9390701 + 14348907 z. -/
def route400 : Chain :=
  ⟨⟨1581107986, 2415919104⟩, 28, [], 28⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1581107986 2415919104 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 85955 (mod 131072): B = 1584333586 (mod 2415919104), clock 28, endpoint 84688721 + 129140163 z. -/
def route401 : Chain :=
  ⟨⟨1584333586, 2415919104⟩, 28, [], 28⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1584333586 2415919104 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 85964 (mod 131072): B = 1584499474 (mod 2415919104), clock 28, endpoint 762278303 + 1162261467 z. -/
def route402 : Chain :=
  ⟨⟨1584499474, 2415919104⟩, 28, [], 28⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1584499474 2415919104 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 86307 (mod 131072): B = 1590821650 (mod 2415919104), clock 28, endpoint 28345178 + 43046721 z. -/
def route403 : Chain :=
  ⟨⟨1590821650, 2415919104⟩, 28, [], 28⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1590821650 2415919104 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 86352 (mod 131072): B = 1591651090 (mod 2415919104), clock 28, endpoint 85079870 + 129140163 z. -/
def route404 : Chain :=
  ⟨⟨1591651090, 2415919104⟩, 28, [], 28⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1591651090 2415919104 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 86584 (mod 131072): B = 1595927314 (mod 2415919104), clock 28, endpoint 255925352 + 387420489 z. -/
def route405 : Chain :=
  ⟨⟨1595927314, 2415919104⟩, 28, [], 28⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1595927314 2415919104 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 86601 (mod 131072): B = 1596240658 (mod 2415919104), clock 28, endpoint 255975599 + 387420489 z. -/
def route406 : Chain :=
  ⟨⟨1596240658, 2415919104⟩, 28, [], 28⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1596240658 2415919104 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 86696 (mod 131072): B = 1597991698 (mod 2415919104), clock 28, endpoint 256256399 + 387420489 z. -/
def route407 : Chain :=
  ⟨⟨1597991698, 2415919104⟩, 28, [], 28⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1597991698 2415919104 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 86820 (mod 131072): B = 1600277266 (mod 2415919104), clock 28, endpoint 28513658 + 43046721 z. -/
def route408 : Chain :=
  ⟨⟨1600277266, 2415919104⟩, 28, [], 28⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1600277266 2415919104 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 86953 (mod 131072): B = 1602728722 (mod 2415919104), clock 28, endpoint 257016035 + 387420489 z. -/
def route409 : Chain :=
  ⟨⟨1602728722, 2415919104⟩, 28, [], 28⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1602728722 2415919104 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 86984 (mod 131072): B = 1603300114 (mod 2415919104), clock 28, endpoint 85702556 + 129140163 z. -/
def route410 : Chain :=
  ⟨⟨1603300114, 2415919104⟩, 28, [], 28⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1603300114 2415919104 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 87103 (mod 131072): B = 1605493522 (mod 2415919104), clock 28, endpoint 28606601 + 43046721 z. -/
def route411 : Chain :=
  ⟨⟨1605493522, 2415919104⟩, 28, [], 28⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1605493522 2415919104 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 87657 (mod 131072): B = 1615704850 (mod 2415919104), clock 28, endpoint 259096907 + 387420489 z. -/
def route412 : Chain :=
  ⟨⟨1615704850, 2415919104⟩, 28, [], 28⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1615704850 2415919104 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 87778 (mod 131072): B = 1617935122 (mod 2415919104), clock 28, endpoint 86484854 + 129140163 z. -/
def route413 : Chain :=
  ⟨⟨1617935122, 2415919104⟩, 28, [], 28⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1617935122 2415919104 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 87829 (mod 131072): B = 1618875154 (mod 2415919104), clock 28, endpoint 86535101 + 129140163 z. -/
def route414 : Chain :=
  ⟨⟨1618875154, 2415919104⟩, 28, [], 28⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1618875154 2415919104 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 87865 (mod 131072): B = 1619538706 (mod 2415919104), clock 28, endpoint 86570570 + 129140163 z. -/
def route415 : Chain :=
  ⟨⟨1619538706, 2415919104⟩, 28, [], 28⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1619538706 2415919104 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 87952 (mod 131072): B = 1621142290 (mod 2415919104), clock 28, endpoint 28885430 + 43046721 z. -/
def route416 : Chain :=
  ⟨⟨1621142290, 2415919104⟩, 28, [], 28⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1621142290 2415919104 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 88079 (mod 131072): B = 1623483154 (mod 2415919104), clock 28, endpoint 3214127 + 4782969 z. -/
def route417 : Chain :=
  ⟨⟨1623483154, 2415919104⟩, 28, [], 28⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1623483154 2415919104 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 88372 (mod 131072): B = 1628883730 (mod 2415919104), clock 28, endpoint 3224819 + 4782969 z. -/
def route418 : Chain :=
  ⟨⟨1628883730, 2415919104⟩, 28, [], 28⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1628883730 2415919104 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 88510 (mod 131072): B = 1631427346 (mod 2415919104), clock 28, endpoint 9689564 + 14348907 z. -/
def route419 : Chain :=
  ⟨⟨1631427346, 2415919104⟩, 28, [], 28⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1631427346 2415919104 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 88904 (mod 131072): B = 1638689554 (mod 2415919104), clock 28, endpoint 87594257 + 129140163 z. -/
def route420 : Chain :=
  ⟨⟨1638689554, 2415919104⟩, 28, [], 28⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1638689554 2415919104 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 88932 (mod 131072): B = 1639205650 (mod 2415919104), clock 28, endpoint 9735761 + 14348907 z. -/
def route421 : Chain :=
  ⟨⟨1639205650, 2415919104⟩, 28, [], 28⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1639205650 2415919104 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 89545 (mod 131072): B = 1650504466 (mod 2415919104), clock 28, endpoint 264677426 + 387420489 z. -/
def route422 : Chain :=
  ⟨⟨1650504466, 2415919104⟩, 28, [], 28⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1650504466 2415919104 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 89775 (mod 131072): B = 1654743826 (mod 2415919104), clock 28, endpoint 9828047 + 14348907 z. -/
def route423 : Chain :=
  ⟨⟨1654743826, 2415919104⟩, 28, [], 28⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1654743826 2415919104 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 89864 (mod 131072): B = 1656384274 (mod 2415919104), clock 28, endpoint 265620323 + 387420489 z. -/
def route424 : Chain :=
  ⟨⟨1656384274, 2415919104⟩, 28, [], 28⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1656384274 2415919104 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 90033 (mod 131072): B = 1659499282 (mod 2415919104), clock 28, endpoint 266119850 + 387420489 z. -/
def route425 : Chain :=
  ⟨⟨1659499282, 2415919104⟩, 28, [], 28⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1659499282 2415919104 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 90102 (mod 131072): B = 1660771090 (mod 2415919104), clock 28, endpoint 29591534 + 43046721 z. -/
def route426 : Chain :=
  ⟨⟨1660771090, 2415919104⟩, 28, [], 28⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1660771090 2415919104 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 90157 (mod 131072): B = 1661784850 (mod 2415919104), clock 28, endpoint 29609597 + 43046721 z. -/
def route427 : Chain :=
  ⟨⟨1661784850, 2415919104⟩, 28, [], 28⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1661784850 2415919104 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 90334 (mod 131072): B = 1665047314 (mod 2415919104), clock 28, endpoint 29667728 + 43046721 z. -/
def route428 : Chain :=
  ⟨⟨1665047314, 2415919104⟩, 28, [], 28⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1665047314 2415919104 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 90888 (mod 131072): B = 1675258642 (mod 2415919104), clock 28, endpoint 29849672 + 43046721 z. -/
def route429 : Chain :=
  ⟨⟨1675258642, 2415919104⟩, 28, [], 28⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1675258642 2415919104 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 90976 (mod 131072): B = 1676880658 (mod 2415919104), clock 28, endpoint 89635718 + 129140163 z. -/
def route430 : Chain :=
  ⟨⟨1676880658, 2415919104⟩, 28, [], 28⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1676880658 2415919104 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 91204 (mod 131072): B = 1681083154 (mod 2415919104), clock 28, endpoint 9984485 + 14348907 z. -/
def route431 : Chain :=
  ⟨⟨1681083154, 2415919104⟩, 28, [], 28⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1681083154 2415919104 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 91672 (mod 131072): B = 1689709330 (mod 2415919104), clock 28, endpoint 2438679413 + 3486784401 z. -/
def route432 : Chain :=
  ⟨⟨1689709330, 2415919104⟩, 28, [], 28⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1689709330 2415919104 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 91880 (mod 131072): B = 1693543186 (mod 2415919104), clock 28, endpoint 90526394 + 129140163 z. -/
def route433 : Chain :=
  ⟨⟨1693543186, 2415919104⟩, 28, [], 28⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1693543186 2415919104 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 92240 (mod 131072): B = 1700178706 (mod 2415919104), clock 28, endpoint 272643266 + 387420489 z. -/
def route434 : Chain :=
  ⟨⟨1700178706, 2415919104⟩, 28, [], 28⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1700178706 2415919104 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 92340 (mod 131072): B = 1702021906 (mod 2415919104), clock 28, endpoint 10108847 + 14348907 z. -/
def route435 : Chain :=
  ⟨⟨1702021906, 2415919104⟩, 28, [], 28⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1702021906 2415919104 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 92521 (mod 131072): B = 1705358098 (mod 2415919104), clock 28, endpoint 273473840 + 387420489 z. -/
def route436 : Chain :=
  ⟨⟨1705358098, 2415919104⟩, 28, [], 28⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1705358098 2415919104 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 92633 (mod 131072): B = 1707422482 (mod 2415919104), clock 28, endpoint 273804887 + 387420489 z. -/
def route437 : Chain :=
  ⟨⟨1707422482, 2415919104⟩, 28, [], 28⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1707422482 2415919104 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 93038 (mod 131072): B = 1714887442 (mod 2415919104), clock 28, endpoint 30555776 + 43046721 z. -/
def route438 : Chain :=
  ⟨⟨1714887442, 2415919104⟩, 28, [], 28⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1714887442 2415919104 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 93264 (mod 131072): B = 1719053074 (mod 2415919104), clock 28, endpoint 30629999 + 43046721 z. -/
def route439 : Chain :=
  ⟨⟨1719053074, 2415919104⟩, 28, [], 28⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1719053074 2415919104 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 93452 (mod 131072): B = 1722518290 (mod 2415919104), clock 28, endpoint 10230581 + 14348907 z. -/
def route440 : Chain :=
  ⟨⟨1722518290, 2415919104⟩, 28, [], 28⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1722518290 2415919104 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 93545 (mod 131072): B = 1724232466 (mod 2415919104), clock 28, endpoint 30722285 + 43046721 z. -/
def route441 : Chain :=
  ⟨⟨1724232466, 2415919104⟩, 28, [], 28⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1724232466 2415919104 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 93633 (mod 131072): B = 1725854482 (mod 2415919104), clock 28, endpoint 92253557 + 129140163 z. -/
def route442 : Chain :=
  ⟨⟨1725854482, 2415919104⟩, 28, [], 28⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1725854482 2415919104 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 93678 (mod 131072): B = 1726683922 (mod 2415919104), clock 28, endpoint 10255322 + 14348907 z. -/
def route443 : Chain :=
  ⟨⟨1726683922, 2415919104⟩, 28, [], 28⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1726683922 2415919104 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 93796 (mod 131072): B = 1728858898 (mod 2415919104), clock 28, endpoint 3422747 + 4782969 z. -/
def route444 : Chain :=
  ⟨⟨1728858898, 2415919104⟩, 28, [], 28⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1728858898 2415919104 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 93825 (mod 131072): B = 1729393426 (mod 2415919104), clock 28, endpoint 92442728 + 129140163 z. -/
def route445 : Chain :=
  ⟨⟨1729393426, 2415919104⟩, 28, [], 28⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1729393426 2415919104 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 93937 (mod 131072): B = 1731457810 (mod 2415919104), clock 28, endpoint 92553077 + 129140163 z. -/
def route446 : Chain :=
  ⟨⟨1731457810, 2415919104⟩, 28, [], 28⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1731457810 2415919104 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 94048 (mod 131072): B = 1733503762 (mod 2415919104), clock 28, endpoint 277987322 + 387420489 z. -/
def route447 : Chain :=
  ⟨⟨1733503762, 2415919104⟩, 28, [], 28⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1733503762 2415919104 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 94085 (mod 131072): B = 1734185746 (mod 2415919104), clock 28, endpoint 92698895 + 129140163 z. -/
def route448 : Chain :=
  ⟨⟨1734185746, 2415919104⟩, 28, [], 28⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1734185746 2415919104 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 94168 (mod 131072): B = 1735715602 (mod 2415919104), clock 28, endpoint 30926891 + 43046721 z. -/
def route449 : Chain :=
  ⟨⟨1735715602, 2415919104⟩, 28, [], 28⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1735715602 2415919104 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 94225 (mod 131072): B = 1736766226 (mod 2415919104), clock 28, endpoint 30945611 + 43046721 z. -/
def route450 : Chain :=
  ⟨⟨1736766226, 2415919104⟩, 28, [], 28⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1736766226 2415919104 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 94280 (mod 131072): B = 1737779986 (mod 2415919104), clock 28, endpoint 30963674 + 43046721 z. -/
def route451 : Chain :=
  ⟨⟨1737779986, 2415919104⟩, 28, [], 28⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1737779986 2415919104 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 94484 (mod 131072): B = 1741540114 (mod 2415919104), clock 28, endpoint 10343558 + 14348907 z. -/
def route452 : Chain :=
  ⟨⟨1741540114, 2415919104⟩, 28, [], 28⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1741540114 2415919104 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 94628 (mod 131072): B = 1744194322 (mod 2415919104), clock 28, endpoint 31077965 + 43046721 z. -/
def route453 : Chain :=
  ⟨⟨1744194322, 2415919104⟩, 28, [], 28⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1744194322 2415919104 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 94860 (mod 131072): B = 1748470546 (mod 2415919104), clock 28, endpoint 31154159 + 43046721 z. -/
def route454 : Chain :=
  ⟨⟨1748470546, 2415919104⟩, 28, [], 28⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1748470546 2415919104 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 94897 (mod 131072): B = 1749152530 (mod 2415919104), clock 28, endpoint 280496783 + 387420489 z. -/
def route455 : Chain :=
  ⟨⟨1749152530, 2415919104⟩, 28, [], 28⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1749152530 2415919104 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 95416 (mod 131072): B = 1758718738 (mod 2415919104), clock 28, endpoint 31336760 + 43046721 z. -/
def route456 : Chain :=
  ⟨⟨1758718738, 2415919104⟩, 28, [], 28⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1758718738 2415919104 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 95492 (mod 131072): B = 1760119570 (mod 2415919104), clock 28, endpoint 10453907 + 14348907 z. -/
def route457 : Chain :=
  ⟨⟨1760119570, 2415919104⟩, 28, [], 28⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1760119570 2415919104 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 95921 (mod 131072): B = 1768026898 (mod 2415919104), clock 28, endpoint 31502612 + 43046721 z. -/
def route458 : Chain :=
  ⟨⟨1768026898, 2415919104⟩, 28, [], 28⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1768026898 2415919104 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 96109 (mod 131072): B = 1771492114 (mod 2415919104), clock 28, endpoint 10521452 + 14348907 z. -/
def route459 : Chain :=
  ⟨⟨1771492114, 2415919104⟩, 28, [], 28⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1771492114 2415919104 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 96121 (mod 131072): B = 1771713298 (mod 2415919104), clock 28, endpoint 94704887 + 129140163 z. -/
def route460 : Chain :=
  ⟨⟨1771713298, 2415919104⟩, 28, [], 28⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1771713298 2415919104 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 96335 (mod 131072): B = 1775657746 (mod 2415919104), clock 28, endpoint 10546193 + 14348907 z. -/
def route461 : Chain :=
  ⟨⟨1775657746, 2415919104⟩, 28, [], 28⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1775657746 2415919104 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 96894 (mod 131072): B = 1785961234 (mod 2415919104), clock 28, endpoint 31822166 + 43046721 z. -/
def route462 : Chain :=
  ⟨⟨1785961234, 2415919104⟩, 28, [], 28⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1785961234 2415919104 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 96940 (mod 131072): B = 1786809106 (mod 2415919104), clock 28, endpoint 95511818 + 129140163 z. -/
def route463 : Chain :=
  ⟨⟨1786809106, 2415919104⟩, 28, [], 28⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1786809106 2415919104 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 97222 (mod 131072): B = 1792006930 (mod 2415919104), clock 28, endpoint 31929887 + 43046721 z. -/
def route464 : Chain :=
  ⟨⟨1792006930, 2415919104⟩, 28, [], 28⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1792006930 2415919104 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 97300 (mod 131072): B = 1793444626 (mod 2415919104), clock 28, endpoint 10651835 + 14348907 z. -/
def route465 : Chain :=
  ⟨⟨1793444626, 2415919104⟩, 28, [], 28⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1793444626 2415919104 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 97517 (mod 131072): B = 1797444370 (mod 2415919104), clock 28, endpoint 32026772 + 43046721 z. -/
def route466 : Chain :=
  ⟨⟨1797444370, 2415919104⟩, 28, [], 28⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1797444370 2415919104 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 97534 (mod 131072): B = 1797757714 (mod 2415919104), clock 28, endpoint 3559151 + 4782969 z. -/
def route467 : Chain :=
  ⟨⟨1797757714, 2415919104⟩, 28, [], 28⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1797757714 2415919104 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 97557 (mod 131072): B = 1798181650 (mod 2415919104), clock 28, endpoint 96119723 + 129140163 z. -/
def route468 : Chain :=
  ⟨⟨1798181650, 2415919104⟩, 28, [], 28⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1798181650 2415919104 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 97654 (mod 131072): B = 1799969554 (mod 2415919104), clock 28, endpoint 10690589 + 14348907 z. -/
def route469 : Chain :=
  ⟨⟨1799969554, 2415919104⟩, 28, [], 28⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1799969554 2415919104 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 97705 (mod 131072): B = 1800909586 (mod 2415919104), clock 28, endpoint 96265541 + 129140163 z. -/
def route470 : Chain :=
  ⟨⟨1800909586, 2415919104⟩, 28, [], 28⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1800909586 2415919104 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 97847 (mod 131072): B = 1803526930 (mod 2415919104), clock 28, endpoint 32135150 + 43046721 z. -/
def route471 : Chain :=
  ⟨⟨1803526930, 2415919104⟩, 28, [], 28⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1803526930 2415919104 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 98018 (mod 131072): B = 1806678802 (mod 2415919104), clock 28, endpoint 32191310 + 43046721 z. -/
def route472 : Chain :=
  ⟨⟨1806678802, 2415919104⟩, 28, [], 28⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1806678802 2415919104 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 98425 (mod 131072): B = 1814180626 (mod 2415919104), clock 28, endpoint 290924786 + 387420489 z. -/
def route473 : Chain :=
  ⟨⟨1814180626, 2415919104⟩, 28, [], 28⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1814180626 2415919104 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 98533 (mod 131072): B = 1816171282 (mod 2415919104), clock 28, endpoint 97081337 + 129140163 z. -/
def route474 : Chain :=
  ⟨⟨1816171282, 2415919104⟩, 28, [], 28⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1816171282 2415919104 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 98992 (mod 131072): B = 1824631570 (mod 2415919104), clock 28, endpoint 10837064 + 14348907 z. -/
def route475 : Chain :=
  ⟨⟨1824631570, 2415919104⟩, 28, [], 28⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1824631570 2415919104 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 99224 (mod 131072): B = 1828907794 (mod 2415919104), clock 28, endpoint 10862462 + 14348907 z. -/
def route476 : Chain :=
  ⟨⟨1828907794, 2415919104⟩, 28, [], 28⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1828907794 2415919104 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 99401 (mod 131072): B = 1832170258 (mod 2415919104), clock 28, endpoint 97936544 + 129140163 z. -/
def route477 : Chain :=
  ⟨⟨1832170258, 2415919104⟩, 28, [], 28⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1832170258 2415919104 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 100012 (mod 131072): B = 1843432210 (mod 2415919104), clock 28, endpoint 10948727 + 14348907 z. -/
def route478 : Chain :=
  ⟨⟨1843432210, 2415919104⟩, 28, [], 28⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1843432210 2415919104 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 100552 (mod 131072): B = 1853385490 (mod 2415919104), clock 28, endpoint 99070580 + 129140163 z. -/
def route479 : Chain :=
  ⟨⟨1853385490, 2415919104⟩, 28, [], 28⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1853385490 2415919104 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 100728 (mod 131072): B = 1856629522 (mod 2415919104), clock 28, endpoint 33081329 + 43046721 z. -/
def route480 : Chain :=
  ⟨⟨1856629522, 2415919104⟩, 28, [], 28⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1856629522 2415919104 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 100852 (mod 131072): B = 1858915090 (mod 2415919104), clock 28, endpoint 33122054 + 43046721 z. -/
def route481 : Chain :=
  ⟨⟨1858915090, 2415919104⟩, 28, [], 28⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1858915090 2415919104 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 100883 (mod 131072): B = 1859486482 (mod 2415919104), clock 28, endpoint 99396701 + 129140163 z. -/
def route482 : Chain :=
  ⟨⟨1859486482, 2415919104⟩, 28, [], 28⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1859486482 2415919104 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 101044 (mod 131072): B = 1862454034 (mod 2415919104), clock 28, endpoint 11061704 + 14348907 z. -/
def route483 : Chain :=
  ⟨⟨1862454034, 2415919104⟩, 28, [], 28⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1862454034 2415919104 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 101096 (mod 131072): B = 1863412498 (mod 2415919104), clock 28, endpoint 298819685 + 387420489 z. -/
def route484 : Chain :=
  ⟨⟨1863412498, 2415919104⟩, 28, [], 28⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1863412498 2415919104 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 101097 (mod 131072): B = 1863430930 (mod 2415919104), clock 28, endpoint 99607547 + 129140163 z. -/
def route485 : Chain :=
  ⟨⟨1863430930, 2415919104⟩, 28, [], 28⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1863430930 2415919104 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 101180 (mod 131072): B = 1864960786 (mod 2415919104), clock 28, endpoint 33229775 + 43046721 z. -/
def route486 : Chain :=
  ⟨⟨1864960786, 2415919104⟩, 28, [], 28⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1864960786 2415919104 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 101385 (mod 131072): B = 1868739346 (mod 2415919104), clock 28, endpoint 899021717 + 1162261467 z. -/
def route487 : Chain :=
  ⟨⟨1868739346, 2415919104⟩, 28, [], 28⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1868739346 2415919104 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 101630 (mod 131072): B = 1873255186 (mod 2415919104), clock 28, endpoint 11125856 + 14348907 z. -/
def route488 : Chain :=
  ⟨⟨1873255186, 2415919104⟩, 28, [], 28⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1873255186 2415919104 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 101822 (mod 131072): B = 1876794130 (mod 2415919104), clock 28, endpoint 3715625 + 4782969 z. -/
def route489 : Chain :=
  ⟨⟨1876794130, 2415919104⟩, 28, [], 28⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1876794130 2415919104 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 101976 (mod 131072): B = 1879632658 (mod 2415919104), clock 28, endpoint 33491198 + 43046721 z. -/
def route490 : Chain :=
  ⟨⟨1879632658, 2415919104⟩, 28, [], 28⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1879632658 2415919104 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 102254 (mod 131072): B = 1884756754 (mod 2415919104), clock 28, endpoint 100747496 + 129140163 z. -/
def route491 : Chain :=
  ⟨⟨1884756754, 2415919104⟩, 28, [], 28⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1884756754 2415919104 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 102531 (mod 131072): B = 1889862418 (mod 2415919104), clock 28, endpoint 101020412 + 129140163 z. -/
def route492 : Chain :=
  ⟨⟨1889862418, 2415919104⟩, 28, [], 28⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1889862418 2415919104 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 102585 (mod 131072): B = 1890857746 (mod 2415919104), clock 28, endpoint 303220847 + 387420489 z. -/
def route493 : Chain :=
  ⟨⟨1890857746, 2415919104⟩, 28, [], 28⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1890857746 2415919104 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 102624 (mod 131072): B = 1891576594 (mod 2415919104), clock 28, endpoint 101112041 + 129140163 z. -/
def route494 : Chain :=
  ⟨⟨1891576594, 2415919104⟩, 28, [], 28⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1891576594 2415919104 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 102697 (mod 131072): B = 1892922130 (mod 2415919104), clock 28, endpoint 2731967048 + 3486784401 z. -/
def route495 : Chain :=
  ⟨⟨1892922130, 2415919104⟩, 28, [], 28⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1892922130 2415919104 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 102878 (mod 131072): B = 1896258322 (mod 2415919104), clock 28, endpoint 33787433 + 43046721 z. -/
def route496 : Chain :=
  ⟨⟨1896258322, 2415919104⟩, 28, [], 28⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1896258322 2415919104 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 103301 (mod 131072): B = 1904055058 (mod 2415919104), clock 28, endpoint 305337188 + 387420489 z. -/
def route497 : Chain :=
  ⟨⟨1904055058, 2415919104⟩, 28, [], 28⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1904055058 2415919104 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 103500 (mod 131072): B = 1907723026 (mod 2415919104), clock 28, endpoint 101975132 + 129140163 z. -/
def route498 : Chain :=
  ⟨⟨1907723026, 2415919104⟩, 28, [], 28⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1907723026 2415919104 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 103665 (mod 131072): B = 1910764306 (mod 2415919104), clock 28, endpoint 102137699 + 129140163 z. -/
def route499 : Chain :=
  ⟨⟨1910764306, 2415919104⟩, 28, [], 28⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1910764306 2415919104 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 104001 (mod 131072): B = 1916957458 (mod 2415919104), clock 28, endpoint 102468746 + 129140163 z. -/
def route500 : Chain :=
  ⟨⟨1916957458, 2415919104⟩, 28, [], 28⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1916957458 2415919104 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 104132 (mod 131072): B = 1919372050 (mod 2415919104), clock 28, endpoint 34199273 + 43046721 z. -/
def route501 : Chain :=
  ⟨⟨1919372050, 2415919104⟩, 28, [], 28⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1919372050 2415919104 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 104737 (mod 131072): B = 1930523410 (mod 2415919104), clock 28, endpoint 309581696 + 387420489 z. -/
def route502 : Chain :=
  ⟨⟨1930523410, 2415919104⟩, 28, [], 28⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1930523410 2415919104 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 105488 (mod 131072): B = 1944365842 (mod 2415919104), clock 28, endpoint 34644611 + 43046721 z. -/
def route503 : Chain :=
  ⟨⟨1944365842, 2415919104⟩, 28, [], 28⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1944365842 2415919104 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 105761 (mod 131072): B = 1949397778 (mod 2415919104), clock 28, endpoint 34734269 + 43046721 z. -/
def route504 : Chain :=
  ⟨⟨1949397778, 2415919104⟩, 28, [], 28⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1949397778 2415919104 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 105763 (mod 131072): B = 1949434642 (mod 2415919104), clock 28, endpoint 34734926 + 43046721 z. -/
def route505 : Chain :=
  ⟨⟨1949434642, 2415919104⟩, 28, [], 28⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1949434642 2415919104 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 105870 (mod 131072): B = 1951406866 (mod 2415919104), clock 28, endpoint 104310200 + 129140163 z. -/
def route506 : Chain :=
  ⟨⟨1951406866, 2415919104⟩, 28, [], 28⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1951406866 2415919104 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 106166 (mod 131072): B = 1956862738 (mod 2415919104), clock 28, endpoint 34867280 + 43046721 z. -/
def route507 : Chain :=
  ⟨⟨1956862738, 2415919104⟩, 28, [], 28⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1956862738 2415919104 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 106276 (mod 131072): B = 1958890258 (mod 2415919104), clock 28, endpoint 34903406 + 43046721 z. -/
def route508 : Chain :=
  ⟨⟨1958890258, 2415919104⟩, 28, [], 28⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1958890258 2415919104 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 106320 (mod 131072): B = 1959701266 (mod 2415919104), clock 28, endpoint 104753567 + 129140163 z. -/
def route509 : Chain :=
  ⟨⟨1959701266, 2415919104⟩, 28, [], 28⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1959701266 2415919104 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 106358 (mod 131072): B = 1960401682 (mod 2415919104), clock 28, endpoint 11643446 + 14348907 z. -/
def route510 : Chain :=
  ⟨⟨1960401682, 2415919104⟩, 28, [], 28⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1960401682 2415919104 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 106572 (mod 131072): B = 1964346130 (mod 2415919104), clock 28, endpoint 11666873 + 14348907 z. -/
def route511 : Chain :=
  ⟨⟨1964346130, 2415919104⟩, 28, [], 28⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1964346130 2415919104 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 106620 (mod 131072): B = 1965230866 (mod 2415919104), clock 28, endpoint 105049145 + 129140163 z. -/
def route512 : Chain :=
  ⟨⟨1965230866, 2415919104⟩, 28, [], 28⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1965230866 2415919104 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 106734 (mod 131072): B = 1967332114 (mod 2415919104), clock 28, endpoint 35053823 + 43046721 z. -/
def route513 : Chain :=
  ⟨⟨1967332114, 2415919104⟩, 28, [], 28⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1967332114 2415919104 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 107140 (mod 131072): B = 1974815506 (mod 2415919104), clock 28, endpoint 11729054 + 14348907 z. -/
def route514 : Chain :=
  ⟨⟨1974815506, 2415919104⟩, 28, [], 28⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1974815506 2415919104 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 107180 (mod 131072): B = 1975552786 (mod 2415919104), clock 28, endpoint 35200298 + 43046721 z. -/
def route515 : Chain :=
  ⟨⟨1975552786, 2415919104⟩, 28, [], 28⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1975552786 2415919104 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 107288 (mod 131072): B = 1977543442 (mod 2415919104), clock 28, endpoint 35235767 + 43046721 z. -/
def route516 : Chain :=
  ⟨⟨1977543442, 2415919104⟩, 28, [], 28⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1977543442 2415919104 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 107400 (mod 131072): B = 1979607826 (mod 2415919104), clock 28, endpoint 35272550 + 43046721 z. -/
def route517 : Chain :=
  ⟨⟨1979607826, 2415919104⟩, 28, [], 28⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1979607826 2415919104 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 107795 (mod 131072): B = 1986888466 (mod 2415919104), clock 28, endpoint 35402276 + 43046721 z. -/
def route518 : Chain :=
  ⟨⟨1986888466, 2415919104⟩, 28, [], 28⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1986888466 2415919104 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 109049 (mod 131072): B = 2010002194 (mod 2415919104), clock 28, endpoint 966981098 + 1162261467 z. -/
def route519 : Chain :=
  ⟨⟨2010002194, 2415919104⟩, 28, [], 28⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2010002194 2415919104 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 109089 (mod 131072): B = 2010739474 (mod 2415919104), clock 28, endpoint 967335797 + 1162261467 z. -/
def route520 : Chain :=
  ⟨⟨2010739474, 2415919104⟩, 28, [], 28⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2010739474 2415919104 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 109222 (mod 131072): B = 2013190930 (mod 2415919104), clock 28, endpoint 107612795 + 129140163 z. -/
def route521 : Chain :=
  ⟨⟨2013190930, 2415919104⟩, 28, [], 28⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2013190930 2415919104 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 109400 (mod 131072): B = 2016471826 (mod 2415919104), clock 28, endpoint 11976464 + 14348907 z. -/
def route522 : Chain :=
  ⟨⟨2016471826, 2415919104⟩, 28, [], 28⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2016471826 2415919104 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 109548 (mod 131072): B = 2019199762 (mod 2415919104), clock 28, endpoint 35977997 + 43046721 z. -/
def route523 : Chain :=
  ⟨⟨2019199762, 2415919104⟩, 28, [], 28⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2019199762 2415919104 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 110057 (mod 131072): B = 2028581650 (mod 2415919104), clock 28, endpoint 36145163 + 43046721 z. -/
def route524 : Chain :=
  ⟨⟨2028581650, 2415919104⟩, 28, [], 28⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2028581650 2415919104 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 110088 (mod 131072): B = 2029153042 (mod 2415919104), clock 28, endpoint 108466031 + 129140163 z. -/
def route525 : Chain :=
  ⟨⟨2029153042, 2415919104⟩, 28, [], 28⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2029153042 2415919104 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 110280 (mod 131072): B = 2032691986 (mod 2415919104), clock 28, endpoint 108655202 + 129140163 z. -/
def route526 : Chain :=
  ⟨⟨2032691986, 2415919104⟩, 28, [], 28⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2032691986 2415919104 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 110577 (mod 131072): B = 2038166290 (mod 2415919104), clock 28, endpoint 326843471 + 387420489 z. -/
def route527 : Chain :=
  ⟨⟨2038166290, 2415919104⟩, 28, [], 28⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2038166290 2415919104 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 110673 (mod 131072): B = 2039935762 (mod 2415919104), clock 28, endpoint 109042409 + 129140163 z. -/
def route528 : Chain :=
  ⟨⟨2039935762, 2415919104⟩, 28, [], 28⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2039935762 2415919104 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 110844 (mod 131072): B = 2043087634 (mod 2415919104), clock 28, endpoint 109210889 + 129140163 z. -/
def route529 : Chain :=
  ⟨⟨2043087634, 2415919104⟩, 28, [], 28⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2043087634 2415919104 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 111465 (mod 131072): B = 2054533906 (mod 2415919104), clock 28, endpoint 109822736 + 129140163 z. -/
def route530 : Chain :=
  ⟨⟨2054533906, 2415919104⟩, 28, [], 28⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2054533906 2415919104 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 111840 (mod 131072): B = 2061445906 (mod 2415919104), clock 28, endpoint 330576626 + 387420489 z. -/
def route531 : Chain :=
  ⟨⟨2061445906, 2415919104⟩, 28, [], 28⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2061445906 2415919104 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 111841 (mod 131072): B = 2061464338 (mod 2415919104), clock 28, endpoint 110193194 + 129140163 z. -/
def route532 : Chain :=
  ⟨⟨2061464338, 2415919104⟩, 28, [], 28⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2061464338 2415919104 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 112094 (mod 131072): B = 2066127634 (mod 2415919104), clock 28, endpoint 110442467 + 129140163 z. -/
def route533 : Chain :=
  ⟨⟨2066127634, 2415919104⟩, 28, [], 28⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2066127634 2415919104 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 112494 (mod 131072): B = 2073500434 (mod 2415919104), clock 28, endpoint 36945524 + 43046721 z. -/
def route534 : Chain :=
  ⟨⟨2073500434, 2415919104⟩, 28, [], 28⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2073500434 2415919104 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 113624 (mod 131072): B = 2094328594 (mod 2415919104), clock 28, endpoint 37316639 + 43046721 z. -/
def route535 : Chain :=
  ⟨⟨2094328594, 2415919104⟩, 28, [], 28⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2094328594 2415919104 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 113740 (mod 131072): B = 2096466706 (mod 2415919104), clock 28, endpoint 37354736 + 43046721 z. -/
def route536 : Chain :=
  ⟨⟨2096466706, 2415919104⟩, 28, [], 28⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2096466706 2415919104 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 113908 (mod 131072): B = 2099563282 (mod 2415919104), clock 28, endpoint 112229732 + 129140163 z. -/
def route537 : Chain :=
  ⟨⟨2099563282, 2415919104⟩, 28, [], 28⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2099563282 2415919104 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 114012 (mod 131072): B = 2101480210 (mod 2415919104), clock 28, endpoint 112332197 + 129140163 z. -/
def route538 : Chain :=
  ⟨⟨2101480210, 2415919104⟩, 28, [], 28⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2101480210 2415919104 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 114146 (mod 131072): B = 2103950098 (mod 2415919104), clock 28, endpoint 12496025 + 14348907 z. -/
def route539 : Chain :=
  ⟨⟨2103950098, 2415919104⟩, 28, [], 28⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2103950098 2415919104 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 114536 (mod 131072): B = 2111138578 (mod 2415919104), clock 28, endpoint 112848473 + 129140163 z. -/
def route540 : Chain :=
  ⟨⟨2111138578, 2415919104⟩, 28, [], 28⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2111138578 2415919104 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 114632 (mod 131072): B = 2112908050 (mod 2415919104), clock 28, endpoint 338829176 + 387420489 z. -/
def route541 : Chain :=
  ⟨⟨2112908050, 2415919104⟩, 28, [], 28⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2112908050 2415919104 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 114913 (mod 131072): B = 2118087442 (mod 2415919104), clock 28, endpoint 339659750 + 387420489 z. -/
def route542 : Chain :=
  ⟨⟨2118087442, 2415919104⟩, 28, [], 28⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2118087442 2415919104 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 114942 (mod 131072): B = 2118621970 (mod 2415919104), clock 28, endpoint 4194389 + 4782969 z. -/
def route543 : Chain :=
  ⟨⟨2118621970, 2415919104⟩, 28, [], 28⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2118621970 2415919104 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 115096 (mod 131072): B = 2121460498 (mod 2415919104), clock 28, endpoint 37800074 + 43046721 z. -/
def route544 : Chain :=
  ⟨⟨2121460498, 2415919104⟩, 28, [], 28⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2121460498 2415919104 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 115300 (mod 131072): B = 2125220626 (mod 2415919104), clock 28, endpoint 12622358 + 14348907 z. -/
def route545 : Chain :=
  ⟨⟨2125220626, 2415919104⟩, 28, [], 28⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2125220626 2415919104 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 115656 (mod 131072): B = 2131782418 (mod 2415919104), clock 28, endpoint 37983989 + 43046721 z. -/
def route546 : Chain :=
  ⟨⟨2131782418, 2415919104⟩, 28, [], 28⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2131782418 2415919104 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 115704 (mod 131072): B = 2132667154 (mod 2415919104), clock 28, endpoint 1025993324 + 1162261467 z. -/
def route547 : Chain :=
  ⟨⟨2132667154, 2415919104⟩, 28, [], 28⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2132667154 2415919104 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 115753 (mod 131072): B = 2133570322 (mod 2415919104), clock 28, endpoint 342142607 + 387420489 z. -/
def route548 : Chain :=
  ⟨⟨2133570322, 2415919104⟩, 28, [], 28⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2133570322 2415919104 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 116220 (mod 131072): B = 2142178066 (mod 2415919104), clock 28, endpoint 38169218 + 43046721 z. -/
def route549 : Chain :=
  ⟨⟨2142178066, 2415919104⟩, 28, [], 28⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2142178066 2415919104 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 116457 (mod 131072): B = 2146546450 (mod 2415919104), clock 28, endpoint 344223479 + 387420489 z. -/
def route550 : Chain :=
  ⟨⟨2146546450, 2415919104⟩, 28, [], 28⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2146546450 2415919104 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 116741 (mod 131072): B = 2151781138 (mod 2415919104), clock 28, endpoint 115020974 + 129140163 z. -/
def route551 : Chain :=
  ⟨⟨2151781138, 2415919104⟩, 28, [], 28⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2151781138 2415919104 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 116777 (mod 131072): B = 2152444690 (mod 2415919104), clock 28, endpoint 1035507989 + 1162261467 z. -/
def route552 : Chain :=
  ⟨⟨2152444690, 2415919104⟩, 28, [], 28⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2152444690 2415919104 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 116876 (mod 131072): B = 2154269458 (mod 2415919104), clock 28, endpoint 12794888 + 14348907 z. -/
def route553 : Chain :=
  ⟨⟨2154269458, 2415919104⟩, 28, [], 28⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2154269458 2415919104 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 116980 (mod 131072): B = 2156186386 (mod 2415919104), clock 28, endpoint 12806273 + 14348907 z. -/
def route554 : Chain :=
  ⟨⟨2156186386, 2415919104⟩, 28, [], 28⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2156186386 2415919104 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 117124 (mod 131072): B = 2158840594 (mod 2415919104), clock 28, endpoint 346194992 + 387420489 z. -/
def route555 : Chain :=
  ⟨⟨2158840594, 2415919104⟩, 28, [], 28⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2158840594 2415919104 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 117188 (mod 131072): B = 2160020242 (mod 2415919104), clock 28, endpoint 115461389 + 129140163 z. -/
def route556 : Chain :=
  ⟨⟨2160020242, 2415919104⟩, 28, [], 28⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2160020242 2415919104 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 117292 (mod 131072): B = 2161937170 (mod 2415919104), clock 28, endpoint 115563854 + 129140163 z. -/
def route557 : Chain :=
  ⟨⟨2161937170, 2415919104⟩, 28, [], 28⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2161937170 2415919104 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 117721 (mod 131072): B = 2169844498 (mod 2415919104), clock 28, endpoint 115986530 + 129140163 z. -/
def route558 : Chain :=
  ⟨⟨2169844498, 2415919104⟩, 28, [], 28⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2169844498 2415919104 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 117816 (mod 131072): B = 2171595538 (mod 2415919104), clock 28, endpoint 116080130 + 129140163 z. -/
def route559 : Chain :=
  ⟨⟨2171595538, 2415919104⟩, 28, [], 28⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2171595538 2415919104 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 118648 (mod 131072): B = 2186930962 (mod 2415919104), clock 28, endpoint 116899868 + 129140163 z. -/
def route560 : Chain :=
  ⟨⟨2186930962, 2415919104⟩, 28, [], 28⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2186930962 2415919104 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 119533 (mod 131072): B = 2203243282 (mod 2415919104), clock 28, endpoint 13085759 + 14348907 z. -/
def route561 : Chain :=
  ⟨⟨2203243282, 2415919104⟩, 28, [], 28⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2203243282 2415919104 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 119692 (mod 131072): B = 2206173970 (mod 2415919104), clock 28, endpoint 13103165 + 14348907 z. -/
def route562 : Chain :=
  ⟨⟨2206173970, 2415919104⟩, 28, [], 28⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2206173970 2415919104 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 119949 (mod 131072): B = 2210910994 (mod 2415919104), clock 28, endpoint 118181693 + 129140163 z. -/
def route563 : Chain :=
  ⟨⟨2210910994, 2415919104⟩, 28, [], 28⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2210910994 2415919104 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 120180 (mod 131072): B = 2215168786 (mod 2415919104), clock 28, endpoint 39469763 + 43046721 z. -/
def route564 : Chain :=
  ⟨⟨2215168786, 2415919104⟩, 28, [], 28⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2215168786 2415919104 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 120184 (mod 131072): B = 2215242514 (mod 2415919104), clock 28, endpoint 39471077 + 43046721 z. -/
def route565 : Chain :=
  ⟨⟨2215242514, 2415919104⟩, 28, [], 28⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2215242514 2415919104 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 120260 (mod 131072): B = 2216643346 (mod 2415919104), clock 28, endpoint 13165346 + 14348907 z. -/
def route566 : Chain :=
  ⟨⟨2216643346, 2415919104⟩, 28, [], 28⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2216643346 2415919104 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 120366 (mod 131072): B = 2218597138 (mod 2415919104), clock 28, endpoint 4392317 + 4782969 z. -/
def route567 : Chain :=
  ⟨⟨2218597138, 2415919104⟩, 28, [], 28⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2218597138 2415919104 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 120380 (mod 131072): B = 2218855186 (mod 2415919104), clock 28, endpoint 118606340 + 129140163 z. -/
def route568 : Chain :=
  ⟨⟨2218855186, 2415919104⟩, 28, [], 28⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2218855186 2415919104 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 120513 (mod 131072): B = 2221306642 (mod 2415919104), clock 28, endpoint 118737380 + 129140163 z. -/
def route569 : Chain :=
  ⟨⟨2221306642, 2415919104⟩, 28, [], 28⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2221306642 2415919104 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 120518 (mod 131072): B = 2221398802 (mod 2415919104), clock 28, endpoint 39580769 + 43046721 z. -/
def route570 : Chain :=
  ⟨⟨2221398802, 2415919104⟩, 28, [], 28⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2221398802 2415919104 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 121103 (mod 131072): B = 2232181522 (mod 2415919104), clock 28, endpoint 13257632 + 14348907 z. -/
def route571 : Chain :=
  ⟨⟨2232181522, 2415919104⟩, 28, [], 28⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2232181522 2415919104 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 121196 (mod 131072): B = 2233895698 (mod 2415919104), clock 28, endpoint 39803438 + 43046721 z. -/
def route572 : Chain :=
  ⟨⟨2233895698, 2415919104⟩, 28, [], 28⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2233895698 2415919104 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 121591 (mod 131072): B = 2241176338 (mod 2415919104), clock 28, endpoint 39933164 + 43046721 z. -/
def route573 : Chain :=
  ⟨⟨2241176338, 2415919104⟩, 28, [], 28⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2241176338 2415919104 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 121717 (mod 131072): B = 2243498770 (mod 2415919104), clock 28, endpoint 119923634 + 129140163 z. -/
def route574 : Chain :=
  ⟨⟨2243498770, 2415919104⟩, 28, [], 28⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2243498770 2415919104 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 121726 (mod 131072): B = 2243664658 (mod 2415919104), clock 28, endpoint 13325834 + 14348907 z. -/
def route575 : Chain :=
  ⟨⟨2243664658, 2415919104⟩, 28, [], 28⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2243664658 2415919104 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 121793 (mod 131072): B = 2244899602 (mod 2415919104), clock 28, endpoint 119998514 + 129140163 z. -/
def route576 : Chain :=
  ⟨⟨2244899602, 2415919104⟩, 28, [], 28⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2244899602 2415919104 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 121977 (mod 131072): B = 2248291090 (mod 2415919104), clock 28, endpoint 360539405 + 387420489 z. -/
def route577 : Chain :=
  ⟨⟨2248291090, 2415919104⟩, 28, [], 28⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2248291090 2415919104 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 122334 (mod 131072): B = 2254871314 (mod 2415919104), clock 28, endpoint 40177181 + 43046721 z. -/
def route578 : Chain :=
  ⟨⟨2254871314, 2415919104⟩, 28, [], 28⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2254871314 2415919104 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 122349 (mod 131072): B = 2255147794 (mod 2415919104), clock 28, endpoint 13394036 + 14348907 z. -/
def route579 : Chain :=
  ⟨⟨2255147794, 2415919104⟩, 28, [], 28⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2255147794 2415919104 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 122497 (mod 131072): B = 2257875730 (mod 2415919104), clock 28, endpoint 40230713 + 43046721 z. -/
def route580 : Chain :=
  ⟨⟨2257875730, 2415919104⟩, 28, [], 28⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2257875730 2415919104 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 123299 (mod 131072): B = 2272658194 (mod 2415919104), clock 28, endpoint 40494107 + 43046721 z. -/
def route581 : Chain :=
  ⟨⟨2272658194, 2415919104⟩, 28, [], 28⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2272658194 2415919104 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 123308 (mod 131072): B = 2272824082 (mod 2415919104), clock 28, endpoint 13499021 + 14348907 z. -/
def route582 : Chain :=
  ⟨⟨2272824082, 2415919104⟩, 28, [], 28⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2272824082 2415919104 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 123377 (mod 131072): B = 2274095890 (mod 2415919104), clock 28, endpoint 121559168 + 129140163 z. -/
def route583 : Chain :=
  ⟨⟨2274095890, 2415919104⟩, 28, [], 28⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2274095890 2415919104 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 123452 (mod 131072): B = 2275478290 (mod 2415919104), clock 28, endpoint 364899188 + 387420489 z. -/
def route584 : Chain :=
  ⟨⟨2275478290, 2415919104⟩, 28, [], 28⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2275478290 2415919104 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 123745 (mod 131072): B = 2280878866 (mod 2415919104), clock 28, endpoint 40640582 + 43046721 z. -/
def route585 : Chain :=
  ⟨⟨2280878866, 2415919104⟩, 28, [], 28⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2280878866 2415919104 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 123793 (mod 131072): B = 2281763602 (mod 2415919104), clock 28, endpoint 121969037 + 129140163 z. -/
def route586 : Chain :=
  ⟨⟨2281763602, 2415919104⟩, 28, [], 28⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2281763602 2415919104 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 123812 (mod 131072): B = 2282113810 (mod 2415919104), clock 28, endpoint 40662587 + 43046721 z. -/
def route587 : Chain :=
  ⟨⟨2282113810, 2415919104⟩, 28, [], 28⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2282113810 2415919104 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 124273 (mod 131072): B = 2290610962 (mod 2415919104), clock 28, endpoint 367325885 + 387420489 z. -/
def route588 : Chain :=
  ⟨⟨2290610962, 2415919104⟩, 28, [], 28⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2290610962 2415919104 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 124847 (mod 131072): B = 2301190930 (mod 2415919104), clock 28, endpoint 13667501 + 14348907 z. -/
def route589 : Chain :=
  ⟨⟨2301190930, 2415919104⟩, 28, [], 28⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2301190930 2415919104 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 125096 (mod 131072): B = 2305780498 (mod 2415919104), clock 28, endpoint 369758495 + 387420489 z. -/
def route590 : Chain :=
  ⟨⟨2305780498, 2415919104⟩, 28, [], 28⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2305780498 2415919104 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 125494 (mod 131072): B = 2313116434 (mod 2415919104), clock 28, endpoint 41214989 + 43046721 z. -/
def route591 : Chain :=
  ⟨⟨2313116434, 2415919104⟩, 28, [], 28⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2313116434 2415919104 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 125820 (mod 131072): B = 2319125266 (mod 2415919104), clock 28, endpoint 123966161 + 129140163 z. -/
def route592 : Chain :=
  ⟨⟨2319125266, 2415919104⟩, 28, [], 28⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2319125266 2415919104 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 126229 (mod 131072): B = 2326663954 (mod 2415919104), clock 28, endpoint 41456378 + 43046721 z. -/
def route593 : Chain :=
  ⟨⟨2326663954, 2415919104⟩, 28, [], 28⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2326663954 2415919104 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 126455 (mod 131072): B = 2330829586 (mod 2415919104), clock 28, endpoint 41530601 + 43046721 z. -/
def route594 : Chain :=
  ⟨⟨2330829586, 2415919104⟩, 28, [], 28⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2330829586 2415919104 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 126504 (mod 131072): B = 2331732754 (mod 2415919104), clock 28, endpoint 373920239 + 387420489 z. -/
def route595 : Chain :=
  ⟨⟨2331732754, 2415919104⟩, 28, [], 28⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2331732754 2415919104 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 126509 (mod 131072): B = 2331824914 (mod 2415919104), clock 28, endpoint 124645007 + 129140163 z. -/
def route596 : Chain :=
  ⟨⟨2331824914, 2415919104⟩, 28, [], 28⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2331824914 2415919104 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 126625 (mod 131072): B = 2333963026 (mod 2415919104), clock 28, endpoint 124759298 + 129140163 z. -/
def route597 : Chain :=
  ⟨⟨2333963026, 2415919104⟩, 28, [], 28⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2333963026 2415919104 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 126744 (mod 131072): B = 2336156434 (mod 2415919104), clock 28, endpoint 41625515 + 43046721 z. -/
def route598 : Chain :=
  ⟨⟨2336156434, 2415919104⟩, 28, [], 28⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2336156434 2415919104 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 126820 (mod 131072): B = 2337557266 (mod 2415919104), clock 28, endpoint 13883492 + 14348907 z. -/
def route599 : Chain :=
  ⟨⟨2337557266, 2415919104⟩, 28, [], 28⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2337557266 2415919104 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 127028 (mod 131072): B = 2341391122 (mod 2415919104), clock 28, endpoint 125156360 + 129140163 z. -/
def route600 : Chain :=
  ⟨⟨2341391122, 2415919104⟩, 28, [], 28⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2341391122 2415919104 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 127221 (mod 131072): B = 2344948498 (mod 2415919104), clock 28, endpoint 125346512 + 129140163 z. -/
def route601 : Chain :=
  ⟨⟨2344948498, 2415919104⟩, 28, [], 28⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2344948498 2415919104 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 127248 (mod 131072): B = 2345446162 (mod 2415919104), clock 28, endpoint 125373116 + 129140163 z. -/
def route602 : Chain :=
  ⟨⟨2345446162, 2415919104⟩, 28, [], 28⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2345446162 2415919104 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 127416 (mod 131072): B = 2348542738 (mod 2415919104), clock 28, endpoint 41846213 + 43046721 z. -/
def route603 : Chain :=
  ⟨⟨2348542738, 2415919104⟩, 28, [], 28⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2348542738 2415919104 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 127486 (mod 131072): B = 2349832978 (mod 2415919104), clock 28, endpoint 125607611 + 129140163 z. -/
def route604 : Chain :=
  ⟨⟨2349832978, 2415919104⟩, 28, [], 28⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2349832978 2415919104 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 127673 (mod 131072): B = 2353279762 (mod 2415919104), clock 28, endpoint 125791850 + 129140163 z. -/
def route605 : Chain :=
  ⟨⟨2353279762, 2415919104⟩, 28, [], 28⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2353279762 2415919104 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 127753 (mod 131072): B = 2354754322 (mod 2415919104), clock 28, endpoint 377612012 + 387420489 z. -/
def route606 : Chain :=
  ⟨⟨2354754322, 2415919104⟩, 28, [], 28⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2354754322 2415919104 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 128286 (mod 131072): B = 2364578578 (mod 2415919104), clock 28, endpoint 14043980 + 14348907 z. -/
def route607 : Chain :=
  ⟨⟨2364578578, 2415919104⟩, 28, [], 28⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2364578578 2415919104 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 128465 (mod 131072): B = 2367877906 (mod 2415919104), clock 28, endpoint 126572177 + 129140163 z. -/
def route608 : Chain :=
  ⟨⟨2367877906, 2415919104⟩, 28, [], 28⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2367877906 2415919104 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 128604 (mod 131072): B = 2370439954 (mod 2415919104), clock 28, endpoint 126709130 + 129140163 z. -/
def route609 : Chain :=
  ⟨⟨2370439954, 2415919104⟩, 28, [], 28⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2370439954 2415919104 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 128622 (mod 131072): B = 2370771730 (mod 2415919104), clock 28, endpoint 14080763 + 14348907 z. -/
def route610 : Chain :=
  ⟨⟨2370771730, 2415919104⟩, 28, [], 28⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2370771730 2415919104 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 128633 (mod 131072): B = 2370974482 (mod 2415919104), clock 28, endpoint 380213102 + 387420489 z. -/
def route611 : Chain :=
  ⟨⟨2370974482, 2415919104⟩, 28, [], 28⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2370974482 2415919104 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 128750 (mod 131072): B = 2373131026 (mod 2415919104), clock 28, endpoint 14094776 + 14348907 z. -/
def route612 : Chain :=
  ⟨⟨2373131026, 2415919104⟩, 28, [], 28⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2373131026 2415919104 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 129169 (mod 131072): B = 2380854034 (mod 2415919104), clock 28, endpoint 42421934 + 43046721 z. -/
def route613 : Chain :=
  ⟨⟨2380854034, 2415919104⟩, 28, [], 28⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2380854034 2415919104 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 129257 (mod 131072): B = 2382476050 (mod 2415919104), clock 28, endpoint 127352504 + 129140163 z. -/
def route614 : Chain :=
  ⟨⟨2382476050, 2415919104⟩, 28, [], 28⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2382476050 2415919104 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 129697 (mod 131072): B = 2390586130 (mod 2415919104), clock 28, endpoint 14198447 + 14348907 z. -/
def route615 : Chain :=
  ⟨⟨2390586130, 2415919104⟩, 28, [], 28⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2390586130 2415919104 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 129784 (mod 131072): B = 2392189714 (mod 2415919104), clock 28, endpoint 383615210 + 387420489 z. -/
def route616 : Chain :=
  ⟨⟨2392189714, 2415919104⟩, 28, [], 28⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2392189714 2415919104 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 129785 (mod 131072): B = 2392208146 (mod 2415919104), clock 28, endpoint 127872722 + 129140163 z. -/
def route617 : Chain :=
  ⟨⟨2392208146, 2415919104⟩, 28, [], 28⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2392208146 2415919104 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 129868 (mod 131072): B = 2393738002 (mod 2415919104), clock 28, endpoint 14217167 + 14348907 z. -/
def route618 : Chain :=
  ⟨⟨2393738002, 2415919104⟩, 28, [], 28⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2393738002 2415919104 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 130100 (mod 131072): B = 2398014226 (mod 2415919104), clock 28, endpoint 14242565 + 14348907 z. -/
def route619 : Chain :=
  ⟨⟨2398014226, 2415919104⟩, 28, [], 28⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2398014226 2415919104 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 130293 (mod 131072): B = 2401571602 (mod 2415919104), clock 28, endpoint 385119704 + 387420489 z. -/
def route620 : Chain :=
  ⟨⟨2401571602, 2415919104⟩, 28, [], 28⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2401571602 2415919104 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 130320 (mod 131072): B = 2402069266 (mod 2415919104), clock 28, endpoint 14266649 + 14348907 z. -/
def route621 : Chain :=
  ⟨⟨2402069266, 2415919104⟩, 28, [], 28⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2402069266 2415919104 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 130564 (mod 131072): B = 2406566674 (mod 2415919104), clock 28, endpoint 14293361 + 14348907 z. -/
def route622 : Chain :=
  ⟨⟨2406566674, 2415919104⟩, 28, [], 28⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2406566674 2415919104 :=
  path (face J) hinv route622 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow5Depth17
