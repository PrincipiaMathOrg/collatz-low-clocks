import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,13) depth 18: 354 merged classes

Row (2,13) is `B = 4222738 + 4718592 n` (mali's V J map n-70e7a5cbda).
Depth <= 17 merged classes were formalized separately
(UnifiedMergedRow13Depth17 n-5d727ccb1c and earlier batches); these are the
minimal equal-clock merged classes at depth 18, excluding largest
subclasses:
n = 1003, 2222, 3294, 3719, 5499, 8427, 9782, 10835, 11271, 11834, 14827, 15382, 17315, 18123, 19011, 19363, 19459, 20534, 20590, 20731, 21499, 22023, 24098, 25334, 25513, 25739, 26123, 29698, 30486, 30795, 30923, 31198, 31682, 32502, 32968, 33283, 33675, 34050, 35099, 37150, 37257, 37259, 38747, 38859, 39926, 39966, 41291, 41347, 42235, 42563, 42742, 42806, 43003, 43275, 43779, 44683, 44766, 45238, 45315, 45435, 45467, 45646, 50206, 50299, 50562, 52034, 52046, 55891, 56387, 57142, 59211, 59811, 59925, 60139, 60323, 61579, 62639, 65291, 68427, 68539, 69942, 70478, 72246, 72587, 72683, 73735, 73922, 74062, 77927, 80123, 80726, 81090, 83458, 86390, 88059, 89563, 90755, 91208, 91358, 91529, 91643, 93494, 94539, 94914, 95542, 95654, 95802, 96950, 97027, 97179, 97673, 98106, 98142, 99067, 99394, 101120, 101154, 101938, 102416, 103312, 103599, 104827, 105410, 105672, 105726, 105794, 108162, 109771, 110158, 110539, 110987, 112206, 112395, 113594, 114038, 115746, 115963, 117056, 117739, 118018, 118094, 118795, 119234, 119350, 119354, 119582, 120839, 120843, 121206, 121402, 122091, 122560, 122923, 123219, 125298, 126518, 126971, 127298, 127453, 128007, 128571, 129126, 129302, 129570, 130498, 130795, 131174, 131275, 131618, 132043, 132146, 132154, 132611, 132843, 134454, 134475, 135258, 135406, 136758, 136843, 136963, 138247, 139339, 139448, 139938, 139976, 141827, 142898, 144054, 144427, 144539, 145210, 145358, 147702, 149520, 149643, 149688, 151374, 152770, 154006, 155035, 156539, 156858, 157579, 157986, 158510, 159802, 160314, 161667, 161803, 162435, 164126, 165154, 165371, 167130, 167602, 167606, 168770, 169163, 169359, 170840, 171074, 171755, 172073, 172578, 172955, 173987, 174280, 174557, 175106, 176651, 176777, 176974, 177099, 177474, 177910, 180683, 181014, 181691, 181895, 182171, 182866, 183171, 184506, 187426, 188107, 188662, 188930, 190330, 190978, 191227, 192167, 192347, 192374, 192686, 192818, 193694, 193867, 194131, 194603, 194610, 196355, 197826, 198430, 198802, 200409, 201026, 201299, 203899, 204027, 205003, 207875, 208283, 208566, 209475, 209543, 211230, 211963, 213033, 213634, 214088, 214395, 214978, 215123, 215682, 216011, 216122, 218155, 218334, 218562, 220553, 221707, 222208, 223291, 223515, 226882, 227563, 227939, 228118, 228491, 229259, 229611, 229710, 230422, 230979, 230985, 230990, 231938, 231979, 232315, 232482, 232715, 232915, 233251, 233347, 234574, 237931, 238264, 238563, 238582, 240374, 240826, 241531, 241714, 241718, 242050, 242426, 243207, 243934, 244914, 244936, 245579, 246786, 248118, 248142, 248219, 248882, 249347, 249995, 250763, 251670, 252702, 253083, 253218, 253818, 254411, 255979, 256130, 256306, 256642, 256899, 258846, 259122, 260619 (mod 262144).
Arms `B` and `9B-1` meet at equal clock 37, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 354/262144 of row parameter,
pairwise disjoint, disjoint from depth <= 17 classes and from
mali's largest paid row-13 class `n = 23 (mod 32)` (further
depth-18 minimal classes excluded as largest subclasses are listed
in the note). Ternary overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow13Depth18
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 1003 (mod 262144): B = 4736970514 (mod 1236950581248), clock 37, endpoint 13352834 + 3486784401 z. -/
def route0 : Chain :=
  ⟨⟨4736970514, 1236950581248⟩, 37, [], 37⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4736970514 1236950581248 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 2222 (mod 262144): B = 10488934162 (mod 1236950581248), clock 37, endpoint 9855596 + 1162261467 z. -/
def route1 : Chain :=
  ⟨⟨10488934162, 1236950581248⟩, 37, [], 37⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10488934162 1236950581248 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 3294 (mod 262144): B = 15547264786 (mod 1236950581248), clock 37, endpoint 14608496 + 1162261467 z. -/
def route2 : Chain :=
  ⟨⟨15547264786, 1236950581248⟩, 37, [], 37⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15547264786 1236950581248 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 3719 (mod 262144): B = 17552666386 (mod 1236950581248), clock 37, endpoint 16492808 + 1162261467 z. -/
def route3 : Chain :=
  ⟨⟨17552666386, 1236950581248⟩, 37, [], 37⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17552666386 1236950581248 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 5499 (mod 262144): B = 25951760146 (mod 1236950581248), clock 37, endpoint 219462752 + 10460353203 z. -/
def route4 : Chain :=
  ⟨⟨25951760146, 1236950581248⟩, 37, [], 37⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25951760146 1236950581248 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 8427 (mod 262144): B = 39767797522 (mod 1236950581248), clock 37, endpoint 37366553 + 1162261467 z. -/
def route5 : Chain :=
  ⟨⟨39767797522, 1236950581248⟩, 37, [], 37⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39767797522 1236950581248 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 9782 (mod 262144): B = 46161489682 (mod 1236950581248), clock 37, endpoint 130122551 + 3486784401 z. -/
def route6 : Chain :=
  ⟨⟨46161489682, 1236950581248⟩, 37, [], 37⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46161489682 1236950581248 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 10835 (mod 262144): B = 51130167058 (mod 1236950581248), clock 37, endpoint 144128531 + 3486784401 z. -/
def route7 : Chain :=
  ⟨⟨51130167058, 1236950581248⟩, 37, [], 37⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51130167058 1236950581248 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 11271 (mod 262144): B = 53187473170 (mod 1236950581248), clock 37, endpoint 149927780 + 3486784401 z. -/
def route8 : Chain :=
  ⟨⟨53187473170, 1236950581248⟩, 37, [], 37⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53187473170 1236950581248 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 11834 (mod 262144): B = 55844040466 (mod 1236950581248), clock 37, endpoint 157416257 + 3486784401 z. -/
def route9 : Chain :=
  ⟨⟨55844040466, 1236950581248⟩, 37, [], 37⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55844040466 1236950581248 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 14827 (mod 262144): B = 69966786322 (mod 1236950581248), clock 37, endpoint 65742077 + 1162261467 z. -/
def route10 : Chain :=
  ⟨⟨69966786322, 1236950581248⟩, 37, [], 37⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69966786322 1236950581248 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 15382 (mod 262144): B = 72585604882 (mod 1236950581248), clock 37, endpoint 68202767 + 1162261467 z. -/
def route11 : Chain :=
  ⟨⟨72585604882, 1236950581248⟩, 37, [], 37⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72585604882 1236950581248 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 17315 (mod 262144): B = 81706643218 (mod 1236950581248), clock 37, endpoint 76773062 + 1162261467 z. -/
def route12 : Chain :=
  ⟨⟨81706643218, 1236950581248⟩, 37, [], 37⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81706643218 1236950581248 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 18123 (mod 262144): B = 85519265554 (mod 1236950581248), clock 37, endpoint 241066415 + 3486784401 z. -/
def route13 : Chain :=
  ⟨⟨85519265554, 1236950581248⟩, 37, [], 37⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85519265554 1236950581248 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 19011 (mod 262144): B = 89709375250 (mod 1236950581248), clock 37, endpoint 252877727 + 3486784401 z. -/
def route14 : Chain :=
  ⟨⟨89709375250, 1236950581248⟩, 37, [], 37⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89709375250 1236950581248 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 19363 (mod 262144): B = 91370319634 (mod 1236950581248), clock 37, endpoint 257559689 + 3486784401 z. -/
def route15 : Chain :=
  ⟨⟨91370319634, 1236950581248⟩, 37, [], 37⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91370319634 1236950581248 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 19459 (mod 262144): B = 91823304466 (mod 1236950581248), clock 37, endpoint 776509760 + 10460353203 z. -/
def route16 : Chain :=
  ⟨⟨91823304466, 1236950581248⟩, 37, [], 37⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91823304466 1236950581248 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 20534 (mod 262144): B = 96895790866 (mod 1236950581248), clock 37, endpoint 91045064 + 1162261467 z. -/
def route17 : Chain :=
  ⟨⟨96895790866, 1236950581248⟩, 37, [], 37⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96895790866 1236950581248 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 20590 (mod 262144): B = 97160032018 (mod 1236950581248), clock 37, endpoint 30431117 + 387420489 z. -/
def route18 : Chain :=
  ⟨⟨97160032018, 1236950581248⟩, 37, [], 37⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97160032018 1236950581248 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 20731 (mod 262144): B = 97825353490 (mod 1236950581248), clock 37, endpoint 275755493 + 3486784401 z. -/
def route19 : Chain :=
  ⟨⟨97825353490, 1236950581248⟩, 37, [], 37⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97825353490 1236950581248 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 21499 (mod 262144): B = 101449232146 (mod 1236950581248), clock 37, endpoint 285970682 + 3486784401 z. -/
def route20 : Chain :=
  ⟨⟨101449232146, 1236950581248⟩, 37, [], 37⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101449232146 1236950581248 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 22023 (mod 262144): B = 103921774354 (mod 1236950581248), clock 37, endpoint 97646807 + 1162261467 z. -/
def route21 : Chain :=
  ⟨⟨103921774354, 1236950581248⟩, 37, [], 37⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103921774354 1236950581248 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 24098 (mod 262144): B = 113712852754 (mod 1236950581248), clock 37, endpoint 320540051 + 3486784401 z. -/
def route22 : Chain :=
  ⟨⟨113712852754, 1236950581248⟩, 37, [], 37⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113712852754 1236950581248 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 25334 (mod 262144): B = 119545032466 (mod 1236950581248), clock 37, endpoint 112326707 + 1162261467 z. -/
def route23 : Chain :=
  ⟨⟨119545032466, 1236950581248⟩, 37, [], 37⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119545032466 1236950581248 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 25513 (mod 262144): B = 120389660434 (mod 1236950581248), clock 37, endpoint 339361004 + 3486784401 z. -/
def route24 : Chain :=
  ⟨⟨120389660434, 1236950581248⟩, 37, [], 37⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 120389660434 1236950581248 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 25739 (mod 262144): B = 121456062226 (mod 1236950581248), clock 37, endpoint 1027101107 + 10460353203 z. -/
def route25 : Chain :=
  ⟨⟨121456062226, 1236950581248⟩, 37, [], 37⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121456062226 1236950581248 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 26123 (mod 262144): B = 123268001554 (mod 1236950581248), clock 37, endpoint 3127271672 + 31381059609 z. -/
def route26 : Chain :=
  ⟨⟨123268001554, 1236950581248⟩, 37, [], 37⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123268001554 1236950581248 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 29698 (mod 262144): B = 140136967954 (mod 1236950581248), clock 37, endpoint 1185077405 + 10460353203 z. -/
def route27 : Chain :=
  ⟨⟨140136967954, 1236950581248⟩, 37, [], 37⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140136967954 1236950581248 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 30486 (mod 262144): B = 143855218450 (mod 1236950581248), clock 37, endpoint 135169004 + 1162261467 z. -/
def route28 : Chain :=
  ⟨⟨143855218450, 1236950581248⟩, 37, [], 37⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143855218450 1236950581248 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 30795 (mod 262144): B = 145313263378 (mod 1236950581248), clock 37, endpoint 1228851083 + 10460353203 z. -/
def route29 : Chain :=
  ⟨⟨145313263378, 1236950581248⟩, 37, [], 37⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145313263378 1236950581248 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 30923 (mod 262144): B = 145917243154 (mod 1236950581248), clock 37, endpoint 3701876033 + 31381059609 z. -/
def route30 : Chain :=
  ⟨⟨145917243154, 1236950581248⟩, 37, [], 37⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145917243154 1236950581248 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 31198 (mod 262144): B = 147214855954 (mod 1236950581248), clock 37, endpoint 138325781 + 1162261467 z. -/
def route31 : Chain :=
  ⟨⟨147214855954, 1236950581248⟩, 37, [], 37⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147214855954 1236950581248 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 31682 (mod 262144): B = 149498654482 (mod 1236950581248), clock 37, endpoint 421415039 + 3486784401 z. -/
def route32 : Chain :=
  ⟨⟨149498654482, 1236950581248⟩, 37, [], 37⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149498654482 1236950581248 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 32502 (mod 262144): B = 153367899922 (mod 1236950581248), clock 37, endpoint 48035765 + 387420489 z. -/
def route33 : Chain :=
  ⟨⟨153367899922, 1236950581248⟩, 37, [], 37⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 153367899922 1236950581248 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 32968 (mod 262144): B = 155566763794 (mod 1236950581248), clock 37, endpoint 48724463 + 387420489 z. -/
def route34 : Chain :=
  ⟨⟨155566763794, 1236950581248⟩, 37, [], 37⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 155566763794 1236950581248 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 33283 (mod 262144): B = 157053120274 (mod 1236950581248), clock 37, endpoint 1328129948 + 10460353203 z. -/
def route35 : Chain :=
  ⟨⟨157053120274, 1236950581248⟩, 37, [], 37⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 157053120274 1236950581248 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 33675 (mod 262144): B = 158902808338 (mod 1236950581248), clock 37, endpoint 1343771957 + 10460353203 z. -/
def route36 : Chain :=
  ⟨⟨158902808338, 1236950581248⟩, 37, [], 37⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 158902808338 1236950581248 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 34050 (mod 262144): B = 160672280338 (mod 1236950581248), clock 37, endpoint 452911871 + 3486784401 z. -/
def route37 : Chain :=
  ⟨⟨160672280338, 1236950581248⟩, 37, [], 37⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 160672280338 1236950581248 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 35099 (mod 262144): B = 165622083346 (mod 1236950581248), clock 37, endpoint 1400593943 + 10460353203 z. -/
def route38 : Chain :=
  ⟨⟨165622083346, 1236950581248⟩, 37, [], 37⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 165622083346 1236950581248 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 37150 (mod 262144): B = 175299915538 (mod 1236950581248), clock 37, endpoint 494145056 + 3486784401 z. -/
def route39 : Chain :=
  ⟨⟨175299915538, 1236950581248⟩, 37, [], 37⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 175299915538 1236950581248 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 37257 (mod 262144): B = 175804804882 (mod 1236950581248), clock 37, endpoint 165189422 + 1162261467 z. -/
def route40 : Chain :=
  ⟨⟨175804804882, 1236950581248⟩, 37, [], 37⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 175804804882 1236950581248 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 37259 (mod 262144): B = 175814242066 (mod 1236950581248), clock 37, endpoint 495594866 + 3486784401 z. -/
def route41 : Chain :=
  ⟨⟨175814242066, 1236950581248⟩, 37, [], 37⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 175814242066 1236950581248 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 38747 (mod 262144): B = 182835506962 (mod 1236950581248), clock 37, endpoint 1546160381 + 10460353203 z. -/
def route42 : Chain :=
  ⟨⟨182835506962, 1236950581248⟩, 37, [], 37⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 182835506962 1236950581248 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 38859 (mod 262144): B = 183363989266 (mod 1236950581248), clock 37, endpoint 516876509 + 3486784401 z. -/
def route43 : Chain :=
  ⟨⟨183363989266, 1236950581248⟩, 37, [], 37⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 183363989266 1236950581248 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 39926 (mod 262144): B = 188398726930 (mod 1236950581248), clock 37, endpoint 531068705 + 3486784401 z. -/
def route44 : Chain :=
  ⟨⟨188398726930, 1236950581248⟩, 37, [], 37⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 188398726930 1236950581248 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 39966 (mod 262144): B = 188587470610 (mod 1236950581248), clock 37, endpoint 59066750 + 387420489 z. -/
def route45 : Chain :=
  ⟨⟨188587470610, 1236950581248⟩, 37, [], 37⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 188587470610 1236950581248 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 41291 (mod 262144): B = 194839605010 (mod 1236950581248), clock 37, endpoint 4943021456 + 31381059609 z. -/
def route46 : Chain :=
  ⟨⟨194839605010, 1236950581248⟩, 37, [], 37⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 194839605010 1236950581248 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 41347 (mod 262144): B = 195103846162 (mod 1236950581248), clock 37, endpoint 549969464 + 3486784401 z. -/
def route47 : Chain :=
  ⟨⟨195103846162, 1236950581248⟩, 37, [], 37⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 195103846162 1236950581248 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 42235 (mod 262144): B = 199293955858 (mod 1236950581248), clock 37, endpoint 561780776 + 3486784401 z. -/
def route48 : Chain :=
  ⟨⟨199293955858, 1236950581248⟩, 37, [], 37⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 199293955858 1236950581248 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 42563 (mod 262144): B = 200841654034 (mod 1236950581248), clock 37, endpoint 1698430538 + 10460353203 z. -/
def route49 : Chain :=
  ⟨⟨200841654034, 1236950581248⟩, 37, [], 37⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 200841654034 1236950581248 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 42742 (mod 262144): B = 201686282002 (mod 1236950581248), clock 37, endpoint 189508133 + 1162261467 z. -/
def route50 : Chain :=
  ⟨⟨201686282002, 1236950581248⟩, 37, [], 37⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 201686282002 1236950581248 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 42806 (mod 262144): B = 201988271890 (mod 1236950581248), clock 37, endpoint 63263963 + 387420489 z. -/
def route51 : Chain :=
  ⟨⟨201988271890, 1236950581248⟩, 37, [], 37⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 201988271890 1236950581248 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 43003 (mod 262144): B = 202917834514 (mod 1236950581248), clock 37, endpoint 571995965 + 3486784401 z. -/
def route52 : Chain :=
  ⟨⟨202917834514, 1236950581248⟩, 37, [], 37⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 202917834514 1236950581248 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 43275 (mod 262144): B = 204201291538 (mod 1236950581248), clock 37, endpoint 15541573781 + 94143178827 z. -/
def route53 : Chain :=
  ⟨⟨204201291538, 1236950581248⟩, 37, [], 37⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 204201291538 1236950581248 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 43779 (mod 262144): B = 206579461906 (mod 1236950581248), clock 37, endpoint 5240858051 + 31381059609 z. -/
def route54 : Chain :=
  ⟨⟨206579461906, 1236950581248⟩, 37, [], 37⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 206579461906 1236950581248 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 44683 (mod 262144): B = 210845069074 (mod 1236950581248), clock 37, endpoint 198113897 + 1162261467 z. -/
def route55 : Chain :=
  ⟨⟨210845069074, 1236950581248⟩, 37, [], 37⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 210845069074 1236950581248 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 44766 (mod 262144): B = 211236712210 (mod 1236950581248), clock 37, endpoint 66160631 + 387420489 z. -/
def route56 : Chain :=
  ⟨⟨211236712210, 1236950581248⟩, 37, [], 37⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 211236712210 1236950581248 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 45238 (mod 262144): B = 213463887634 (mod 1236950581248), clock 37, endpoint 200574587 + 1162261467 z. -/
def route57 : Chain :=
  ⟨⟨213463887634, 1236950581248⟩, 37, [], 37⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 213463887634 1236950581248 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 45315 (mod 262144): B = 213827219218 (mod 1236950581248), clock 37, endpoint 602747939 + 3486784401 z. -/
def route58 : Chain :=
  ⟨⟨213827219218, 1236950581248⟩, 37, [], 37⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 213827219218 1236950581248 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 45435 (mod 262144): B = 214393450258 (mod 1236950581248), clock 37, endpoint 604344062 + 3486784401 z. -/
def route59 : Chain :=
  ⟨⟨214393450258, 1236950581248⟩, 37, [], 37⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 214393450258 1236950581248 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 45467 (mod 262144): B = 214544445202 (mod 1236950581248), clock 37, endpoint 1814309084 + 10460353203 z. -/
def route60 : Chain :=
  ⟨⟨214544445202, 1236950581248⟩, 37, [], 37⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 214544445202 1236950581248 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 45646 (mod 262144): B = 215389073170 (mod 1236950581248), clock 37, endpoint 67461176 + 387420489 z. -/
def route61 : Chain :=
  ⟨⟨215389073170, 1236950581248⟩, 37, [], 37⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 215389073170 1236950581248 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 50206 (mod 262144): B = 236905852690 (mod 1236950581248), clock 37, endpoint 222601088 + 1162261467 z. -/
def route62 : Chain :=
  ⟨⟨236905852690, 1236950581248⟩, 37, [], 37⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 236905852690 1236950581248 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 50299 (mod 262144): B = 237344681746 (mod 1236950581248), clock 37, endpoint 2007120770 + 10460353203 z. -/
def route63 : Chain :=
  ⟨⟨237344681746, 1236950581248⟩, 37, [], 37⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 237344681746 1236950581248 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 50562 (mod 262144): B = 238585671442 (mod 1236950581248), clock 37, endpoint 672538427 + 3486784401 z. -/
def route64 : Chain :=
  ⟨⟨238585671442, 1236950581248⟩, 37, [], 37⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 238585671442 1236950581248 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 52034 (mod 262144): B = 245531438866 (mod 1236950581248), clock 37, endpoint 2076352616 + 10460353203 z. -/
def route65 : Chain :=
  ⟨⟨245531438866, 1236950581248⟩, 37, [], 37⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 245531438866 1236950581248 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 52046 (mod 262144): B = 245588061970 (mod 1236950581248), clock 37, endpoint 25639895 + 129140163 z. -/
def route66 : Chain :=
  ⟨⟨245588061970, 1236950581248⟩, 37, [], 37⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 245588061970 1236950581248 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 55891 (mod 262144): B = 263731048210 (mod 1236950581248), clock 37, endpoint 2230258799 + 10460353203 z. -/
def route67 : Chain :=
  ⟨⟨263731048210, 1236950581248⟩, 37, [], 37⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 263731048210 1236950581248 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 56387 (mod 262144): B = 266071469842 (mod 1236950581248), clock 37, endpoint 2250050726 + 10460353203 z. -/
def route68 : Chain :=
  ⟨⟨266071469842, 1236950581248⟩, 37, [], 37⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 266071469842 1236950581248 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 57142 (mod 262144): B = 269634006802 (mod 1236950581248), clock 37, endpoint 253353062 + 1162261467 z. -/
def route69 : Chain :=
  ⟨⟨269634006802, 1236950581248⟩, 37, [], 37⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 269634006802 1236950581248 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 59211 (mod 262144): B = 279396773650 (mod 1236950581248), clock 37, endpoint 2362737026 + 10460353203 z. -/
def route70 : Chain :=
  ⟨⟨279396773650, 1236950581248⟩, 37, [], 37⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 279396773650 1236950581248 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 59811 (mod 262144): B = 282227928850 (mod 1236950581248), clock 37, endpoint 795559625 + 3486784401 z. -/
def route71 : Chain :=
  ⟨⟨282227928850, 1236950581248⟩, 37, [], 37⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 282227928850 1236950581248 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 59925 (mod 262144): B = 282765848338 (mod 1236950581248), clock 37, endpoint 265691981 + 1162261467 z. -/
def route72 : Chain :=
  ⟨⟨282765848338, 1236950581248⟩, 37, [], 37⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 282765848338 1236950581248 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 60139 (mod 262144): B = 283775627026 (mod 1236950581248), clock 37, endpoint 266640788 + 1162261467 z. -/
def route73 : Chain :=
  ⟨⟨283775627026, 1236950581248⟩, 37, [], 37⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 283775627026 1236950581248 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 60323 (mod 262144): B = 284643847954 (mod 1236950581248), clock 37, endpoint 267456584 + 1162261467 z. -/
def route74 : Chain :=
  ⟨⟨284643847954, 1236950581248⟩, 37, [], 37⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 284643847954 1236950581248 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 61579 (mod 262144): B = 290570399506 (mod 1236950581248), clock 37, endpoint 2457227522 + 10460353203 z. -/
def route75 : Chain :=
  ⟨⟨290570399506, 1236950581248⟩, 37, [], 37⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 290570399506 1236950581248 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 62639 (mod 262144): B = 295572107026 (mod 1236950581248), clock 37, endpoint 833174930 + 3486784401 z. -/
def route76 : Chain :=
  ⟨⟨295572107026, 1236950581248⟩, 37, [], 37⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 295572107026 1236950581248 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 65291 (mod 262144): B = 308085813010 (mod 1236950581248), clock 37, endpoint 289483085 + 1162261467 z. -/
def route77 : Chain :=
  ⟨⟨308085813010, 1236950581248⟩, 37, [], 37⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 308085813010 1236950581248 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 68427 (mod 262144): B = 322883317522 (mod 1236950581248), clock 37, endpoint 2730483818 + 10460353203 z. -/
def route78 : Chain :=
  ⟨⟨322883317522, 1236950581248⟩, 37, [], 37⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 322883317522 1236950581248 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 68539 (mod 262144): B = 323411799826 (mod 1236950581248), clock 37, endpoint 911650988 + 3486784401 z. -/
def route79 : Chain :=
  ⟨⟨323411799826, 1236950581248⟩, 37, [], 37⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 323411799826 1236950581248 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 69942 (mod 262144): B = 330031984402 (mod 1236950581248), clock 37, endpoint 310104110 + 1162261467 z. -/
def route80 : Chain :=
  ⟨⟨330031984402, 1236950581248⟩, 37, [], 37⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 330031984402 1236950581248 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 70478 (mod 262144): B = 332561149714 (mod 1236950581248), clock 37, endpoint 104160188 + 387420489 z. -/
def route81 : Chain :=
  ⟨⟨332561149714, 1236950581248⟩, 37, [], 37⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 332561149714 1236950581248 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 72246 (mod 262144): B = 340903620370 (mod 1236950581248), clock 37, endpoint 320319299 + 1162261467 z. -/
def route82 : Chain :=
  ⟨⟨340903620370, 1236950581248⟩, 37, [], 37⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 340903620370 1236950581248 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 72587 (mod 262144): B = 342512660242 (mod 1236950581248), clock 37, endpoint 321831182 + 1162261467 z. -/
def route83 : Chain :=
  ⟨⟨342512660242, 1236950581248⟩, 37, [], 37⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 342512660242 1236950581248 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 72683 (mod 262144): B = 342965645074 (mod 1236950581248), clock 37, endpoint 966770444 + 3486784401 z. -/
def route84 : Chain :=
  ⟨⟨342965645074, 1236950581248⟩, 37, [], 37⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 342965645074 1236950581248 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 73735 (mod 262144): B = 347929603858 (mod 1236950581248), clock 37, endpoint 326921042 + 1162261467 z. -/
def route85 : Chain :=
  ⟨⟨347929603858, 1236950581248⟩, 37, [], 37⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 347929603858 1236950581248 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 73922 (mod 262144): B = 348811980562 (mod 1236950581248), clock 37, endpoint 983250416 + 3486784401 z. -/
def route86 : Chain :=
  ⟨⟨348811980562, 1236950581248⟩, 37, [], 37⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 348811980562 1236950581248 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 74062 (mod 262144): B = 349472583442 (mod 1236950581248), clock 37, endpoint 36485651 + 129140163 z. -/
def route87 : Chain :=
  ⟨⟨349472583442, 1236950581248⟩, 37, [], 37⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 349472583442 1236950581248 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 77927 (mod 262144): B = 367709941522 (mod 1236950581248), clock 37, endpoint 1036521029 + 3486784401 z. -/
def route88 : Chain :=
  ⟨⟨367709941522, 1236950581248⟩, 37, [], 37⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 367709941522 1236950581248 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 80123 (mod 262144): B = 378071969554 (mod 1236950581248), clock 37, endpoint 3197190251 + 10460353203 z. -/
def route89 : Chain :=
  ⟨⟨378071969554, 1236950581248⟩, 37, [], 37⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 378071969554 1236950581248 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 80726 (mod 262144): B = 380917280530 (mod 1236950581248), clock 37, endpoint 357916868 + 1162261467 z. -/
def route90 : Chain :=
  ⟨⟨380917280530, 1236950581248⟩, 37, [], 37⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 380917280530 1236950581248 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 81090 (mod 262144): B = 382634848018 (mod 1236950581248), clock 37, endpoint 1078592177 + 3486784401 z. -/
def route91 : Chain :=
  ⟨⟨382634848018, 1236950581248⟩, 37, [], 37⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 382634848018 1236950581248 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 83458 (mod 262144): B = 393808473874 (mod 1236950581248), clock 37, endpoint 1110089009 + 3486784401 z. -/
def route92 : Chain :=
  ⟨⟨393808473874, 1236950581248⟩, 37, [], 37⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 393808473874 1236950581248 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 86390 (mod 262144): B = 407643385618 (mod 1236950581248), clock 37, endpoint 1149087620 + 3486784401 z. -/
def route93 : Chain :=
  ⟨⟨407643385618, 1236950581248⟩, 37, [], 37⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 407643385618 1236950581248 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 88059 (mod 262144): B = 415518715666 (mod 1236950581248), clock 37, endpoint 3513861101 + 10460353203 z. -/
def route94 : Chain :=
  ⟨⟨415518715666, 1236950581248⟩, 37, [], 37⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 415518715666 1236950581248 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 89563 (mod 262144): B = 422615478034 (mod 1236950581248), clock 37, endpoint 3573875333 + 10460353203 z. -/
def route95 : Chain :=
  ⟨⟨422615478034, 1236950581248⟩, 37, [], 37⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 422615478034 1236950581248 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 90755 (mod 262144): B = 428240039698 (mod 1236950581248), clock 37, endpoint 1207146602 + 3486784401 z. -/
def route96 : Chain :=
  ⟨⟨428240039698, 1236950581248⟩, 37, [], 37⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 428240039698 1236950581248 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 91208 (mod 262144): B = 430377561874 (mod 1236950581248), clock 37, endpoint 404390657 + 1162261467 z. -/
def route97 : Chain :=
  ⟨⟨430377561874, 1236950581248⟩, 37, [], 37⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 430377561874 1236950581248 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 91358 (mod 262144): B = 431085350674 (mod 1236950581248), clock 37, endpoint 1215167123 + 3486784401 z. -/
def route98 : Chain :=
  ⟨⟨431085350674, 1236950581248⟩, 37, [], 37⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 431085350674 1236950581248 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 91529 (mod 262144): B = 431892229906 (mod 1236950581248), clock 37, endpoint 135271289 + 387420489 z. -/
def route99 : Chain :=
  ⟨⟨431892229906, 1236950581248⟩, 37, [], 37⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 431892229906 1236950581248 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 91643 (mod 262144): B = 432430149394 (mod 1236950581248), clock 37, endpoint 1218957914 + 3486784401 z. -/
def route100 : Chain :=
  ⟨⟨432430149394, 1236950581248⟩, 37, [], 37⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 432430149394 1236950581248 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 93494 (mod 262144): B = 441164263186 (mod 1236950581248), clock 37, endpoint 1243578116 + 3486784401 z. -/
def route101 : Chain :=
  ⟨⟨441164263186, 1236950581248⟩, 37, [], 37⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 441164263186 1236950581248 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 94539 (mod 262144): B = 446095191826 (mod 1236950581248), clock 37, endpoint 3772433063 + 10460353203 z. -/
def route102 : Chain :=
  ⟨⟨446095191826, 1236950581248⟩, 37, [], 37⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 446095191826 1236950581248 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 94914 (mod 262144): B = 447864663826 (mod 1236950581248), clock 37, endpoint 420821858 + 1162261467 z. -/
def route103 : Chain :=
  ⟨⟨447864663826, 1236950581248⟩, 37, [], 37⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 447864663826 1236950581248 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 95542 (mod 262144): B = 450827939602 (mod 1236950581248), clock 37, endpoint 3812455856 + 10460353203 z. -/
def route104 : Chain :=
  ⟨⟨450827939602, 1236950581248⟩, 37, [], 37⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 450827939602 1236950581248 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 95654 (mod 262144): B = 451356421906 (mod 1236950581248), clock 37, endpoint 424102778 + 1162261467 z. -/
def route105 : Chain :=
  ⟨⟨451356421906, 1236950581248⟩, 37, [], 37⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 451356421906 1236950581248 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 95802 (mod 262144): B = 452054773522 (mod 1236950581248), clock 37, endpoint 424758962 + 1162261467 z. -/
def route106 : Chain :=
  ⟨⟨452054773522, 1236950581248⟩, 37, [], 37⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 452054773522 1236950581248 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 96950 (mod 262144): B = 457471717138 (mod 1236950581248), clock 37, endpoint 429848822 + 1162261467 z. -/
def route107 : Chain :=
  ⟨⟨457471717138, 1236950581248⟩, 37, [], 37⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 457471717138 1236950581248 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 97027 (mod 262144): B = 457835048722 (mod 1236950581248), clock 37, endpoint 3871711928 + 10460353203 z. -/
def route108 : Chain :=
  ⟨⟨457835048722, 1236950581248⟩, 37, [], 37⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 457835048722 1236950581248 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 97179 (mod 262144): B = 458552274706 (mod 1236950581248), clock 37, endpoint 3877777196 + 10460353203 z. -/
def route109 : Chain :=
  ⟨⟨458552274706, 1236950581248⟩, 37, [], 37⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 458552274706 1236950581248 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 97673 (mod 262144): B = 460883259154 (mod 1236950581248), clock 37, endpoint 433054370 + 1162261467 z. -/
def route110 : Chain :=
  ⟨⟨460883259154, 1236950581248⟩, 37, [], 37⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 460883259154 1236950581248 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 98106 (mod 262144): B = 462926409490 (mod 1236950581248), clock 37, endpoint 434974151 + 1162261467 z. -/
def route111 : Chain :=
  ⟨⟨462926409490, 1236950581248⟩, 37, [], 37⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 462926409490 1236950581248 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 98142 (mod 262144): B = 463096278802 (mod 1236950581248), clock 37, endpoint 435133763 + 1162261467 z. -/
def route112 : Chain :=
  ⟨⟨463096278802, 1236950581248⟩, 37, [], 37⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 463096278802 1236950581248 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 99067 (mod 262144): B = 467460976402 (mod 1236950581248), clock 37, endpoint 439234913 + 1162261467 z. -/
def route113 : Chain :=
  ⟨⟨467460976402, 1236950581248⟩, 37, [], 37⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 467460976402 1236950581248 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 99394 (mod 262144): B = 469003955986 (mod 1236950581248), clock 37, endpoint 1322054174 + 3486784401 z. -/
def route114 : Chain :=
  ⟨⟨469003955986, 1236950581248⟩, 37, [], 37⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 469003955986 1236950581248 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 101120 (mod 262144): B = 477148245778 (mod 1236950581248), clock 37, endpoint 448337249 + 1162261467 z. -/
def route115 : Chain :=
  ⟨⟨477148245778, 1236950581248⟩, 37, [], 37⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 477148245778 1236950581248 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 101154 (mod 262144): B = 477308677906 (mod 1236950581248), clock 37, endpoint 1345463981 + 3486784401 z. -/
def route116 : Chain :=
  ⟨⟨477308677906, 1236950581248⟩, 37, [], 37⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 477308677906 1236950581248 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 101938 (mod 262144): B = 481008054034 (mod 1236950581248), clock 37, endpoint 1355891987 + 3486784401 z. -/
def route117 : Chain :=
  ⟨⟨481008054034, 1236950581248⟩, 37, [], 37⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 481008054034 1236950581248 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 102416 (mod 262144): B = 483263541010 (mod 1236950581248), clock 37, endpoint 454083293 + 1162261467 z. -/
def route118 : Chain :=
  ⟨⟨483263541010, 1236950581248⟩, 37, [], 37⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 483263541010 1236950581248 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 103312 (mod 262144): B = 487491399442 (mod 1236950581248), clock 37, endpoint 458055866 + 1162261467 z. -/
def route119 : Chain :=
  ⟨⟨487491399442, 1236950581248⟩, 37, [], 37⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 487491399442 1236950581248 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 103599 (mod 262144): B = 488845635346 (mod 1236950581248), clock 37, endpoint 459328331 + 1162261467 z. -/
def route120 : Chain :=
  ⟨⟨488845635346, 1236950581248⟩, 37, [], 37⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 488845635346 1236950581248 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 104827 (mod 262144): B = 494640066322 (mod 1236950581248), clock 37, endpoint 4182955958 + 10460353203 z. -/
def route121 : Chain :=
  ⟨⟨494640066322, 1236950581248⟩, 37, [], 37⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 494640066322 1236950581248 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 105410 (mod 262144): B = 497391005458 (mod 1236950581248), clock 37, endpoint 4206219455 + 10460353203 z. -/
def route122 : Chain :=
  ⟨⟨497391005458, 1236950581248⟩, 37, [], 37⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 497391005458 1236950581248 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 105672 (mod 262144): B = 498627276562 (mod 1236950581248), clock 37, endpoint 156173114 + 387420489 z. -/
def route123 : Chain :=
  ⟨⟨498627276562, 1236950581248⟩, 37, [], 37⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 498627276562 1236950581248 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 105726 (mod 262144): B = 498882080530 (mod 1236950581248), clock 37, endpoint 52084307 + 129140163 z. -/
def route124 : Chain :=
  ⟨⟨498882080530, 1236950581248⟩, 37, [], 37⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 498882080530 1236950581248 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 105794 (mod 262144): B = 499202944786 (mod 1236950581248), clock 37, endpoint 1407180746 + 3486784401 z. -/
def route125 : Chain :=
  ⟨⟨499202944786, 1236950581248⟩, 37, [], 37⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 499202944786 1236950581248 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 108162 (mod 262144): B = 510376570642 (mod 1236950581248), clock 37, endpoint 1438677578 + 3486784401 z. -/
def route126 : Chain :=
  ⟨⟨510376570642, 1236950581248⟩, 37, [], 37⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 510376570642 1236950581248 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 109771 (mod 262144): B = 517968785170 (mod 1236950581248), clock 37, endpoint 1460078930 + 3486784401 z. -/
def route127 : Chain :=
  ⟨⟨517968785170, 1236950581248⟩, 37, [], 37⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 517968785170 1236950581248 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 110158 (mod 262144): B = 519794880274 (mod 1236950581248), clock 37, endpoint 162802937 + 387420489 z. -/
def route128 : Chain :=
  ⟨⟨519794880274, 1236950581248⟩, 37, [], 37⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 519794880274 1236950581248 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 110539 (mod 262144): B = 521592663826 (mod 1236950581248), clock 37, endpoint 1470294119 + 3486784401 z. -/
def route129 : Chain :=
  ⟨⟨521592663826, 1236950581248⟩, 37, [], 37⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 521592663826 1236950581248 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 110987 (mod 262144): B = 523706593042 (mod 1236950581248), clock 37, endpoint 4428758936 + 10460353203 z. -/
def route130 : Chain :=
  ⟨⟨523706593042, 1236950581248⟩, 37, [], 37⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 523706593042 1236950581248 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 112206 (mod 262144): B = 529458556690 (mod 1236950581248), clock 37, endpoint 497488979 + 1162261467 z. -/
def route131 : Chain :=
  ⟨⟨529458556690, 1236950581248⟩, 37, [], 37⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 529458556690 1236950581248 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 112395 (mod 262144): B = 530350370578 (mod 1236950581248), clock 37, endpoint 498326942 + 1162261467 z. -/
def route132 : Chain :=
  ⟨⟨530350370578, 1236950581248⟩, 37, [], 37⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 530350370578 1236950581248 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 113594 (mod 262144): B = 536007962386 (mod 1236950581248), clock 37, endpoint 1510928756 + 3486784401 z. -/
def route133 : Chain :=
  ⟨⟨536007962386, 1236950581248⟩, 37, [], 37⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 536007962386 1236950581248 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 114038 (mod 262144): B = 538103017234 (mod 1236950581248), clock 37, endpoint 1516834412 + 3486784401 z. -/
def route134 : Chain :=
  ⟨⟨538103017234, 1236950581248⟩, 37, [], 37⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 538103017234 1236950581248 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 115746 (mod 262144): B = 546162372370 (mod 1236950581248), clock 37, endpoint 1539552566 + 3486784401 z. -/
def route135 : Chain :=
  ⟨⟨546162372370, 1236950581248⟩, 37, [], 37⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 546162372370 1236950581248 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 115963 (mod 262144): B = 547186306834 (mod 1236950581248), clock 37, endpoint 4627316666 + 10460353203 z. -/
def route136 : Chain :=
  ⟨⟨547186306834, 1236950581248⟩, 37, [], 37⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 547186306834 1236950581248 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 117056 (mod 262144): B = 552343727890 (mod 1236950581248), clock 37, endpoint 172997435 + 387420489 z. -/
def route137 : Chain :=
  ⟨⟨552343727890, 1236950581248⟩, 37, [], 37⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 552343727890 1236950581248 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 117739 (mod 262144): B = 555566526226 (mod 1236950581248), clock 37, endpoint 4698184538 + 10460353203 z. -/
def route138 : Chain :=
  ⟨⟨555566526226, 1236950581248⟩, 37, [], 37⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 555566526226 1236950581248 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 118018 (mod 262144): B = 556883013394 (mod 1236950581248), clock 37, endpoint 523257500 + 1162261467 z. -/
def route139 : Chain :=
  ⟨⟨556883013394, 1236950581248⟩, 37, [], 37⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 556883013394 1236950581248 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 118094 (mod 262144): B = 557241626386 (mod 1236950581248), clock 37, endpoint 58177163 + 129140163 z. -/
def route140 : Chain :=
  ⟨⟨557241626386, 1236950581248⟩, 37, [], 37⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 557241626386 1236950581248 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 118795 (mod 262144): B = 560549359378 (mod 1236950581248), clock 37, endpoint 526702466 + 1162261467 z. -/
def route141 : Chain :=
  ⟨⟨560549359378, 1236950581248⟩, 37, [], 37⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 560549359378 1236950581248 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 119234 (mod 262144): B = 562620821266 (mod 1236950581248), clock 37, endpoint 4757839643 + 10460353203 z. -/
def route142 : Chain :=
  ⟨⟨562620821266, 1236950581248⟩, 37, [], 37⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 562620821266 1236950581248 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 119350 (mod 262144): B = 563168177938 (mod 1236950581248), clock 37, endpoint 529163156 + 1162261467 z. -/
def route143 : Chain :=
  ⟨⟨563168177938, 1236950581248⟩, 37, [], 37⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 563168177938 1236950581248 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 119354 (mod 262144): B = 563187052306 (mod 1236950581248), clock 37, endpoint 1587542672 + 3486784401 z. -/
def route144 : Chain :=
  ⟨⟨563187052306, 1236950581248⟩, 37, [], 37⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 563187052306 1236950581248 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 119582 (mod 262144): B = 564262891282 (mod 1236950581248), clock 37, endpoint 176730590 + 387420489 z. -/
def route145 : Chain :=
  ⟨⟨564262891282, 1236950581248⟩, 37, [], 37⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 564262891282 1236950581248 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 120839 (mod 262144): B = 570194161426 (mod 1236950581248), clock 37, endpoint 535764899 + 1162261467 z. -/
def route146 : Chain :=
  ⟨⟨570194161426, 1236950581248⟩, 37, [], 37⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 570194161426 1236950581248 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 120843 (mod 262144): B = 570213035794 (mod 1236950581248), clock 37, endpoint 1607347901 + 3486784401 z. -/
def route147 : Chain :=
  ⟨⟨570213035794, 1236950581248⟩, 37, [], 37⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 570213035794 1236950581248 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 121206 (mod 262144): B = 571925884690 (mod 1236950581248), clock 37, endpoint 1612176173 + 3486784401 z. -/
def route148 : Chain :=
  ⟨⟨571925884690, 1236950581248⟩, 37, [], 37⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 571925884690 1236950581248 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 121402 (mod 262144): B = 572850728722 (mod 1236950581248), clock 37, endpoint 4844349524 + 10460353203 z. -/
def route149 : Chain :=
  ⟨⟨572850728722, 1236950581248⟩, 37, [], 37⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 572850728722 1236950581248 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 122091 (mod 262144): B = 576101838610 (mod 1236950581248), clock 37, endpoint 1623947582 + 3486784401 z. -/
def route150 : Chain :=
  ⟨⟨576101838610, 1236950581248⟩, 37, [], 37⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 576101838610 1236950581248 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 122560 (mod 262144): B = 578314858258 (mod 1236950581248), clock 37, endpoint 181131752 + 387420489 z. -/
def route151 : Chain :=
  ⟨⟨578314858258, 1236950581248⟩, 37, [], 37⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 578314858258 1236950581248 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 122923 (mod 262144): B = 580027707154 (mod 1236950581248), clock 37, endpoint 1635014036 + 3486784401 z. -/
def route152 : Chain :=
  ⟨⟨580027707154, 1236950581248⟩, 37, [], 37⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 580027707154 1236950581248 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 123219 (mod 262144): B = 581424410386 (mod 1236950581248), clock 37, endpoint 1638951140 + 3486784401 z. -/
def route153 : Chain :=
  ⟨⟨581424410386, 1236950581248⟩, 37, [], 37⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 581424410386 1236950581248 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 125298 (mod 262144): B = 591234363154 (mod 1236950581248), clock 37, endpoint 555534659 + 1162261467 z. -/
def route154 : Chain :=
  ⟨⟨591234363154, 1236950581248⟩, 37, [], 37⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 591234363154 1236950581248 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 126518 (mod 262144): B = 596991045394 (mod 1236950581248), clock 37, endpoint 186981248 + 387420489 z. -/
def route155 : Chain :=
  ⟨⟨596991045394, 1236950581248⟩, 37, [], 37⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 596991045394 1236950581248 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 126971 (mod 262144): B = 599128567570 (mod 1236950581248), clock 37, endpoint 562952198 + 1162261467 z. -/
def route156 : Chain :=
  ⟨⟨599128567570, 1236950581248⟩, 37, [], 37⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 599128567570 1236950581248 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 127298 (mod 262144): B = 600671547154 (mod 1236950581248), clock 37, endpoint 1693206029 + 3486784401 z. -/
def route157 : Chain :=
  ⟨⟨600671547154, 1236950581248⟩, 37, [], 37⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 600671547154 1236950581248 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 127453 (mod 262144): B = 601402928914 (mod 1236950581248), clock 37, endpoint 565089230 + 1162261467 z. -/
def route158 : Chain :=
  ⟨⟨601402928914, 1236950581248⟩, 37, [], 37⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 601402928914 1236950581248 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 128007 (mod 262144): B = 604017028882 (mod 1236950581248), clock 37, endpoint 189181829 + 387420489 z. -/
def route159 : Chain :=
  ⟨⟨604017028882, 1236950581248⟩, 37, [], 37⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 604017028882 1236950581248 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 128571 (mod 262144): B = 606678314770 (mod 1236950581248), clock 37, endpoint 570046079 + 1162261467 z. -/
def route160 : Chain :=
  ⟨⟨606678314770, 1236950581248⟩, 37, [], 37⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 606678314770 1236950581248 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 129126 (mod 262144): B = 609297133330 (mod 1236950581248), clock 37, endpoint 572506769 + 1162261467 z. -/
def route161 : Chain :=
  ⟨⟨609297133330, 1236950581248⟩, 37, [], 37⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 609297133330 1236950581248 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 129302 (mod 262144): B = 610127605522 (mod 1236950581248), clock 37, endpoint 573287096 + 1162261467 z. -/
def route162 : Chain :=
  ⟨⟨610127605522, 1236950581248⟩, 37, [], 37⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 610127605522 1236950581248 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 129570 (mod 262144): B = 611392188178 (mod 1236950581248), clock 37, endpoint 574475321 + 1162261467 z. -/
def route163 : Chain :=
  ⟨⟨611392188178, 1236950581248⟩, 37, [], 37⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 611392188178 1236950581248 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 130498 (mod 262144): B = 615771041554 (mod 1236950581248), clock 37, endpoint 1735769315 + 3486784401 z. -/
def route164 : Chain :=
  ⟨⟨615771041554, 1236950581248⟩, 37, [], 37⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 615771041554 1236950581248 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 130795 (mod 262144): B = 617172463378 (mod 1236950581248), clock 37, endpoint 1739719721 + 3486784401 z. -/
def route165 : Chain :=
  ⟨⟨617172463378, 1236950581248⟩, 37, [], 37⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 617172463378 1236950581248 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 131174 (mod 262144): B = 618960809746 (mod 1236950581248), clock 37, endpoint 1744760810 + 3486784401 z. -/
def route166 : Chain :=
  ⟨⟨618960809746, 1236950581248⟩, 37, [], 37⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 618960809746 1236950581248 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 131275 (mod 262144): B = 619437387538 (mod 1236950581248), clock 37, endpoint 1746104213 + 3486784401 z. -/
def route167 : Chain :=
  ⟨⟨619437387538, 1236950581248⟩, 37, [], 37⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 619437387538 1236950581248 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 131618 (mod 262144): B = 621055864594 (mod 1236950581248), clock 37, endpoint 1750666466 + 3486784401 z. -/
def route168 : Chain :=
  ⟨⟨621055864594, 1236950581248⟩, 37, [], 37⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 621055864594 1236950581248 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 132043 (mod 262144): B = 623061266194 (mod 1236950581248), clock 37, endpoint 1756319402 + 3486784401 z. -/
def route169 : Chain :=
  ⟨⟨623061266194, 1236950581248⟩, 37, [], 37⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 623061266194 1236950581248 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 132146 (mod 262144): B = 623547281170 (mod 1236950581248), clock 37, endpoint 1757689409 + 3486784401 z. -/
def route170 : Chain :=
  ⟨⟨623547281170, 1236950581248⟩, 37, [], 37⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 623547281170 1236950581248 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 132154 (mod 262144): B = 623585029906 (mod 1236950581248), clock 37, endpoint 1757795816 + 3486784401 z. -/
def route171 : Chain :=
  ⟨⟨623585029906, 1236950581248⟩, 37, [], 37⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 623585029906 1236950581248 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 132611 (mod 262144): B = 625741426450 (mod 1236950581248), clock 37, endpoint 5291623154 + 10460353203 z. -/
def route172 : Chain :=
  ⟨⟨625741426450, 1236950581248⟩, 37, [], 37⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 625741426450 1236950581248 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 132843 (mod 262144): B = 626836139794 (mod 1236950581248), clock 37, endpoint 5300880671 + 10460353203 z. -/
def route173 : Chain :=
  ⟨⟨626836139794, 1236950581248⟩, 37, [], 37⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 626836139794 1236950581248 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 134454 (mod 262144): B = 634437791506 (mod 1236950581248), clock 37, endpoint 596129393 + 1162261467 z. -/
def route174 : Chain :=
  ⟨⟨634437791506, 1236950581248⟩, 37, [], 37⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 634437791506 1236950581248 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 134475 (mod 262144): B = 634536881938 (mod 1236950581248), clock 37, endpoint 1788667499 + 3486784401 z. -/
def route175 : Chain :=
  ⟨⟨634536881938, 1236950581248⟩, 37, [], 37⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 634536881938 1236950581248 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 135258 (mod 262144): B = 638231539474 (mod 1236950581248), clock 37, endpoint 599694068 + 1162261467 z. -/
def route176 : Chain :=
  ⟨⟨638231539474, 1236950581248⟩, 37, [], 37⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 638231539474 1236950581248 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 135406 (mod 262144): B = 638929891090 (mod 1236950581248), clock 37, endpoint 22235195 + 43046721 z. -/
def route177 : Chain :=
  ⟨⟨638929891090, 1236950581248⟩, 37, [], 37⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 638929891090 1236950581248 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 136758 (mod 262144): B = 645309427474 (mod 1236950581248), clock 37, endpoint 606344582 + 1162261467 z. -/
def route178 : Chain :=
  ⟨⟨645309427474, 1236950581248⟩, 37, [], 37⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 645309427474 1236950581248 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 136843 (mod 262144): B = 645710507794 (mod 1236950581248), clock 37, endpoint 1820164331 + 3486784401 z. -/
def route179 : Chain :=
  ⟨⟨645710507794, 1236950581248⟩, 37, [], 37⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 645710507794 1236950581248 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 136963 (mod 262144): B = 646276738834 (mod 1236950581248), clock 37, endpoint 1821760454 + 3486784401 z. -/
def route180 : Chain :=
  ⟨⟨646276738834, 1236950581248⟩, 37, [], 37⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 646276738834 1236950581248 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 138247 (mod 262144): B = 652335410962 (mod 1236950581248), clock 37, endpoint 612946325 + 1162261467 z. -/
def route181 : Chain :=
  ⟨⟨652335410962, 1236950581248⟩, 37, [], 37⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 652335410962 1236950581248 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 139339 (mod 262144): B = 657488113426 (mod 1236950581248), clock 37, endpoint 5560091081 + 10460353203 z. -/
def route182 : Chain :=
  ⟨⟨657488113426, 1236950581248⟩, 37, [], 37⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 657488113426 1236950581248 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 139448 (mod 262144): B = 658002439954 (mod 1236950581248), clock 37, endpoint 206090390 + 387420489 z. -/
def route183 : Chain :=
  ⟨⟨658002439954, 1236950581248⟩, 37, [], 37⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 658002439954 1236950581248 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 139938 (mod 262144): B = 660314550034 (mod 1236950581248), clock 37, endpoint 206814557 + 387420489 z. -/
def route184 : Chain :=
  ⟨⟨660314550034, 1236950581248⟩, 37, [], 37⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 660314550034 1236950581248 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 139976 (mod 262144): B = 660493856530 (mod 1236950581248), clock 37, endpoint 206870717 + 387420489 z. -/
def route185 : Chain :=
  ⟨⟨660493856530, 1236950581248⟩, 37, [], 37⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 660493856530 1236950581248 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 141827 (mod 262144): B = 669227970322 (mod 1236950581248), clock 37, endpoint 5659369946 + 10460353203 z. -/
def route186 : Chain :=
  ⟨⟨669227970322, 1236950581248⟩, 37, [], 37⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 669227970322 1236950581248 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 142898 (mod 262144): B = 674281582354 (mod 1236950581248), clock 37, endpoint 633567350 + 1162261467 z. -/
def route187 : Chain :=
  ⟨⟨674281582354, 1236950581248⟩, 37, [], 37⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 674281582354 1236950581248 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 144054 (mod 262144): B = 679736274706 (mod 1236950581248), clock 37, endpoint 638692679 + 1162261467 z. -/
def route188 : Chain :=
  ⟨⟨679736274706, 1236950581248⟩, 37, [], 37⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 679736274706 1236950581248 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 144427 (mod 262144): B = 681496309522 (mod 1236950581248), clock 37, endpoint 1921039319 + 3486784401 z. -/
def route189 : Chain :=
  ⟨⟨681496309522, 1236950581248⟩, 37, [], 37⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 681496309522 1236950581248 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 144539 (mod 262144): B = 682024791826 (mod 1236950581248), clock 37, endpoint 5767587101 + 10460353203 z. -/
def route190 : Chain :=
  ⟨⟨682024791826, 1236950581248⟩, 37, [], 37⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 682024791826 1236950581248 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 145210 (mod 262144): B = 685190967058 (mod 1236950581248), clock 37, endpoint 643818008 + 1162261467 z. -/
def route191 : Chain :=
  ⟨⟨685190967058, 1236950581248⟩, 37, [], 37⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 685190967058 1236950581248 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 145358 (mod 262144): B = 685889318674 (mod 1236950581248), clock 37, endpoint 23869415 + 43046721 z. -/
def route192 : Chain :=
  ⟨⟨685889318674, 1236950581248⟩, 37, [], 37⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 685889318674 1236950581248 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 147702 (mod 262144): B = 696949698322 (mod 1236950581248), clock 37, endpoint 1964600183 + 3486784401 z. -/
def route193 : Chain :=
  ⟨⟨696949698322, 1236950581248⟩, 37, [], 37⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 696949698322 1236950581248 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 149520 (mod 262144): B = 705528098578 (mod 1236950581248), clock 37, endpoint 662927150 + 1162261467 z. -/
def route194 : Chain :=
  ⟨⟨705528098578, 1236950581248⟩, 37, [], 37⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 705528098578 1236950581248 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 149643 (mod 262144): B = 706108485394 (mod 1236950581248), clock 37, endpoint 17913757277 + 31381059609 z. -/
def route195 : Chain :=
  ⟨⟨706108485394, 1236950581248⟩, 37, [], 37⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 706108485394 1236950581248 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 149688 (mod 262144): B = 706320822034 (mod 1236950581248), clock 37, endpoint 663672008 + 1162261467 z. -/
def route196 : Chain :=
  ⟨⟨706320822034, 1236950581248⟩, 37, [], 37⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 706320822034 1236950581248 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 151374 (mod 262144): B = 714276368146 (mod 1236950581248), clock 37, endpoint 223715729 + 387420489 z. -/
def route197 : Chain :=
  ⟨⟨714276368146, 1236950581248⟩, 37, [], 37⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 714276368146 1236950581248 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 152770 (mod 262144): B = 720863522578 (mod 1236950581248), clock 37, endpoint 2032009787 + 3486784401 z. -/
def route198 : Chain :=
  ⟨⟨720863522578, 1236950581248⟩, 37, [], 37⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 720863522578 1236950581248 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 154006 (mod 262144): B = 726695702290 (mod 1236950581248), clock 37, endpoint 682816619 + 1162261467 z. -/
def route199 : Chain :=
  ⟨⟨726695702290, 1236950581248⟩, 37, [], 37⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 726695702290 1236950581248 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 155035 (mod 262144): B = 731551133458 (mod 1236950581248), clock 37, endpoint 18559229510 + 31381059609 z. -/
def route200 : Chain :=
  ⟨⟨731551133458, 1236950581248⟩, 37, [], 37⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 731551133458 1236950581248 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 156539 (mod 262144): B = 738647895826 (mod 1236950581248), clock 37, endpoint 6246424070 + 10460353203 z. -/
def route201 : Chain :=
  ⟨⟨738647895826, 1236950581248⟩, 37, [], 37⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 738647895826 1236950581248 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 156858 (mod 262144): B = 740153126674 (mod 1236950581248), clock 37, endpoint 2086384385 + 3486784401 z. -/
def route202 : Chain :=
  ⟨⟨740153126674, 1236950581248⟩, 37, [], 37⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 740153126674 1236950581248 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 157579 (mod 262144): B = 743555231506 (mod 1236950581248), clock 37, endpoint 2095974425 + 3486784401 z. -/
def route203 : Chain :=
  ⟨⟨743555231506, 1236950581248⟩, 37, [], 37⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 743555231506 1236950581248 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 157986 (mod 262144): B = 745475698450 (mod 1236950581248), clock 37, endpoint 2101387943 + 3486784401 z. -/
def route204 : Chain :=
  ⟨⟨745475698450, 1236950581248⟩, 37, [], 37⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 745475698450 1236950581248 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 158510 (mod 262144): B = 747948240658 (mod 1236950581248), clock 37, endpoint 234261965 + 387420489 z. -/
def route205 : Chain :=
  ⟨⟨747948240658, 1236950581248⟩, 37, [], 37⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 747948240658 1236950581248 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 159802 (mod 262144): B = 754044661522 (mod 1236950581248), clock 37, endpoint 2125542608 + 3486784401 z. -/
def route206 : Chain :=
  ⟨⟨754044661522, 1236950581248⟩, 37, [], 37⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 754044661522 1236950581248 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 160314 (mod 262144): B = 756460580626 (mod 1236950581248), clock 37, endpoint 710784245 + 1162261467 z. -/
def route207 : Chain :=
  ⟨⟨756460580626, 1236950581248⟩, 37, [], 37⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 756460580626 1236950581248 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 161667 (mod 262144): B = 762844835602 (mod 1236950581248), clock 37, endpoint 2150349023 + 3486784401 z. -/
def route208 : Chain :=
  ⟨⟨762844835602, 1236950581248⟩, 37, [], 37⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 762844835602 1236950581248 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 161803 (mod 262144): B = 763486564114 (mod 1236950581248), clock 37, endpoint 717385988 + 1162261467 z. -/
def route209 : Chain :=
  ⟨⟨763486564114, 1236950581248⟩, 37, [], 37⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 763486564114 1236950581248 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 162435 (mod 262144): B = 766468714258 (mod 1236950581248), clock 37, endpoint 2160564212 + 3486784401 z. -/
def route210 : Chain :=
  ⟨⟨766468714258, 1236950581248⟩, 37, [], 37⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 766468714258 1236950581248 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 164126 (mod 262144): B = 774447853330 (mod 1236950581248), clock 37, endpoint 727685417 + 1162261467 z. -/
def route211 : Chain :=
  ⟨⟨774447853330, 1236950581248⟩, 37, [], 37⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 774447853330 1236950581248 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 165154 (mod 262144): B = 779298565906 (mod 1236950581248), clock 37, endpoint 2196729704 + 3486784401 z. -/
def route212 : Chain :=
  ⟨⟨779298565906, 1236950581248⟩, 37, [], 37⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 779298565906 1236950581248 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 165371 (mod 262144): B = 780322500370 (mod 1236950581248), clock 37, endpoint 6598848080 + 10460353203 z. -/
def route213 : Chain :=
  ⟨⟨780322500370, 1236950581248⟩, 37, [], 37⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 780322500370 1236950581248 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 167130 (mod 262144): B = 788622503698 (mod 1236950581248), clock 37, endpoint 247001393 + 387420489 z. -/
def route214 : Chain :=
  ⟨⟨788622503698, 1236950581248⟩, 37, [], 37⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 788622503698 1236950581248 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 167602 (mod 262144): B = 790849679122 (mod 1236950581248), clock 37, endpoint 743096873 + 1162261467 z. -/
def route215 : Chain :=
  ⟨⟨790849679122, 1236950581248⟩, 37, [], 37⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 790849679122 1236950581248 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 167606 (mod 262144): B = 790868553490 (mod 1236950581248), clock 37, endpoint 2229343823 + 3486784401 z. -/
def route216 : Chain :=
  ⟨⟨790868553490, 1236950581248⟩, 37, [], 37⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 790868553490 1236950581248 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 168770 (mod 262144): B = 796360994578 (mod 1236950581248), clock 37, endpoint 20203435955 + 31381059609 z. -/
def route217 : Chain :=
  ⟨⟨796360994578, 1236950581248⟩, 37, [], 37⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 796360994578 1236950581248 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 169163 (mod 262144): B = 798215401234 (mod 1236950581248), clock 37, endpoint 6750160562 + 10460353203 z. -/
def route218 : Chain :=
  ⟨⟨798215401234, 1236950581248⟩, 37, [], 37⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 798215401234 1236950581248 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 169359 (mod 262144): B = 799140245266 (mod 1236950581248), clock 37, endpoint 750886841 + 1162261467 z. -/
def route219 : Chain :=
  ⟨⟨799140245266, 1236950581248⟩, 37, [], 37⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 799140245266 1236950581248 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 170840 (mod 262144): B = 806128480018 (mod 1236950581248), clock 37, endpoint 757453115 + 1162261467 z. -/
def route220 : Chain :=
  ⟨⟨806128480018, 1236950581248⟩, 37, [], 37⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 806128480018 1236950581248 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 171074 (mod 262144): B = 807232630546 (mod 1236950581248), clock 37, endpoint 2275471784 + 3486784401 z. -/
def route221 : Chain :=
  ⟨⟨807232630546, 1236950581248⟩, 37, [], 37⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 807232630546 1236950581248 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 171755 (mod 262144): B = 810445991698 (mod 1236950581248), clock 37, endpoint 761509928 + 1162261467 z. -/
def route222 : Chain :=
  ⟨⟨810445991698, 1236950581248⟩, 37, [], 37⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 810445991698 1236950581248 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 172073 (mod 262144): B = 811946503954 (mod 1236950581248), clock 37, endpoint 2288759510 + 3486784401 z. -/
def route223 : Chain :=
  ⟨⟨811946503954, 1236950581248⟩, 37, [], 37⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 811946503954 1236950581248 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 172578 (mod 262144): B = 814329392914 (mod 1236950581248), clock 37, endpoint 765158843 + 1162261467 z. -/
def route224 : Chain :=
  ⟨⟨814329392914, 1236950581248⟩, 37, [], 37⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 814329392914 1236950581248 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 172955 (mod 262144): B = 816108302098 (mod 1236950581248), clock 37, endpoint 6901473044 + 10460353203 z. -/
def route225 : Chain :=
  ⟨⟨816108302098, 1236950581248⟩, 37, [], 37⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 816108302098 1236950581248 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 173987 (mod 262144): B = 820977889042 (mod 1236950581248), clock 37, endpoint 2314217675 + 3486784401 z. -/
def route226 : Chain :=
  ⟨⟨820977889042, 1236950581248⟩, 37, [], 37⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 820977889042 1236950581248 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 174280 (mod 262144): B = 822360436498 (mod 1236950581248), clock 37, endpoint 257568320 + 387420489 z. -/
def route227 : Chain :=
  ⟨⟨822360436498, 1236950581248⟩, 37, [], 37⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 822360436498 1236950581248 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 174557 (mod 262144): B = 823667486482 (mod 1236950581248), clock 37, endpoint 773933087 + 1162261467 z. -/
def route228 : Chain :=
  ⟨⟨823667486482, 1236950581248⟩, 37, [], 37⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 823667486482 1236950581248 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 175106 (mod 262144): B = 826257993490 (mod 1236950581248), clock 37, endpoint 2329101524 + 3486784401 z. -/
def route229 : Chain :=
  ⟨⟨826257993490, 1236950581248⟩, 37, [], 37⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 826257993490 1236950581248 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 176651 (mod 262144): B = 833548218130 (mod 1236950581248), clock 37, endpoint 2349651611 + 3486784401 z. -/
def route230 : Chain :=
  ⟨⟨833548218130, 1236950581248⟩, 37, [], 37⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 833548218130 1236950581248 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 176777 (mod 262144): B = 834142760722 (mod 1236950581248), clock 37, endpoint 783775847 + 1162261467 z. -/
def route231 : Chain :=
  ⟨⟨834142760722, 1236950581248⟩, 37, [], 37⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 834142760722 1236950581248 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 176974 (mod 262144): B = 835072323346 (mod 1236950581248), clock 37, endpoint 87183254 + 129140163 z. -/
def route232 : Chain :=
  ⟨⟨835072323346, 1236950581248⟩, 37, [], 37⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 835072323346 1236950581248 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 177099 (mod 262144): B = 835662147346 (mod 1236950581248), clock 37, endpoint 7066831412 + 10460353203 z. -/
def route233 : Chain :=
  ⟨⟨835662147346, 1236950581248⟩, 37, [], 37⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 835662147346 1236950581248 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 177474 (mod 262144): B = 837431619346 (mod 1236950581248), clock 37, endpoint 2360598356 + 3486784401 z. -/
def route234 : Chain :=
  ⟨⟨837431619346, 1236950581248⟩, 37, [], 37⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 837431619346 1236950581248 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 177910 (mod 262144): B = 839488925458 (mod 1236950581248), clock 37, endpoint 2366397605 + 3486784401 z. -/
def route235 : Chain :=
  ⟨⟨839488925458, 1236950581248⟩, 37, [], 37⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 839488925458 1236950581248 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 180683 (mod 262144): B = 852573581074 (mod 1236950581248), clock 37, endpoint 2403281351 + 3486784401 z. -/
def route236 : Chain :=
  ⟨⟨852573581074, 1236950581248⟩, 37, [], 37⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 852573581074 1236950581248 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 181014 (mod 262144): B = 854135435026 (mod 1236950581248), clock 37, endpoint 802561331 + 1162261467 z. -/
def route237 : Chain :=
  ⟨⟨854135435026, 1236950581248⟩, 37, [], 37⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 854135435026 1236950581248 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 181691 (mod 262144): B = 857329921810 (mod 1236950581248), clock 37, endpoint 2416688786 + 3486784401 z. -/
def route238 : Chain :=
  ⟨⟨857329921810, 1236950581248⟩, 37, [], 37⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 857329921810 1236950581248 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 181895 (mod 262144): B = 858292514578 (mod 1236950581248), clock 37, endpoint 2419402196 + 3486784401 z. -/
def route239 : Chain :=
  ⟨⟨858292514578, 1236950581248⟩, 37, [], 37⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 858292514578 1236950581248 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 182171 (mod 262144): B = 859594845970 (mod 1236950581248), clock 37, endpoint 7269219836 + 10460353203 z. -/
def route240 : Chain :=
  ⟨⟨859594845970, 1236950581248⟩, 37, [], 37⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 859594845970 1236950581248 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 182866 (mod 262144): B = 862874267410 (mod 1236950581248), clock 37, endpoint 2432317493 + 3486784401 z. -/
def route241 : Chain :=
  ⟨⟨862874267410, 1236950581248⟩, 37, [], 37⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 862874267410 1236950581248 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 183171 (mod 262144): B = 864313437970 (mod 1236950581248), clock 37, endpoint 2436374306 + 3486784401 z. -/
def route242 : Chain :=
  ⟨⟨864313437970, 1236950581248⟩, 37, [], 37⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 864313437970 1236950581248 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 184506 (mod 262144): B = 870612758290 (mod 1236950581248), clock 37, endpoint 2454131177 + 3486784401 z. -/
def route243 : Chain :=
  ⟨⟨870612758290, 1236950581248⟩, 37, [], 37⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 870612758290 1236950581248 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 187426 (mod 262144): B = 884391046930 (mod 1236950581248), clock 37, endpoint 2492970176 + 3486784401 z. -/
def route244 : Chain :=
  ⟨⟨884391046930, 1236950581248⟩, 37, [], 37⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 884391046930 1236950581248 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 188107 (mod 262144): B = 887604408082 (mod 1236950581248), clock 37, endpoint 834009392 + 1162261467 z. -/
def route245 : Chain :=
  ⟨⟨887604408082, 1236950581248⟩, 37, [], 37⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 887604408082 1236950581248 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 188662 (mod 262144): B = 890223226642 (mod 1236950581248), clock 37, endpoint 836470082 + 1162261467 z. -/
def route246 : Chain :=
  ⟨⟨890223226642, 1236950581248⟩, 37, [], 37⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 890223226642 1236950581248 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 188930 (mod 262144): B = 891487809298 (mod 1236950581248), clock 37, endpoint 837658307 + 1162261467 z. -/
def route247 : Chain :=
  ⟨⟨891487809298, 1236950581248⟩, 37, [], 37⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 891487809298 1236950581248 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 190330 (mod 262144): B = 898093838098 (mod 1236950581248), clock 37, endpoint 2531596358 + 3486784401 z. -/
def route248 : Chain :=
  ⟨⟨898093838098, 1236950581248⟩, 37, [], 37⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 898093838098 1236950581248 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 190978 (mod 262144): B = 901151485714 (mod 1236950581248), clock 37, endpoint 2540215424 + 3486784401 z. -/
def route249 : Chain :=
  ⟨⟨901151485714, 1236950581248⟩, 37, [], 37⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 901151485714 1236950581248 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 191227 (mod 262144): B = 902326415122 (mod 1236950581248), clock 37, endpoint 2543527379 + 3486784401 z. -/
def route250 : Chain :=
  ⟨⟨902326415122, 1236950581248⟩, 37, [], 37⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 902326415122 1236950581248 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 192167 (mod 262144): B = 906761891602 (mod 1236950581248), clock 37, endpoint 284003372 + 387420489 z. -/
def route251 : Chain :=
  ⟨⟨906761891602, 1236950581248⟩, 37, [], 37⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 906761891602 1236950581248 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 192347 (mod 262144): B = 907611238162 (mod 1236950581248), clock 37, endpoint 7675273586 + 10460353203 z. -/
def route252 : Chain :=
  ⟨⟨907611238162, 1236950581248⟩, 37, [], 37⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 907611238162 1236950581248 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 192374 (mod 262144): B = 907738640146 (mod 1236950581248), clock 37, endpoint 2558783657 + 3486784401 z. -/
def route253 : Chain :=
  ⟨⟨907738640146, 1236950581248⟩, 37, [], 37⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 907738640146 1236950581248 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 192686 (mod 262144): B = 909210840850 (mod 1236950581248), clock 37, endpoint 854311193 + 1162261467 z. -/
def route254 : Chain :=
  ⟨⟨909210840850, 1236950581248⟩, 37, [], 37⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 909210840850 1236950581248 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 192818 (mod 262144): B = 909833694994 (mod 1236950581248), clock 37, endpoint 2564689313 + 3486784401 z. -/
def route255 : Chain :=
  ⟨⟨909833694994, 1236950581248⟩, 37, [], 37⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 909833694994 1236950581248 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 193694 (mod 262144): B = 913967181586 (mod 1236950581248), clock 37, endpoint 286260113 + 387420489 z. -/
def route256 : Chain :=
  ⟨⟨913967181586, 1236950581248⟩, 37, [], 37⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 913967181586 1236950581248 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 193867 (mod 262144): B = 914783498002 (mod 1236950581248), clock 37, endpoint 7735926269 + 10460353203 z. -/
def route257 : Chain :=
  ⟨⟨914783498002, 1236950581248⟩, 37, [], 37⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 914783498002 1236950581248 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 194131 (mod 262144): B = 916029206290 (mod 1236950581248), clock 37, endpoint 2582153561 + 3486784401 z. -/
def route258 : Chain :=
  ⟨⟨916029206290, 1236950581248⟩, 37, [], 37⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 916029206290 1236950581248 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 194603 (mod 262144): B = 918256381714 (mod 1236950581248), clock 37, endpoint 2588431646 + 3486784401 z. -/
def route259 : Chain :=
  ⟨⟨918256381714, 1236950581248⟩, 37, [], 37⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 918256381714 1236950581248 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 194610 (mod 262144): B = 918289411858 (mod 1236950581248), clock 37, endpoint 862841585 + 1162261467 z. -/
def route260 : Chain :=
  ⟨⟨918289411858, 1236950581248⟩, 37, [], 37⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 918289411858 1236950581248 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 196355 (mod 262144): B = 926523354898 (mod 1236950581248), clock 37, endpoint 7835205134 + 10460353203 z. -/
def route261 : Chain :=
  ⟨⟨926523354898, 1236950581248⟩, 37, [], 37⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 926523354898 1236950581248 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 197826 (mod 262144): B = 933464403730 (mod 1236950581248), clock 37, endpoint 7893902567 + 10460353203 z. -/
def route262 : Chain :=
  ⟨⟨933464403730, 1236950581248⟩, 37, [], 37⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 933464403730 1236950581248 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 198430 (mod 262144): B = 936314433298 (mod 1236950581248), clock 37, endpoint 879778226 + 1162261467 z. -/
def route263 : Chain :=
  ⟨⟨936314433298, 1236950581248⟩, 37, [], 37⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 936314433298 1236950581248 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 198802 (mod 262144): B = 938069749522 (mod 1236950581248), clock 37, endpoint 2644282658 + 3486784401 z. -/
def route264 : Chain :=
  ⟨⟨938069749522, 1236950581248⟩, 37, [], 37⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 938069749522 1236950581248 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 200409 (mod 262144): B = 945652526866 (mod 1236950581248), clock 37, endpoint 888552470 + 1162261467 z. -/
def route265 : Chain :=
  ⟨⟨945652526866, 1236950581248⟩, 37, [], 37⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 945652526866 1236950581248 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 201026 (mod 262144): B = 948563898130 (mod 1236950581248), clock 37, endpoint 8021592425 + 10460353203 z. -/
def route266 : Chain :=
  ⟨⟨948563898130, 1236950581248⟩, 37, [], 37⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 948563898130 1236950581248 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 201299 (mod 262144): B = 949852073746 (mod 1236950581248), clock 37, endpoint 2677495322 + 3486784401 z. -/
def route267 : Chain :=
  ⟨⟨949852073746, 1236950581248⟩, 37, [], 37⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 949852073746 1236950581248 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 203899 (mod 262144): B = 962120412946 (mod 1236950581248), clock 37, endpoint 8136233975 + 10460353203 z. -/
def route268 : Chain :=
  ⟨⟨962120412946, 1236950581248⟩, 37, [], 37⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 962120412946 1236950581248 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 204027 (mod 262144): B = 962724392722 (mod 1236950581248), clock 37, endpoint 24424024709 + 31381059609 z. -/
def route269 : Chain :=
  ⟨⟨962724392722, 1236950581248⟩, 37, [], 37⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 962724392722 1236950581248 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 205003 (mod 262144): B = 967329738514 (mod 1236950581248), clock 37, endpoint 8180286977 + 10460353203 z. -/
def route270 : Chain :=
  ⟨⟨967329738514, 1236950581248⟩, 37, [], 37⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 967329738514 1236950581248 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 207875 (mod 262144): B = 980881534738 (mod 1236950581248), clock 37, endpoint 2764962875 + 3486784401 z. -/
def route271 : Chain :=
  ⟨⟨980881534738, 1236950581248⟩, 37, [], 37⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 980881534738 1236950581248 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 208283 (mod 262144): B = 982806720274 (mod 1236950581248), clock 37, endpoint 8311169081 + 10460353203 z. -/
def route272 : Chain :=
  ⟨⟨982806720274, 1236950581248⟩, 37, [], 37⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 982806720274 1236950581248 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 208566 (mod 262144): B = 984142081810 (mod 1236950581248), clock 37, endpoint 924717962 + 1162261467 z. -/
def route273 : Chain :=
  ⟨⟨984142081810, 1236950581248⟩, 37, [], 37⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 984142081810 1236950581248 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 209475 (mod 262144): B = 988431281938 (mod 1236950581248), clock 37, endpoint 2786244518 + 3486784401 z. -/
def route274 : Chain :=
  ⟨⟨988431281938, 1236950581248⟩, 37, [], 37⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 988431281938 1236950581248 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 209543 (mod 262144): B = 988752146194 (mod 1236950581248), clock 37, endpoint 2787148988 + 3486784401 z. -/
def route275 : Chain :=
  ⟨⟨988752146194, 1236950581248⟩, 37, [], 37⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 988752146194 1236950581248 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 211230 (mod 262144): B = 996712410898 (mod 1236950581248), clock 37, endpoint 936529274 + 1162261467 z. -/
def route276 : Chain :=
  ⟨⟨996712410898, 1236950581248⟩, 37, [], 37⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 996712410898 1236950581248 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 211963 (mod 262144): B = 1000171138834 (mod 1236950581248), clock 37, endpoint 2819337473 + 3486784401 z. -/
def route277 : Chain :=
  ⟨⟨1000171138834, 1236950581248⟩, 37, [], 37⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1000171138834 1236950581248 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 213033 (mod 262144): B = 1005220032274 (mod 1236950581248), clock 37, endpoint 944523191 + 1162261467 z. -/
def route278 : Chain :=
  ⟨⟨1005220032274, 1236950581248⟩, 37, [], 37⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1005220032274 1236950581248 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 213634 (mod 262144): B = 1008055906066 (mod 1236950581248), clock 37, endpoint 947187830 + 1162261467 z. -/
def route279 : Chain :=
  ⟨⟨1008055906066, 1236950581248⟩, 37, [], 37⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1008055906066 1236950581248 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 214088 (mod 262144): B = 1010198146834 (mod 1236950581248), clock 37, endpoint 316400240 + 387420489 z. -/
def route280 : Chain :=
  ⟨⟨1010198146834, 1236950581248⟩, 37, [], 37⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1010198146834 1236950581248 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 214395 (mod 262144): B = 1011646754578 (mod 1236950581248), clock 37, endpoint 25665170132 + 31381059609 z. -/
def route281 : Chain :=
  ⟨⟨1011646754578, 1236950581248⟩, 37, [], 37⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1011646754578 1236950581248 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 214978 (mod 262144): B = 1014397693714 (mod 1236950581248), clock 37, endpoint 25734960623 + 31381059609 z. -/
def route282 : Chain :=
  ⟨⟨1014397693714, 1236950581248⟩, 37, [], 37⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1014397693714 1236950581248 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 215123 (mod 262144): B = 1015081889554 (mod 1236950581248), clock 37, endpoint 953789573 + 1162261467 z. -/
def route283 : Chain :=
  ⟨⟨1015081889554, 1236950581248⟩, 37, [], 37⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1015081889554 1236950581248 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 215682 (mod 262144): B = 1017719582482 (mod 1236950581248), clock 37, endpoint 2868803993 + 3486784401 z. -/
def route284 : Chain :=
  ⟨⟨1017719582482, 1236950581248⟩, 37, [], 37⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1017719582482 1236950581248 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 216011 (mod 262144): B = 1019271999250 (mod 1236950581248), clock 37, endpoint 957726677 + 1162261467 z. -/
def route285 : Chain :=
  ⟨⟨1019271999250, 1236950581248⟩, 37, [], 37⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1019271999250 1236950581248 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 216122 (mod 262144): B = 1019795762962 (mod 1236950581248), clock 37, endpoint 958218815 + 1162261467 z. -/
def route286 : Chain :=
  ⟨⟨1019795762962, 1236950581248⟩, 37, [], 37⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1019795762962 1236950581248 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 218155 (mod 262144): B = 1029388660498 (mod 1236950581248), clock 37, endpoint 8705092295 + 10460353203 z. -/
def route287 : Chain :=
  ⟨⟨1029388660498, 1236950581248⟩, 37, [], 37⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1029388660498 1236950581248 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 218334 (mod 262144): B = 1030233288466 (mod 1236950581248), clock 37, endpoint 968026106 + 1162261467 z. -/
def route288 : Chain :=
  ⟨⟨1030233288466, 1236950581248⟩, 37, [], 37⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1030233288466 1236950581248 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 218562 (mod 262144): B = 1031309127442 (mod 1236950581248), clock 37, endpoint 8721332849 + 10460353203 z. -/
def route289 : Chain :=
  ⟨⟨1031309127442, 1236950581248⟩, 37, [], 37⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1031309127442 1236950581248 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 220553 (mod 262144): B = 1040703844114 (mod 1236950581248), clock 37, endpoint 325954811 + 387420489 z. -/
def route290 : Chain :=
  ⟨⟨1040703844114, 1236950581248⟩, 37, [], 37⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1040703844114 1236950581248 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 221707 (mod 262144): B = 1046149099282 (mod 1236950581248), clock 37, endpoint 8846828039 + 10460353203 z. -/
def route291 : Chain :=
  ⟨⟨1046149099282, 1236950581248⟩, 37, [], 37⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1046149099282 1236950581248 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 222208 (mod 262144): B = 1048513113874 (mod 1236950581248), clock 37, endpoint 985202165 + 1162261467 z. -/
def route292 : Chain :=
  ⟨⟨1048513113874, 1236950581248⟩, 37, [], 37⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1048513113874 1236950581248 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 223291 (mod 262144): B = 1053623349010 (mod 1236950581248), clock 37, endpoint 990003836 + 1162261467 z. -/
def route293 : Chain :=
  ⟨⟨1053623349010, 1236950581248⟩, 37, [], 37⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1053623349010 1236950581248 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 223515 (mod 262144): B = 1054680313618 (mod 1236950581248), clock 37, endpoint 2972990936 + 3486784401 z. -/
def route294 : Chain :=
  ⟨⟨1054680313618, 1236950581248⟩, 37, [], 37⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1054680313618 1236950581248 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 226882 (mod 262144): B = 1070567812882 (mod 1236950581248), clock 37, endpoint 3017775494 + 3486784401 z. -/
def route295 : Chain :=
  ⟨⟨1070567812882, 1236950581248⟩, 37, [], 37⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1070567812882 1236950581248 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 227563 (mod 262144): B = 1073781174034 (mod 1236950581248), clock 37, endpoint 1008944498 + 1162261467 z. -/
def route296 : Chain :=
  ⟨⟨1073781174034, 1236950581248⟩, 37, [], 37⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1073781174034 1236950581248 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 227939 (mod 262144): B = 1075555364626 (mod 1236950581248), clock 37, endpoint 3031834679 + 3486784401 z. -/
def route297 : Chain :=
  ⟨⟨1075555364626, 1236950581248⟩, 37, [], 37⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1075555364626 1236950581248 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 228118 (mod 262144): B = 1076399992594 (mod 1236950581248), clock 37, endpoint 1011405188 + 1162261467 z. -/
def route298 : Chain :=
  ⟨⟨1076399992594, 1236950581248⟩, 37, [], 37⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1076399992594 1236950581248 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 228491 (mod 262144): B = 1078160027410 (mod 1236950581248), clock 37, endpoint 3039176846 + 3486784401 z. -/
def route299 : Chain :=
  ⟨⟨1078160027410, 1236950581248⟩, 37, [], 37⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1078160027410 1236950581248 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 229259 (mod 262144): B = 1081783906066 (mod 1236950581248), clock 37, endpoint 3049392035 + 3486784401 z. -/
def route300 : Chain :=
  ⟨⟨1081783906066, 1236950581248⟩, 37, [], 37⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1081783906066 1236950581248 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 229611 (mod 262144): B = 1083444850450 (mod 1236950581248), clock 37, endpoint 3054073997 + 3486784401 z. -/
def route301 : Chain :=
  ⟨⟨1083444850450, 1236950581248⟩, 37, [], 37⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1083444850450 1236950581248 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 229710 (mod 262144): B = 1083911991058 (mod 1236950581248), clock 37, endpoint 339487868 + 387420489 z. -/
def route302 : Chain :=
  ⟨⟨1083911991058, 1236950581248⟩, 37, [], 37⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1083911991058 1236950581248 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 230422 (mod 262144): B = 1087271628562 (mod 1236950581248), clock 37, endpoint 1021620377 + 1162261467 z. -/
def route303 : Chain :=
  ⟨⟨1087271628562, 1236950581248⟩, 37, [], 37⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1087271628562 1236950581248 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 230979 (mod 262144): B = 1089899884306 (mod 1236950581248), clock 37, endpoint 3072269801 + 3486784401 z. -/
def route304 : Chain :=
  ⟨⟨1089899884306, 1236950581248⟩, 37, [], 37⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1089899884306 1236950581248 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 230985 (mod 262144): B = 1089928195858 (mod 1236950581248), clock 37, endpoint 1024116536 + 1162261467 z. -/
def route305 : Chain :=
  ⟨⟨1089928195858, 1236950581248⟩, 37, [], 37⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1089928195858 1236950581248 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 230990 (mod 262144): B = 1089951788818 (mod 1236950581248), clock 37, endpoint 341379569 + 387420489 z. -/
def route306 : Chain :=
  ⟨⟨1089951788818, 1236950581248⟩, 37, [], 37⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1089951788818 1236950581248 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 231938 (mod 262144): B = 1094425014034 (mod 1236950581248), clock 37, endpoint 1028341829 + 1162261467 z. -/
def route307 : Chain :=
  ⟨⟨1094425014034, 1236950581248⟩, 37, [], 37⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1094425014034 1236950581248 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 231979 (mod 262144): B = 1094618476306 (mod 1236950581248), clock 37, endpoint 9256712483 + 10460353203 z. -/
def route308 : Chain :=
  ⟨⟨1094618476306, 1236950581248⟩, 37, [], 37⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1094618476306 1236950581248 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 232315 (mod 262144): B = 1096203923218 (mod 1236950581248), clock 37, endpoint 9270119918 + 10460353203 z. -/
def route309 : Chain :=
  ⟨⟨1096203923218, 1236950581248⟩, 37, [], 37⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1096203923218 1236950581248 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 232482 (mod 262144): B = 1096991928082 (mod 1236950581248), clock 37, endpoint 9276783734 + 10460353203 z. -/
def route310 : Chain :=
  ⟨⟨1096991928082, 1236950581248⟩, 37, [], 37⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1096991928082 1236950581248 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 232715 (mod 262144): B = 1098091360018 (mod 1236950581248), clock 37, endpoint 1031786795 + 1162261467 z. -/
def route311 : Chain :=
  ⟨⟨1098091360018, 1236950581248⟩, 37, [], 37⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1098091360018 1236950581248 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 232915 (mod 262144): B = 1099035078418 (mod 1236950581248), clock 37, endpoint 3098020589 + 3486784401 z. -/
def route312 : Chain :=
  ⟨⟨1099035078418, 1236950581248⟩, 37, [], 37⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1099035078418 1236950581248 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 233251 (mod 262144): B = 1100620525330 (mod 1236950581248), clock 37, endpoint 1034163245 + 1162261467 z. -/
def route313 : Chain :=
  ⟨⟨1100620525330, 1236950581248⟩, 37, [], 37⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1100620525330 1236950581248 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 233347 (mod 262144): B = 1101073510162 (mod 1236950581248), clock 37, endpoint 3103766633 + 3486784401 z. -/
def route314 : Chain :=
  ⟨⟨1101073510162, 1236950581248⟩, 37, [], 37⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1101073510162 1236950581248 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 234574 (mod 262144): B = 1106863222546 (mod 1236950581248), clock 37, endpoint 115558778 + 129140163 z. -/
def route315 : Chain :=
  ⟨⟨1106863222546, 1236950581248⟩, 37, [], 37⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1106863222546 1236950581248 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 237931 (mod 262144): B = 1122703535890 (mod 1236950581248), clock 37, endpoint 351637616 + 387420489 z. -/
def route316 : Chain :=
  ⟨⟨1122703535890, 1236950581248⟩, 37, [], 37⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1122703535890 1236950581248 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 238264 (mod 262144): B = 1124274827026 (mod 1236950581248), clock 37, endpoint 352129754 + 387420489 z. -/
def route317 : Chain :=
  ⟨⟨1124274827026, 1236950581248⟩, 37, [], 37⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1124274827026 1236950581248 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 238563 (mod 262144): B = 1125685686034 (mod 1236950581248), clock 37, endpoint 3173144789 + 3486784401 z. -/
def route318 : Chain :=
  ⟨⟨1125685686034, 1236950581248⟩, 37, [], 37⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1125685686034 1236950581248 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 238582 (mod 262144): B = 1125775339282 (mod 1236950581248), clock 37, endpoint 3173397509 + 3486784401 z. -/
def route319 : Chain :=
  ⟨⟨1125775339282, 1236950581248⟩, 37, [], 37⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1125775339282 1236950581248 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 240374 (mod 262144): B = 1134231056146 (mod 1236950581248), clock 37, endpoint 1065744317 + 1162261467 z. -/
def route320 : Chain :=
  ⟨⟨1134231056146, 1236950581248⟩, 37, [], 37⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1134231056146 1236950581248 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 240826 (mod 262144): B = 1136363859730 (mod 1236950581248), clock 37, endpoint 1067748338 + 1162261467 z. -/
def route321 : Chain :=
  ⟨⟨1136363859730, 1236950581248⟩, 37, [], 37⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1136363859730 1236950581248 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 241531 (mod 262144): B = 1139690467090 (mod 1236950581248), clock 37, endpoint 9637866710 + 10460353203 z. -/
def route322 : Chain :=
  ⟨⟨1139690467090, 1236950581248⟩, 37, [], 37⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1139690467090 1236950581248 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 241714 (mod 262144): B = 1140553969426 (mod 1236950581248), clock 37, endpoint 1071685442 + 1162261467 z. -/
def route323 : Chain :=
  ⟨⟨1140553969426, 1236950581248⟩, 37, [], 37⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1140553969426 1236950581248 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 241718 (mod 262144): B = 1140572843794 (mod 1236950581248), clock 37, endpoint 3215109530 + 3486784401 z. -/
def route324 : Chain :=
  ⟨⟨1140572843794, 1236950581248⟩, 37, [], 37⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1140572843794 1236950581248 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 242050 (mod 262144): B = 1142139416338 (mod 1236950581248), clock 37, endpoint 3219525470 + 3486784401 z. -/
def route325 : Chain :=
  ⟨⟨1142139416338, 1236950581248⟩, 37, [], 37⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1142139416338 1236950581248 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 242426 (mod 262144): B = 1143913606930 (mod 1236950581248), clock 37, endpoint 1074842219 + 1162261467 z. -/
def route326 : Chain :=
  ⟨⟨1143913606930, 1236950581248⟩, 37, [], 37⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1143913606930 1236950581248 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 243207 (mod 262144): B = 1147598827282 (mod 1236950581248), clock 37, endpoint 3234914759 + 3486784401 z. -/
def route327 : Chain :=
  ⟨⟨1147598827282, 1236950581248⟩, 37, [], 37⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1147598827282 1236950581248 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 243934 (mod 262144): B = 1151029243666 (mod 1236950581248), clock 37, endpoint 1081528202 + 1162261467 z. -/
def route328 : Chain :=
  ⟨⟨1151029243666, 1236950581248⟩, 37, [], 37⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1151029243666 1236950581248 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 244914 (mod 262144): B = 1155653463826 (mod 1236950581248), clock 37, endpoint 1085873204 + 1162261467 z. -/
def route329 : Chain :=
  ⟨⟨1155653463826, 1236950581248⟩, 37, [], 37⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1155653463826 1236950581248 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 244936 (mod 262144): B = 1155757272850 (mod 1236950581248), clock 37, endpoint 1085970746 + 1162261467 z. -/
def route330 : Chain :=
  ⟨⟨1155757272850, 1236950581248⟩, 37, [], 37⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1155757272850 1236950581248 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 245579 (mod 262144): B = 1158791327506 (mod 1236950581248), clock 37, endpoint 9799394381 + 10460353203 z. -/
def route331 : Chain :=
  ⟨⟨1158791327506, 1236950581248⟩, 37, [], 37⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1158791327506 1236950581248 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 246786 (mod 262144): B = 1164486668050 (mod 1236950581248), clock 37, endpoint 3282519134 + 3486784401 z. -/
def route332 : Chain :=
  ⟨⟨1164486668050, 1236950581248⟩, 37, [], 37⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1164486668050 1236950581248 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 248118 (mod 262144): B = 1170771832594 (mod 1236950581248), clock 37, endpoint 3300236102 + 3486784401 z. -/
def route333 : Chain :=
  ⟨⟨1170771832594, 1236950581248⟩, 37, [], 37⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1170771832594 1236950581248 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 248142 (mod 262144): B = 1170885078802 (mod 1236950581248), clock 37, endpoint 1100185112 + 1162261467 z. -/
def route334 : Chain :=
  ⟨⟨1170885078802, 1236950581248⟩, 37, [], 37⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1170885078802 1236950581248 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 248219 (mod 262144): B = 1171248410386 (mod 1236950581248), clock 37, endpoint 3301579505 + 3486784401 z. -/
def route335 : Chain :=
  ⟨⟨1171248410386, 1236950581248⟩, 37, [], 37⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1171248410386 1236950581248 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 248882 (mod 262144): B = 1174376836882 (mod 1236950581248), clock 37, endpoint 367822010 + 387420489 z. -/
def route336 : Chain :=
  ⟨⟨1174376836882, 1236950581248⟩, 37, [], 37⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1174376836882 1236950581248 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 249347 (mod 262144): B = 1176570982162 (mod 1236950581248), clock 37, endpoint 29849247569 + 31381059609 z. -/
def route337 : Chain :=
  ⟨⟨1176570982162, 1236950581248⟩, 37, [], 37⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1176570982162 1236950581248 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 249995 (mod 262144): B = 1179628629778 (mod 1236950581248), clock 37, endpoint 3325202129 + 3486784401 z. -/
def route338 : Chain :=
  ⟨⟨1179628629778, 1236950581248⟩, 37, [], 37⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1179628629778 1236950581248 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 250763 (mod 262144): B = 1183252508434 (mod 1236950581248), clock 37, endpoint 3335417318 + 3486784401 z. -/
def route339 : Chain :=
  ⟨⟨1183252508434, 1236950581248⟩, 37, [], 37⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1183252508434 1236950581248 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 251670 (mod 262144): B = 1187532271378 (mod 1236950581248), clock 37, endpoint 3347481350 + 3486784401 z. -/
def route340 : Chain :=
  ⟨⟨1187532271378, 1236950581248⟩, 37, [], 37⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1187532271378 1236950581248 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 252702 (mod 262144): B = 1192401858322 (mod 1236950581248), clock 37, endpoint 373467557 + 387420489 z. -/
def route341 : Chain :=
  ⟨⟨1192401858322, 1236950581248⟩, 37, [], 37⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1192401858322 1236950581248 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 253083 (mod 262144): B = 1194199641874 (mod 1236950581248), clock 37, endpoint 10098827099 + 10460353203 z. -/
def route342 : Chain :=
  ⟨⟨1194199641874, 1236950581248⟩, 37, [], 37⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1194199641874 1236950581248 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 253218 (mod 262144): B = 1194836651794 (mod 1236950581248), clock 37, endpoint 10104214016 + 10460353203 z. -/
def route343 : Chain :=
  ⟨⟨1194836651794, 1236950581248⟩, 37, [], 37⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1194836651794 1236950581248 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 253818 (mod 262144): B = 1197667806994 (mod 1236950581248), clock 37, endpoint 3376051955 + 3486784401 z. -/
def route344 : Chain :=
  ⟨⟨1197667806994, 1236950581248⟩, 37, [], 37⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1197667806994 1236950581248 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 254411 (mod 262144): B = 1200465932050 (mod 1236950581248), clock 37, endpoint 10151818391 + 10460353203 z. -/
def route345 : Chain :=
  ⟨⟨1200465932050, 1236950581248⟩, 37, [], 37⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1200465932050 1236950581248 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 255979 (mod 262144): B = 1207864684306 (mod 1236950581248), clock 37, endpoint 3404795474 + 3486784401 z. -/
def route346 : Chain :=
  ⟨⟨1207864684306, 1236950581248⟩, 37, [], 37⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1207864684306 1236950581248 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 256130 (mod 262144): B = 1208577191698 (mod 1236950581248), clock 37, endpoint 3406803929 + 3486784401 z. -/
def route347 : Chain :=
  ⟨⟨1208577191698, 1236950581248⟩, 37, [], 37⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1208577191698 1236950581248 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 256306 (mod 262144): B = 1209407663890 (mod 1236950581248), clock 37, endpoint 3409144910 + 3486784401 z. -/
def route348 : Chain :=
  ⟨⟨1209407663890, 1236950581248⟩, 37, [], 37⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1209407663890 1236950581248 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 256642 (mod 262144): B = 1210993110802 (mod 1236950581248), clock 37, endpoint 1137871352 + 1162261467 z. -/
def route349 : Chain :=
  ⟨⟨1210993110802, 1236950581248⟩, 37, [], 37⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1210993110802 1236950581248 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 256899 (mod 262144): B = 1212205788946 (mod 1236950581248), clock 37, endpoint 10251097256 + 10460353203 z. -/
def route350 : Chain :=
  ⟨⟨1212205788946, 1236950581248⟩, 37, [], 37⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1212205788946 1236950581248 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 258846 (mod 262144): B = 1221392887570 (mod 1236950581248), clock 37, endpoint 1147643174 + 1162261467 z. -/
def route351 : Chain :=
  ⟨⟨1221392887570, 1236950581248⟩, 37, [], 37⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1221392887570 1236950581248 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 259122 (mod 262144): B = 1222695218962 (mod 1236950581248), clock 37, endpoint 1148866868 + 1162261467 z. -/
def route352 : Chain :=
  ⟨⟨1222695218962, 1236950581248⟩, 37, [], 37⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1222695218962 1236950581248 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 260619 (mod 262144): B = 1229758951186 (mod 1236950581248), clock 37, endpoint 1155504080 + 1162261467 z. -/
def route353 : Chain :=
  ⟨⟨1229758951186, 1236950581248⟩, 37, [], 37⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1229758951186 1236950581248 :=
  path (face J) hinv route353 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow13Depth18
