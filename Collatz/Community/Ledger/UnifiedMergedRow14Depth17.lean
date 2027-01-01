import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,14) depth 17: 507 merged classes

Row (2,14) is `B = 1863442 + 9437184 n` (mali's V J map n-70e7a5cbda).
Depth <= 16 merged classes were formalized separately
(UnifiedMergedRow14Depth16 n-b7d7688665 and earlier batches); these are the
minimal equal-clock merged classes at depth 17, excluding largest
subclasses:
n = 46, 585, 644, 810, 1170, 1698, 1771, 2576, 2884, 3346, 3771, 4356, 4431, 4562, 4673, 4884, 4946, 5170, 5455, 5563, 7215, 7271, 7664, 7702, 7739, 9353, 9374, 9591, 9968, 10146, 10171, 10172, 10287, 10465, 10722, 11008, 11415, 11721, 11770, 12146, 12176, 12299, 12307, 12715, 13005, 13085, 13440, 13543, 14249, 14433, 14462, 14699, 14724, 14898, 15032, 15259, 15314, 15453, 15650, 15670, 15744, 15958, 16116, 16225, 16558, 16636, 16649, 16669, 17472, 17853, 18174, 18766, 19937, 20381, 20480, 20626, 20919, 21099, 21462, 22111, 22498, 22542, 22633, 22817, 22912, 23581, 23675, 23728, 25067, 25177, 25289, 25673, 25821, 25874, 25935, 26311, 26584, 27120, 27609, 27666, 28260, 28383, 28385, 28913, 29021, 29354, 30096, 30576, 30681, 30823, 31012, 31420, 31790, 32695, 32896, 33359, 33889, 34094, 34249, 34258, 34407, 34450, 34671, 34689, 34850, 34910, 34947, 34968, 35133, 35280, 36041, 36100, 36266, 36352, 36823, 36914, 37290, 37336, 37398, 37449, 37981, 38287, 38366, 38404, 39527, 39555, 39773, 40425, 40723, 40790, 41262, 41646, 41856, 42006, 42044, 42062, 42153, 42802, 43120, 43177, 43195, 43485, 43579, 44142, 44361, 44849, 44974, 45330, 45331, 45378, 45794, 45810, 45929, 46093, 46237, 46483, 46512, 47486, 47778, 47854, 48673, 48729, 48970, 49918, 50160, 50354, 50599, 50911, 51246, 51510, 51823, 52178, 52222, 52238, 52457, 52463, 52509, 53087, 53089, 53236, 53371, 53422, 53503, 53705, 53947, 53950, 54178, 54283, 55408, 55436, 55472, 55510, 55527, 55556, 55887, 55991, 56327, 56361, 56548, 56846, 56943, 56958, 57437, 57439, 57712, 57770, 57979, 58063, 58146, 58162, 58463, 59012, 59056, 59390, 59776, 59864, 59945, 60206, 60523, 60907, 61129, 61249, 61656, 61661, 62322, 62413, 62419, 62441, 63657, 63677, 64255, 64530, 64861, 65194, 65968, 66017, 66352, 66857, 67004, 67024, 67414, 67529, 67567, 68306, 69328, 69374, 69531, 69700, 69756, 69976, 70122, 70387, 70589, 70675, 71261, 71275, 71344, 71390, 71556, 71613, 71659, 71727, 72353, 72417, 72522, 72820, 72830, 72875, 72891, 72905, 72943, 73481, 74787, 75037, 76179, 76385, 76496, 76637, 77161, 77166, 77213, 77554, 77601, 77902, 77919, 78126, 78132, 78334, 78596, 79320, 79598, 79858, 80372, 80528, 80786, 80788, 80862, 81326, 81565, 81810, 81902, 82049, 82589, 82767, 82887, 83627, 83815, 83844, 85426, 86148, 86480, 86561, 86638, 87026, 87326, 87362, 87410, 87722, 87785, 87826, 88215, 88269, 88654, 88662, 88809, 89070, 89343, 89369, 89513, 89565, 89731, 89851, 89898, 90219, 90738, 90811, 90845, 91169, 92093, 92115, 92121, 92358, 93295, 93602, 93986, 94187, 95440, 95507, 95785, 95979, 96210, 96254, 96723, 96734, 97010, 97337, 97454, 98002, 98096, 98520, 98748, 98799, 99054, 99186, 99517, 99691, 100047, 100178, 100713, 101119, 101200, 101231, 102045, 102290, 102510, 102610, 103280, 103299, 103335, 103687, 103799, 104114, 104225, 104297, 104303, 104354, 104359, 104370, 104445, 104738, 105689, 105823, 105954, 105970, 106227, 106820, 106847, 106939, 106992, 107111, 108014, 108031, 108139, 108265, 108715, 108964, 109056, 109417, 109464, 109714, 110130, 110227, 111007, 111151, 111182, 111323, 111821, 111841, 112008, 112225, 112768, 112974, 113360, 113643, 114397, 114602, 114664, 116151, 116355, 116706, 117078, 117136, 117360, 117543, 118204, 118313, 119235, 119344, 120031, 120489, 120491, 120905, 121686, 121816, 121872, 122045, 122131, 122290, 122351, 122593, 122838, 122977, 123298, 123597, 123615, 123666, 123890, 124193, 124221, 124248, 124304, 124527, 124594, 124839, 124841, 125865, 125934, 125935, 126217, 126404, 126625, 126903, 126906, 127090, 127241, 127266, 127327, 128591, 129058, 129222, 129636, 129949, 130527, 130638, 130896, 130973, 131055 (mod 131072).
Arms `B` and `9B-1` meet at equal clock 37, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 507/131072 of row parameter,
pairwise disjoint, disjoint from depth <= 16 classes and from
mali's largest paid row-14 class `n = 5 (mod 16)` (further
depth-17 minimal classes excluded as largest subclasses are listed
in the note). Ternary overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow14Depth17
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 46 (mod 131072): B = 435973906 (mod 1236950581248), clock 37, endpoint 3686843 + 10460353203 z. -/
def route0 : Chain :=
  ⟨⟨435973906, 1236950581248⟩, 37, [], 37⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 435973906 1236950581248 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 585 (mod 131072): B = 5522616082 (mod 1236950581248), clock 37, endpoint 15567455 + 3486784401 z. -/
def route1 : Chain :=
  ⟨⟨5522616082, 1236950581248⟩, 37, [], 37⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5522616082 1236950581248 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 644 (mod 131072): B = 6079409938 (mod 1236950581248), clock 37, endpoint 51410927 + 10460353203 z. -/
def route2 : Chain :=
  ⟨⟨6079409938, 1236950581248⟩, 37, [], 37⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6079409938 1236950581248 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 810 (mod 131072): B = 7645982482 (mod 1236950581248), clock 37, endpoint 7184306 + 1162261467 z. -/
def route3 : Chain :=
  ⟨⟨7645982482, 1236950581248⟩, 37, [], 37⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7645982482 1236950581248 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 1170 (mod 131072): B = 11043368722 (mod 1236950581248), clock 37, endpoint 93388970 + 10460353203 z. -/
def route4 : Chain :=
  ⟨⟨11043368722, 1236950581248⟩, 37, [], 37⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11043368722 1236950581248 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1698 (mod 131072): B = 16026201874 (mod 1236950581248), clock 37, endpoint 15058514 + 1162261467 z. -/
def route5 : Chain :=
  ⟨⟨16026201874, 1236950581248⟩, 37, [], 37⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16026201874 1236950581248 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1771 (mod 131072): B = 16715116306 (mod 1236950581248), clock 37, endpoint 141352472 + 10460353203 z. -/
def route6 : Chain :=
  ⟨⟨16715116306, 1236950581248⟩, 37, [], 37⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16715116306 1236950581248 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 2576 (mod 131072): B = 24312049426 (mod 1236950581248), clock 37, endpoint 205596431 + 10460353203 z. -/
def route7 : Chain :=
  ⟨⟨24312049426, 1236950581248⟩, 37, [], 37⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24312049426 1236950581248 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 2884 (mod 131072): B = 27218702098 (mod 1236950581248), clock 37, endpoint 690530186 + 31381059609 z. -/
def route8 : Chain :=
  ⟨⟨27218702098, 1236950581248⟩, 37, [], 37⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27218702098 1236950581248 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 3346 (mod 131072): B = 31578681106 (mod 1236950581248), clock 37, endpoint 89015726 + 3486784401 z. -/
def route9 : Chain :=
  ⟨⟨31578681106, 1236950581248⟩, 37, [], 37⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31578681106 1236950581248 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 3771 (mod 131072): B = 35589484306 (mod 1236950581248), clock 37, endpoint 902894384 + 31381059609 z. -/
def route10 : Chain :=
  ⟨⟨35589484306, 1236950581248⟩, 37, [], 37⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35589484306 1236950581248 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 4356 (mod 131072): B = 41110236946 (mod 1236950581248), clock 37, endpoint 347651399 + 10460353203 z. -/
def route11 : Chain :=
  ⟨⟨41110236946, 1236950581248⟩, 37, [], 37⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41110236946 1236950581248 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 4431 (mod 131072): B = 41818025746 (mod 1236950581248), clock 37, endpoint 39292985 + 1162261467 z. -/
def route12 : Chain :=
  ⟨⟨41818025746, 1236950581248⟩, 37, [], 37⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41818025746 1236950581248 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 4562 (mod 131072): B = 43054296850 (mod 1236950581248), clock 37, endpoint 121363823 + 3486784401 z. -/
def route13 : Chain :=
  ⟨⟨43054296850, 1236950581248⟩, 37, [], 37⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43054296850 1236950581248 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 4673 (mod 131072): B = 44101824274 (mod 1236950581248), clock 37, endpoint 124316651 + 3486784401 z. -/
def route14 : Chain :=
  ⟨⟨44101824274, 1236950581248⟩, 37, [], 37⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44101824274 1236950581248 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 4884 (mod 131072): B = 46093070098 (mod 1236950581248), clock 37, endpoint 1169367155 + 31381059609 z. -/
def route15 : Chain :=
  ⟨⟨46093070098, 1236950581248⟩, 37, [], 37⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46093070098 1236950581248 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 4946 (mod 131072): B = 46678175506 (mod 1236950581248), clock 37, endpoint 131579012 + 3486784401 z. -/
def route16 : Chain :=
  ⟨⟨46678175506, 1236950581248⟩, 37, [], 37⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46678175506 1236950581248 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 5170 (mod 131072): B = 48792104722 (mod 1236950581248), clock 37, endpoint 412613615 + 10460353203 z. -/
def route17 : Chain :=
  ⟨⟨48792104722, 1236950581248⟩, 37, [], 37⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48792104722 1236950581248 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 5455 (mod 131072): B = 51481702162 (mod 1236950581248), clock 37, endpoint 145119458 + 3486784401 z. -/
def route18 : Chain :=
  ⟨⟨51481702162, 1236950581248⟩, 37, [], 37⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51481702162 1236950581248 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 5563 (mod 131072): B = 52500918034 (mod 1236950581248), clock 37, endpoint 443977436 + 10460353203 z. -/
def route19 : Chain :=
  ⟨⟨52500918034, 1236950581248⟩, 37, [], 37⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52500918034 1236950581248 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 7215 (mod 131072): B = 68091146002 (mod 1236950581248), clock 37, endpoint 21326564 + 387420489 z. -/
def route20 : Chain :=
  ⟨⟨68091146002, 1236950581248⟩, 37, [], 37⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68091146002 1236950581248 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 7271 (mod 131072): B = 68619628306 (mod 1236950581248), clock 37, endpoint 64476263 + 1162261467 z. -/
def route21 : Chain :=
  ⟨⟨68619628306, 1236950581248⟩, 37, [], 37⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68619628306 1236950581248 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 7664 (mod 131072): B = 72328441618 (mod 1236950581248), clock 37, endpoint 611650181 + 10460353203 z. -/
def route22 : Chain :=
  ⟨⟨72328441618, 1236950581248⟩, 37, [], 37⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72328441618 1236950581248 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 7702 (mod 131072): B = 72687054610 (mod 1236950581248), clock 37, endpoint 204894272 + 3486784401 z. -/
def route23 : Chain :=
  ⟨⟨72687054610, 1236950581248⟩, 37, [], 37⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72687054610 1236950581248 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 7739 (mod 131072): B = 73036230418 (mod 1236950581248), clock 37, endpoint 205878548 + 3486784401 z. -/
def route24 : Chain :=
  ⟨⟨73036230418, 1236950581248⟩, 37, [], 37⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73036230418 1236950581248 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 9353 (mod 131072): B = 88267845394 (mod 1236950581248), clock 37, endpoint 248814263 + 3486784401 z. -/
def route25 : Chain :=
  ⟨⟨88267845394, 1236950581248⟩, 37, [], 37⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88267845394 1236950581248 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 9374 (mod 131072): B = 88466026258 (mod 1236950581248), clock 37, endpoint 748118717 + 10460353203 z. -/
def route26 : Chain :=
  ⟨⟨88466026258, 1236950581248⟩, 37, [], 37⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88466026258 1236950581248 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 9591 (mod 131072): B = 90513895186 (mod 1236950581248), clock 37, endpoint 765436655 + 10460353203 z. -/
def route27 : Chain :=
  ⟨⟨90513895186, 1236950581248⟩, 37, [], 37⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90513895186 1236950581248 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 9968 (mod 131072): B = 94071713554 (mod 1236950581248), clock 37, endpoint 265174526 + 3486784401 z. -/
def route28 : Chain :=
  ⟨⟨94071713554, 1236950581248⟩, 37, [], 37⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94071713554 1236950581248 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 10146 (mod 131072): B = 95751532306 (mod 1236950581248), clock 37, endpoint 809729075 + 10460353203 z. -/
def route29 : Chain :=
  ⟨⟨95751532306, 1236950581248⟩, 37, [], 37⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95751532306 1236950581248 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 10171 (mod 131072): B = 95987461906 (mod 1236950581248), clock 37, endpoint 811724228 + 10460353203 z. -/
def route30 : Chain :=
  ⟨⟨95987461906, 1236950581248⟩, 37, [], 37⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95987461906 1236950581248 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 10172 (mod 131072): B = 95996899090 (mod 1236950581248), clock 37, endpoint 811804034 + 10460353203 z. -/
def route31 : Chain :=
  ⟨⟨95996899090, 1236950581248⟩, 37, [], 37⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95996899090 1236950581248 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 10287 (mod 131072): B = 97082175250 (mod 1236950581248), clock 37, endpoint 91220195 + 1162261467 z. -/
def route32 : Chain :=
  ⟨⟨97082175250, 1236950581248⟩, 37, [], 37⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97082175250 1236950581248 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 10465 (mod 131072): B = 98761994002 (mod 1236950581248), clock 37, endpoint 835187240 + 10460353203 z. -/
def route33 : Chain :=
  ⟨⟨98761994002, 1236950581248⟩, 37, [], 37⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98761994002 1236950581248 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 10722 (mod 131072): B = 101187350290 (mod 1236950581248), clock 37, endpoint 285232475 + 3486784401 z. -/
def route34 : Chain :=
  ⟨⟨101187350290, 1236950581248⟩, 37, [], 37⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101187350290 1236950581248 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 11008 (mod 131072): B = 103886384914 (mod 1236950581248), clock 37, endpoint 878521985 + 10460353203 z. -/
def route35 : Chain :=
  ⟨⟨103886384914, 1236950581248⟩, 37, [], 37⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103886384914 1236950581248 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 11415 (mod 131072): B = 107727318802 (mod 1236950581248), clock 37, endpoint 911003093 + 10460353203 z. -/
def route36 : Chain :=
  ⟨⟨107727318802, 1236950581248⟩, 37, [], 37⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107727318802 1236950581248 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 11721 (mod 131072): B = 110615097106 (mod 1236950581248), clock 37, endpoint 311807927 + 3486784401 z. -/
def route37 : Chain :=
  ⟨⟨110615097106, 1236950581248⟩, 37, [], 37⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110615097106 1236950581248 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 11770 (mod 131072): B = 111077519122 (mod 1236950581248), clock 37, endpoint 34790159 + 387420489 z. -/
def route38 : Chain :=
  ⟨⟨111077519122, 1236950581248⟩, 37, [], 37⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111077519122 1236950581248 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 12146 (mod 131072): B = 114625900306 (mod 1236950581248), clock 37, endpoint 2908024193 + 31381059609 z. -/
def route39 : Chain :=
  ⟨⟨114625900306, 1236950581248⟩, 37, [], 37⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114625900306 1236950581248 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 12176 (mod 131072): B = 114909015826 (mod 1236950581248), clock 37, endpoint 971735582 + 10460353203 z. -/
def route40 : Chain :=
  ⟨⟨114909015826, 1236950581248⟩, 37, [], 37⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114909015826 1236950581248 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 12299 (mod 131072): B = 116069789458 (mod 1236950581248), clock 37, endpoint 327183914 + 3486784401 z. -/
def route41 : Chain :=
  ⟨⟨116069789458, 1236950581248⟩, 37, [], 37⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116069789458 1236950581248 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 12307 (mod 131072): B = 116145286930 (mod 1236950581248), clock 37, endpoint 982190189 + 10460353203 z. -/
def route42 : Chain :=
  ⟨⟨116145286930, 1236950581248⟩, 37, [], 37⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116145286930 1236950581248 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 12715 (mod 131072): B = 119995658002 (mod 1236950581248), clock 37, endpoint 338250368 + 3486784401 z. -/
def route43 : Chain :=
  ⟨⟨119995658002, 1236950581248⟩, 37, [], 37⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119995658002 1236950581248 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 13005 (mod 131072): B = 122732441362 (mod 1236950581248), clock 37, endpoint 115321655 + 1162261467 z. -/
def route44 : Chain :=
  ⟨⟨122732441362, 1236950581248⟩, 37, [], 37⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122732441362 1236950581248 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 13085 (mod 131072): B = 123487416082 (mod 1236950581248), clock 37, endpoint 348093128 + 3486784401 z. -/
def route45 : Chain :=
  ⟨⟨123487416082, 1236950581248⟩, 37, [], 37⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123487416082 1236950581248 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 13440 (mod 131072): B = 126837616402 (mod 1236950581248), clock 37, endpoint 1072610570 + 10460353203 z. -/
def route46 : Chain :=
  ⟨⟨126837616402, 1236950581248⟩, 37, [], 37⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126837616402 1236950581248 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 13543 (mod 131072): B = 127809646354 (mod 1236950581248), clock 37, endpoint 360276869 + 3486784401 z. -/
def route47 : Chain :=
  ⟨⟨127809646354, 1236950581248⟩, 37, [], 37⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127809646354 1236950581248 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 14249 (mod 131072): B = 134472298258 (mod 1236950581248), clock 37, endpoint 126352640 + 1162261467 z. -/
def route48 : Chain :=
  ⟨⟨134472298258, 1236950581248⟩, 37, [], 37⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 134472298258 1236950581248 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 14433 (mod 131072): B = 136208740114 (mod 1236950581248), clock 37, endpoint 1151858090 + 10460353203 z. -/
def route49 : Chain :=
  ⟨⟨136208740114, 1236950581248⟩, 37, [], 37⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136208740114 1236950581248 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 14462 (mod 131072): B = 136482418450 (mod 1236950581248), clock 37, endpoint 1154172467 + 10460353203 z. -/
def route50 : Chain :=
  ⟨⟨136482418450, 1236950581248⟩, 37, [], 37⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136482418450 1236950581248 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 14699 (mod 131072): B = 138719031058 (mod 1236950581248), clock 37, endpoint 391028843 + 3486784401 z. -/
def route51 : Chain :=
  ⟨⟨138719031058, 1236950581248⟩, 37, [], 37⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138719031058 1236950581248 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 14724 (mod 131072): B = 138954960658 (mod 1236950581248), clock 37, endpoint 10575735131 + 94143178827 z. -/
def route52 : Chain :=
  ⟨⟨138954960658, 1236950581248⟩, 37, [], 37⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138954960658 1236950581248 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 14898 (mod 131072): B = 140597030674 (mod 1236950581248), clock 37, endpoint 396322652 + 3486784401 z. -/
def route53 : Chain :=
  ⟨⟨140597030674, 1236950581248⟩, 37, [], 37⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140597030674 1236950581248 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 15032 (mod 131072): B = 141861613330 (mod 1236950581248), clock 37, endpoint 399887327 + 3486784401 z. -/
def route54 : Chain :=
  ⟨⟨141861613330, 1236950581248⟩, 37, [], 37⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141861613330 1236950581248 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 15259 (mod 131072): B = 144003854098 (mod 1236950581248), clock 37, endpoint 1217777978 + 10460353203 z. -/
def route55 : Chain :=
  ⟨⟨144003854098, 1236950581248⟩, 37, [], 37⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144003854098 1236950581248 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 15314 (mod 131072): B = 144522899218 (mod 1236950581248), clock 37, endpoint 407389106 + 3486784401 z. -/
def route56 : Chain :=
  ⟨⟨144522899218, 1236950581248⟩, 37, [], 37⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144522899218 1236950581248 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 15453 (mod 131072): B = 145834667794 (mod 1236950581248), clock 37, endpoint 411086792 + 3486784401 z. -/
def route57 : Chain :=
  ⟨⟨145834667794, 1236950581248⟩, 37, [], 37⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145834667794 1236950581248 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 15650 (mod 131072): B = 147693793042 (mod 1236950581248), clock 37, endpoint 138775799 + 1162261467 z. -/
def route58 : Chain :=
  ⟨⟨147693793042, 1236950581248⟩, 37, [], 37⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147693793042 1236950581248 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 15670 (mod 131072): B = 147882536722 (mod 1236950581248), clock 37, endpoint 416859437 + 3486784401 z. -/
def route59 : Chain :=
  ⟨⟨147882536722, 1236950581248⟩, 37, [], 37⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147882536722 1236950581248 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 15744 (mod 131072): B = 148580888338 (mod 1236950581248), clock 37, endpoint 418827989 + 3486784401 z. -/
def route60 : Chain :=
  ⟨⟨148580888338, 1236950581248⟩, 37, [], 37⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148580888338 1236950581248 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 15958 (mod 131072): B = 150600445714 (mod 1236950581248), clock 37, endpoint 3820687454 + 31381059609 z. -/
def route61 : Chain :=
  ⟨⟨150600445714, 1236950581248⟩, 37, [], 37⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150600445714 1236950581248 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 16116 (mod 131072): B = 152091520786 (mod 1236950581248), clock 37, endpoint 1286171858 + 10460353203 z. -/
def route62 : Chain :=
  ⟨⟨152091520786, 1236950581248⟩, 37, [], 37⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 152091520786 1236950581248 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 16225 (mod 131072): B = 153120173842 (mod 1236950581248), clock 37, endpoint 431623577 + 3486784401 z. -/
def route63 : Chain :=
  ⟨⟨153120173842, 1236950581248⟩, 37, [], 37⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 153120173842 1236950581248 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 16558 (mod 131072): B = 156262756114 (mod 1236950581248), clock 37, endpoint 440482061 + 3486784401 z. -/
def route64 : Chain :=
  ⟨⟨156262756114, 1236950581248⟩, 37, [], 37⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 156262756114 1236950581248 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 16636 (mod 131072): B = 156998856466 (mod 1236950581248), clock 37, endpoint 1327671062 + 10460353203 z. -/
def route65 : Chain :=
  ⟨⟨156998856466, 1236950581248⟩, 37, [], 37⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 156998856466 1236950581248 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 16649 (mod 131072): B = 157121539858 (mod 1236950581248), clock 37, endpoint 147634283 + 1162261467 z. -/
def route66 : Chain :=
  ⟨⟨157121539858, 1236950581248⟩, 37, [], 37⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 157121539858 1236950581248 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 16669 (mod 131072): B = 157310283538 (mod 1236950581248), clock 37, endpoint 443434889 + 3486784401 z. -/
def route67 : Chain :=
  ⟨⟨157310283538, 1236950581248⟩, 37, [], 37⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 157310283538 1236950581248 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 17472 (mod 131072): B = 164888342290 (mod 1236950581248), clock 37, endpoint 154932113 + 1162261467 z. -/
def route68 : Chain :=
  ⟨⟨164888342290, 1236950581248⟩, 37, [], 37⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 164888342290 1236950581248 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 17853 (mod 131072): B = 168483909394 (mod 1236950581248), clock 37, endpoint 474931721 + 3486784401 z. -/
def route69 : Chain :=
  ⟨⟨168483909394, 1236950581248⟩, 37, [], 37⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 168483909394 1236950581248 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 18174 (mod 131072): B = 171513245458 (mod 1236950581248), clock 37, endpoint 1450412939 + 10460353203 z. -/
def route70 : Chain :=
  ⟨⟨171513245458, 1236950581248⟩, 37, [], 37⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 171513245458 1236950581248 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 18766 (mod 131072): B = 177100058386 (mod 1236950581248), clock 37, endpoint 1497658187 + 10460353203 z. -/
def route71 : Chain :=
  ⟨⟨177100058386, 1236950581248⟩, 37, [], 37⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 177100058386 1236950581248 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 19937 (mod 131072): B = 188151000850 (mod 1236950581248), clock 37, endpoint 176790134 + 1162261467 z. -/
def route72 : Chain :=
  ⟨⟨188151000850, 1236950581248⟩, 37, [], 37⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 188151000850 1236950581248 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 20381 (mod 131072): B = 192341110546 (mod 1236950581248), clock 37, endpoint 180727238 + 1162261467 z. -/
def route73 : Chain :=
  ⟨⟨192341110546, 1236950581248⟩, 37, [], 37⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 192341110546 1236950581248 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 20480 (mod 131072): B = 193275391762 (mod 1236950581248), clock 37, endpoint 1634445947 + 10460353203 z. -/
def route74 : Chain :=
  ⟨⟨193275391762, 1236950581248⟩, 37, [], 37⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193275391762 1236950581248 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 20626 (mod 131072): B = 194653220626 (mod 1236950581248), clock 37, endpoint 182899739 + 1162261467 z. -/
def route75 : Chain :=
  ⟨⟨194653220626, 1236950581248⟩, 37, [], 37⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 194653220626 1236950581248 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 20919 (mod 131072): B = 197418315538 (mod 1236950581248), clock 37, endpoint 556493618 + 3486784401 z. -/
def route76 : Chain :=
  ⟨⟨197418315538, 1236950581248⟩, 37, [], 37⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 197418315538 1236950581248 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 21099 (mod 131072): B = 199117008658 (mod 1236950581248), clock 37, endpoint 5051537885 + 31381059609 z. -/
def route77 : Chain :=
  ⟨⟨199117008658, 1236950581248⟩, 37, [], 37⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 199117008658 1236950581248 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 21462 (mod 131072): B = 202542706450 (mod 1236950581248), clock 37, endpoint 1712815598 + 10460353203 z. -/
def route78 : Chain :=
  ⟨⟨202542706450, 1236950581248⟩, 37, [], 37⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 202542706450 1236950581248 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 22111 (mod 131072): B = 208667438866 (mod 1236950581248), clock 37, endpoint 196067756 + 1162261467 z. -/
def route79 : Chain :=
  ⟨⟨208667438866, 1236950581248⟩, 37, [], 37⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 208667438866 1236950581248 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 22498 (mod 131072): B = 212319629074 (mod 1236950581248), clock 37, endpoint 1795494782 + 10460353203 z. -/
def route80 : Chain :=
  ⟨⟨212319629074, 1236950581248⟩, 37, [], 37⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 212319629074 1236950581248 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 22542 (mod 131072): B = 212734865170 (mod 1236950581248), clock 37, endpoint 599668751 + 3486784401 z. -/
def route81 : Chain :=
  ⟨⟨212734865170, 1236950581248⟩, 37, [], 37⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 212734865170 1236950581248 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 22633 (mod 131072): B = 213593648914 (mod 1236950581248), clock 37, endpoint 66898838 + 387420489 z. -/
def route82 : Chain :=
  ⟨⟨213593648914, 1236950581248⟩, 37, [], 37⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 213593648914 1236950581248 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 22817 (mod 131072): B = 215330090770 (mod 1236950581248), clock 37, endpoint 1820952947 + 10460353203 z. -/
def route83 : Chain :=
  ⟨⟨215330090770, 1236950581248⟩, 37, [], 37⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 215330090770 1236950581248 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 22912 (mod 131072): B = 216226623250 (mod 1236950581248), clock 37, endpoint 609511511 + 3486784401 z. -/
def route84 : Chain :=
  ⟨⟨216226623250, 1236950581248⟩, 37, [], 37⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 216226623250 1236950581248 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 23581 (mod 131072): B = 222540099346 (mod 1236950581248), clock 37, endpoint 209102762 + 1162261467 z. -/
def route85 : Chain :=
  ⟨⟨222540099346, 1236950581248⟩, 37, [], 37⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 222540099346 1236950581248 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 23675 (mod 131072): B = 223427194642 (mod 1236950581248), clock 37, endpoint 629808878 + 3486784401 z. -/
def route86 : Chain :=
  ⟨⟨223427194642, 1236950581248⟩, 37, [], 37⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 223427194642 1236950581248 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 23728 (mod 131072): B = 223927365394 (mod 1236950581248), clock 37, endpoint 1893656360 + 10460353203 z. -/
def route87 : Chain :=
  ⟨⟨223927365394, 1236950581248⟩, 37, [], 37⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 223927365394 1236950581248 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 25067 (mod 131072): B = 236563754770 (mod 1236950581248), clock 37, endpoint 666838937 + 3486784401 z. -/
def route88 : Chain :=
  ⟨⟨236563754770, 1236950581248⟩, 37, [], 37⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 236563754770 1236950581248 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 25177 (mod 131072): B = 237601845010 (mod 1236950581248), clock 37, endpoint 223255055 + 1162261467 z. -/
def route89 : Chain :=
  ⟨⟨237601845010, 1236950581248⟩, 37, [], 37⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 237601845010 1236950581248 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 25289 (mod 131072): B = 238658809618 (mod 1236950581248), clock 37, endpoint 672744593 + 3486784401 z. -/
def route90 : Chain :=
  ⟨⟨238658809618, 1236950581248⟩, 37, [], 37⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 238658809618 1236950581248 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 25673 (mod 131072): B = 242282688274 (mod 1236950581248), clock 37, endpoint 682959782 + 3486784401 z. -/
def route91 : Chain :=
  ⟨⟨242282688274, 1236950581248⟩, 37, [], 37⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 242282688274 1236950581248 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 25821 (mod 131072): B = 243679391506 (mod 1236950581248), clock 37, endpoint 686896886 + 3486784401 z. -/
def route92 : Chain :=
  ⟨⟨243679391506, 1236950581248⟩, 37, [], 37⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 243679391506 1236950581248 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 25874 (mod 131072): B = 244179562258 (mod 1236950581248), clock 37, endpoint 2064920384 + 10460353203 z. -/
def route93 : Chain :=
  ⟨⟨244179562258, 1236950581248⟩, 37, [], 37⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 244179562258 1236950581248 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 25935 (mod 131072): B = 244755230482 (mod 1236950581248), clock 37, endpoint 229976507 + 1162261467 z. -/
def route94 : Chain :=
  ⟨⟨244755230482, 1236950581248⟩, 37, [], 37⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 244755230482 1236950581248 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 26311 (mod 131072): B = 248303611666 (mod 1236950581248), clock 37, endpoint 699931892 + 3486784401 z. -/
def route95 : Chain :=
  ⟨⟨248303611666, 1236950581248⟩, 37, [], 37⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 248303611666 1236950581248 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 26584 (mod 131072): B = 250879962898 (mod 1236950581248), clock 37, endpoint 707194253 + 3486784401 z. -/
def route96 : Chain :=
  ⟨⟨250879962898, 1236950581248⟩, 37, [], 37⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250879962898 1236950581248 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 27120 (mod 131072): B = 255938293522 (mod 1236950581248), clock 37, endpoint 6493076579 + 31381059609 z. -/
def route97 : Chain :=
  ⟨⟨255938293522, 1236950581248⟩, 37, [], 37⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 255938293522 1236950581248 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 27609 (mod 131072): B = 260553076498 (mod 1236950581248), clock 37, endpoint 81606818 + 387420489 z. -/
def route98 : Chain :=
  ⟨⟨260553076498, 1236950581248⟩, 37, [], 37⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 260553076498 1236950581248 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 27666 (mod 131072): B = 261090995986 (mod 1236950581248), clock 37, endpoint 735977675 + 3486784401 z. -/
def route99 : Chain :=
  ⟨⟨261090995986, 1236950581248⟩, 37, [], 37⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 261090995986 1236950581248 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 28260 (mod 131072): B = 266696683282 (mod 1236950581248), clock 37, endpoint 2255337884 + 10460353203 z. -/
def route100 : Chain :=
  ⟨⟨266696683282, 1236950581248⟩, 37, [], 37⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 266696683282 1236950581248 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 28383 (mod 131072): B = 267857456914 (mod 1236950581248), clock 37, endpoint 755051348 + 3486784401 z. -/
def route101 : Chain :=
  ⟨⟨267857456914, 1236950581248⟩, 37, [], 37⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 267857456914 1236950581248 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 28385 (mod 131072): B = 267876331282 (mod 1236950581248), clock 37, endpoint 2265313655 + 10460353203 z. -/
def route102 : Chain :=
  ⟨⟨267876331282, 1236950581248⟩, 37, [], 37⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 267876331282 1236950581248 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 28913 (mod 131072): B = 272859164434 (mod 1236950581248), clock 37, endpoint 256383479 + 1162261467 z. -/
def route103 : Chain :=
  ⟨⟨272859164434, 1236950581248⟩, 37, [], 37⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 272859164434 1236950581248 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 29021 (mod 131072): B = 273878380306 (mod 1236950581248), clock 37, endpoint 772023458 + 3486784401 z. -/
def route104 : Chain :=
  ⟨⟨273878380306, 1236950581248⟩, 37, [], 37⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 273878380306 1236950581248 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 29354 (mod 131072): B = 277020962578 (mod 1236950581248), clock 37, endpoint 780881942 + 3486784401 z. -/
def route105 : Chain :=
  ⟨⟨277020962578, 1236950581248⟩, 37, [], 37⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 277020962578 1236950581248 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 30096 (mod 131072): B = 284023353106 (mod 1236950581248), clock 37, endpoint 2401861997 + 10460353203 z. -/
def route106 : Chain :=
  ⟨⟨284023353106, 1236950581248⟩, 37, [], 37⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 284023353106 1236950581248 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 30576 (mod 131072): B = 288553201426 (mod 1236950581248), clock 37, endpoint 7320506861 + 31381059609 z. -/
def route107 : Chain :=
  ⟨⟨288553201426, 1236950581248⟩, 37, [], 37⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 288553201426 1236950581248 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 30681 (mod 131072): B = 289544105746 (mod 1236950581248), clock 37, endpoint 272060957 + 1162261467 z. -/
def route108 : Chain :=
  ⟨⟨289544105746, 1236950581248⟩, 37, [], 37⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 289544105746 1236950581248 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 30823 (mod 131072): B = 290884185874 (mod 1236950581248), clock 37, endpoint 273320120 + 1162261467 z. -/
def route109 : Chain :=
  ⟨⟨290884185874, 1236950581248⟩, 37, [], 37⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 290884185874 1236950581248 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 31012 (mod 131072): B = 292667813650 (mod 1236950581248), clock 37, endpoint 2474964440 + 10460353203 z. -/
def route110 : Chain :=
  ⟨⟨292667813650, 1236950581248⟩, 37, [], 37⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 292667813650 1236950581248 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 31420 (mod 131072): B = 296518184722 (mod 1236950581248), clock 37, endpoint 2507525354 + 10460353203 z. -/
def route111 : Chain :=
  ⟨⟨296518184722, 1236950581248⟩, 37, [], 37⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 296518184722 1236950581248 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 31790 (mod 131072): B = 300009942802 (mod 1236950581248), clock 37, endpoint 2537053634 + 10460353203 z. -/
def route112 : Chain :=
  ⟨⟨300009942802, 1236950581248⟩, 37, [], 37⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 300009942802 1236950581248 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 32695 (mod 131072): B = 308550594322 (mod 1236950581248), clock 37, endpoint 2609278211 + 10460353203 z. -/
def route113 : Chain :=
  ⟨⟨308550594322, 1236950581248⟩, 37, [], 37⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 308550594322 1236950581248 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 32896 (mod 131072): B = 310447468306 (mod 1236950581248), clock 37, endpoint 7875957746 + 31381059609 z. -/
def route114 : Chain :=
  ⟨⟨310447468306, 1236950581248⟩, 37, [], 37⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 310447468306 1236950581248 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 33359 (mod 131072): B = 314816884498 (mod 1236950581248), clock 37, endpoint 887423168 + 3486784401 z. -/
def route115 : Chain :=
  ⟨⟨314816884498, 1236950581248⟩, 37, [], 37⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 314816884498 1236950581248 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 33889 (mod 131072): B = 319818592018 (mod 1236950581248), clock 37, endpoint 300507419 + 1162261467 z. -/
def route116 : Chain :=
  ⟨⟨319818592018, 1236950581248⟩, 37, [], 37⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 319818592018 1236950581248 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 34094 (mod 131072): B = 321753214738 (mod 1236950581248), clock 37, endpoint 906975677 + 3486784401 z. -/
def route117 : Chain :=
  ⟨⟨321753214738, 1236950581248⟩, 37, [], 37⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 321753214738 1236950581248 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 34249 (mod 131072): B = 323215978258 (mod 1236950581248), clock 37, endpoint 2733296987 + 10460353203 z. -/
def route118 : Chain :=
  ⟨⟨323215978258, 1236950581248⟩, 37, [], 37⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 323215978258 1236950581248 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 34258 (mod 131072): B = 323300912914 (mod 1236950581248), clock 37, endpoint 2734015241 + 10460353203 z. -/
def route119 : Chain :=
  ⟨⟨323300912914, 1236950581248⟩, 37, [], 37⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 323300912914 1236950581248 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 34407 (mod 131072): B = 324707053330 (mod 1236950581248), clock 37, endpoint 101700236 + 387420489 z. -/
def route120 : Chain :=
  ⟨⟨324707053330, 1236950581248⟩, 37, [], 37⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 324707053330 1236950581248 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 34450 (mod 131072): B = 325112852242 (mod 1236950581248), clock 37, endpoint 8248014074 + 31381059609 z. -/
def route121 : Chain :=
  ⟨⟨325112852242, 1236950581248⟩, 37, [], 37⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 325112852242 1236950581248 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 34671 (mod 131072): B = 327198469906 (mod 1236950581248), clock 37, endpoint 102480563 + 387420489 z. -/
def route122 : Chain :=
  ⟨⟨327198469906, 1236950581248⟩, 37, [], 37⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 327198469906 1236950581248 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 34689 (mod 131072): B = 327368339218 (mod 1236950581248), clock 37, endpoint 307601300 + 1162261467 z. -/
def route123 : Chain :=
  ⟨⟨327368339218, 1236950581248⟩, 37, [], 37⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 327368339218 1236950581248 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 34850 (mod 131072): B = 328887725842 (mod 1236950581248), clock 37, endpoint 2781260489 + 10460353203 z. -/
def route124 : Chain :=
  ⟨⟨328887725842, 1236950581248⟩, 37, [], 37⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 328887725842 1236950581248 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 34910 (mod 131072): B = 329453956882 (mod 1236950581248), clock 37, endpoint 2786048858 + 10460353203 z. -/
def route125 : Chain :=
  ⟨⟨329453956882, 1236950581248⟩, 37, [], 37⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 329453956882 1236950581248 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 34947 (mod 131072): B = 329803132690 (mod 1236950581248), clock 37, endpoint 2789001686 + 10460353203 z. -/
def route126 : Chain :=
  ⟨⟨329803132690, 1236950581248⟩, 37, [], 37⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 329803132690 1236950581248 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 34968 (mod 131072): B = 330001313554 (mod 1236950581248), clock 37, endpoint 930225872 + 3486784401 z. -/
def route127 : Chain :=
  ⟨⟨330001313554, 1236950581248⟩, 37, [], 37⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 330001313554 1236950581248 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 35133 (mod 131072): B = 331558448914 (mod 1236950581248), clock 37, endpoint 311538404 + 1162261467 z. -/
def route128 : Chain :=
  ⟨⟨331558448914, 1236950581248⟩, 37, [], 37⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 331558448914 1236950581248 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 35280 (mod 131072): B = 332945714962 (mod 1236950581248), clock 37, endpoint 2815577138 + 10460353203 z. -/
def route129 : Chain :=
  ⟨⟨332945714962, 1236950581248⟩, 37, [], 37⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 332945714962 1236950581248 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 36041 (mod 131072): B = 340127411986 (mod 1236950581248), clock 37, endpoint 958769876 + 3486784401 z. -/
def route130 : Chain :=
  ⟨⟨340127411986, 1236950581248⟩, 37, [], 37⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 340127411986 1236950581248 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 36100 (mod 131072): B = 340684205842 (mod 1236950581248), clock 37, endpoint 2881018190 + 10460353203 z. -/
def route131 : Chain :=
  ⟨⟨340684205842, 1236950581248⟩, 37, [], 37⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 340684205842 1236950581248 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 36266 (mod 131072): B = 342250778386 (mod 1236950581248), clock 37, endpoint 321585113 + 1162261467 z. -/
def route132 : Chain :=
  ⟨⟨342250778386, 1236950581248⟩, 37, [], 37⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 342250778386 1236950581248 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 36352 (mod 131072): B = 343062376210 (mod 1236950581248), clock 37, endpoint 8703388028 + 31381059609 z. -/
def route133 : Chain :=
  ⟨⟨343062376210, 1236950581248⟩, 37, [], 37⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 343062376210 1236950581248 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 36823 (mod 131072): B = 347507289874 (mod 1236950581248), clock 37, endpoint 2938718045 + 10460353203 z. -/
def route134 : Chain :=
  ⟨⟨347507289874, 1236950581248⟩, 37, [], 37⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 347507289874 1236950581248 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 36914 (mod 131072): B = 348366073618 (mod 1236950581248), clock 37, endpoint 2945980406 + 10460353203 z. -/
def route135 : Chain :=
  ⟨⟨348366073618, 1236950581248⟩, 37, [], 37⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 348366073618 1236950581248 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 37290 (mod 131072): B = 351914454802 (mod 1236950581248), clock 37, endpoint 991995842 + 3486784401 z. -/
def route136 : Chain :=
  ⟨⟨351914454802, 1236950581248⟩, 37, [], 37⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 351914454802 1236950581248 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 37336 (mod 131072): B = 352348565266 (mod 1236950581248), clock 37, endpoint 993219536 + 3486784401 z. -/
def route137 : Chain :=
  ⟨⟨352348565266, 1236950581248⟩, 37, [], 37⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 352348565266 1236950581248 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 37398 (mod 131072): B = 352933670674 (mod 1236950581248), clock 37, endpoint 2984606588 + 10460353203 z. -/
def route138 : Chain :=
  ⟨⟨352933670674, 1236950581248⟩, 37, [], 37⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 352933670674 1236950581248 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 37449 (mod 131072): B = 353414967058 (mod 1236950581248), clock 37, endpoint 2988676703 + 10460353203 z. -/
def route139 : Chain :=
  ⟨⟨353414967058, 1236950581248⟩, 37, [], 37⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 353414967058 1236950581248 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 37981 (mod 131072): B = 358435548946 (mod 1236950581248), clock 37, endpoint 3031133582 + 10460353203 z. -/
def route140 : Chain :=
  ⟨⟨358435548946, 1236950581248⟩, 37, [], 37⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 358435548946 1236950581248 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 38287 (mod 131072): B = 361323327250 (mod 1236950581248), clock 37, endpoint 339506030 + 1162261467 z. -/
def route141 : Chain :=
  ⟨⟨361323327250, 1236950581248⟩, 37, [], 37⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 361323327250 1236950581248 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 38366 (mod 131072): B = 362068864786 (mod 1236950581248), clock 37, endpoint 3061858952 + 10460353203 z. -/
def route142 : Chain :=
  ⟨⟨362068864786, 1236950581248⟩, 37, [], 37⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 362068864786 1236950581248 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 38404 (mod 131072): B = 362427477778 (mod 1236950581248), clock 37, endpoint 1021630529 + 3486784401 z. -/
def route143 : Chain :=
  ⟨⟨362427477778, 1236950581248⟩, 37, [], 37⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 362427477778 1236950581248 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 39527 (mod 131072): B = 373025435410 (mod 1236950581248), clock 37, endpoint 350501546 + 1162261467 z. -/
def route144 : Chain :=
  ⟨⟨373025435410, 1236950581248⟩, 37, [], 37⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 373025435410 1236950581248 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 39555 (mod 131072): B = 373289676562 (mod 1236950581248), clock 37, endpoint 3156748478 + 10460353203 z. -/
def route145 : Chain :=
  ⟨⟨373289676562, 1236950581248⟩, 37, [], 37⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 373289676562 1236950581248 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 39773 (mod 131072): B = 375346982674 (mod 1236950581248), clock 37, endpoint 1058048741 + 3486784401 z. -/
def route146 : Chain :=
  ⟨⟨375346982674, 1236950581248⟩, 37, [], 37⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 375346982674 1236950581248 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 40425 (mod 131072): B = 381500026642 (mod 1236950581248), clock 37, endpoint 9678539522 + 31381059609 z. -/
def route147 : Chain :=
  ⟨⟨381500026642, 1236950581248⟩, 37, [], 37⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 381500026642 1236950581248 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 40723 (mod 131072): B = 384312307474 (mod 1236950581248), clock 37, endpoint 3249962075 + 10460353203 z. -/
def route148 : Chain :=
  ⟨⟨384312307474, 1236950581248⟩, 37, [], 37⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 384312307474 1236950581248 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 40790 (mod 131072): B = 384944598802 (mod 1236950581248), clock 37, endpoint 9765927263 + 31381059609 z. -/
def route149 : Chain :=
  ⟨⟨384944598802, 1236950581248⟩, 37, [], 37⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 384944598802 1236950581248 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 41262 (mod 131072): B = 389398949650 (mod 1236950581248), clock 37, endpoint 1097659199 + 3486784401 z. -/
def route150 : Chain :=
  ⟨⟨389398949650, 1236950581248⟩, 37, [], 37⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 389398949650 1236950581248 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 41646 (mod 131072): B = 393022828306 (mod 1236950581248), clock 37, endpoint 1107874388 + 3486784401 z. -/
def route151 : Chain :=
  ⟨⟨393022828306, 1236950581248⟩, 37, [], 37⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 393022828306 1236950581248 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 41856 (mod 131072): B = 395004636946 (mod 1236950581248), clock 37, endpoint 3340382456 + 10460353203 z. -/
def route152 : Chain :=
  ⟨⟨395004636946, 1236950581248⟩, 37, [], 37⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 395004636946 1236950581248 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 42006 (mod 131072): B = 396420214546 (mod 1236950581248), clock 37, endpoint 3352353380 + 10460353203 z. -/
def route153 : Chain :=
  ⟨⟨396420214546, 1236950581248⟩, 37, [], 37⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 396420214546 1236950581248 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 42044 (mod 131072): B = 396778827538 (mod 1236950581248), clock 37, endpoint 3355386014 + 10460353203 z. -/
def route154 : Chain :=
  ⟨⟨396778827538, 1236950581248⟩, 37, [], 37⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 396778827538 1236950581248 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 42062 (mod 131072): B = 396948696850 (mod 1236950581248), clock 37, endpoint 1118940842 + 3486784401 z. -/
def route155 : Chain :=
  ⟨⟨396948696850, 1236950581248⟩, 37, [], 37⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 396948696850 1236950581248 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 42153 (mod 131072): B = 397807480594 (mod 1236950581248), clock 37, endpoint 373787210 + 1162261467 z. -/
def route156 : Chain :=
  ⟨⟨397807480594, 1236950581248⟩, 37, [], 37⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 397807480594 1236950581248 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 42802 (mod 131072): B = 403932213010 (mod 1236950581248), clock 37, endpoint 1138626362 + 3486784401 z. -/
def route157 : Chain :=
  ⟨⟨403932213010, 1236950581248⟩, 37, [], 37⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 403932213010 1236950581248 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 43120 (mod 131072): B = 406933237522 (mod 1236950581248), clock 37, endpoint 3441257444 + 10460353203 z. -/
def route158 : Chain :=
  ⟨⟨406933237522, 1236950581248⟩, 37, [], 37⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 406933237522 1236950581248 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 43177 (mod 131072): B = 407471157010 (mod 1236950581248), clock 37, endpoint 1148602133 + 3486784401 z. -/
def route159 : Chain :=
  ⟨⟨407471157010, 1236950581248⟩, 37, [], 37⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 407471157010 1236950581248 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 43195 (mod 131072): B = 407641026322 (mod 1236950581248), clock 37, endpoint 1149080969 + 3486784401 z. -/
def route160 : Chain :=
  ⟨⟨407641026322, 1236950581248⟩, 37, [], 37⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 407641026322 1236950581248 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 43485 (mod 131072): B = 410377809682 (mod 1236950581248), clock 37, endpoint 385598522 + 1162261467 z. -/
def route161 : Chain :=
  ⟨⟨410377809682, 1236950581248⟩, 37, [], 37⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 410377809682 1236950581248 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 43579 (mod 131072): B = 411264904978 (mod 1236950581248), clock 37, endpoint 1159296158 + 3486784401 z. -/
def route162 : Chain :=
  ⟨⟨411264904978, 1236950581248⟩, 37, [], 37⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 411264904978 1236950581248 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 44142 (mod 131072): B = 416578039570 (mod 1236950581248), clock 37, endpoint 3522819341 + 10460353203 z. -/
def route163 : Chain :=
  ⟨⟨416578039570, 1236950581248⟩, 37, [], 37⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 416578039570 1236950581248 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 44361 (mod 131072): B = 418644782866 (mod 1236950581248), clock 37, endpoint 3540296891 + 10460353203 z. -/
def route164 : Chain :=
  ⟨⟨418644782866, 1236950581248⟩, 37, [], 37⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 418644782866 1236950581248 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 44849 (mod 131072): B = 423250128658 (mod 1236950581248), clock 37, endpoint 132564530 + 387420489 z. -/
def route165 : Chain :=
  ⟨⟨423250128658, 1236950581248⟩, 37, [], 37⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 423250128658 1236950581248 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 44974 (mod 131072): B = 424429776658 (mod 1236950581248), clock 37, endpoint 398802008 + 1162261467 z. -/
def route166 : Chain :=
  ⟨⟨424429776658, 1236950581248⟩, 37, [], 37⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 424429776658 1236950581248 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 45330 (mod 131072): B = 427789414162 (mod 1236950581248), clock 37, endpoint 401958785 + 1162261467 z. -/
def route167 : Chain :=
  ⟨⟨427789414162, 1236950581248⟩, 37, [], 37⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 427789414162 1236950581248 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 45331 (mod 131072): B = 427798851346 (mod 1236950581248), clock 37, endpoint 3617708867 + 10460353203 z. -/
def route168 : Chain :=
  ⟨⟨427798851346, 1236950581248⟩, 37, [], 37⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 427798851346 1236950581248 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 45378 (mod 131072): B = 428242398994 (mod 1236950581248), clock 37, endpoint 1207153253 + 3486784401 z. -/
def route169 : Chain :=
  ⟨⟨428242398994, 1236950581248⟩, 37, [], 37⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 428242398994 1236950581248 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 45794 (mod 131072): B = 432168267538 (mod 1236950581248), clock 37, endpoint 1218219707 + 3486784401 z. -/
def route170 : Chain :=
  ⟨⟨432168267538, 1236950581248⟩, 37, [], 37⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 432168267538 1236950581248 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 45810 (mod 131072): B = 432319262482 (mod 1236950581248), clock 37, endpoint 3655936019 + 10460353203 z. -/
def route171 : Chain :=
  ⟨⟨432319262482, 1236950581248⟩, 37, [], 37⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 432319262482 1236950581248 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 45929 (mod 131072): B = 433442287378 (mod 1236950581248), clock 37, endpoint 1221810986 + 3486784401 z. -/
def route172 : Chain :=
  ⟨⟨433442287378, 1236950581248⟩, 37, [], 37⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 433442287378 1236950581248 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 46093 (mod 131072): B = 434989985554 (mod 1236950581248), clock 37, endpoint 136241525 + 387420489 z. -/
def route173 : Chain :=
  ⟨⟨434989985554, 1236950581248⟩, 37, [], 37⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 434989985554 1236950581248 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 46237 (mod 131072): B = 436348940050 (mod 1236950581248), clock 37, endpoint 410001473 + 1162261467 z. -/
def route174 : Chain :=
  ⟨⟨436348940050, 1236950581248⟩, 37, [], 37⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 436348940050 1236950581248 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 46483 (mod 131072): B = 438670487314 (mod 1236950581248), clock 37, endpoint 1236548522 + 3486784401 z. -/
def route175 : Chain :=
  ⟨⟨438670487314, 1236950581248⟩, 37, [], 37⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 438670487314 1236950581248 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 46512 (mod 131072): B = 438944165650 (mod 1236950581248), clock 37, endpoint 11135879831 + 31381059609 z. -/
def route176 : Chain :=
  ⟨⟨438944165650, 1236950581248⟩, 37, [], 37⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 438944165650 1236950581248 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 47486 (mod 131072): B = 448135982866 (mod 1236950581248), clock 37, endpoint 3789691145 + 10460353203 z. -/
def route177 : Chain :=
  ⟨⟨448135982866, 1236950581248⟩, 37, [], 37⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 448135982866 1236950581248 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 47778 (mod 131072): B = 450891640594 (mod 1236950581248), clock 37, endpoint 1270998182 + 3486784401 z. -/
def route178 : Chain :=
  ⟨⟨450891640594, 1236950581248⟩, 37, [], 37⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 450891640594 1236950581248 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 47854 (mod 131072): B = 451608866578 (mod 1236950581248), clock 37, endpoint 3819059813 + 10460353203 z. -/
def route179 : Chain :=
  ⟨⟨451608866578, 1236950581248⟩, 37, [], 37⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 451608866578 1236950581248 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 48673 (mod 131072): B = 459337920274 (mod 1236950581248), clock 37, endpoint 3884421059 + 10460353203 z. -/
def route180 : Chain :=
  ⟨⟨459337920274, 1236950581248⟩, 37, [], 37⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 459337920274 1236950581248 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 48729 (mod 131072): B = 459866402578 (mod 1236950581248), clock 37, endpoint 432098912 + 1162261467 z. -/
def route181 : Chain :=
  ⟨⟨459866402578, 1236950581248⟩, 37, [], 37⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 459866402578 1236950581248 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 48970 (mod 131072): B = 462140763922 (mod 1236950581248), clock 37, endpoint 434235944 + 1162261467 z. -/
def route182 : Chain :=
  ⟨⟨462140763922, 1236950581248⟩, 37, [], 37⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 462140763922 1236950581248 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 49918 (mod 131072): B = 471087214354 (mod 1236950581248), clock 37, endpoint 3983779730 + 10460353203 z. -/
def route183 : Chain :=
  ⟨⟨471087214354, 1236950581248⟩, 37, [], 37⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 471087214354 1236950581248 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 50160 (mod 131072): B = 473371012882 (mod 1236950581248), clock 37, endpoint 4003092821 + 10460353203 z. -/
def route184 : Chain :=
  ⟨⟨473371012882, 1236950581248⟩, 37, [], 37⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 473371012882 1236950581248 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 50354 (mod 131072): B = 475201826578 (mod 1236950581248), clock 37, endpoint 1339525073 + 3486784401 z. -/
def route185 : Chain :=
  ⟨⟨475201826578, 1236950581248⟩, 37, [], 37⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 475201826578 1236950581248 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 50599 (mod 131072): B = 477513936658 (mod 1236950581248), clock 37, endpoint 1346042576 + 3486784401 z. -/
def route186 : Chain :=
  ⟨⟨477513936658, 1236950581248⟩, 37, [], 37⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 477513936658 1236950581248 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 50911 (mod 131072): B = 480458338066 (mod 1236950581248), clock 37, endpoint 4063027250 + 10460353203 z. -/
def route187 : Chain :=
  ⟨⟨480458338066, 1236950581248⟩, 37, [], 37⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 480458338066 1236950581248 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 51246 (mod 131072): B = 483619794706 (mod 1236950581248), clock 37, endpoint 12269286938 + 31381059609 z. -/
def route188 : Chain :=
  ⟨⟨483619794706, 1236950581248⟩, 37, [], 37⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 483619794706 1236950581248 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 51510 (mod 131072): B = 486111211282 (mod 1236950581248), clock 37, endpoint 1370277047 + 3486784401 z. -/
def route189 : Chain :=
  ⟨⟨486111211282, 1236950581248⟩, 37, [], 37⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 486111211282 1236950581248 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 51823 (mod 131072): B = 489065049874 (mod 1236950581248), clock 37, endpoint 153178166 + 387420489 z. -/
def route190 : Chain :=
  ⟨⟨489065049874, 1236950581248⟩, 37, [], 37⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 489065049874 1236950581248 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 52178 (mod 131072): B = 492415250194 (mod 1236950581248), clock 37, endpoint 4164141656 + 10460353203 z. -/
def route191 : Chain :=
  ⟨⟨492415250194, 1236950581248⟩, 37, [], 37⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 492415250194 1236950581248 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 52222 (mod 131072): B = 492830486290 (mod 1236950581248), clock 37, endpoint 1389217709 + 3486784401 z. -/
def route192 : Chain :=
  ⟨⟨492830486290, 1236950581248⟩, 37, [], 37⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 492830486290 1236950581248 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 52238 (mod 131072): B = 492981481234 (mod 1236950581248), clock 37, endpoint 4168930025 + 10460353203 z. -/
def route193 : Chain :=
  ⟨⟨492981481234, 1236950581248⟩, 37, [], 37⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 492981481234 1236950581248 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 52457 (mod 131072): B = 495048224530 (mod 1236950581248), clock 37, endpoint 465156398 + 1162261467 z. -/
def route194 : Chain :=
  ⟨⟨495048224530, 1236950581248⟩, 37, [], 37⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 495048224530 1236950581248 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 52463 (mod 131072): B = 495104847634 (mod 1236950581248), clock 37, endpoint 1395628805 + 3486784401 z. -/
def route195 : Chain :=
  ⟨⟨495104847634, 1236950581248⟩, 37, [], 37⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 495104847634 1236950581248 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 52509 (mod 131072): B = 495538958098 (mod 1236950581248), clock 37, endpoint 1396852499 + 3486784401 z. -/
def route196 : Chain :=
  ⟨⟨495538958098, 1236950581248⟩, 37, [], 37⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 495538958098 1236950581248 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 53087 (mod 131072): B = 500993650450 (mod 1236950581248), clock 37, endpoint 1412228486 + 3486784401 z. -/
def route197 : Chain :=
  ⟨⟨500993650450, 1236950581248⟩, 37, [], 37⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 500993650450 1236950581248 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 53089 (mod 131072): B = 501012524818 (mod 1236950581248), clock 37, endpoint 4236845069 + 10460353203 z. -/
def route198 : Chain :=
  ⟨⟨501012524818, 1236950581248⟩, 37, [], 37⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 501012524818 1236950581248 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 53236 (mod 131072): B = 502399790866 (mod 1236950581248), clock 37, endpoint 12745729721 + 31381059609 z. -/
def route199 : Chain :=
  ⟨⟨502399790866, 1236950581248⟩, 37, [], 37⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 502399790866 1236950581248 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 53371 (mod 131072): B = 503673810706 (mod 1236950581248), clock 37, endpoint 4259350406 + 10460353203 z. -/
def route200 : Chain :=
  ⟨⟨503673810706, 1236950581248⟩, 37, [], 37⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 503673810706 1236950581248 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 53422 (mod 131072): B = 504155107090 (mod 1236950581248), clock 37, endpoint 4263420521 + 10460353203 z. -/
def route201 : Chain :=
  ⟨⟨504155107090, 1236950581248⟩, 37, [], 37⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 504155107090 1236950581248 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 53503 (mod 131072): B = 504919518994 (mod 1236950581248), clock 37, endpoint 1423294940 + 3486784401 z. -/
def route202 : Chain :=
  ⟨⟨504919518994, 1236950581248⟩, 37, [], 37⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 504919518994 1236950581248 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 53705 (mod 131072): B = 506825830162 (mod 1236950581248), clock 37, endpoint 476222852 + 1162261467 z. -/
def route203 : Chain :=
  ⟨⟨506825830162, 1236950581248⟩, 37, [], 37⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 506825830162 1236950581248 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 53947 (mod 131072): B = 509109628690 (mod 1236950581248), clock 37, endpoint 1435106252 + 3486784401 z. -/
def route204 : Chain :=
  ⟨⟨509109628690, 1236950581248⟩, 37, [], 37⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 509109628690 1236950581248 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 53950 (mod 131072): B = 509137940242 (mod 1236950581248), clock 37, endpoint 478395353 + 1162261467 z. -/
def route205 : Chain :=
  ⟨⟨509137940242, 1236950581248⟩, 37, [], 37⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 509137940242 1236950581248 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 54178 (mod 131072): B = 511289618194 (mod 1236950581248), clock 37, endpoint 12971261936 + 31381059609 z. -/
def route206 : Chain :=
  ⟨⟨511289618194, 1236950581248⟩, 37, [], 37⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 511289618194 1236950581248 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 54283 (mod 131072): B = 512280522514 (mod 1236950581248), clock 37, endpoint 481348181 + 1162261467 z. -/
def route207 : Chain :=
  ⟨⟨512280522514, 1236950581248⟩, 37, [], 37⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 512280522514 1236950581248 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 55408 (mod 131072): B = 522897354514 (mod 1236950581248), clock 37, endpoint 13265746670 + 31381059609 z. -/
def route208 : Chain :=
  ⟨⟨522897354514, 1236950581248⟩, 37, [], 37⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 522897354514 1236950581248 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 55436 (mod 131072): B = 523161595666 (mod 1236950581248), clock 37, endpoint 1474716710 + 3486784401 z. -/
def route209 : Chain :=
  ⟨⟨523161595666, 1236950581248⟩, 37, [], 37⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 523161595666 1236950581248 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 55472 (mod 131072): B = 523501334290 (mod 1236950581248), clock 37, endpoint 4427023151 + 10460353203 z. -/
def route210 : Chain :=
  ⟨⟨523501334290, 1236950581248⟩, 37, [], 37⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 523501334290 1236950581248 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 55510 (mod 131072): B = 523859947282 (mod 1236950581248), clock 37, endpoint 1476685262 + 3486784401 z. -/
def route211 : Chain :=
  ⟨⟨523859947282, 1236950581248⟩, 37, [], 37⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 523859947282 1236950581248 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 55527 (mod 131072): B = 524020379410 (mod 1236950581248), clock 37, endpoint 492379166 + 1162261467 z. -/
def route212 : Chain :=
  ⟨⟨524020379410, 1236950581248⟩, 37, [], 37⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 524020379410 1236950581248 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 55556 (mod 131072): B = 524294057746 (mod 1236950581248), clock 37, endpoint 13301180606 + 31381059609 z. -/
def route213 : Chain :=
  ⟨⟨524294057746, 1236950581248⟩, 37, [], 37⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 524294057746 1236950581248 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 55887 (mod 131072): B = 527417765650 (mod 1236950581248), clock 37, endpoint 4460142710 + 10460353203 z. -/
def route214 : Chain :=
  ⟨⟨527417765650, 1236950581248⟩, 37, [], 37⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 527417765650 1236950581248 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 55991 (mod 131072): B = 528399232786 (mod 1236950581248), clock 37, endpoint 1489480850 + 3486784401 z. -/
def route215 : Chain :=
  ⟨⟨528399232786, 1236950581248⟩, 37, [], 37⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 528399232786 1236950581248 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 56327 (mod 131072): B = 531570126610 (mod 1236950581248), clock 37, endpoint 499473047 + 1162261467 z. -/
def route216 : Chain :=
  ⟨⟨531570126610, 1236950581248⟩, 37, [], 37⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 531570126610 1236950581248 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 56361 (mod 131072): B = 531890990866 (mod 1236950581248), clock 37, endpoint 1499323610 + 3486784401 z. -/
def route217 : Chain :=
  ⟨⟨531890990866, 1236950581248⟩, 37, [], 37⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 531890990866 1236950581248 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 56548 (mod 131072): B = 533655744274 (mod 1236950581248), clock 37, endpoint 4512894581 + 10460353203 z. -/
def route218 : Chain :=
  ⟨⟨533655744274, 1236950581248⟩, 37, [], 37⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 533655744274 1236950581248 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 56846 (mod 131072): B = 536468025106 (mod 1236950581248), clock 37, endpoint 4536676817 + 10460353203 z. -/
def route219 : Chain :=
  ⟨⟨536468025106, 1236950581248⟩, 37, [], 37⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 536468025106 1236950581248 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 56943 (mod 131072): B = 537383431954 (mod 1236950581248), clock 37, endpoint 504935336 + 1162261467 z. -/
def route220 : Chain :=
  ⟨⟨537383431954, 1236950581248⟩, 37, [], 37⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 537383431954 1236950581248 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 56958 (mod 131072): B = 537524989714 (mod 1236950581248), clock 37, endpoint 4545615107 + 10460353203 z. -/
def route221 : Chain :=
  ⟨⟨537524989714, 1236950581248⟩, 37, [], 37⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 537524989714 1236950581248 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 57437 (mod 131072): B = 542045400850 (mod 1236950581248), clock 37, endpoint 509315807 + 1162261467 z. -/
def route222 : Chain :=
  ⟨⟨542045400850, 1236950581248⟩, 37, [], 37⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 542045400850 1236950581248 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 57439 (mod 131072): B = 542064275218 (mod 1236950581248), clock 37, endpoint 1528000625 + 3486784401 z. -/
def route223 : Chain :=
  ⟨⟨542064275218, 1236950581248⟩, 37, [], 37⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 542064275218 1236950581248 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 57712 (mod 131072): B = 544640626450 (mod 1236950581248), clock 37, endpoint 13817366858 + 31381059609 z. -/
def route224 : Chain :=
  ⟨⟨544640626450, 1236950581248⟩, 37, [], 37⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 544640626450 1236950581248 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 57770 (mod 131072): B = 545187983122 (mod 1236950581248), clock 37, endpoint 512268635 + 1162261467 z. -/
def route225 : Chain :=
  ⟨⟨545187983122, 1236950581248⟩, 37, [], 37⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 545187983122 1236950581248 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 57979 (mod 131072): B = 547160354578 (mod 1236950581248), clock 37, endpoint 4627097198 + 10460353203 z. -/
def route226 : Chain :=
  ⟨⟨547160354578, 1236950581248⟩, 37, [], 37⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 547160354578 1236950581248 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 58063 (mod 131072): B = 547953078034 (mod 1236950581248), clock 37, endpoint 1544600306 + 3486784401 z. -/
def route227 : Chain :=
  ⟨⟨547953078034, 1236950581248⟩, 37, [], 37⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 547953078034 1236950581248 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 58146 (mod 131072): B = 548736364306 (mod 1236950581248), clock 37, endpoint 1546808276 + 3486784401 z. -/
def route228 : Chain :=
  ⟨⟨548736364306, 1236950581248⟩, 37, [], 37⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 548736364306 1236950581248 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 58162 (mod 131072): B = 548887359250 (mod 1236950581248), clock 37, endpoint 4641701726 + 10460353203 z. -/
def route229 : Chain :=
  ⟨⟨548887359250, 1236950581248⟩, 37, [], 37⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 548887359250 1236950581248 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 58463 (mod 131072): B = 551727951634 (mod 1236950581248), clock 37, endpoint 4665723383 + 10460353203 z. -/
def route230 : Chain :=
  ⟨⟨551727951634, 1236950581248⟩, 37, [], 37⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 551727951634 1236950581248 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 59012 (mod 131072): B = 556908965650 (mod 1236950581248), clock 37, endpoint 14128610888 + 31381059609 z. -/
def route231 : Chain :=
  ⟨⟨556908965650, 1236950581248⟩, 37, [], 37⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 556908965650 1236950581248 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 59056 (mod 131072): B = 557324201746 (mod 1236950581248), clock 37, endpoint 4713048434 + 10460353203 z. -/
def route232 : Chain :=
  ⟨⟨557324201746, 1236950581248⟩, 37, [], 37⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 557324201746 1236950581248 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 59390 (mod 131072): B = 560476221202 (mod 1236950581248), clock 37, endpoint 1579901231 + 3486784401 z. -/
def route233 : Chain :=
  ⟨⟨560476221202, 1236950581248⟩, 37, [], 37⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 560476221202 1236950581248 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 59776 (mod 131072): B = 564118974226 (mod 1236950581248), clock 37, endpoint 4770508871 + 10460353203 z. -/
def route234 : Chain :=
  ⟨⟨564118974226, 1236950581248⟩, 37, [], 37⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 564118974226 1236950581248 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 59864 (mod 131072): B = 564949446418 (mod 1236950581248), clock 37, endpoint 4777531814 + 10460353203 z. -/
def route235 : Chain :=
  ⟨⟨564949446418, 1236950581248⟩, 37, [], 37⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 564949446418 1236950581248 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 59945 (mod 131072): B = 565713858322 (mod 1236950581248), clock 37, endpoint 1594665371 + 3486784401 z. -/
def route236 : Chain :=
  ⟨⟨565713858322, 1236950581248⟩, 37, [], 37⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 565713858322 1236950581248 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 60206 (mod 131072): B = 568176963346 (mod 1236950581248), clock 37, endpoint 4804825520 + 10460353203 z. -/
def route237 : Chain :=
  ⟨⟨568176963346, 1236950581248⟩, 37, [], 37⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 568176963346 1236950581248 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 60523 (mod 131072): B = 571168550674 (mod 1236950581248), clock 37, endpoint 1610041358 + 3486784401 z. -/
def route238 : Chain :=
  ⟨⟨571168550674, 1236950581248⟩, 37, [], 37⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 571168550674 1236950581248 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 60907 (mod 131072): B = 574792429330 (mod 1236950581248), clock 37, endpoint 1620256547 + 3486784401 z. -/
def route239 : Chain :=
  ⟨⟨574792429330, 1236950581248⟩, 37, [], 37⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 574792429330 1236950581248 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 61129 (mod 131072): B = 576887484178 (mod 1236950581248), clock 37, endpoint 1626162203 + 3486784401 z. -/
def route240 : Chain :=
  ⟨⟨576887484178, 1236950581248⟩, 37, [], 37⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 576887484178 1236950581248 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 61249 (mod 131072): B = 578019946258 (mod 1236950581248), clock 37, endpoint 1629354449 + 3486784401 z. -/
def route241 : Chain :=
  ⟨⟨578019946258, 1236950581248⟩, 37, [], 37⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 578019946258 1236950581248 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 61656 (mod 131072): B = 581860880146 (mod 1236950581248), clock 37, endpoint 1640181485 + 3486784401 z. -/
def route242 : Chain :=
  ⟨⟨581860880146, 1236950581248⟩, 37, [], 37⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 581860880146 1236950581248 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 61661 (mod 131072): B = 581908066066 (mod 1236950581248), clock 37, endpoint 1640314496 + 3486784401 z. -/
def route243 : Chain :=
  ⟨⟨581908066066, 1236950581248⟩, 37, [], 37⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 581908066066 1236950581248 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 62322 (mod 131072): B = 588146044690 (mod 1236950581248), clock 37, endpoint 1657898453 + 3486784401 z. -/
def route244 : Chain :=
  ⟨⟨588146044690, 1236950581248⟩, 37, [], 37⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 588146044690 1236950581248 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 62413 (mod 131072): B = 589004828434 (mod 1236950581248), clock 37, endpoint 553439747 + 1162261467 z. -/
def route245 : Chain :=
  ⟨⟨589004828434, 1236950581248⟩, 37, [], 37⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 589004828434 1236950581248 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 62419 (mod 131072): B = 589061451538 (mod 1236950581248), clock 37, endpoint 1660478852 + 3486784401 z. -/
def route246 : Chain :=
  ⟨⟨589061451538, 1236950581248⟩, 37, [], 37⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 589061451538 1236950581248 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 62441 (mod 131072): B = 589269069586 (mod 1236950581248), clock 37, endpoint 184562678 + 387420489 z. -/
def route247 : Chain :=
  ⟨⟨589269069586, 1236950581248⟩, 37, [], 37⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 589269069586 1236950581248 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 63657 (mod 131072): B = 600744685330 (mod 1236950581248), clock 37, endpoint 564470732 + 1162261467 z. -/
def route248 : Chain :=
  ⟨⟨600744685330, 1236950581248⟩, 37, [], 37⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 600744685330 1236950581248 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 63677 (mod 131072): B = 600933429010 (mod 1236950581248), clock 37, endpoint 1693944236 + 3486784401 z. -/
def route249 : Chain :=
  ⟨⟨600933429010, 1236950581248⟩, 37, [], 37⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 600933429010 1236950581248 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 64255 (mod 131072): B = 606388121362 (mod 1236950581248), clock 37, endpoint 1709320223 + 3486784401 z. -/
def route250 : Chain :=
  ⟨⟨606388121362, 1236950581248⟩, 37, [], 37⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 606388121362 1236950581248 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 64530 (mod 131072): B = 608983346962 (mod 1236950581248), clock 37, endpoint 5149907363 + 10460353203 z. -/
def route251 : Chain :=
  ⟨⟨608983346962, 1236950581248⟩, 37, [], 37⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 608983346962 1236950581248 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 64861 (mod 131072): B = 612107054866 (mod 1236950581248), clock 37, endpoint 1725441068 + 3486784401 z. -/
def route252 : Chain :=
  ⟨⟨612107054866, 1236950581248⟩, 37, [], 37⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 612107054866 1236950581248 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 65194 (mod 131072): B = 615249637138 (mod 1236950581248), clock 37, endpoint 1734299552 + 3486784401 z. -/
def route253 : Chain :=
  ⟨⟨615249637138, 1236950581248⟩, 37, [], 37⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 615249637138 1236950581248 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 65968 (mod 131072): B = 622554017554 (mod 1236950581248), clock 37, endpoint 47382017600 + 94143178827 z. -/
def route254 : Chain :=
  ⟨⟨622554017554, 1236950581248⟩, 37, [], 37⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 622554017554 1236950581248 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 66017 (mod 131072): B = 623016439570 (mod 1236950581248), clock 37, endpoint 1756193042 + 3486784401 z. -/
def route255 : Chain :=
  ⟨⟨623016439570, 1236950581248⟩, 37, [], 37⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 623016439570 1236950581248 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 66352 (mod 131072): B = 626177896210 (mod 1236950581248), clock 37, endpoint 5295314189 + 10460353203 z. -/
def route256 : Chain :=
  ⟨⟨626177896210, 1236950581248⟩, 37, [], 37⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 626177896210 1236950581248 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 66857 (mod 131072): B = 630943674130 (mod 1236950581248), clock 37, endpoint 592846256 + 1162261467 z. -/
def route257 : Chain :=
  ⟨⟨630943674130, 1236950581248⟩, 37, [], 37⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 630943674130 1236950581248 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 67004 (mod 131072): B = 632330940178 (mod 1236950581248), clock 37, endpoint 5347347806 + 10460353203 z. -/
def route258 : Chain :=
  ⟨⟨632330940178, 1236950581248⟩, 37, [], 37⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 632330940178 1236950581248 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 67024 (mod 131072): B = 632519683858 (mod 1236950581248), clock 37, endpoint 5348943929 + 10460353203 z. -/
def route259 : Chain :=
  ⟨⟨632519683858, 1236950581248⟩, 37, [], 37⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 632519683858 1236950581248 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 67414 (mod 131072): B = 636200185618 (mod 1236950581248), clock 37, endpoint 5380068332 + 10460353203 z. -/
def route260 : Chain :=
  ⟨⟨636200185618, 1236950581248⟩, 37, [], 37⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 636200185618 1236950581248 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 67529 (mod 131072): B = 637285461778 (mod 1236950581248), clock 37, endpoint 16167738125 + 31381059609 z. -/
def route261 : Chain :=
  ⟨⟨637285461778, 1236950581248⟩, 37, [], 37⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 637285461778 1236950581248 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 67567 (mod 131072): B = 637644074770 (mod 1236950581248), clock 37, endpoint 1797426227 + 3486784401 z. -/
def route262 : Chain :=
  ⟨⟨637644074770, 1236950581248⟩, 37, [], 37⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 637644074770 1236950581248 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 68306 (mod 131072): B = 644618153746 (mod 1236950581248), clock 37, endpoint 1817085143 + 3486784401 z. -/
def route263 : Chain :=
  ⟨⟨644618153746, 1236950581248⟩, 37, [], 37⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 644618153746 1236950581248 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 69328 (mod 131072): B = 654262955794 (mod 1236950581248), clock 37, endpoint 1844272442 + 3486784401 z. -/
def route264 : Chain :=
  ⟨⟨654262955794, 1236950581248⟩, 37, [], 37⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 654262955794 1236950581248 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 69374 (mod 131072): B = 654697066258 (mod 1236950581248), clock 37, endpoint 16609465226 + 31381059609 z. -/
def route265 : Chain :=
  ⟨⟨654697066258, 1236950581248⟩, 37, [], 37⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 654697066258 1236950581248 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 69531 (mod 131072): B = 656178704146 (mod 1236950581248), clock 37, endpoint 5549017976 + 10460353203 z. -/
def route266 : Chain :=
  ⟨⟨656178704146, 1236950581248⟩, 37, [], 37⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 656178704146 1236950581248 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 69700 (mod 131072): B = 657773588242 (mod 1236950581248), clock 37, endpoint 5562505217 + 10460353203 z. -/
def route267 : Chain :=
  ⟨⟨657773588242, 1236950581248⟩, 37, [], 37⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 657773588242 1236950581248 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 69756 (mod 131072): B = 658302070546 (mod 1236950581248), clock 37, endpoint 5566974362 + 10460353203 z. -/
def route268 : Chain :=
  ⟨⟨658302070546, 1236950581248⟩, 37, [], 37⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 658302070546 1236950581248 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 69976 (mod 131072): B = 660378251026 (mod 1236950581248), clock 37, endpoint 5584531718 + 10460353203 z. -/
def route269 : Chain :=
  ⟨⟨660378251026, 1236950581248⟩, 37, [], 37⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 660378251026 1236950581248 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 70122 (mod 131072): B = 661756079890 (mod 1236950581248), clock 37, endpoint 621798158 + 1162261467 z. -/
def route270 : Chain :=
  ⟨⟨661756079890, 1236950581248⟩, 37, [], 37⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 661756079890 1236950581248 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 70387 (mod 131072): B = 664256933650 (mod 1236950581248), clock 37, endpoint 1872444017 + 3486784401 z. -/
def route271 : Chain :=
  ⟨⟨664256933650, 1236950581248⟩, 37, [], 37⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 664256933650 1236950581248 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 70589 (mod 131072): B = 666163244818 (mod 1236950581248), clock 37, endpoint 625939211 + 1162261467 z. -/
def route272 : Chain :=
  ⟨⟨666163244818, 1236950581248⟩, 37, [], 37⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 666163244818 1236950581248 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 70675 (mod 131072): B = 666974842642 (mod 1236950581248), clock 37, endpoint 16920948674 + 31381059609 z. -/
def route273 : Chain :=
  ⟨⟨666974842642, 1236950581248⟩, 37, [], 37⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 666974842642 1236950581248 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 71261 (mod 131072): B = 672505032466 (mod 1236950581248), clock 37, endpoint 17061247910 + 31381059609 z. -/
def route274 : Chain :=
  ⟨⟨672505032466, 1236950581248⟩, 37, [], 37⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 672505032466 1236950581248 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 71275 (mod 131072): B = 672637153042 (mod 1236950581248), clock 37, endpoint 1896066641 + 3486784401 z. -/
def route275 : Chain :=
  ⟨⟨672637153042, 1236950581248⟩, 37, [], 37⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 672637153042 1236950581248 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 71344 (mod 131072): B = 673288318738 (mod 1236950581248), clock 37, endpoint 17081119640 + 31381059609 z. -/
def route276 : Chain :=
  ⟨⟨673288318738, 1236950581248⟩, 37, [], 37⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 673288318738 1236950581248 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 71390 (mod 131072): B = 673722429202 (mod 1236950581248), clock 37, endpoint 5697377630 + 10460353203 z. -/
def route277 : Chain :=
  ⟨⟨673722429202, 1236950581248⟩, 37, [], 37⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 673722429202 1236950581248 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 71556 (mod 131072): B = 675289001746 (mod 1236950581248), clock 37, endpoint 5710625453 + 10460353203 z. -/
def route278 : Chain :=
  ⟨⟨675289001746, 1236950581248⟩, 37, [], 37⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 675289001746 1236950581248 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 71613 (mod 131072): B = 675826921234 (mod 1236950581248), clock 37, endpoint 1905058136 + 3486784401 z. -/
def route279 : Chain :=
  ⟨⟨675826921234, 1236950581248⟩, 37, [], 37⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 675826921234 1236950581248 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 71659 (mod 131072): B = 676261031698 (mod 1236950581248), clock 37, endpoint 1906281830 + 3486784401 z. -/
def route280 : Chain :=
  ⟨⟨676261031698, 1236950581248⟩, 37, [], 37⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 676261031698 1236950581248 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 71727 (mod 131072): B = 676902760210 (mod 1236950581248), clock 37, endpoint 212010086 + 387420489 z. -/
def route281 : Chain :=
  ⟨⟨676902760210, 1236950581248⟩, 37, [], 37⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 676902760210 1236950581248 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 72353 (mod 131072): B = 682810437394 (mod 1236950581248), clock 37, endpoint 5774230964 + 10460353203 z. -/
def route282 : Chain :=
  ⟨⟨682810437394, 1236950581248⟩, 37, [], 37⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 682810437394 1236950581248 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 72417 (mod 131072): B = 683414417170 (mod 1236950581248), clock 37, endpoint 17338015676 + 31381059609 z. -/
def route283 : Chain :=
  ⟨⟨683414417170, 1236950581248⟩, 37, [], 37⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 683414417170 1236950581248 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 72522 (mod 131072): B = 684405321490 (mod 1236950581248), clock 37, endpoint 643079801 + 1162261467 z. -/
def route284 : Chain :=
  ⟨⟨684405321490, 1236950581248⟩, 37, [], 37⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 684405321490 1236950581248 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 72820 (mod 131072): B = 687217602322 (mod 1236950581248), clock 37, endpoint 5811500441 + 10460353203 z. -/
def route285 : Chain :=
  ⟨⟨687217602322, 1236950581248⟩, 37, [], 37⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 687217602322 1236950581248 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 72830 (mod 131072): B = 687311974162 (mod 1236950581248), clock 37, endpoint 17436895508 + 31381059609 z. -/
def route286 : Chain :=
  ⟨⟨687311974162, 1236950581248⟩, 37, [], 37⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 687311974162 1236950581248 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 72875 (mod 131072): B = 687736647442 (mod 1236950581248), clock 37, endpoint 1938629927 + 3486784401 z. -/
def route287 : Chain :=
  ⟨⟨687736647442, 1236950581248⟩, 37, [], 37⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 687736647442 1236950581248 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 72891 (mod 131072): B = 687887642386 (mod 1236950581248), clock 37, endpoint 5817166679 + 10460353203 z. -/
def route288 : Chain :=
  ⟨⟨687887642386, 1236950581248⟩, 37, [], 37⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 687887642386 1236950581248 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 72905 (mod 131072): B = 688019762962 (mod 1236950581248), clock 37, endpoint 5818283966 + 10460353203 z. -/
def route289 : Chain :=
  ⟨⟨688019762962, 1236950581248⟩, 37, [], 37⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 688019762962 1236950581248 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 72943 (mod 131072): B = 688378375954 (mod 1236950581248), clock 37, endpoint 646812956 + 1162261467 z. -/
def route290 : Chain :=
  ⟨⟨688378375954, 1236950581248⟩, 37, [], 37⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 688378375954 1236950581248 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 73481 (mod 131072): B = 693455580946 (mod 1236950581248), clock 37, endpoint 1954750772 + 3486784401 z. -/
def route291 : Chain :=
  ⟨⟨693455580946, 1236950581248⟩, 37, [], 37⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 693455580946 1236950581248 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 74787 (mod 131072): B = 705780543250 (mod 1236950581248), clock 37, endpoint 5968479161 + 10460353203 z. -/
def route292 : Chain :=
  ⟨⟨705780543250, 1236950581248⟩, 37, [], 37⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 705780543250 1236950581248 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 75037 (mod 131072): B = 708139839250 (mod 1236950581248), clock 37, endpoint 5988430703 + 10460353203 z. -/
def route293 : Chain :=
  ⟨⟨708139839250, 1236950581248⟩, 37, [], 37⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 708139839250 1236950581248 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 76179 (mod 131072): B = 718917103378 (mod 1236950581248), clock 37, endpoint 6079569338 + 10460353203 z. -/
def route294 : Chain :=
  ⟨⟨718917103378, 1236950581248⟩, 37, [], 37⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 718917103378 1236950581248 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 76385 (mod 131072): B = 720861163282 (mod 1236950581248), clock 37, endpoint 2032003136 + 3486784401 z. -/
def route295 : Chain :=
  ⟨⟨720861163282, 1236950581248⟩, 37, [], 37⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 720861163282 1236950581248 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 76496 (mod 131072): B = 721908690706 (mod 1236950581248), clock 37, endpoint 2034955964 + 3486784401 z. -/
def route296 : Chain :=
  ⟨⟨721908690706, 1236950581248⟩, 37, [], 37⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 721908690706 1236950581248 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 76637 (mod 131072): B = 723239333650 (mod 1236950581248), clock 37, endpoint 6116120561 + 10460353203 z. -/
def route297 : Chain :=
  ⟨⟨723239333650, 1236950581248⟩, 37, [], 37⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 723239333650 1236950581248 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 77161 (mod 131072): B = 728184418066 (mod 1236950581248), clock 37, endpoint 684215444 + 1162261467 z. -/
def route298 : Chain :=
  ⟨⟨728184418066, 1236950581248⟩, 37, [], 37⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 728184418066 1236950581248 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 77166 (mod 131072): B = 728231603986 (mod 1236950581248), clock 37, endpoint 6158338019 + 10460353203 z. -/
def route299 : Chain :=
  ⟨⟨728231603986, 1236950581248⟩, 37, [], 37⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 728231603986 1236950581248 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 77213 (mod 131072): B = 728675151634 (mod 1236950581248), clock 37, endpoint 2054029637 + 3486784401 z. -/
def route300 : Chain :=
  ⟨⟨728675151634, 1236950581248⟩, 37, [], 37⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 728675151634 1236950581248 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 77554 (mod 131072): B = 731893231378 (mod 1236950581248), clock 37, endpoint 6189302810 + 10460353203 z. -/
def route301 : Chain :=
  ⟨⟨731893231378, 1236950581248⟩, 37, [], 37⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 731893231378 1236950581248 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 77601 (mod 131072): B = 732336779026 (mod 1236950581248), clock 37, endpoint 18579161099 + 31381059609 z. -/
def route302 : Chain :=
  ⟨⟨732336779026, 1236950581248⟩, 37, [], 37⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 732336779026 1236950581248 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 77902 (mod 131072): B = 735177371410 (mod 1236950581248), clock 37, endpoint 2072358452 + 3486784401 z. -/
def route303 : Chain :=
  ⟨⟨735177371410, 1236950581248⟩, 37, [], 37⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 735177371410 1236950581248 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 77919 (mod 131072): B = 735337803538 (mod 1236950581248), clock 37, endpoint 690936896 + 1162261467 z. -/
def route304 : Chain :=
  ⟨⟨735337803538, 1236950581248⟩, 37, [], 37⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 735337803538 1236950581248 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 78126 (mod 131072): B = 737291300626 (mod 1236950581248), clock 37, endpoint 6234951935 + 10460353203 z. -/
def route305 : Chain :=
  ⟨⟨737291300626, 1236950581248⟩, 37, [], 37⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 737291300626 1236950581248 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 78132 (mod 131072): B = 737347923730 (mod 1236950581248), clock 37, endpoint 6235430771 + 10460353203 z. -/
def route306 : Chain :=
  ⟨⟨737347923730, 1236950581248⟩, 37, [], 37⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 737347923730 1236950581248 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 78334 (mod 131072): B = 739254234898 (mod 1236950581248), clock 37, endpoint 6251551616 + 10460353203 z. -/
def route307 : Chain :=
  ⟨⟨739254234898, 1236950581248⟩, 37, [], 37⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 739254234898 1236950581248 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 78596 (mod 131072): B = 741726777106 (mod 1236950581248), clock 37, endpoint 6272460830 + 10460353203 z. -/
def route308 : Chain :=
  ⟨⟨741726777106, 1236950581248⟩, 37, [], 37⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 741726777106 1236950581248 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 79320 (mod 131072): B = 748559298322 (mod 1236950581248), clock 37, endpoint 703360055 + 1162261467 z. -/
def route309 : Chain :=
  ⟨⟨748559298322, 1236950581248⟩, 37, [], 37⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 748559298322 1236950581248 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 79598 (mod 131072): B = 751182835474 (mod 1236950581248), clock 37, endpoint 6352426604 + 10460353203 z. -/
def route310 : Chain :=
  ⟨⟨751182835474, 1236950581248⟩, 37, [], 37⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 751182835474 1236950581248 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 79858 (mod 131072): B = 753636503314 (mod 1236950581248), clock 37, endpoint 2124392069 + 3486784401 z. -/
def route311 : Chain :=
  ⟨⟨753636503314, 1236950581248⟩, 37, [], 37⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 753636503314 1236950581248 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 80372 (mod 131072): B = 758487215890 (mod 1236950581248), clock 37, endpoint 19242589718 + 31381059609 z. -/
def route312 : Chain :=
  ⟨⟨758487215890, 1236950581248⟩, 37, [], 37⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 758487215890 1236950581248 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 80528 (mod 131072): B = 759959416594 (mod 1236950581248), clock 37, endpoint 6426646334 + 10460353203 z. -/
def route313 : Chain :=
  ⟨⟨759959416594, 1236950581248⟩, 37, [], 37⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 759959416594 1236950581248 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 80786 (mod 131072): B = 762394210066 (mod 1236950581248), clock 37, endpoint 716359592 + 1162261467 z. -/
def route314 : Chain :=
  ⟨⟨762394210066, 1236950581248⟩, 37, [], 37⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 762394210066 1236950581248 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 80788 (mod 131072): B = 762413084434 (mod 1236950581248), clock 37, endpoint 6447395936 + 10460353203 z. -/
def route315 : Chain :=
  ⟨⟨762413084434, 1236950581248⟩, 37, [], 37⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 762413084434 1236950581248 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 80862 (mod 131072): B = 763111436050 (mod 1236950581248), clock 37, endpoint 6453301592 + 10460353203 z. -/
def route316 : Chain :=
  ⟨⟨763111436050, 1236950581248⟩, 37, [], 37⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 763111436050 1236950581248 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 81326 (mod 131072): B = 767490289426 (mod 1236950581248), clock 37, endpoint 58412984861 + 94143178827 z. -/
def route317 : Chain :=
  ⟨⟨767490289426, 1236950581248⟩, 37, [], 37⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 767490289426 1236950581248 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 81565 (mod 131072): B = 769745776402 (mod 1236950581248), clock 37, endpoint 2169801776 + 3486784401 z. -/
def route318 : Chain :=
  ⟨⟨769745776402, 1236950581248⟩, 37, [], 37⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 769745776402 1236950581248 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 81810 (mod 131072): B = 772057886482 (mod 1236950581248), clock 37, endpoint 2176319279 + 3486784401 z. -/
def route319 : Chain :=
  ⟨⟨772057886482, 1236950581248⟩, 37, [], 37⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 772057886482 1236950581248 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 81902 (mod 131072): B = 772926107410 (mod 1236950581248), clock 37, endpoint 2178766667 + 3486784401 z. -/
def route320 : Chain :=
  ⟨⟨772926107410, 1236950581248⟩, 37, [], 37⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 772926107410 1236950581248 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 82049 (mod 131072): B = 774313373458 (mod 1236950581248), clock 37, endpoint 727559057 + 1162261467 z. -/
def route321 : Chain :=
  ⟨⟨774313373458, 1236950581248⟩, 37, [], 37⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 774313373458 1236950581248 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 82589 (mod 131072): B = 779409452818 (mod 1236950581248), clock 37, endpoint 6591126836 + 10460353203 z. -/
def route322 : Chain :=
  ⟨⟨779409452818, 1236950581248⟩, 37, [], 37⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 779409452818 1236950581248 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 82767 (mod 131072): B = 781089271570 (mod 1236950581248), clock 37, endpoint 2201777444 + 3486784401 z. -/
def route323 : Chain :=
  ⟨⟨781089271570, 1236950581248⟩, 37, [], 37⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 781089271570 1236950581248 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 82887 (mod 131072): B = 782221733650 (mod 1236950581248), clock 37, endpoint 2204969690 + 3486784401 z. -/
def route324 : Chain :=
  ⟨⟨782221733650, 1236950581248⟩, 37, [], 37⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 782221733650 1236950581248 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 83627 (mod 131072): B = 789205249810 (mod 1236950581248), clock 37, endpoint 2224655210 + 3486784401 z. -/
def route325 : Chain :=
  ⟨⟨789205249810, 1236950581248⟩, 37, [], 37⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 789205249810 1236950581248 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 83815 (mod 131072): B = 790979440402 (mod 1236950581248), clock 37, endpoint 247739600 + 387420489 z. -/
def route326 : Chain :=
  ⟨⟨790979440402, 1236950581248⟩, 37, [], 37⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 790979440402 1236950581248 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 83844 (mod 131072): B = 791253118738 (mod 1236950581248), clock 37, endpoint 20073850697 + 31381059609 z. -/
def route327 : Chain :=
  ⟨⟨791253118738, 1236950581248⟩, 37, [], 37⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 791253118738 1236950581248 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 85426 (mod 131072): B = 806182743826 (mod 1236950581248), clock 37, endpoint 2272512305 + 3486784401 z. -/
def route328 : Chain :=
  ⟨⟨806182743826, 1236950581248⟩, 37, [], 37⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 806182743826 1236950581248 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 86148 (mod 131072): B = 812996390674 (mod 1236950581248), clock 37, endpoint 20625470885 + 31381059609 z. -/
def route329 : Chain :=
  ⟨⟨812996390674, 1236950581248⟩, 37, [], 37⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 812996390674 1236950581248 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 86480 (mod 131072): B = 816129535762 (mod 1236950581248), clock 37, endpoint 20704957823 + 31381059609 z. -/
def route330 : Chain :=
  ⟨⟨816129535762, 1236950581248⟩, 37, [], 37⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 816129535762 1236950581248 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 86561 (mod 131072): B = 816893947666 (mod 1236950581248), clock 37, endpoint 6908116907 + 10460353203 z. -/
def route331 : Chain :=
  ⟨⟨816893947666, 1236950581248⟩, 37, [], 37⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 816893947666 1236950581248 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 86638 (mod 131072): B = 817620610834 (mod 1236950581248), clock 37, endpoint 6914261981 + 10460353203 z. -/
def route332 : Chain :=
  ⟨⟨817620610834, 1236950581248⟩, 37, [], 37⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 817620610834 1236950581248 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 87026 (mod 131072): B = 821282238226 (mod 1236950581248), clock 37, endpoint 2315075591 + 3486784401 z. -/
def route333 : Chain :=
  ⟨⟨821282238226, 1236950581248⟩, 37, [], 37⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 821282238226 1236950581248 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 87326 (mod 131072): B = 824113393426 (mod 1236950581248), clock 37, endpoint 6969168620 + 10460353203 z. -/
def route334 : Chain :=
  ⟨⟨824113393426, 1236950581248⟩, 37, [], 37⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 824113393426 1236950581248 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 87362 (mod 131072): B = 824453132050 (mod 1236950581248), clock 37, endpoint 774671294 + 1162261467 z. -/
def route335 : Chain :=
  ⟨⟨824453132050, 1236950581248⟩, 37, [], 37⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 824453132050 1236950581248 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 87410 (mod 131072): B = 824906116882 (mod 1236950581248), clock 37, endpoint 2325290780 + 3486784401 z. -/
def route336 : Chain :=
  ⟨⟨824906116882, 1236950581248⟩, 37, [], 37⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 824906116882 1236950581248 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 87722 (mod 131072): B = 827850518290 (mod 1236950581248), clock 37, endpoint 7000771862 + 10460353203 z. -/
def route337 : Chain :=
  ⟨⟨827850518290, 1236950581248⟩, 37, [], 37⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 827850518290 1236950581248 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 87785 (mod 131072): B = 828445060882 (mod 1236950581248), clock 37, endpoint 2335266551 + 3486784401 z. -/
def route338 : Chain :=
  ⟨⟨828445060882, 1236950581248⟩, 37, [], 37⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 828445060882 1236950581248 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 87826 (mod 131072): B = 828831985426 (mod 1236950581248), clock 37, endpoint 2336357234 + 3486784401 z. -/
def route339 : Chain :=
  ⟨⟨828831985426, 1236950581248⟩, 37, [], 37⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 828831985426 1236950581248 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 88215 (mod 131072): B = 832503050002 (mod 1236950581248), clock 37, endpoint 7040116298 + 10460353203 z. -/
def route340 : Chain :=
  ⟨⟨832503050002, 1236950581248⟩, 37, [], 37⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 832503050002 1236950581248 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 88269 (mod 131072): B = 833012657938 (mod 1236950581248), clock 37, endpoint 782713982 + 1162261467 z. -/
def route341 : Chain :=
  ⟨⟨833012657938, 1236950581248⟩, 37, [], 37⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 833012657938 1236950581248 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 88654 (mod 131072): B = 836645973778 (mod 1236950581248), clock 37, endpoint 2358383735 + 3486784401 z. -/
def route342 : Chain :=
  ⟨⟨836645973778, 1236950581248⟩, 37, [], 37⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 836645973778 1236950581248 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 88662 (mod 131072): B = 836721471250 (mod 1236950581248), clock 37, endpoint 7075789652 + 10460353203 z. -/
def route343 : Chain :=
  ⟨⟨836721471250, 1236950581248⟩, 37, [], 37⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 836721471250 1236950581248 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 88809 (mod 131072): B = 838108737298 (mod 1236950581248), clock 37, endpoint 7087521161 + 10460353203 z. -/
def route344 : Chain :=
  ⟨⟨838108737298, 1236950581248⟩, 37, [], 37⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 838108737298 1236950581248 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 89070 (mod 131072): B = 840571842322 (mod 1236950581248), clock 37, endpoint 2369450189 + 3486784401 z. -/
def route345 : Chain :=
  ⟨⟨840571842322, 1236950581248⟩, 37, [], 37⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 840571842322 1236950581248 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 89343 (mod 131072): B = 843148193554 (mod 1236950581248), clock 37, endpoint 2376712550 + 3486784401 z. -/
def route346 : Chain :=
  ⟨⟨843148193554, 1236950581248⟩, 37, [], 37⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 843148193554 1236950581248 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 89369 (mod 131072): B = 843393560338 (mod 1236950581248), clock 37, endpoint 264156023 + 387420489 z. -/
def route347 : Chain :=
  ⟨⟨843393560338, 1236950581248⟩, 37, [], 37⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 843393560338 1236950581248 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 89513 (mod 131072): B = 844752514834 (mod 1236950581248), clock 37, endpoint 793744967 + 1162261467 z. -/
def route348 : Chain :=
  ⟨⟨844752514834, 1236950581248⟩, 37, [], 37⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 844752514834 1236950581248 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 89565 (mod 131072): B = 845243248402 (mod 1236950581248), clock 37, endpoint 2382618206 + 3486784401 z. -/
def route349 : Chain :=
  ⟨⟨845243248402, 1236950581248⟩, 37, [], 37⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 845243248402 1236950581248 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 89731 (mod 131072): B = 846809820946 (mod 1236950581248), clock 37, endpoint 21483307316 + 31381059609 z. -/
def route350 : Chain :=
  ⟨⟨846809820946, 1236950581248⟩, 37, [], 37⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 846809820946 1236950581248 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 89851 (mod 131072): B = 847942283026 (mod 1236950581248), clock 37, endpoint 7170679178 + 10460353203 z. -/
def route351 : Chain :=
  ⟨⟨847942283026, 1236950581248⟩, 37, [], 37⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 847942283026 1236950581248 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 89898 (mod 131072): B = 848385830674 (mod 1236950581248), clock 37, endpoint 2391476690 + 3486784401 z. -/
def route352 : Chain :=
  ⟨⟨848385830674, 1236950581248⟩, 37, [], 37⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 848385830674 1236950581248 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 90219 (mod 131072): B = 851415166738 (mod 1236950581248), clock 37, endpoint 7200047846 + 10460353203 z. -/
def route353 : Chain :=
  ⟨⟨851415166738, 1236950581248⟩, 37, [], 37⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 851415166738 1236950581248 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 90738 (mod 131072): B = 856313065234 (mod 1236950581248), clock 37, endpoint 804607472 + 1162261467 z. -/
def route354 : Chain :=
  ⟨⟨856313065234, 1236950581248⟩, 37, [], 37⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 856313065234 1236950581248 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 90811 (mod 131072): B = 857001979666 (mod 1236950581248), clock 37, endpoint 7247293094 + 10460353203 z. -/
def route355 : Chain :=
  ⟨⟨857001979666, 1236950581248⟩, 37, [], 37⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 857001979666 1236950581248 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 90845 (mod 131072): B = 857322843922 (mod 1236950581248), clock 37, endpoint 805556279 + 1162261467 z. -/
def route356 : Chain :=
  ⟨⟨857322843922, 1236950581248⟩, 37, [], 37⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 857322843922 1236950581248 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 91169 (mod 131072): B = 860380491538 (mod 1236950581248), clock 37, endpoint 7275863699 + 10460353203 z. -/
def route357 : Chain :=
  ⟨⟨860380491538, 1236950581248⟩, 37, [], 37⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 860380491538 1236950581248 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 92093 (mod 131072): B = 869100449554 (mod 1236950581248), clock 37, endpoint 816622733 + 1162261467 z. -/
def route358 : Chain :=
  ⟨⟨869100449554, 1236950581248⟩, 37, [], 37⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 869100449554 1236950581248 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 92115 (mod 131072): B = 869308067602 (mod 1236950581248), clock 37, endpoint 7351360328 + 10460353203 z. -/
def route359 : Chain :=
  ⟨⟨869308067602, 1236950581248⟩, 37, [], 37⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 869308067602 1236950581248 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 92121 (mod 131072): B = 869364690706 (mod 1236950581248), clock 37, endpoint 272290340 + 387420489 z. -/
def route360 : Chain :=
  ⟨⟨869364690706, 1236950581248⟩, 37, [], 37⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 869364690706 1236950581248 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 92358 (mod 131072): B = 871601303314 (mod 1236950581248), clock 37, endpoint 2456917742 + 3486784401 z. -/
def route361 : Chain :=
  ⟨⟨871601303314, 1236950581248⟩, 37, [], 37⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 871601303314 1236950581248 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 93295 (mod 131072): B = 880443944722 (mod 1236950581248), clock 37, endpoint 7445531603 + 10460353203 z. -/
def route362 : Chain :=
  ⟨⟨880443944722, 1236950581248⟩, 37, [], 37⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 880443944722 1236950581248 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 93602 (mod 131072): B = 883341160210 (mod 1236950581248), clock 37, endpoint 2490010697 + 3486784401 z. -/
def route363 : Chain :=
  ⟨⟨883341160210, 1236950581248⟩, 37, [], 37⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 883341160210 1236950581248 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 93986 (mod 131072): B = 886965038866 (mod 1236950581248), clock 37, endpoint 2500225886 + 3486784401 z. -/
def route364 : Chain :=
  ⟨⟨886965038866, 1236950581248⟩, 37, [], 37⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 886965038866 1236950581248 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 94187 (mod 131072): B = 888861912850 (mod 1236950581248), clock 37, endpoint 7516718696 + 10460353203 z. -/
def route365 : Chain :=
  ⟨⟨888861912850, 1236950581248⟩, 37, [], 37⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 888861912850 1236950581248 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 95440 (mod 131072): B = 900686704402 (mod 1236950581248), clock 37, endpoint 7616715815 + 10460353203 z. -/
def route366 : Chain :=
  ⟨⟨900686704402, 1236950581248⟩, 37, [], 37⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 900686704402 1236950581248 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 95507 (mod 131072): B = 901318995730 (mod 1236950581248), clock 37, endpoint 22866188483 + 31381059609 z. -/
def route367 : Chain :=
  ⟨⟨901318995730, 1236950581248⟩, 37, [], 37⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 901318995730 1236950581248 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 95785 (mod 131072): B = 903942532882 (mod 1236950581248), clock 37, endpoint 2548082981 + 3486784401 z. -/
def route368 : Chain :=
  ⟨⟨903942532882, 1236950581248⟩, 37, [], 37⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 903942532882 1236950581248 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 95979 (mod 131072): B = 905773346578 (mod 1236950581248), clock 37, endpoint 2553243779 + 3486784401 z. -/
def route369 : Chain :=
  ⟨⟨905773346578, 1236950581248⟩, 37, [], 37⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 905773346578 1236950581248 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 96210 (mod 131072): B = 907953336082 (mod 1236950581248), clock 37, endpoint 23034499679 + 31381059609 z. -/
def route370 : Chain :=
  ⟨⟨907953336082, 1236950581248⟩, 37, [], 37⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 907953336082 1236950581248 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 96254 (mod 131072): B = 908368572178 (mod 1236950581248), clock 37, endpoint 7681678031 + 10460353203 z. -/
def route371 : Chain :=
  ⟨⟨908368572178, 1236950581248⟩, 37, [], 37⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 908368572178 1236950581248 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 96723 (mod 131072): B = 912794611474 (mod 1236950581248), clock 37, endpoint 7719107120 + 10460353203 z. -/
def route372 : Chain :=
  ⟨⟨912794611474, 1236950581248⟩, 37, [], 37⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 912794611474 1236950581248 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 96734 (mod 131072): B = 912898420498 (mod 1236950581248), clock 37, endpoint 23159954963 + 31381059609 z. -/
def route373 : Chain :=
  ⟨⟨912898420498, 1236950581248⟩, 37, [], 37⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 912898420498 1236950581248 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 97010 (mod 131072): B = 915503083282 (mod 1236950581248), clock 37, endpoint 23226034466 + 31381059609 z. -/
def route374 : Chain :=
  ⟨⟨915503083282, 1236950581248⟩, 37, [], 37⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 915503083282 1236950581248 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 97337 (mod 131072): B = 918589042450 (mod 1236950581248), clock 37, endpoint 863123123 + 1162261467 z. -/
def route375 : Chain :=
  ⟨⟨918589042450, 1236950581248⟩, 37, [], 37⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 918589042450 1236950581248 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 97454 (mod 131072): B = 919693192978 (mod 1236950581248), clock 37, endpoint 23332336274 + 31381059609 z. -/
def route376 : Chain :=
  ⟨⟨919693192978, 1236950581248⟩, 37, [], 37⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 919693192978 1236950581248 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 98002 (mod 131072): B = 924864769810 (mod 1236950581248), clock 37, endpoint 7821179201 + 10460353203 z. -/
def route377 : Chain :=
  ⟨⟨924864769810, 1236950581248⟩, 37, [], 37⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 924864769810 1236950581248 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 98096 (mod 131072): B = 925751865106 (mod 1236950581248), clock 37, endpoint 7828680980 + 10460353203 z. -/
def route378 : Chain :=
  ⟨⟨925751865106, 1236950581248⟩, 37, [], 37⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 925751865106 1236950581248 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 98520 (mod 131072): B = 929753231122 (mod 1236950581248), clock 37, endpoint 7862518793 + 10460353203 z. -/
def route379 : Chain :=
  ⟨⟨929753231122, 1236950581248⟩, 37, [], 37⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 929753231122 1236950581248 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 98748 (mod 131072): B = 931904909074 (mod 1236950581248), clock 37, endpoint 7880714597 + 10460353203 z. -/
def route380 : Chain :=
  ⟨⟨931904909074, 1236950581248⟩, 37, [], 37⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 931904909074 1236950581248 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 98799 (mod 131072): B = 932386205458 (mod 1236950581248), clock 37, endpoint 876087191 + 1162261467 z. -/
def route381 : Chain :=
  ⟨⟨932386205458, 1236950581248⟩, 37, [], 37⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 932386205458 1236950581248 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 99054 (mod 131072): B = 934792687378 (mod 1236950581248), clock 37, endpoint 23715405848 + 31381059609 z. -/
def route382 : Chain :=
  ⟨⟨934792687378, 1236950581248⟩, 37, [], 37⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 934792687378 1236950581248 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 99186 (mod 131072): B = 936038395666 (mod 1236950581248), clock 37, endpoint 7915669697 + 10460353203 z. -/
def route383 : Chain :=
  ⟨⟨936038395666, 1236950581248⟩, 37, [], 37⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 936038395666 1236950581248 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 99517 (mod 131072): B = 939162103570 (mod 1236950581248), clock 37, endpoint 2647361846 + 3486784401 z. -/
def route384 : Chain :=
  ⟨⟨939162103570, 1236950581248⟩, 37, [], 37⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 939162103570 1236950581248 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 99691 (mod 131072): B = 940804173586 (mod 1236950581248), clock 37, endpoint 883996868 + 1162261467 z. -/
def route385 : Chain :=
  ⟨⟨940804173586, 1236950581248⟩, 37, [], 37⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 940804173586 1236950581248 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 100047 (mod 131072): B = 944163811090 (mod 1236950581248), clock 37, endpoint 887153645 + 1162261467 z. -/
def route386 : Chain :=
  ⟨⟨944163811090, 1236950581248⟩, 37, [], 37⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 944163811090 1236950581248 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 100178 (mod 131072): B = 945400082194 (mod 1236950581248), clock 37, endpoint 2664945803 + 3486784401 z. -/
def route387 : Chain :=
  ⟨⟨945400082194, 1236950581248⟩, 37, [], 37⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 945400082194 1236950581248 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 100713 (mod 131072): B = 950448975634 (mod 1236950581248), clock 37, endpoint 893059301 + 1162261467 z. -/
def route388 : Chain :=
  ⟨⟨950448975634, 1236950581248⟩, 37, [], 37⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 950448975634 1236950581248 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 101119 (mod 131072): B = 954280472338 (mod 1236950581248), clock 37, endpoint 8069935007 + 10460353203 z. -/
def route389 : Chain :=
  ⟨⟨954280472338, 1236950581248⟩, 37, [], 37⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 954280472338 1236950581248 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 101200 (mod 131072): B = 955044884242 (mod 1236950581248), clock 37, endpoint 2692133102 + 3486784401 z. -/
def route390 : Chain :=
  ⟨⟨955044884242, 1236950581248⟩, 37, [], 37⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 955044884242 1236950581248 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 101231 (mod 131072): B = 955337436946 (mod 1236950581248), clock 37, endpoint 299217530 + 387420489 z. -/
def route391 : Chain :=
  ⟨⟨955337436946, 1236950581248⟩, 37, [], 37⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 955337436946 1236950581248 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 102045 (mod 131072): B = 963019304722 (mod 1236950581248), clock 37, endpoint 904870613 + 1162261467 z. -/
def route392 : Chain :=
  ⟨⟨963019304722, 1236950581248⟩, 37, [], 37⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 963019304722 1236950581248 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 102290 (mod 131072): B = 965331414802 (mod 1236950581248), clock 37, endpoint 907043114 + 1162261467 z. -/
def route393 : Chain :=
  ⟨⟨965331414802, 1236950581248⟩, 37, [], 37⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 965331414802 1236950581248 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 102510 (mod 131072): B = 967407595282 (mod 1236950581248), clock 37, endpoint 24542836130 + 31381059609 z. -/
def route394 : Chain :=
  ⟨⟨967407595282, 1236950581248⟩, 37, [], 37⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 967407595282 1236950581248 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 102610 (mod 131072): B = 968351313682 (mod 1236950581248), clock 37, endpoint 8188925993 + 10460353203 z. -/
def route395 : Chain :=
  ⟨⟨968351313682, 1236950581248⟩, 37, [], 37⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 968351313682 1236950581248 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 103280 (mod 131072): B = 974674226962 (mod 1236950581248), clock 37, endpoint 8242396121 + 10460353203 z. -/
def route396 : Chain :=
  ⟨⟨974674226962, 1236950581248⟩, 37, [], 37⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 974674226962 1236950581248 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 103299 (mod 131072): B = 974853533458 (mod 1236950581248), clock 37, endpoint 8243912438 + 10460353203 z. -/
def route397 : Chain :=
  ⟨⟨974853533458, 1236950581248⟩, 37, [], 37⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 974853533458 1236950581248 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 103335 (mod 131072): B = 975193272082 (mod 1236950581248), clock 37, endpoint 916309496 + 1162261467 z. -/
def route398 : Chain :=
  ⟨⟨975193272082, 1236950581248⟩, 37, [], 37⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 975193272082 1236950581248 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 103687 (mod 131072): B = 978515160850 (mod 1236950581248), clock 37, endpoint 919430804 + 1162261467 z. -/
def route399 : Chain :=
  ⟨⟨978515160850, 1236950581248⟩, 37, [], 37⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 978515160850 1236950581248 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 103799 (mod 131072): B = 979572125458 (mod 1236950581248), clock 37, endpoint 2761271840 + 3486784401 z. -/
def route400 : Chain :=
  ⟨⟨979572125458, 1236950581248⟩, 37, [], 37⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 979572125458 1236950581248 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 104114 (mod 131072): B = 982544838418 (mod 1236950581248), clock 37, endpoint 2769651488 + 3486784401 z. -/
def route401 : Chain :=
  ⟨⟨982544838418, 1236950581248⟩, 37, [], 37⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 982544838418 1236950581248 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 104225 (mod 131072): B = 983592365842 (mod 1236950581248), clock 37, endpoint 8317812944 + 10460353203 z. -/
def route402 : Chain :=
  ⟨⟨983592365842, 1236950581248⟩, 37, [], 37⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 983592365842 1236950581248 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 104297 (mod 131072): B = 984271843090 (mod 1236950581248), clock 37, endpoint 308279963 + 387420489 z. -/
def route403 : Chain :=
  ⟨⟨984271843090, 1236950581248⟩, 37, [], 37⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 984271843090 1236950581248 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 104303 (mod 131072): B = 984328466194 (mod 1236950581248), clock 37, endpoint 924893093 + 1162261467 z. -/
def route404 : Chain :=
  ⟨⟨984328466194, 1236950581248⟩, 37, [], 37⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 984328466194 1236950581248 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 104354 (mod 131072): B = 984809762578 (mod 1236950581248), clock 37, endpoint 2776035980 + 3486784401 z. -/
def route405 : Chain :=
  ⟨⟨984809762578, 1236950581248⟩, 37, [], 37⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 984809762578 1236950581248 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 104359 (mod 131072): B = 984856948498 (mod 1236950581248), clock 37, endpoint 2776168991 + 3486784401 z. -/
def route406 : Chain :=
  ⟨⟨984856948498, 1236950581248⟩, 37, [], 37⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 984856948498 1236950581248 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 104370 (mod 131072): B = 984960757522 (mod 1236950581248), clock 37, endpoint 8329384838 + 10460353203 z. -/
def route407 : Chain :=
  ⟨⟨984960757522, 1236950581248⟩, 37, [], 37⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 984960757522 1236950581248 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 104445 (mod 131072): B = 985668546322 (mod 1236950581248), clock 37, endpoint 926152256 + 1162261467 z. -/
def route408 : Chain :=
  ⟨⟨985668546322, 1236950581248⟩, 37, [], 37⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 985668546322 1236950581248 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 104738 (mod 131072): B = 988433641234 (mod 1236950581248), clock 37, endpoint 2786251169 + 3486784401 z. -/
def route409 : Chain :=
  ⟨⟨988433641234, 1236950581248⟩, 37, [], 37⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 988433641234 1236950581248 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 105689 (mod 131072): B = 997408403218 (mod 1236950581248), clock 37, endpoint 937183241 + 1162261467 z. -/
def route410 : Chain :=
  ⟨⟨997408403218, 1236950581248⟩, 37, [], 37⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 997408403218 1236950581248 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 105823 (mod 131072): B = 998672985874 (mod 1236950581248), clock 37, endpoint 938371466 + 1162261467 z. -/
def route411 : Chain :=
  ⟨⟨998672985874, 1236950581248⟩, 37, [], 37⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 998672985874 1236950581248 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 105954 (mod 131072): B = 999909256978 (mod 1236950581248), clock 37, endpoint 2818599266 + 3486784401 z. -/
def route412 : Chain :=
  ⟨⟨999909256978, 1236950581248⟩, 37, [], 37⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 999909256978 1236950581248 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 105970 (mod 131072): B = 1000060251922 (mod 1236950581248), clock 37, endpoint 8457074696 + 10460353203 z. -/
def route413 : Chain :=
  ⟨⟨1000060251922, 1236950581248⟩, 37, [], 37⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1000060251922 1236950581248 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 106227 (mod 131072): B = 1002485608210 (mod 1236950581248), clock 37, endpoint 2825861627 + 3486784401 z. -/
def route414 : Chain :=
  ⟨⟨1002485608210, 1236950581248⟩, 37, [], 37⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1002485608210 1236950581248 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 106820 (mod 131072): B = 1008081858322 (mod 1236950581248), clock 37, endpoint 25574729798 + 31381059609 z. -/
def route415 : Chain :=
  ⟨⟨1008081858322, 1236950581248⟩, 37, [], 37⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1008081858322 1236950581248 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 106847 (mod 131072): B = 1008336662290 (mod 1236950581248), clock 37, endpoint 2842354901 + 3486784401 z. -/
def route416 : Chain :=
  ⟨⟨1008336662290, 1236950581248⟩, 37, [], 37⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1008336662290 1236950581248 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 106939 (mod 131072): B = 1009204883218 (mod 1236950581248), clock 37, endpoint 2844802289 + 3486784401 z. -/
def route417 : Chain :=
  ⟨⟨1009204883218, 1236950581248⟩, 37, [], 37⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1009204883218 1236950581248 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 106992 (mod 131072): B = 1009705053970 (mod 1236950581248), clock 37, endpoint 8538636593 + 10460353203 z. -/
def route418 : Chain :=
  ⟨⟨1009705053970, 1236950581248⟩, 37, [], 37⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1009705053970 1236950581248 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 107111 (mod 131072): B = 1010828078866 (mod 1236950581248), clock 37, endpoint 2849377844 + 3486784401 z. -/
def route419 : Chain :=
  ⟨⟨1010828078866, 1236950581248⟩, 37, [], 37⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1010828078866 1236950581248 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 108014 (mod 131072): B = 1019349856018 (mod 1236950581248), clock 37, endpoint 8620198490 + 10460353203 z. -/
def route420 : Chain :=
  ⟨⟨1019349856018, 1236950581248⟩, 37, [], 37⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1019349856018 1236950581248 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 108031 (mod 131072): B = 1019510288146 (mod 1236950581248), clock 37, endpoint 8621555195 + 10460353203 z. -/
def route421 : Chain :=
  ⟨⟨1019510288146, 1236950581248⟩, 37, [], 37⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1019510288146 1236950581248 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 108139 (mod 131072): B = 1020529504018 (mod 1236950581248), clock 37, endpoint 8630174261 + 10460353203 z. -/
def route422 : Chain :=
  ⟨⟨1020529504018, 1236950581248⟩, 37, [], 37⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1020529504018 1236950581248 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 108265 (mod 131072): B = 1021718589202 (mod 1236950581248), clock 37, endpoint 960025538 + 1162261467 z. -/
def route423 : Chain :=
  ⟨⟨1021718589202, 1236950581248⟩, 37, [], 37⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1021718589202 1236950581248 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 108715 (mod 131072): B = 1025965322002 (mod 1236950581248), clock 37, endpoint 2892047537 + 3486784401 z. -/
def route424 : Chain :=
  ⟨⟨1025965322002, 1236950581248⟩, 37, [], 37⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1025965322002 1236950581248 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 108964 (mod 131072): B = 1028315180818 (mod 1236950581248), clock 37, endpoint 8696014343 + 10460353203 z. -/
def route425 : Chain :=
  ⟨⟨1028315180818, 1236950581248⟩, 37, [], 37⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1028315180818 1236950581248 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 109056 (mod 131072): B = 1029183401746 (mod 1236950581248), clock 37, endpoint 8703356510 + 10460353203 z. -/
def route426 : Chain :=
  ⟨⟨1029183401746, 1236950581248⟩, 37, [], 37⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1029183401746 1236950581248 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 109417 (mod 131072): B = 1032590225170 (mod 1236950581248), clock 37, endpoint 970240727 + 1162261467 z. -/
def route427 : Chain :=
  ⟨⟨1032590225170, 1236950581248⟩, 37, [], 37⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1032590225170 1236950581248 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 109464 (mod 131072): B = 1033033772818 (mod 1236950581248), clock 37, endpoint 2911972475 + 3486784401 z. -/
def route428 : Chain :=
  ⟨⟨1033033772818, 1236950581248⟩, 37, [], 37⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1033033772818 1236950581248 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 109714 (mod 131072): B = 1035393068818 (mod 1236950581248), clock 37, endpoint 2918622989 + 3486784401 z. -/
def route429 : Chain :=
  ⟨⟨1035393068818, 1236950581248⟩, 37, [], 37⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1035393068818 1236950581248 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 110130 (mod 131072): B = 1039318937362 (mod 1236950581248), clock 37, endpoint 2929689443 + 3486784401 z. -/
def route430 : Chain :=
  ⟨⟨1039318937362, 1236950581248⟩, 37, [], 37⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1039318937362 1236950581248 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 110227 (mod 131072): B = 1040234344210 (mod 1236950581248), clock 37, endpoint 2932269842 + 3486784401 z. -/
def route431 : Chain :=
  ⟨⟨1040234344210, 1236950581248⟩, 37, [], 37⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1040234344210 1236950581248 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 111007 (mod 131072): B = 1047595347730 (mod 1236950581248), clock 37, endpoint 328113272 + 387420489 z. -/
def route432 : Chain :=
  ⟨⟨1047595347730, 1236950581248⟩, 37, [], 37⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1047595347730 1236950581248 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 111151 (mod 131072): B = 1048954302226 (mod 1236950581248), clock 37, endpoint 985616714 + 1162261467 z. -/
def route433 : Chain :=
  ⟨⟨1048954302226, 1236950581248⟩, 37, [], 37⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1048954302226 1236950581248 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 111182 (mod 131072): B = 1049246854930 (mod 1236950581248), clock 37, endpoint 8873024411 + 10460353203 z. -/
def route434 : Chain :=
  ⟨⟨1049246854930, 1236950581248⟩, 37, [], 37⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1049246854930 1236950581248 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 111323 (mod 131072): B = 1050577497874 (mod 1236950581248), clock 37, endpoint 2961425693 + 3486784401 z. -/
def route435 : Chain :=
  ⟨⟨1050577497874, 1236950581248⟩, 37, [], 37⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1050577497874 1236950581248 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 111821 (mod 131072): B = 1055277215506 (mod 1236950581248), clock 37, endpoint 991557839 + 1162261467 z. -/
def route436 : Chain :=
  ⟨⟨1055277215506, 1236950581248⟩, 37, [], 37⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1055277215506 1236950581248 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 111841 (mod 131072): B = 1055465959186 (mod 1236950581248), clock 37, endpoint 2975205557 + 3486784401 z. -/
def route437 : Chain :=
  ⟨⟨1055465959186, 1236950581248⟩, 37, [], 37⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1055465959186 1236950581248 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 112008 (mod 131072): B = 1057041968914 (mod 1236950581248), clock 37, endpoint 8938944299 + 10460353203 z. -/
def route438 : Chain :=
  ⟨⟨1057041968914, 1236950581248⟩, 37, [], 37⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1057041968914 1236950581248 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 112225 (mod 131072): B = 1059089837842 (mod 1236950581248), clock 37, endpoint 2985420746 + 3486784401 z. -/
def route439 : Chain :=
  ⟨⟨1059089837842, 1236950581248⟩, 37, [], 37⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1059089837842 1236950581248 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 112768 (mod 131072): B = 1064214228754 (mod 1236950581248), clock 37, endpoint 8999596982 + 10460353203 z. -/
def route440 : Chain :=
  ⟨⟨1064214228754, 1236950581248⟩, 37, [], 37⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1064214228754 1236950581248 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 112974 (mod 131072): B = 1066158288658 (mod 1236950581248), clock 37, endpoint 3005345684 + 3486784401 z. -/
def route441 : Chain :=
  ⟨⟨1066158288658, 1236950581248⟩, 37, [], 37⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1066158288658 1236950581248 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 113360 (mod 131072): B = 1069801041682 (mod 1236950581248), clock 37, endpoint 9046842230 + 10460353203 z. -/
def route442 : Chain :=
  ⟨⟨1069801041682, 1236950581248⟩, 37, [], 37⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1069801041682 1236950581248 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 113643 (mod 131072): B = 1072471764754 (mod 1236950581248), clock 37, endpoint 1007714153 + 1162261467 z. -/
def route443 : Chain :=
  ⟨⟨1072471764754, 1236950581248⟩, 37, [], 37⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1072471764754 1236950581248 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 114397 (mod 131072): B = 1079587401490 (mod 1236950581248), clock 37, endpoint 1014400136 + 1162261467 z. -/
def route444 : Chain :=
  ⟨⟨1079587401490, 1236950581248⟩, 37, [], 37⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1079587401490 1236950581248 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 114602 (mod 131072): B = 1081522024210 (mod 1236950581248), clock 37, endpoint 3048653828 + 3486784401 z. -/
def route445 : Chain :=
  ⟨⟨1081522024210, 1236950581248⟩, 37, [], 37⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1081522024210 1236950581248 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 114664 (mod 131072): B = 1082107129618 (mod 1236950581248), clock 37, endpoint 9150909464 + 10460353203 z. -/
def route446 : Chain :=
  ⟨⟨1082107129618, 1236950581248⟩, 37, [], 37⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1082107129618 1236950581248 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 116151 (mod 131072): B = 1096140222226 (mod 1236950581248), clock 37, endpoint 3089860409 + 3486784401 z. -/
def route447 : Chain :=
  ⟨⟨1096140222226, 1236950581248⟩, 37, [], 37⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1096140222226 1236950581248 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 116355 (mod 131072): B = 1098065407762 (mod 1236950581248), clock 37, endpoint 9285861683 + 10460353203 z. -/
def route448 : Chain :=
  ⟨⟨1098065407762, 1236950581248⟩, 37, [], 37⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1098065407762 1236950581248 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 116706 (mod 131072): B = 1101377859346 (mod 1236950581248), clock 37, endpoint 3104624549 + 3486784401 z. -/
def route449 : Chain :=
  ⟨⟨1101377859346, 1236950581248⟩, 37, [], 37⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1101377859346 1236950581248 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 117078 (mod 131072): B = 1104888491794 (mod 1236950581248), clock 37, endpoint 9343561538 + 10460353203 z. -/
def route450 : Chain :=
  ⟨⟨1104888491794, 1236950581248⟩, 37, [], 37⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1104888491794 1236950581248 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 117136 (mod 131072): B = 1105435848466 (mod 1236950581248), clock 37, endpoint 3116063432 + 3486784401 z. -/
def route451 : Chain :=
  ⟨⟨1105435848466, 1236950581248⟩, 37, [], 37⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1105435848466 1236950581248 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 117360 (mod 131072): B = 1107549777682 (mod 1236950581248), clock 37, endpoint 84294601877 + 94143178827 z. -/
def route452 : Chain :=
  ⟨⟨1107549777682, 1236950581248⟩, 37, [], 37⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1107549777682 1236950581248 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 117543 (mod 131072): B = 1109276782354 (mod 1236950581248), clock 37, endpoint 3126890468 + 3486784401 z. -/
def route453 : Chain :=
  ⟨⟨1109276782354, 1236950581248⟩, 37, [], 37⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1109276782354 1236950581248 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 118204 (mod 131072): B = 1115514760978 (mod 1236950581248), clock 37, endpoint 28300269827 + 31381059609 z. -/
def route454 : Chain :=
  ⟨⟨1115514760978, 1236950581248⟩, 37, [], 37⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1115514760978 1236950581248 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 118313 (mod 131072): B = 1116543414034 (mod 1236950581248), clock 37, endpoint 9442122149 + 10460353203 z. -/
def route455 : Chain :=
  ⟨⟨1116543414034, 1236950581248⟩, 37, [], 37⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1116543414034 1236950581248 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 119235 (mod 131072): B = 1125244497682 (mod 1236950581248), clock 37, endpoint 9515703428 + 10460353203 z. -/
def route456 : Chain :=
  ⟨⟨1125244497682, 1236950581248⟩, 37, [], 37⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1125244497682 1236950581248 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 119344 (mod 131072): B = 1126273150738 (mod 1236950581248), clock 37, endpoint 9524402300 + 10460353203 z. -/
def route457 : Chain :=
  ⟨⟨1126273150738, 1236950581248⟩, 37, [], 37⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1126273150738 1236950581248 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 120031 (mod 131072): B = 1132756496146 (mod 1236950581248), clock 37, endpoint 3193076378 + 3486784401 z. -/
def route458 : Chain :=
  ⟨⟨1132756496146, 1236950581248⟩, 37, [], 37⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1132756496146 1236950581248 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 120489 (mod 131072): B = 1137078726418 (mod 1236950581248), clock 37, endpoint 3205260119 + 3486784401 z. -/
def route459 : Chain :=
  ⟨⟨1137078726418, 1236950581248⟩, 37, [], 37⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1137078726418 1236950581248 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 120491 (mod 131072): B = 1137097600786 (mod 1236950581248), clock 37, endpoint 9615939968 + 10460353203 z. -/
def route460 : Chain :=
  ⟨⟨1137097600786, 1236950581248⟩, 37, [], 37⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1137097600786 1236950581248 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 120905 (mod 131072): B = 1141004594962 (mod 1236950581248), clock 37, endpoint 3216326573 + 3486784401 z. -/
def route461 : Chain :=
  ⟨⟨1141004594962, 1236950581248⟩, 37, [], 37⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1141004594962 1236950581248 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 121686 (mod 131072): B = 1148375035666 (mod 1236950581248), clock 37, endpoint 9711308330 + 10460353203 z. -/
def route462 : Chain :=
  ⟨⟨1148375035666, 1236950581248⟩, 37, [], 37⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1148375035666 1236950581248 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 121816 (mod 131072): B = 1149601869586 (mod 1236950581248), clock 37, endpoint 3240561044 + 3486784401 z. -/
def route463 : Chain :=
  ⟨⟨1149601869586, 1236950581248⟩, 37, [], 37⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1149601869586 1236950581248 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 121872 (mod 131072): B = 1150130351890 (mod 1236950581248), clock 37, endpoint 9726152276 + 10460353203 z. -/
def route464 : Chain :=
  ⟨⟨1150130351890, 1236950581248⟩, 37, [], 37⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1150130351890 1236950581248 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 122045 (mod 131072): B = 1151762984722 (mod 1236950581248), clock 37, endpoint 9739958744 + 10460353203 z. -/
def route465 : Chain :=
  ⟨⟨1151762984722, 1236950581248⟩, 37, [], 37⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1151762984722 1236950581248 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 122131 (mod 131072): B = 1152574582546 (mod 1236950581248), clock 37, endpoint 9746822072 + 10460353203 z. -/
def route466 : Chain :=
  ⟨⟨1152574582546, 1236950581248⟩, 37, [], 37⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1152574582546 1236950581248 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 122290 (mod 131072): B = 1154075094802 (mod 1236950581248), clock 37, endpoint 9759511253 + 10460353203 z. -/
def route467 : Chain :=
  ⟨⟨1154075094802, 1236950581248⟩, 37, [], 37⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1154075094802 1236950581248 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 122351 (mod 131072): B = 1154650763026 (mod 1236950581248), clock 37, endpoint 1084931048 + 1162261467 z. -/
def route468 : Chain :=
  ⟨⟨1154650763026, 1236950581248⟩, 37, [], 37⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1154650763026 1236950581248 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 122593 (mod 131072): B = 1156934561554 (mod 1236950581248), clock 37, endpoint 3261230840 + 3486784401 z. -/
def route469 : Chain :=
  ⟨⟨1156934561554, 1236950581248⟩, 37, [], 37⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1156934561554 1236950581248 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 122838 (mod 131072): B = 1159246671634 (mod 1236950581248), clock 37, endpoint 3267748343 + 3486784401 z. -/
def route470 : Chain :=
  ⟨⟨1159246671634, 1236950581248⟩, 37, [], 37⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1159246671634 1236950581248 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 122977 (mod 131072): B = 1160558440210 (mod 1236950581248), clock 37, endpoint 3271446029 + 3486784401 z. -/
def route471 : Chain :=
  ⟨⟨1160558440210, 1236950581248⟩, 37, [], 37⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1160558440210 1236950581248 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 123298 (mod 131072): B = 1163587776274 (mod 1236950581248), clock 37, endpoint 9839955863 + 10460353203 z. -/
def route472 : Chain :=
  ⟨⟨1163587776274, 1236950581248⟩, 37, [], 37⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1163587776274 1236950581248 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 123597 (mod 131072): B = 1166409494290 (mod 1236950581248), clock 37, endpoint 3287939303 + 3486784401 z. -/
def route473 : Chain :=
  ⟨⟨1166409494290, 1236950581248⟩, 37, [], 37⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1166409494290 1236950581248 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 123615 (mod 131072): B = 1166579363602 (mod 1236950581248), clock 37, endpoint 3288418139 + 3486784401 z. -/
def route474 : Chain :=
  ⟨⟨1166579363602, 1236950581248⟩, 37, [], 37⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1166579363602 1236950581248 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 123666 (mod 131072): B = 1167060659986 (mod 1236950581248), clock 37, endpoint 3289774844 + 3486784401 z. -/
def route475 : Chain :=
  ⟨⟨1167060659986, 1236950581248⟩, 37, [], 37⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1167060659986 1236950581248 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 123890 (mod 131072): B = 1169174589202 (mod 1236950581248), clock 37, endpoint 9887201111 + 10460353203 z. -/
def route476 : Chain :=
  ⟨⟨1169174589202, 1236950581248⟩, 37, [], 37⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1169174589202 1236950581248 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 124193 (mod 131072): B = 1172034055954 (mod 1236950581248), clock 37, endpoint 3303794126 + 3486784401 z. -/
def route477 : Chain :=
  ⟨⟨1172034055954, 1236950581248⟩, 37, [], 37⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1172034055954 1236950581248 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 124221 (mod 131072): B = 1172298297106 (mod 1236950581248), clock 37, endpoint 3304538984 + 3486784401 z. -/
def route478 : Chain :=
  ⟨⟨1172298297106, 1236950581248⟩, 37, [], 37⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1172298297106 1236950581248 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 124248 (mod 131072): B = 1172553101074 (mod 1236950581248), clock 37, endpoint 9915771716 + 10460353203 z. -/
def route479 : Chain :=
  ⟨⟨1172553101074, 1236950581248⟩, 37, [], 37⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1172553101074 1236950581248 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 124304 (mod 131072): B = 1173081583378 (mod 1236950581248), clock 37, endpoint 3306746954 + 3486784401 z. -/
def route480 : Chain :=
  ⟨⟨1173081583378, 1236950581248⟩, 37, [], 37⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1173081583378 1236950581248 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 124527 (mod 131072): B = 1175186075410 (mod 1236950581248), clock 37, endpoint 3312679214 + 3486784401 z. -/
def route481 : Chain :=
  ⟨⟨1175186075410, 1236950581248⟩, 37, [], 37⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1175186075410 1236950581248 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 124594 (mod 131072): B = 1175818366738 (mod 1236950581248), clock 37, endpoint 1104820517 + 1162261467 z. -/
def route482 : Chain :=
  ⟨⟨1175818366738, 1236950581248⟩, 37, [], 37⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1175818366738 1236950581248 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 124839 (mod 131072): B = 1178130476818 (mod 1236950581248), clock 37, endpoint 1106993018 + 1162261467 z. -/
def route483 : Chain :=
  ⟨⟨1178130476818, 1236950581248⟩, 37, [], 37⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1178130476818 1236950581248 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 124841 (mod 131072): B = 1178149351186 (mod 1236950581248), clock 37, endpoint 3321032258 + 3486784401 z. -/
def route484 : Chain :=
  ⟨⟨1178149351186, 1236950581248⟩, 37, [], 37⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1178149351186 1236950581248 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 125865 (mod 131072): B = 1187813027602 (mod 1236950581248), clock 37, endpoint 10044818282 + 10460353203 z. -/
def route485 : Chain :=
  ⟨⟨1187813027602, 1236950581248⟩, 37, [], 37⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1187813027602 1236950581248 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 125934 (mod 131072): B = 1188464193298 (mod 1236950581248), clock 37, endpoint 10050324905 + 10460353203 z. -/
def route486 : Chain :=
  ⟨⟨1188464193298, 1236950581248⟩, 37, [], 37⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1188464193298 1236950581248 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 125935 (mod 131072): B = 1188473630482 (mod 1236950581248), clock 37, endpoint 372237212 + 387420489 z. -/
def route487 : Chain :=
  ⟨⟨1188473630482, 1236950581248⟩, 37, [], 37⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1188473630482 1236950581248 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 126217 (mod 131072): B = 1191134916370 (mod 1236950581248), clock 37, endpoint 1119212228 + 1162261467 z. -/
def route488 : Chain :=
  ⟨⟨1191134916370, 1236950581248⟩, 37, [], 37⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1191134916370 1236950581248 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 126404 (mod 131072): B = 1192899669778 (mod 1236950581248), clock 37, endpoint 10087833800 + 10460353203 z. -/
def route489 : Chain :=
  ⟨⟨1192899669778, 1236950581248⟩, 37, [], 37⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1192899669778 1236950581248 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 126625 (mod 131072): B = 1194985287442 (mod 1236950581248), clock 37, endpoint 10105470962 + 10460353203 z. -/
def route490 : Chain :=
  ⟨⟨1194985287442, 1236950581248⟩, 37, [], 37⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1194985287442 1236950581248 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 126903 (mod 131072): B = 1197608824594 (mod 1236950581248), clock 37, endpoint 3375885692 + 3486784401 z. -/
def route491 : Chain :=
  ⟨⟨1197608824594, 1236950581248⟩, 37, [], 37⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1197608824594 1236950581248 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 126906 (mod 131072): B = 1197637136146 (mod 1236950581248), clock 37, endpoint 1125321833 + 1162261467 z. -/
def route492 : Chain :=
  ⟨⟨1197637136146, 1236950581248⟩, 37, [], 37⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1197637136146 1236950581248 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 127090 (mod 131072): B = 1199373578002 (mod 1236950581248), clock 37, endpoint 91283227445 + 94143178827 z. -/
def route493 : Chain :=
  ⟨⟨1199373578002, 1236950581248⟩, 37, [], 37⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1199373578002 1236950581248 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 127241 (mod 131072): B = 1200798592786 (mod 1236950581248), clock 37, endpoint 3384877187 + 3486784401 z. -/
def route494 : Chain :=
  ⟨⟨1200798592786, 1236950581248⟩, 37, [], 37⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1200798592786 1236950581248 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 127266 (mod 131072): B = 1201034522386 (mod 1236950581248), clock 37, endpoint 10156626713 + 10460353203 z. -/
def route495 : Chain :=
  ⟨⟨1201034522386, 1236950581248⟩, 37, [], 37⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1201034522386 1236950581248 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 127327 (mod 131072): B = 1201610190610 (mod 1236950581248), clock 37, endpoint 1129054988 + 1162261467 z. -/
def route496 : Chain :=
  ⟨⟨1201610190610, 1236950581248⟩, 37, [], 37⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1201610190610 1236950581248 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 128591 (mod 131072): B = 1213538791186 (mod 1236950581248), clock 37, endpoint 3420789959 + 3486784401 z. -/
def route497 : Chain :=
  ⟨⟨1213538791186, 1236950581248⟩, 37, [], 37⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1213538791186 1236950581248 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 129058 (mod 131072): B = 1217945956114 (mod 1236950581248), clock 37, endpoint 3433213118 + 3486784401 z. -/
def route498 : Chain :=
  ⟨⟨1217945956114, 1236950581248⟩, 37, [], 37⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1217945956114 1236950581248 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 129222 (mod 131072): B = 1219493654290 (mod 1236950581248), clock 37, endpoint 10312727564 + 10460353203 z. -/
def route499 : Chain :=
  ⟨⟨1219493654290, 1236950581248⟩, 37, [], 37⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1219493654290 1236950581248 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 129636 (mod 131072): B = 1223400648466 (mod 1236950581248), clock 37, endpoint 3448589105 + 3486784401 z. -/
def route500 : Chain :=
  ⟨⟨1223400648466, 1236950581248⟩, 37, [], 37⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1223400648466 1236950581248 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 129949 (mod 131072): B = 1226354487058 (mod 1236950581248), clock 37, endpoint 1152305183 + 1162261467 z. -/
def route501 : Chain :=
  ⟨⟨1226354487058, 1236950581248⟩, 37, [], 37⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1226354487058 1236950581248 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 130527 (mod 131072): B = 1231809179410 (mod 1236950581248), clock 37, endpoint 1157430512 + 1162261467 z. -/
def route502 : Chain :=
  ⟨⟨1231809179410, 1236950581248⟩, 37, [], 37⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1231809179410 1236950581248 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 130638 (mod 131072): B = 1232856706834 (mod 1236950581248), clock 37, endpoint 1158414788 + 1162261467 z. -/
def route503 : Chain :=
  ⟨⟨1232856706834, 1236950581248⟩, 37, [], 37⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1232856706834 1236950581248 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 130896 (mod 131072): B = 1235291500306 (mod 1236950581248), clock 37, endpoint 10446323078 + 10460353203 z. -/
def route504 : Chain :=
  ⟨⟨1235291500306, 1236950581248⟩, 37, [], 37⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1235291500306 1236950581248 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 130973 (mod 131072): B = 1236018163474 (mod 1236950581248), clock 37, endpoint 3484156052 + 3486784401 z. -/
def route505 : Chain :=
  ⟨⟨1236018163474, 1236950581248⟩, 37, [], 37⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1236018163474 1236950581248 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 131055 (mod 131072): B = 1236792012562 (mod 1236950581248), clock 37, endpoint 1162112474 + 1162261467 z. -/
def route506 : Chain :=
  ⟨⟨1236792012562, 1236950581248⟩, 37, [], 37⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1236792012562 1236950581248 :=
  path (face J) hinv route506 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow14Depth17
