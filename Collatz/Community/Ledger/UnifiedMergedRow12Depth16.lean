import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,12) depth 16: 429 merged classes

Row (2,12) is `B = 683794 + 2359296 n` (mali's V J map n-70e7a5cbda).
Depth <= 15 merged classes were formalized separately
(UnifiedMergedRow12Depth15 and earlier batches); these are the
minimal equal-clock merged classes at depth 16, excluding largest
subclasses:
n = 222, 337, 551, 823, 951, 994, 1302, 1324, 1683, 1825, 1993, 2087, 2814, 2927, 3030, 3036, 3143, 3303, 3353, 3369, 3436, 3466, 3529, 3601, 3812, 3926, 4113, 4202, 4264, 4576, 4680, 4726, 4754, 4896, 5089, 5518, 5566, 5627, 5734, 5792, 5820, 6666, 6955, 7055, 7242, 7384, 7419, 7497, 7503, 7578, 7601, 7910, 8241, 8257, 8412, 8486, 8634, 8708, 8737, 8766, 8788, 8808, 8865, 8873, 9178, 9184, 9466, 10201, 10260, 10494, 10993, 11116, 11164, 11377, 11390, 11876, 12040, 12520, 12551, 12554, 12642, 12856, 12970, 13066, 13095, 13434, 13777, 13798, 13841, 13975, 14043, 14345, 14364, 14414, 14584, 14662, 14879, 14967, 14970, 15130, 15416, 15643, 15705, 15721, 15906, 16092, 16280, 16366, 16374, 16530, 16648, 16833, 16988, 17153, 17527, 17742, 17818, 18457, 18702, 18951, 19018, 19393, 19608, 19638, 19943, 20012, 20017, 20182, 20262, 20446, 20568, 20810, 20842, 20974, 21319, 21350, 21595, 21964, 22330, 22418, 22434, 22585, 22670, 22794, 22817, 23340, 23370, 23386, 23970, 24038, 24096, 24283, 24297, 24300, 24327, 24536, 24705, 24919, 25082, 25194, 25211, 25319, 25422, 25428, 25673, 25696, 25828, 26044, 26103, 26150, 26166, 26283, 26318, 26572, 26846, 26857, 26970, 27288, 27294, 27393, 27407, 27481, 27646, 27702, 28071, 28184, 28230, 28268, 28712, 28842, 29474, 29766, 29768, 29851, 29895, 30170, 30304, 30404, 30520, 30614, 30649, 30746, 30804, 30926, 31010, 31020, 31200, 31208, 31271, 31916, 32056, 32444, 32658, 32786, 32792, 32892, 32999, 33160, 33206, 33244, 33338, 33435, 33508, 33895, 34171, 34249, 34282, 34536, 34695, 34742, 34978, 35703, 36058, 36118, 36390, 36518, 36524, 36570, 36635, 36689, 37211, 37250, 37281, 37288, 37560, 37569, 37654, 37711, 37768, 37879, 38078, 38164, 38257, 38455, 38484, 38664, 38710, 38788, 38842, 38870, 39380, 40120, 40145, 40224, 40321, 40657, 40736, 40990, 41194, 41198, 41265, 41358, 41359, 41537, 41713, 42208, 42216, 42522, 42523, 42772, 42939, 42986, 43035, 43073, 43112, 43224, 43315, 43582, 43676, 43767, 44201, 44314, 44386, 44553, 44601, 44631, 45033, 45118, 45156, 45457, 45690, 45967, 46298, 46334, 46343, 46588, 46692, 46796, 46874, 46956, 47598, 47720, 48118, 48497, 48662, 48987, 49001, 49024, 49177, 49180, 49422, 49542, 49607, 49610, 49672, 49912, 50097, 50116, 50151, 50231, 50528, 50534, 50537, 50716, 50779, 50786, 50811, 50897, 51210, 51288, 51319, 51473, 51932, 51979, 51998, 52097, 52281, 52763, 53094, 53154, 53185, 53196, 53339, 53800, 53889, 53961, 54007, 54266, 54518, 54609, 55020, 55163, 55510, 55636, 56119, 56126, 56135, 56162, 56449, 56465, 56826, 56886, 56928, 56964, 57162, 57483, 57502, 57550, 57561, 57596, 57671, 57897, 57992, 57998, 58199, 58273, 58811, 58849, 59185, 59416, 59735, 59850, 59864, 59894, 60486, 60489, 60583, 60649, 60778, 60856, 60886, 61240, 61262, 61425, 61670, 61724, 61730, 62025, 62468, 62974, 63100, 63128, 63148, 63175, 63374, 63596, 63638, 63929, 64161, 64251, 64392, 64673, 64711, 64788, 65220, 65240, 65418, 65462, 65465 (mod 65536).
Arms `B` and `9B-1` meet at equal clock 34, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 429/65536 of row parameter,
pairwise disjoint, disjoint from depth <= 15 classes and from
mali's largest paid row-12 class `n = 5 (mod 8)` (further
depth-16 minimal classes excluded as largest subclasses are listed
in the note). Ternary overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow12Depth16
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 222 (mod 65536): B = 524447506 (mod 154618822656), clock 34, endpoint 1314083 + 387420489 z. -/
def route0 : Chain :=
  ⟨⟨524447506, 154618822656⟩, 34, [], 34⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 524447506 154618822656 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 337 (mod 65536): B = 795766546 (mod 154618822656), clock 34, endpoint 53835617 + 10460353203 z. -/
def route1 : Chain :=
  ⟨⟨795766546, 154618822656⟩, 34, [], 34⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 795766546 154618822656 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 551 (mod 65536): B = 1300655890 (mod 154618822656), clock 34, endpoint 9776963 + 1162261467 z. -/
def route2 : Chain :=
  ⟨⟨1300655890, 154618822656⟩, 34, [], 34⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1300655890 154618822656 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 823 (mod 65536): B = 1942384402 (mod 154618822656), clock 34, endpoint 14600801 + 1162261467 z. -/
def route3 : Chain :=
  ⟨⟨1942384402, 154618822656⟩, 34, [], 34⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1942384402 154618822656 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 951 (mod 65536): B = 2244374290 (mod 154618822656), clock 34, endpoint 50612528 + 3486784401 z. -/
def route4 : Chain :=
  ⟨⟨2244374290, 154618822656⟩, 34, [], 34⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2244374290 154618822656 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 994 (mod 65536): B = 2345824018 (mod 154618822656), clock 34, endpoint 5877812 + 387420489 z. -/
def route5 : Chain :=
  ⟨⟨2345824018, 154618822656⟩, 34, [], 34⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2345824018 154618822656 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1302 (mod 65536): B = 3072487186 (mod 154618822656), clock 34, endpoint 7698575 + 387420489 z. -/
def route6 : Chain :=
  ⟨⟨3072487186, 154618822656⟩, 34, [], 34⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3072487186 154618822656 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1324 (mod 65536): B = 3124391698 (mod 154618822656), clock 34, endpoint 23485889 + 1162261467 z. -/
def route7 : Chain :=
  ⟨⟨3124391698, 154618822656⟩, 34, [], 34⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3124391698 154618822656 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1683 (mod 65536): B = 3971378962 (mod 154618822656), clock 34, endpoint 3316961 + 129140163 z. -/
def route8 : Chain :=
  ⟨⟨3971378962, 154618822656⟩, 34, [], 34⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3971378962 154618822656 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1825 (mod 65536): B = 4306398994 (mod 154618822656), clock 34, endpoint 97112918 + 3486784401 z. -/
def route9 : Chain :=
  ⟨⟨4306398994, 154618822656⟩, 34, [], 34⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4306398994 154618822656 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 1993 (mod 65536): B = 4702760722 (mod 154618822656), clock 34, endpoint 11783468 + 387420489 z. -/
def route10 : Chain :=
  ⟨⟨4702760722, 154618822656⟩, 34, [], 34⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4702760722 154618822656 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 2087 (mod 65536): B = 4924534546 (mod 154618822656), clock 34, endpoint 111052397 + 3486784401 z. -/
def route11 : Chain :=
  ⟨⟨4924534546, 154618822656⟩, 34, [], 34⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4924534546 154618822656 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 2814 (mod 65536): B = 6639742738 (mod 154618822656), clock 34, endpoint 5545622 + 129140163 z. -/
def route12 : Chain :=
  ⟨⟨6639742738, 154618822656⟩, 34, [], 34⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6639742738 154618822656 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 2927 (mod 65536): B = 6906343186 (mod 154618822656), clock 34, endpoint 5768291 + 129140163 z. -/
def route13 : Chain :=
  ⟨⟨6906343186, 154618822656⟩, 34, [], 34⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6906343186 154618822656 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 3030 (mod 65536): B = 7149350674 (mod 154618822656), clock 34, endpoint 17913764 + 387420489 z. -/
def route14 : Chain :=
  ⟨⟨7149350674, 154618822656⟩, 34, [], 34⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7149350674 154618822656 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 3036 (mod 65536): B = 7163506450 (mod 154618822656), clock 34, endpoint 17949233 + 387420489 z. -/
def route15 : Chain :=
  ⟨⟨7163506450, 154618822656⟩, 34, [], 34⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7163506450 154618822656 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 3143 (mod 65536): B = 7415951122 (mod 154618822656), clock 34, endpoint 18581771 + 387420489 z. -/
def route16 : Chain :=
  ⟨⟨7415951122, 154618822656⟩, 34, [], 34⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7415951122 154618822656 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 3303 (mod 65536): B = 7793438482 (mod 154618822656), clock 34, endpoint 58582865 + 1162261467 z. -/
def route17 : Chain :=
  ⟨⟨7793438482, 154618822656⟩, 34, [], 34⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7793438482 154618822656 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 3353 (mod 65536): B = 7911403282 (mod 154618822656), clock 34, endpoint 59469599 + 1162261467 z. -/
def route18 : Chain :=
  ⟨⟨7911403282, 154618822656⟩, 34, [], 34⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7911403282 154618822656 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 3369 (mod 65536): B = 7949152018 (mod 154618822656), clock 34, endpoint 19917785 + 387420489 z. -/
def route19 : Chain :=
  ⟨⟨7949152018, 154618822656⟩, 34, [], 34⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7949152018 154618822656 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 3436 (mod 65536): B = 8107224850 (mod 154618822656), clock 34, endpoint 6771287 + 129140163 z. -/
def route20 : Chain :=
  ⟨⟨8107224850, 154618822656⟩, 34, [], 34⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8107224850 154618822656 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 3466 (mod 65536): B = 8178003730 (mod 154618822656), clock 34, endpoint 61473620 + 1162261467 z. -/
def route21 : Chain :=
  ⟨⟨8178003730, 154618822656⟩, 34, [], 34⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8178003730 154618822656 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 3529 (mod 65536): B = 8326639378 (mod 154618822656), clock 34, endpoint 62590907 + 1162261467 z. -/
def route22 : Chain :=
  ⟨⟨8326639378, 154618822656⟩, 34, [], 34⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8326639378 154618822656 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 3601 (mod 65536): B = 8496508690 (mod 154618822656), clock 34, endpoint 191603414 + 3486784401 z. -/
def route23 : Chain :=
  ⟨⟨8496508690, 154618822656⟩, 34, [], 34⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8496508690 154618822656 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 3812 (mod 65536): B = 8994320146 (mod 154618822656), clock 34, endpoint 67609829 + 1162261467 z. -/
def route24 : Chain :=
  ⟨⟨8994320146, 154618822656⟩, 34, [], 34⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8994320146 154618822656 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 3926 (mod 65536): B = 9263279890 (mod 154618822656), clock 34, endpoint 7736843 + 129140163 z. -/
def route25 : Chain :=
  ⟨⟨9263279890, 154618822656⟩, 34, [], 34⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9263279890 154618822656 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 4113 (mod 65536): B = 9704468242 (mod 154618822656), clock 34, endpoint 656531750 + 10460353203 z. -/
def route26 : Chain :=
  ⟨⟨9704468242, 154618822656⟩, 34, [], 34⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9704468242 154618822656 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 4202 (mod 65536): B = 9914445586 (mod 154618822656), clock 34, endpoint 223579082 + 3486784401 z. -/
def route27 : Chain :=
  ⟨⟨9914445586, 154618822656⟩, 34, [], 34⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9914445586 154618822656 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 4264 (mod 65536): B = 10060721938 (mod 154618822656), clock 34, endpoint 680633219 + 10460353203 z. -/
def route28 : Chain :=
  ⟨⟨10060721938, 154618822656⟩, 34, [], 34⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10060721938 154618822656 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 4576 (mod 65536): B = 10796822290 (mod 154618822656), clock 34, endpoint 27053048 + 387420489 z. -/
def route29 : Chain :=
  ⟨⟨10796822290, 154618822656⟩, 34, [], 34⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10796822290 154618822656 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 4680 (mod 65536): B = 11042189074 (mod 154618822656), clock 34, endpoint 9222617 + 129140163 z. -/
def route30 : Chain :=
  ⟨⟨11042189074, 154618822656⟩, 34, [], 34⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11042189074 154618822656 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 4726 (mod 65536): B = 11150716690 (mod 154618822656), clock 34, endpoint 27939782 + 387420489 z. -/
def route31 : Chain :=
  ⟨⟨11150716690, 154618822656⟩, 34, [], 34⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11150716690 154618822656 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 4754 (mod 65536): B = 11216776978 (mod 154618822656), clock 34, endpoint 84315917 + 1162261467 z. -/
def route32 : Chain :=
  ⟨⟨11216776978, 154618822656⟩, 34, [], 34⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11216776978 154618822656 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 4896 (mod 65536): B = 11551797010 (mod 154618822656), clock 34, endpoint 28944749 + 387420489 z. -/
def route33 : Chain :=
  ⟨⟨11551797010, 154618822656⟩, 34, [], 34⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11551797010 154618822656 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 5089 (mod 65536): B = 12007141138 (mod 154618822656), clock 34, endpoint 90257042 + 1162261467 z. -/
def route34 : Chain :=
  ⟨⟨12007141138, 154618822656⟩, 34, [], 34⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12007141138 154618822656 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 5518 (mod 65536): B = 13019279122 (mod 154618822656), clock 34, endpoint 32621744 + 387420489 z. -/
def route35 : Chain :=
  ⟨⟨13019279122, 154618822656⟩, 34, [], 34⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13019279122 154618822656 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 5566 (mod 65536): B = 13132525330 (mod 154618822656), clock 34, endpoint 10968500 + 129140163 z. -/
def route36 : Chain :=
  ⟨⟨13132525330, 154618822656⟩, 34, [], 34⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13132525330 154618822656 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 5627 (mod 65536): B = 13276442386 (mod 154618822656), clock 34, endpoint 299394935 + 3486784401 z. -/
def route37 : Chain :=
  ⟨⟨13276442386, 154618822656⟩, 34, [], 34⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13276442386 154618822656 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 5734 (mod 65536): B = 13528887058 (mod 154618822656), clock 34, endpoint 915263327 + 10460353203 z. -/
def route38 : Chain :=
  ⟨⟨13528887058, 154618822656⟩, 34, [], 34⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13528887058 154618822656 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 5792 (mod 65536): B = 13665726226 (mod 154618822656), clock 34, endpoint 11413838 + 129140163 z. -/
def route39 : Chain :=
  ⟨⟨13665726226, 154618822656⟩, 34, [], 34⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13665726226 154618822656 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 5820 (mod 65536): B = 13731786514 (mod 154618822656), clock 34, endpoint 34407038 + 387420489 z. -/
def route40 : Chain :=
  ⟨⟨13731786514, 154618822656⟩, 34, [], 34⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13731786514 154618822656 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 6666 (mod 65536): B = 15727750930 (mod 154618822656), clock 34, endpoint 118224668 + 1162261467 z. -/
def route41 : Chain :=
  ⟨⟨15727750930, 154618822656⟩, 34, [], 34⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15727750930 154618822656 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 6955 (mod 65536): B = 16409587474 (mod 154618822656), clock 34, endpoint 123349997 + 1162261467 z. -/
def route42 : Chain :=
  ⟨⟨16409587474, 154618822656⟩, 34, [], 34⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16409587474 154618822656 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 7055 (mod 65536): B = 16645517074 (mod 154618822656), clock 34, endpoint 13902608 + 129140163 z. -/
def route43 : Chain :=
  ⟨⟨16645517074, 154618822656⟩, 34, [], 34⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16645517074 154618822656 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 7242 (mod 65536): B = 17086705426 (mod 154618822656), clock 34, endpoint 128439857 + 1162261467 z. -/
def route44 : Chain :=
  ⟨⟨17086705426, 154618822656⟩, 34, [], 34⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17086705426 154618822656 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 7384 (mod 65536): B = 17421725458 (mod 154618822656), clock 34, endpoint 43652729 + 387420489 z. -/
def route45 : Chain :=
  ⟨⟨17421725458, 154618822656⟩, 34, [], 34⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17421725458 154618822656 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 7419 (mod 65536): B = 17504300818 (mod 154618822656), clock 34, endpoint 394736696 + 3486784401 z. -/
def route46 : Chain :=
  ⟨⟨17504300818, 154618822656⟩, 34, [], 34⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17504300818 154618822656 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 7497 (mod 65536): B = 17688325906 (mod 154618822656), clock 34, endpoint 44320736 + 387420489 z. -/
def route47 : Chain :=
  ⟨⟨17688325906, 154618822656⟩, 34, [], 34⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17688325906 154618822656 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 7503 (mod 65536): B = 17702481682 (mod 154618822656), clock 34, endpoint 44356205 + 387420489 z. -/
def route48 : Chain :=
  ⟨⟨17702481682, 154618822656⟩, 34, [], 34⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17702481682 154618822656 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 7578 (mod 65536): B = 17879428882 (mod 154618822656), clock 34, endpoint 403196150 + 3486784401 z. -/
def route49 : Chain :=
  ⟨⟨17879428882, 154618822656⟩, 34, [], 34⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17879428882 154618822656 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 7601 (mod 65536): B = 17933692690 (mod 154618822656), clock 34, endpoint 404419844 + 3486784401 z. -/
def route50 : Chain :=
  ⟨⟨17933692690, 154618822656⟩, 34, [], 34⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17933692690 154618822656 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 7910 (mod 65536): B = 18662715154 (mod 154618822656), clock 34, endpoint 140286638 + 1162261467 z. -/
def route51 : Chain :=
  ⟨⟨18662715154, 154618822656⟩, 34, [], 34⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18662715154 154618822656 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 8241 (mod 65536): B = 19443642130 (mod 154618822656), clock 34, endpoint 146156825 + 1162261467 z. -/
def route52 : Chain :=
  ⟨⟨19443642130, 154618822656⟩, 34, [], 34⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19443642130 154618822656 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 8257 (mod 65536): B = 19481390866 (mod 154618822656), clock 34, endpoint 48813527 + 387420489 z. -/
def route53 : Chain :=
  ⟨⟨19481390866, 154618822656⟩, 34, [], 34⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19481390866 154618822656 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 8412 (mod 65536): B = 19847081746 (mod 154618822656), clock 34, endpoint 16576607 + 129140163 z. -/
def route54 : Chain :=
  ⟨⟨19847081746, 154618822656⟩, 34, [], 34⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19847081746 154618822656 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 8486 (mod 65536): B = 20021669650 (mod 154618822656), clock 34, endpoint 150501827 + 1162261467 z. -/
def route55 : Chain :=
  ⟨⟨20021669650, 154618822656⟩, 34, [], 34⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20021669650 154618822656 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 8634 (mod 65536): B = 20370845458 (mod 154618822656), clock 34, endpoint 51042188 + 387420489 z. -/
def route56 : Chain :=
  ⟨⟨20370845458, 154618822656⟩, 34, [], 34⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20370845458 154618822656 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 8708 (mod 65536): B = 20545433362 (mod 154618822656), clock 34, endpoint 154438931 + 1162261467 z. -/
def route57 : Chain :=
  ⟨⟨20545433362, 154618822656⟩, 34, [], 34⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20545433362 154618822656 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 8737 (mod 65536): B = 20613852946 (mod 154618822656), clock 34, endpoint 464859710 + 3486784401 z. -/
def route58 : Chain :=
  ⟨⟨20613852946, 154618822656⟩, 34, [], 34⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20613852946 154618822656 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 8766 (mod 65536): B = 20682272530 (mod 154618822656), clock 34, endpoint 51822515 + 387420489 z. -/
def route59 : Chain :=
  ⟨⟨20682272530, 154618822656⟩, 34, [], 34⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20682272530 154618822656 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 8788 (mod 65536): B = 20734177042 (mod 154618822656), clock 34, endpoint 155857709 + 1162261467 z. -/
def route60 : Chain :=
  ⟨⟨20734177042, 154618822656⟩, 34, [], 34⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20734177042 154618822656 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 8808 (mod 65536): B = 20781362962 (mod 154618822656), clock 34, endpoint 17356934 + 129140163 z. -/
def route61 : Chain :=
  ⟨⟨20781362962, 154618822656⟩, 34, [], 34⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20781362962 154618822656 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 8865 (mod 65536): B = 20915842834 (mod 154618822656), clock 34, endpoint 157223279 + 1162261467 z. -/
def route62 : Chain :=
  ⟨⟨20915842834, 154618822656⟩, 34, [], 34⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20915842834 154618822656 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 8873 (mod 65536): B = 20934717202 (mod 154618822656), clock 34, endpoint 52455053 + 387420489 z. -/
def route63 : Chain :=
  ⟨⟨20934717202, 154618822656⟩, 34, [], 34⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20934717202 154618822656 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 9178 (mod 65536): B = 21654302482 (mod 154618822656), clock 34, endpoint 488322722 + 3486784401 z. -/
def route64 : Chain :=
  ⟨⟨21654302482, 154618822656⟩, 34, [], 34⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21654302482 154618822656 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 9184 (mod 65536): B = 21668458258 (mod 154618822656), clock 34, endpoint 162880652 + 1162261467 z. -/
def route65 : Chain :=
  ⟨⟨21668458258, 154618822656⟩, 34, [], 34⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21668458258 154618822656 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 9466 (mod 65536): B = 22333779730 (mod 154618822656), clock 34, endpoint 1510936517 + 10460353203 z. -/
def route66 : Chain :=
  ⟨⟨22333779730, 154618822656⟩, 34, [], 34⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22333779730 154618822656 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 10201 (mod 65536): B = 24067862290 (mod 154618822656), clock 34, endpoint 14654264141 + 94143178827 z. -/
def route67 : Chain :=
  ⟨⟨24067862290, 154618822656⟩, 34, [], 34⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24067862290 154618822656 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 10260 (mod 65536): B = 24207060754 (mod 154618822656), clock 34, endpoint 20218133 + 129140163 z. -/
def route68 : Chain :=
  ⟨⟨24207060754, 154618822656⟩, 34, [], 34⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24207060754 154618822656 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 10494 (mod 65536): B = 24759136018 (mod 154618822656), clock 34, endpoint 62037704 + 387420489 z. -/
def route69 : Chain :=
  ⟨⟨24759136018, 154618822656⟩, 34, [], 34⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24759136018 154618822656 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 10993 (mod 65536): B = 25936424722 (mod 154618822656), clock 34, endpoint 194962727 + 1162261467 z. -/
def route70 : Chain :=
  ⟨⟨25936424722, 154618822656⟩, 34, [], 34⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25936424722 154618822656 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 11116 (mod 65536): B = 26226618130 (mod 154618822656), clock 34, endpoint 65714699 + 387420489 z. -/
def route71 : Chain :=
  ⟨⟨26226618130, 154618822656⟩, 34, [], 34⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26226618130 154618822656 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 11164 (mod 65536): B = 26339864338 (mod 154618822656), clock 34, endpoint 21999485 + 129140163 z. -/
def route72 : Chain :=
  ⟨⟨26339864338, 154618822656⟩, 34, [], 34⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26339864338 154618822656 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 11377 (mod 65536): B = 26842394386 (mod 154618822656), clock 34, endpoint 605318555 + 3486784401 z. -/
def route73 : Chain :=
  ⟨⟨26842394386, 154618822656⟩, 34, [], 34⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26842394386 154618822656 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 11390 (mod 65536): B = 26873065234 (mod 154618822656), clock 34, endpoint 22444823 + 129140163 z. -/
def route74 : Chain :=
  ⟨⟨26873065234, 154618822656⟩, 34, [], 34⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26873065234 154618822656 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 11876 (mod 65536): B = 28019683090 (mod 154618822656), clock 34, endpoint 70207490 + 387420489 z. -/
def route75 : Chain :=
  ⟨⟨28019683090, 154618822656⟩, 34, [], 34⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28019683090 154618822656 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 12040 (mod 65536): B = 28406607634 (mod 154618822656), clock 34, endpoint 71176988 + 387420489 z. -/
def route76 : Chain :=
  ⟨⟨28406607634, 154618822656⟩, 34, [], 34⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28406607634 154618822656 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 12520 (mod 65536): B = 29539069714 (mod 154618822656), clock 34, endpoint 222043619 + 1162261467 z. -/
def route77 : Chain :=
  ⟨⟨29539069714, 154618822656⟩, 34, [], 34⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29539069714 154618822656 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 12551 (mod 65536): B = 29612207890 (mod 154618822656), clock 34, endpoint 222593393 + 1162261467 z. -/
def route78 : Chain :=
  ⟨⟨29612207890, 154618822656⟩, 34, [], 34⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29612207890 154618822656 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 12554 (mod 65536): B = 29619285778 (mod 154618822656), clock 34, endpoint 667939790 + 3486784401 z. -/
def route79 : Chain :=
  ⟨⟨29619285778, 154618822656⟩, 34, [], 34⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29619285778 154618822656 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 12642 (mod 65536): B = 29826903826 (mod 154618822656), clock 34, endpoint 672621752 + 3486784401 z. -/
def route80 : Chain :=
  ⟨⟨29826903826, 154618822656⟩, 34, [], 34⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29826903826 154618822656 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 12856 (mod 65536): B = 30331793170 (mod 154618822656), clock 34, endpoint 76000826 + 387420489 z. -/
def route81 : Chain :=
  ⟨⟨30331793170, 154618822656⟩, 34, [], 34⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30331793170 154618822656 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 12970 (mod 65536): B = 30600752914 (mod 154618822656), clock 34, endpoint 690072698 + 3486784401 z. -/
def route82 : Chain :=
  ⟨⟨30600752914, 154618822656⟩, 34, [], 34⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30600752914 154618822656 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 13066 (mod 65536): B = 30827245330 (mod 154618822656), clock 34, endpoint 2085540878 + 10460353203 z. -/
def route83 : Chain :=
  ⟨⟨30827245330, 154618822656⟩, 34, [], 34⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30827245330 154618822656 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 13095 (mod 65536): B = 30895664914 (mod 154618822656), clock 34, endpoint 77413691 + 387420489 z. -/
def route84 : Chain :=
  ⟨⟨30895664914, 154618822656⟩, 34, [], 34⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30895664914 154618822656 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 13434 (mod 65536): B = 31695466258 (mod 154618822656), clock 34, endpoint 79417712 + 387420489 z. -/
def route85 : Chain :=
  ⟨⟨31695466258, 154618822656⟩, 34, [], 34⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31695466258 154618822656 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 13777 (mod 65536): B = 32504704786 (mod 154618822656), clock 34, endpoint 733008413 + 3486784401 z. -/
def route86 : Chain :=
  ⟨⟨32504704786, 154618822656⟩, 34, [], 34⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32504704786 154618822656 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 13798 (mod 65536): B = 32554250002 (mod 154618822656), clock 34, endpoint 734125700 + 3486784401 z. -/
def route87 : Chain :=
  ⟨⟨32554250002, 154618822656⟩, 34, [], 34⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32554250002 154618822656 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 13841 (mod 65536): B = 32655699730 (mod 154618822656), clock 34, endpoint 245471159 + 1162261467 z. -/
def route88 : Chain :=
  ⟨⟨32655699730, 154618822656⟩, 34, [], 34⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32655699730 154618822656 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 13975 (mod 65536): B = 32971845394 (mod 154618822656), clock 34, endpoint 247847609 + 1162261467 z. -/
def route89 : Chain :=
  ⟨⟨32971845394, 154618822656⟩, 34, [], 34⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32971845394 154618822656 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 14043 (mod 65536): B = 33132277522 (mod 154618822656), clock 34, endpoint 747160706 + 3486784401 z. -/
def route90 : Chain :=
  ⟨⟨33132277522, 154618822656⟩, 34, [], 34⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33132277522 154618822656 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 14345 (mod 65536): B = 33844784914 (mod 154618822656), clock 34, endpoint 84803150 + 387420489 z. -/
def route91 : Chain :=
  ⟨⟨33844784914, 154618822656⟩, 34, [], 34⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33844784914 154618822656 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 14364 (mod 65536): B = 33889611538 (mod 154618822656), clock 34, endpoint 84915470 + 387420489 z. -/
def route92 : Chain :=
  ⟨⟨33889611538, 154618822656⟩, 34, [], 34⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33889611538 154618822656 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 14414 (mod 65536): B = 34007576338 (mod 154618822656), clock 34, endpoint 766899434 + 3486784401 z. -/
def route93 : Chain :=
  ⟨⟨34007576338, 154618822656⟩, 34, [], 34⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34007576338 154618822656 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 14584 (mod 65536): B = 34408656658 (mod 154618822656), clock 34, endpoint 86216015 + 387420489 z. -/
def route94 : Chain :=
  ⟨⟨34408656658, 154618822656⟩, 34, [], 34⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34408656658 154618822656 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 14662 (mod 65536): B = 34592681746 (mod 154618822656), clock 34, endpoint 260031350 + 1162261467 z. -/
def route95 : Chain :=
  ⟨⟨34592681746, 154618822656⟩, 34, [], 34⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34592681746 154618822656 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 14879 (mod 65536): B = 35104648978 (mod 154618822656), clock 34, endpoint 87959927 + 387420489 z. -/
def route96 : Chain :=
  ⟨⟨35104648978, 154618822656⟩, 34, [], 34⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35104648978 154618822656 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 14967 (mod 65536): B = 35312267026 (mod 154618822656), clock 34, endpoint 88480145 + 387420489 z. -/
def route97 : Chain :=
  ⟨⟨35312267026, 154618822656⟩, 34, [], 34⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35312267026 154618822656 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 14970 (mod 65536): B = 35319344914 (mod 154618822656), clock 34, endpoint 265493639 + 1162261467 z. -/
def route98 : Chain :=
  ⟨⟨35319344914, 154618822656⟩, 34, [], 34⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35319344914 154618822656 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 15130 (mod 65536): B = 35696832274 (mod 154618822656), clock 34, endpoint 804993572 + 3486784401 z. -/
def route99 : Chain :=
  ⟨⟨35696832274, 154618822656⟩, 34, [], 34⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35696832274 154618822656 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 15416 (mod 65536): B = 36371590930 (mod 154618822656), clock 34, endpoint 273403316 + 1162261467 z. -/
def route100 : Chain :=
  ⟨⟨36371590930, 154618822656⟩, 34, [], 34⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36371590930 154618822656 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 15643 (mod 65536): B = 36907151122 (mod 154618822656), clock 34, endpoint 832287278 + 3486784401 z. -/
def route101 : Chain :=
  ⟨⟨36907151122, 154618822656⟩, 34, [], 34⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36907151122 154618822656 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 15705 (mod 65536): B = 37053427474 (mod 154618822656), clock 34, endpoint 278528645 + 1162261467 z. -/
def route102 : Chain :=
  ⟨⟨37053427474, 154618822656⟩, 34, [], 34⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37053427474 154618822656 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 15721 (mod 65536): B = 37091176210 (mod 154618822656), clock 34, endpoint 92937467 + 387420489 z. -/
def route103 : Chain :=
  ⟨⟨37091176210, 154618822656⟩, 34, [], 34⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37091176210 154618822656 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 15906 (mod 65536): B = 37527645970 (mod 154618822656), clock 34, endpoint 282093320 + 1162261467 z. -/
def route104 : Chain :=
  ⟨⟨37527645970, 154618822656⟩, 34, [], 34⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37527645970 154618822656 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 16092 (mod 65536): B = 37966475026 (mod 154618822656), clock 34, endpoint 95130659 + 387420489 z. -/
def route105 : Chain :=
  ⟨⟨37966475026, 154618822656⟩, 34, [], 34⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37966475026 154618822656 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 16280 (mod 65536): B = 38410022674 (mod 154618822656), clock 34, endpoint 866178299 + 3486784401 z. -/
def route106 : Chain :=
  ⟨⟨38410022674, 154618822656⟩, 34, [], 34⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38410022674 154618822656 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 16366 (mod 65536): B = 38612922130 (mod 154618822656), clock 34, endpoint 32250143 + 129140163 z. -/
def route107 : Chain :=
  ⟨⟨38612922130, 154618822656⟩, 34, [], 34⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38612922130 154618822656 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 16374 (mod 65536): B = 38631796498 (mod 154618822656), clock 34, endpoint 871179482 + 3486784401 z. -/
def route108 : Chain :=
  ⟨⟨38631796498, 154618822656⟩, 34, [], 34⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38631796498 154618822656 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 16530 (mod 65536): B = 38999846674 (mod 154618822656), clock 34, endpoint 293159774 + 1162261467 z. -/
def route109 : Chain :=
  ⟨⟨38999846674, 154618822656⟩, 34, [], 34⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38999846674 154618822656 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 16648 (mod 65536): B = 39278243602 (mod 154618822656), clock 34, endpoint 295252472 + 1162261467 z. -/
def route110 : Chain :=
  ⟨⟨39278243602, 154618822656⟩, 34, [], 34⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39278243602 154618822656 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 16833 (mod 65536): B = 39714713362 (mod 154618822656), clock 34, endpoint 99511130 + 387420489 z. -/
def route111 : Chain :=
  ⟨⟨39714713362, 154618822656⟩, 34, [], 34⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39714713362 154618822656 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 16988 (mod 65536): B = 40080404242 (mod 154618822656), clock 34, endpoint 33475808 + 129140163 z. -/
def route112 : Chain :=
  ⟨⟨40080404242, 154618822656⟩, 34, [], 34⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40080404242 154618822656 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 17153 (mod 65536): B = 40469688082 (mod 154618822656), clock 34, endpoint 912625481 + 3486784401 z. -/
def route113 : Chain :=
  ⟨⟨40469688082, 154618822656⟩, 34, [], 34⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40469688082 154618822656 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 17527 (mod 65536): B = 41352064786 (mod 154618822656), clock 34, endpoint 310841273 + 1162261467 z. -/
def route114 : Chain :=
  ⟨⟨41352064786, 154618822656⟩, 34, [], 34⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41352064786 154618822656 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 17742 (mod 65536): B = 41859313426 (mod 154618822656), clock 34, endpoint 34961582 + 129140163 z. -/
def route115 : Chain :=
  ⟨⟨41859313426, 154618822656⟩, 34, [], 34⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41859313426 154618822656 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 17818 (mod 65536): B = 42038619922 (mod 154618822656), clock 34, endpoint 316002071 + 1162261467 z. -/
def route116 : Chain :=
  ⟨⟨42038619922, 154618822656⟩, 34, [], 34⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42038619922 154618822656 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 18457 (mod 65536): B = 43546210066 (mod 154618822656), clock 34, endpoint 327334547 + 1162261467 z. -/
def route117 : Chain :=
  ⟨⟨43546210066, 154618822656⟩, 34, [], 34⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43546210066 154618822656 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 18702 (mod 65536): B = 44124237586 (mod 154618822656), clock 34, endpoint 331679549 + 1162261467 z. -/
def route118 : Chain :=
  ⟨⟨44124237586, 154618822656⟩, 34, [], 34⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44124237586 154618822656 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 18951 (mod 65536): B = 44711702290 (mod 154618822656), clock 34, endpoint 336095489 + 1162261467 z. -/
def route119 : Chain :=
  ⟨⟨44711702290, 154618822656⟩, 34, [], 34⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44711702290 154618822656 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 19018 (mod 65536): B = 44869775122 (mod 154618822656), clock 34, endpoint 337283714 + 1162261467 z. -/
def route120 : Chain :=
  ⟨⟨44869775122, 154618822656⟩, 34, [], 34⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44869775122 154618822656 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 19393 (mod 65536): B = 45754511122 (mod 154618822656), clock 34, endpoint 343934228 + 1162261467 z. -/
def route121 : Chain :=
  ⟨⟨45754511122, 154618822656⟩, 34, [], 34⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45754511122 154618822656 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 19608 (mod 65536): B = 46261759762 (mod 154618822656), clock 34, endpoint 38638577 + 129140163 z. -/
def route122 : Chain :=
  ⟨⟨46261759762, 154618822656⟩, 34, [], 34⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46261759762 154618822656 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 19638 (mod 65536): B = 46332538642 (mod 154618822656), clock 34, endpoint 348279230 + 1162261467 z. -/
def route123 : Chain :=
  ⟨⟨46332538642, 154618822656⟩, 34, [], 34⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46332538642 154618822656 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 19943 (mod 65536): B = 47052123922 (mod 154618822656), clock 34, endpoint 117896105 + 387420489 z. -/
def route124 : Chain :=
  ⟨⟨47052123922, 154618822656⟩, 34, [], 34⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47052123922 154618822656 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 20012 (mod 65536): B = 47214915346 (mod 154618822656), clock 34, endpoint 1064736029 + 3486784401 z. -/
def route125 : Chain :=
  ⟨⟨47214915346, 154618822656⟩, 34, [], 34⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47214915346 154618822656 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 20017 (mod 65536): B = 47226711826 (mod 154618822656), clock 34, endpoint 355000682 + 1162261467 z. -/
def route126 : Chain :=
  ⟨⟨47226711826, 154618822656⟩, 34, [], 34⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47226711826 154618822656 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 20182 (mod 65536): B = 47615995666 (mod 154618822656), clock 34, endpoint 119308970 + 387420489 z. -/
def route127 : Chain :=
  ⟨⟨47615995666, 154618822656⟩, 34, [], 34⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47615995666 154618822656 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 20262 (mod 65536): B = 47804739346 (mod 154618822656), clock 34, endpoint 359345684 + 1162261467 z. -/
def route128 : Chain :=
  ⟨⟨47804739346, 154618822656⟩, 34, [], 34⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47804739346 154618822656 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 20446 (mod 65536): B = 48238849810 (mod 154618822656), clock 34, endpoint 120869624 + 387420489 z. -/
def route129 : Chain :=
  ⟨⟨48238849810, 154618822656⟩, 34, [], 34⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48238849810 154618822656 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 20568 (mod 65536): B = 48526683922 (mod 154618822656), clock 34, endpoint 364772504 + 1162261467 z. -/
def route130 : Chain :=
  ⟨⟨48526683922, 154618822656⟩, 34, [], 34⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48526683922 154618822656 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 20810 (mod 65536): B = 49097633554 (mod 154618822656), clock 34, endpoint 123021434 + 387420489 z. -/
def route131 : Chain :=
  ⟨⟨49097633554, 154618822656⟩, 34, [], 34⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49097633554 154618822656 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 20842 (mod 65536): B = 49173131026 (mod 154618822656), clock 34, endpoint 3326686301 + 10460353203 z. -/
def route132 : Chain :=
  ⟨⟨49173131026, 154618822656⟩, 34, [], 34⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49173131026 154618822656 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 20974 (mod 65536): B = 49484558098 (mod 154618822656), clock 34, endpoint 123990932 + 387420489 z. -/
def route133 : Chain :=
  ⟨⟨49484558098, 154618822656⟩, 34, [], 34⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49484558098 154618822656 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 21319 (mod 65536): B = 50298515218 (mod 154618822656), clock 34, endpoint 126030422 + 387420489 z. -/
def route134 : Chain :=
  ⟨⟨50298515218, 154618822656⟩, 34, [], 34⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50298515218 154618822656 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 21350 (mod 65536): B = 50371653394 (mod 154618822656), clock 34, endpoint 1135923122 + 3486784401 z. -/
def route135 : Chain :=
  ⟨⟨50371653394, 154618822656⟩, 34, [], 34⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50371653394 154618822656 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 21595 (mod 65536): B = 50949680914 (mod 154618822656), clock 34, endpoint 1148958128 + 3486784401 z. -/
def route136 : Chain :=
  ⟨⟨50949680914, 154618822656⟩, 34, [], 34⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50949680914 154618822656 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 21964 (mod 65536): B = 51820261138 (mod 154618822656), clock 34, endpoint 43281128 + 129140163 z. -/
def route137 : Chain :=
  ⟨⟨51820261138, 154618822656⟩, 34, [], 34⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51820261138 154618822656 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 22330 (mod 65536): B = 52683763474 (mod 154618822656), clock 34, endpoint 10692568316 + 31381059609 z. -/
def route138 : Chain :=
  ⟨⟨52683763474, 154618822656⟩, 34, [], 34⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52683763474 154618822656 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 22418 (mod 65536): B = 52891381522 (mod 154618822656), clock 34, endpoint 1192745108 + 3486784401 z. -/
def route139 : Chain :=
  ⟨⟨52891381522, 154618822656⟩, 34, [], 34⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52891381522 154618822656 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 22434 (mod 65536): B = 52929130258 (mod 154618822656), clock 34, endpoint 397865459 + 1162261467 z. -/
def route140 : Chain :=
  ⟨⟨52929130258, 154618822656⟩, 34, [], 34⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52929130258 154618822656 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 22585 (mod 65536): B = 53285383954 (mod 154618822656), clock 34, endpoint 400543400 + 1162261467 z. -/
def route141 : Chain :=
  ⟨⟨53285383954, 154618822656⟩, 34, [], 34⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53285383954 154618822656 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 22670 (mod 65536): B = 53485924114 (mod 154618822656), clock 34, endpoint 134016950 + 387420489 z. -/
def route142 : Chain :=
  ⟨⟨53485924114, 154618822656⟩, 34, [], 34⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53485924114 154618822656 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 22794 (mod 65536): B = 53778476818 (mod 154618822656), clock 34, endpoint 404249951 + 1162261467 z. -/
def route143 : Chain :=
  ⟨⟨53778476818, 154618822656⟩, 34, [], 34⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53778476818 154618822656 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 22817 (mod 65536): B = 53832740626 (mod 154618822656), clock 34, endpoint 404657849 + 1162261467 z. -/
def route144 : Chain :=
  ⟨⟨53832740626, 154618822656⟩, 34, [], 34⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53832740626 154618822656 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 23340 (mod 65536): B = 55066652434 (mod 154618822656), clock 34, endpoint 45992567 + 129140163 z. -/
def route145 : Chain :=
  ⟨⟨55066652434, 154618822656⟩, 34, [], 34⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55066652434 154618822656 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 23370 (mod 65536): B = 55137431314 (mod 154618822656), clock 34, endpoint 414465140 + 1162261467 z. -/
def route146 : Chain :=
  ⟨⟨55137431314, 154618822656⟩, 34, [], 34⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55137431314 154618822656 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 23386 (mod 65536): B = 55175180050 (mod 154618822656), clock 34, endpoint 138249632 + 387420489 z. -/
def route147 : Chain :=
  ⟨⟨55175180050, 154618822656⟩, 34, [], 34⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55175180050 154618822656 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 23970 (mod 65536): B = 56553008914 (mod 154618822656), clock 34, endpoint 1275317885 + 3486784401 z. -/
def route148 : Chain :=
  ⟨⟨56553008914, 154618822656⟩, 34, [], 34⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56553008914 154618822656 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 24038 (mod 65536): B = 56713441042 (mod 154618822656), clock 34, endpoint 426311921 + 1162261467 z. -/
def route149 : Chain :=
  ⟨⟨56713441042, 154618822656⟩, 34, [], 34⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56713441042 154618822656 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 24096 (mod 65536): B = 56850280210 (mod 154618822656), clock 34, endpoint 142446845 + 387420489 z. -/
def route150 : Chain :=
  ⟨⟨56850280210, 154618822656⟩, 34, [], 34⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56850280210 154618822656 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 24283 (mod 65536): B = 57291468562 (mod 154618822656), clock 34, endpoint 430656923 + 1162261467 z. -/
def route151 : Chain :=
  ⟨⟨57291468562, 154618822656⟩, 34, [], 34⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57291468562 154618822656 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 24297 (mod 65536): B = 57324498706 (mod 154618822656), clock 34, endpoint 143635070 + 387420489 z. -/
def route152 : Chain :=
  ⟨⟨57324498706, 154618822656⟩, 34, [], 34⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57324498706 154618822656 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 24300 (mod 65536): B = 57331576594 (mod 154618822656), clock 34, endpoint 430958414 + 1162261467 z. -/
def route153 : Chain :=
  ⟨⟨57331576594, 154618822656⟩, 34, [], 34⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57331576594 154618822656 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 24327 (mod 65536): B = 57395277586 (mod 154618822656), clock 34, endpoint 431437250 + 1162261467 z. -/
def route154 : Chain :=
  ⟨⟨57395277586, 154618822656⟩, 34, [], 34⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57395277586 154618822656 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 24536 (mod 65536): B = 57888370450 (mod 154618822656), clock 34, endpoint 145047935 + 387420489 z. -/
def route155 : Chain :=
  ⟨⟨57888370450, 154618822656⟩, 34, [], 34⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57888370450 154618822656 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 24705 (mod 65536): B = 58287091474 (mod 154618822656), clock 34, endpoint 1314422903 + 3486784401 z. -/
def route156 : Chain :=
  ⟨⟨58287091474, 154618822656⟩, 34, [], 34⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58287091474 154618822656 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 24919 (mod 65536): B = 58791980818 (mod 154618822656), clock 34, endpoint 147312065 + 387420489 z. -/
def route157 : Chain :=
  ⟨⟨58791980818, 154618822656⟩, 34, [], 34⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58791980818 154618822656 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 25082 (mod 65536): B = 59176546066 (mod 154618822656), clock 34, endpoint 1334480852 + 3486784401 z. -/
def route158 : Chain :=
  ⟨⟨59176546066, 154618822656⟩, 34, [], 34⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59176546066 154618822656 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 25194 (mod 65536): B = 59440787218 (mod 154618822656), clock 34, endpoint 446813237 + 1162261467 z. -/
def route159 : Chain :=
  ⟨⟨59440787218, 154618822656⟩, 34, [], 34⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59440787218 154618822656 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 25211 (mod 65536): B = 59480895250 (mod 154618822656), clock 34, endpoint 1341344180 + 3486784401 z. -/
def route160 : Chain :=
  ⟨⟨59480895250, 154618822656⟩, 34, [], 34⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59480895250 154618822656 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 25319 (mod 65536): B = 59735699218 (mod 154618822656), clock 34, endpoint 49892231 + 129140163 z. -/
def route161 : Chain :=
  ⟨⟨59735699218, 154618822656⟩, 34, [], 34⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59735699218 154618822656 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 25422 (mod 65536): B = 59978706706 (mod 154618822656), clock 34, endpoint 150285584 + 387420489 z. -/
def route162 : Chain :=
  ⟨⟨59978706706, 154618822656⟩, 34, [], 34⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59978706706 154618822656 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 25428 (mod 65536): B = 59992862482 (mod 154618822656), clock 34, endpoint 150321053 + 387420489 z. -/
def route163 : Chain :=
  ⟨⟨59992862482, 154618822656⟩, 34, [], 34⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59992862482 154618822656 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 25673 (mod 65536): B = 60570890002 (mod 154618822656), clock 34, endpoint 151769387 + 387420489 z. -/
def route164 : Chain :=
  ⟨⟨60570890002, 154618822656⟩, 34, [], 34⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60570890002 154618822656 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 25696 (mod 65536): B = 60625153810 (mod 154618822656), clock 34, endpoint 50635118 + 129140163 z. -/
def route165 : Chain :=
  ⟨⟨60625153810, 154618822656⟩, 34, [], 34⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60625153810 154618822656 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 25828 (mod 65536): B = 60936580882 (mod 154618822656), clock 34, endpoint 50895227 + 129140163 z. -/
def route166 : Chain :=
  ⟨⟨60936580882, 154618822656⟩, 34, [], 34⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60936580882 154618822656 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 26044 (mod 65536): B = 61446188818 (mod 154618822656), clock 34, endpoint 153962579 + 387420489 z. -/
def route167 : Chain :=
  ⟨⟨61446188818, 154618822656⟩, 34, [], 34⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61446188818 154618822656 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 26103 (mod 65536): B = 61585387282 (mod 154618822656), clock 34, endpoint 462934082 + 1162261467 z. -/
def route168 : Chain :=
  ⟨⟨61585387282, 154618822656⟩, 34, [], 34⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61585387282 154618822656 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 26150 (mod 65536): B = 61696274194 (mod 154618822656), clock 34, endpoint 1391302838 + 3486784401 z. -/
def route169 : Chain :=
  ⟨⟨61696274194, 154618822656⟩, 34, [], 34⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61696274194 154618822656 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 26166 (mod 65536): B = 61734022930 (mod 154618822656), clock 34, endpoint 464051369 + 1162261467 z. -/
def route170 : Chain :=
  ⟨⟨61734022930, 154618822656⟩, 34, [], 34⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61734022930 154618822656 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 26283 (mod 65536): B = 62010060562 (mod 154618822656), clock 34, endpoint 466126328 + 1162261467 z. -/
def route171 : Chain :=
  ⟨⟨62010060562, 154618822656⟩, 34, [], 34⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62010060562 154618822656 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 26318 (mod 65536): B = 62092635922 (mod 154618822656), clock 34, endpoint 51860783 + 129140163 z. -/
def route172 : Chain :=
  ⟨⟨62092635922, 154618822656⟩, 34, [], 34⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62092635922 154618822656 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 26572 (mod 65536): B = 62691897106 (mod 154618822656), clock 34, endpoint 157083887 + 387420489 z. -/
def route173 : Chain :=
  ⟨⟨62691897106, 154618822656⟩, 34, [], 34⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62691897106 154618822656 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 26846 (mod 65536): B = 63338344210 (mod 154618822656), clock 34, endpoint 52901219 + 129140163 z. -/
def route174 : Chain :=
  ⟨⟨63338344210, 154618822656⟩, 34, [], 34⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63338344210 154618822656 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 26857 (mod 65536): B = 63364296466 (mod 154618822656), clock 34, endpoint 476306048 + 1162261467 z. -/
def route175 : Chain :=
  ⟨⟨63364296466, 154618822656⟩, 34, [], 34⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63364296466 154618822656 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 26970 (mod 65536): B = 63630896914 (mod 154618822656), clock 34, endpoint 478310069 + 1162261467 z. -/
def route176 : Chain :=
  ⟨⟨63630896914, 154618822656⟩, 34, [], 34⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63630896914 154618822656 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 27288 (mod 65536): B = 64381153042 (mod 154618822656), clock 34, endpoint 161316569 + 387420489 z. -/
def route177 : Chain :=
  ⟨⟨64381153042, 154618822656⟩, 34, [], 34⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64381153042 154618822656 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 27294 (mod 65536): B = 64395308818 (mod 154618822656), clock 34, endpoint 161352038 + 387420489 z. -/
def route178 : Chain :=
  ⟨⟨64395308818, 154618822656⟩, 34, [], 34⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64395308818 154618822656 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 27393 (mod 65536): B = 64628879122 (mod 154618822656), clock 34, endpoint 485811848 + 1162261467 z. -/
def route179 : Chain :=
  ⟨⟨64628879122, 154618822656⟩, 34, [], 34⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64628879122 154618822656 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 27407 (mod 65536): B = 64661909266 (mod 154618822656), clock 34, endpoint 162020045 + 387420489 z. -/
def route180 : Chain :=
  ⟨⟨64661909266, 154618822656⟩, 34, [], 34⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64661909266 154618822656 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 27481 (mod 65536): B = 64836497170 (mod 154618822656), clock 34, endpoint 487372502 + 1162261467 z. -/
def route181 : Chain :=
  ⟨⟨64836497170, 154618822656⟩, 34, [], 34⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64836497170 154618822656 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 27646 (mod 65536): B = 65225781010 (mod 154618822656), clock 34, endpoint 163432910 + 387420489 z. -/
def route182 : Chain :=
  ⟨⟨65225781010, 154618822656⟩, 34, [], 34⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65225781010 154618822656 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 27702 (mod 65536): B = 65357901586 (mod 154618822656), clock 34, endpoint 1473875615 + 3486784401 z. -/
def route183 : Chain :=
  ⟨⟨65357901586, 154618822656⟩, 34, [], 34⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65357901586 154618822656 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 28071 (mod 65536): B = 66228481810 (mod 154618822656), clock 34, endpoint 55315109 + 129140163 z. -/
def route184 : Chain :=
  ⟨⟨66228481810, 154618822656⟩, 34, [], 34⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66228481810 154618822656 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 28184 (mod 65536): B = 66495082258 (mod 154618822656), clock 34, endpoint 55537778 + 129140163 z. -/
def route185 : Chain :=
  ⟨⟨66495082258, 154618822656⟩, 34, [], 34⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66495082258 154618822656 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 28230 (mod 65536): B = 66603609874 (mod 154618822656), clock 34, endpoint 166885265 + 387420489 z. -/
def route186 : Chain :=
  ⟨⟨66603609874, 154618822656⟩, 34, [], 34⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66603609874 154618822656 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 28268 (mod 65536): B = 66693263122 (mod 154618822656), clock 34, endpoint 167109905 + 387420489 z. -/
def route187 : Chain :=
  ⟨⟨66693263122, 154618822656⟩, 34, [], 34⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66693263122 154618822656 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 28712 (mod 65536): B = 67740790546 (mod 154618822656), clock 34, endpoint 56578214 + 129140163 z. -/
def route188 : Chain :=
  ⟨⟨67740790546, 154618822656⟩, 34, [], 34⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67740790546 154618822656 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 28842 (mod 65536): B = 68047499026 (mod 154618822656), clock 34, endpoint 1534528295 + 3486784401 z. -/
def route189 : Chain :=
  ⟨⟨68047499026, 154618822656⟩, 34, [], 34⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68047499026 154618822656 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 29474 (mod 65536): B = 69538574098 (mod 154618822656), clock 34, endpoint 174239255 + 387420489 z. -/
def route190 : Chain :=
  ⟨⟨69538574098, 154618822656⟩, 34, [], 34⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69538574098 154618822656 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 29766 (mod 65536): B = 70227488530 (mod 154618822656), clock 34, endpoint 527896298 + 1162261467 z. -/
def route191 : Chain :=
  ⟨⟨70227488530, 154618822656⟩, 34, [], 34⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70227488530 154618822656 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 29768 (mod 65536): B = 70232207122 (mod 154618822656), clock 34, endpoint 58659086 + 129140163 z. -/
def route192 : Chain :=
  ⟨⟨70232207122, 154618822656⟩, 34, [], 34⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70232207122 154618822656 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 29851 (mod 65536): B = 70428028690 (mod 154618822656), clock 34, endpoint 176467916 + 387420489 z. -/
def route193 : Chain :=
  ⟨⟨70428028690, 154618822656⟩, 34, [], 34⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70428028690 154618822656 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 29895 (mod 65536): B = 70531837714 (mod 154618822656), clock 34, endpoint 176728025 + 387420489 z. -/
def route194 : Chain :=
  ⟨⟨70531837714, 154618822656⟩, 34, [], 34⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70531837714 154618822656 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 30170 (mod 65536): B = 71180644114 (mod 154618822656), clock 34, endpoint 535061117 + 1162261467 z. -/
def route195 : Chain :=
  ⟨⟨71180644114, 154618822656⟩, 34, [], 34⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71180644114 154618822656 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 30304 (mod 65536): B = 71496789778 (mod 154618822656), clock 34, endpoint 179145857 + 387420489 z. -/
def route196 : Chain :=
  ⟨⟨71496789778, 154618822656⟩, 34, [], 34⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71496789778 154618822656 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 30404 (mod 65536): B = 71732719378 (mod 154618822656), clock 34, endpoint 179737013 + 387420489 z. -/
def route197 : Chain :=
  ⟨⟨71732719378, 154618822656⟩, 34, [], 34⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71732719378 154618822656 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 30520 (mod 65536): B = 72006397714 (mod 154618822656), clock 34, endpoint 541268264 + 1162261467 z. -/
def route198 : Chain :=
  ⟨⟨72006397714, 154618822656⟩, 34, [], 34⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72006397714 154618822656 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 30614 (mod 65536): B = 72228171538 (mod 154618822656), clock 34, endpoint 4886417927 + 10460353203 z. -/
def route199 : Chain :=
  ⟨⟨72228171538, 154618822656⟩, 34, [], 34⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72228171538 154618822656 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 30649 (mod 65536): B = 72310746898 (mod 154618822656), clock 34, endpoint 181185347 + 387420489 z. -/
def route200 : Chain :=
  ⟨⟨72310746898, 154618822656⟩, 34, [], 34⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72310746898 154618822656 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 30746 (mod 65536): B = 72539598610 (mod 154618822656), clock 34, endpoint 545276306 + 1162261467 z. -/
def route201 : Chain :=
  ⟨⟨72539598610, 154618822656⟩, 34, [], 34⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72539598610 154618822656 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 30804 (mod 65536): B = 72676437778 (mod 154618822656), clock 34, endpoint 60700547 + 129140163 z. -/
def route202 : Chain :=
  ⟨⟨72676437778, 154618822656⟩, 34, [], 34⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72676437778 154618822656 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 30926 (mod 65536): B = 72964271890 (mod 154618822656), clock 34, endpoint 182822852 + 387420489 z. -/
def route203 : Chain :=
  ⟨⟨72964271890, 154618822656⟩, 34, [], 34⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72964271890 154618822656 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 31010 (mod 65536): B = 73162452754 (mod 154618822656), clock 34, endpoint 549958268 + 1162261467 z. -/
def route204 : Chain :=
  ⟨⟨73162452754, 154618822656⟩, 34, [], 34⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73162452754 154618822656 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 31020 (mod 65536): B = 73186045714 (mod 154618822656), clock 34, endpoint 183378539 + 387420489 z. -/
def route205 : Chain :=
  ⟨⟨73186045714, 154618822656⟩, 34, [], 34⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73186045714 154618822656 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 31200 (mod 65536): B = 73610718994 (mod 154618822656), clock 34, endpoint 61480874 + 129140163 z. -/
def route206 : Chain :=
  ⟨⟨73610718994, 154618822656⟩, 34, [], 34⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73610718994 154618822656 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 31208 (mod 65536): B = 73629593362 (mod 154618822656), clock 34, endpoint 1660409219 + 3486784401 z. -/
def route207 : Chain :=
  ⟨⟨73629593362, 154618822656⟩, 34, [], 34⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73629593362 154618822656 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 31271 (mod 65536): B = 73778229010 (mod 154618822656), clock 34, endpoint 184862342 + 387420489 z. -/
def route208 : Chain :=
  ⟨⟨73778229010, 154618822656⟩, 34, [], 34⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73778229010 154618822656 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 31916 (mod 65536): B = 75299974930 (mod 154618822656), clock 34, endpoint 62891768 + 129140163 z. -/
def route209 : Chain :=
  ⟨⟨75299974930, 154618822656⟩, 34, [], 34⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75299974930 154618822656 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 32056 (mod 65536): B = 75630276370 (mod 154618822656), clock 34, endpoint 1705526300 + 3486784401 z. -/
def route210 : Chain :=
  ⟨⟨75630276370, 154618822656⟩, 34, [], 34⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75630276370 154618822656 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 32444 (mod 65536): B = 76545683218 (mod 154618822656), clock 34, endpoint 63932204 + 129140163 z. -/
def route211 : Chain :=
  ⟨⟨76545683218, 154618822656⟩, 34, [], 34⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76545683218 154618822656 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 32658 (mod 65536): B = 77050572562 (mod 154618822656), clock 34, endpoint 579185057 + 1162261467 z. -/
def route212 : Chain :=
  ⟨⟨77050572562, 154618822656⟩, 34, [], 34⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77050572562 154618822656 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 32786 (mod 65536): B = 77352562450 (mod 154618822656), clock 34, endpoint 1744365296 + 3486784401 z. -/
def route213 : Chain :=
  ⟨⟨77352562450, 154618822656⟩, 34, [], 34⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77352562450 154618822656 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 32792 (mod 65536): B = 77366718226 (mod 154618822656), clock 34, endpoint 193853837 + 387420489 z. -/
def route214 : Chain :=
  ⟨⟨77366718226, 154618822656⟩, 34, [], 34⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77366718226 154618822656 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 32892 (mod 65536): B = 77602647826 (mod 154618822656), clock 34, endpoint 194444993 + 387420489 z. -/
def route215 : Chain :=
  ⟨⟨77602647826, 154618822656⟩, 34, [], 34⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77602647826 154618822656 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 32999 (mod 65536): B = 77855092498 (mod 154618822656), clock 34, endpoint 195077531 + 387420489 z. -/
def route216 : Chain :=
  ⟨⟨77855092498, 154618822656⟩, 34, [], 34⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77855092498 154618822656 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 33160 (mod 65536): B = 78234939154 (mod 154618822656), clock 34, endpoint 65343098 + 129140163 z. -/
def route217 : Chain :=
  ⟨⟨78234939154, 154618822656⟩, 34, [], 34⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78234939154 154618822656 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 33206 (mod 65536): B = 78343466770 (mod 154618822656), clock 34, endpoint 196301225 + 387420489 z. -/
def route218 : Chain :=
  ⟨⟨78343466770, 154618822656⟩, 34, [], 34⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78343466770 154618822656 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 33244 (mod 65536): B = 78433120018 (mod 154618822656), clock 34, endpoint 196525865 + 387420489 z. -/
def route219 : Chain :=
  ⟨⟨78433120018, 154618822656⟩, 34, [], 34⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78433120018 154618822656 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 33338 (mod 65536): B = 78654893842 (mod 154618822656), clock 34, endpoint 197081552 + 387420489 z. -/
def route220 : Chain :=
  ⟨⟨78654893842, 154618822656⟩, 34, [], 34⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78654893842 154618822656 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 33435 (mod 65536): B = 78883745554 (mod 154618822656), clock 34, endpoint 592964921 + 1162261467 z. -/
def route221 : Chain :=
  ⟨⟨78883745554, 154618822656⟩, 34, [], 34⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78883745554 154618822656 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 33508 (mod 65536): B = 79055974162 (mod 154618822656), clock 34, endpoint 198086519 + 387420489 z. -/
def route222 : Chain :=
  ⟨⟨79055974162, 154618822656⟩, 34, [], 34⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79055974162 154618822656 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 33895 (mod 65536): B = 79969021714 (mod 154618822656), clock 34, endpoint 66791432 + 129140163 z. -/
def route223 : Chain :=
  ⟨⟨79969021714, 154618822656⟩, 34, [], 34⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79969021714 154618822656 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 34171 (mod 65536): B = 80620187410 (mod 154618822656), clock 34, endpoint 1818052985 + 3486784401 z. -/
def route224 : Chain :=
  ⟨⟨80620187410, 154618822656⟩, 34, [], 34⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80620187410 154618822656 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 34249 (mod 65536): B = 80804212498 (mod 154618822656), clock 34, endpoint 202466990 + 387420489 z. -/
def route225 : Chain :=
  ⟨⟨80804212498, 154618822656⟩, 34, [], 34⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80804212498 154618822656 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 34282 (mod 65536): B = 80882069266 (mod 154618822656), clock 34, endpoint 1823958641 + 3486784401 z. -/
def route226 : Chain :=
  ⟨⟨80882069266, 154618822656⟩, 34, [], 34⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80882069266 154618822656 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 34536 (mod 65536): B = 81481330450 (mod 154618822656), clock 34, endpoint 68054537 + 129140163 z. -/
def route227 : Chain :=
  ⟨⟨81481330450, 154618822656⟩, 34, [], 34⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81481330450 154618822656 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 34695 (mod 65536): B = 81856458514 (mod 154618822656), clock 34, endpoint 205103549 + 387420489 z. -/
def route228 : Chain :=
  ⟨⟨81856458514, 154618822656⟩, 34, [], 34⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81856458514 154618822656 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 34742 (mod 65536): B = 81967345426 (mod 154618822656), clock 34, endpoint 616144178 + 1162261467 z. -/
def route229 : Chain :=
  ⟨⟨81967345426, 154618822656⟩, 34, [], 34⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81967345426 154618822656 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 34978 (mod 65536): B = 82524139282 (mod 154618822656), clock 34, endpoint 206776523 + 387420489 z. -/
def route230 : Chain :=
  ⟨⟨82524139282, 154618822656⟩, 34, [], 34⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82524139282 154618822656 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 35703 (mod 65536): B = 84234628882 (mod 154618822656), clock 34, endpoint 5698685036 + 10460353203 z. -/
def route231 : Chain :=
  ⟨⟨84234628882, 154618822656⟩, 34, [], 34⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84234628882 154618822656 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 36058 (mod 65536): B = 85072178962 (mod 154618822656), clock 34, endpoint 1918449137 + 3486784401 z. -/
def route232 : Chain :=
  ⟨⟨85072178962, 154618822656⟩, 34, [], 34⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85072178962 154618822656 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 36118 (mod 65536): B = 85213736722 (mod 154618822656), clock 34, endpoint 640547129 + 1162261467 z. -/
def route233 : Chain :=
  ⟨⟨85213736722, 154618822656⟩, 34, [], 34⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85213736722 154618822656 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 36390 (mod 65536): B = 85855465234 (mod 154618822656), clock 34, endpoint 645370967 + 1162261467 z. -/
def route234 : Chain :=
  ⟨⟨85855465234, 154618822656⟩, 34, [], 34⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85855465234 154618822656 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 36518 (mod 65536): B = 86157455122 (mod 154618822656), clock 34, endpoint 1942923026 + 3486784401 z. -/
def route235 : Chain :=
  ⟨⟨86157455122, 154618822656⟩, 34, [], 34⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 86157455122 154618822656 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 36524 (mod 65536): B = 86171610898 (mod 154618822656), clock 34, endpoint 215915807 + 387420489 z. -/
def route236 : Chain :=
  ⟨⟨86171610898, 154618822656⟩, 34, [], 34⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 86171610898 154618822656 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 36570 (mod 65536): B = 86280138514 (mod 154618822656), clock 34, endpoint 5837068919 + 10460353203 z. -/
def route237 : Chain :=
  ⟨⟨86280138514, 154618822656⟩, 34, [], 34⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 86280138514 154618822656 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 36635 (mod 65536): B = 86433492754 (mod 154618822656), clock 34, endpoint 649715969 + 1162261467 z. -/
def route238 : Chain :=
  ⟨⟨86433492754, 154618822656⟩, 34, [], 34⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 86433492754 154618822656 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 36689 (mod 65536): B = 86560894738 (mod 154618822656), clock 34, endpoint 1952020928 + 3486784401 z. -/
def route239 : Chain :=
  ⟨⟨86560894738, 154618822656⟩, 34, [], 34⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 86560894738 154618822656 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 37211 (mod 65536): B = 87792447250 (mod 154618822656), clock 34, endpoint 659931158 + 1162261467 z. -/
def route240 : Chain :=
  ⟨⟨87792447250, 154618822656⟩, 34, [], 34⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87792447250 154618822656 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 37250 (mod 65536): B = 87884459794 (mod 154618822656), clock 34, endpoint 73402535 + 129140163 z. -/
def route241 : Chain :=
  ⟨⟨87884459794, 154618822656⟩, 34, [], 34⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87884459794 154618822656 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 37281 (mod 65536): B = 87957597970 (mod 154618822656), clock 34, endpoint 1983517760 + 3486784401 z. -/
def route242 : Chain :=
  ⟨⟨87957597970, 154618822656⟩, 34, [], 34⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87957597970 154618822656 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 37288 (mod 65536): B = 87974113042 (mod 154618822656), clock 34, endpoint 73477415 + 129140163 z. -/
def route243 : Chain :=
  ⟨⟨87974113042, 154618822656⟩, 34, [], 34⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87974113042 154618822656 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 37560 (mod 65536): B = 88615841554 (mod 154618822656), clock 34, endpoint 222040190 + 387420489 z. -/
def route244 : Chain :=
  ⟨⟨88615841554, 154618822656⟩, 34, [], 34⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88615841554 154618822656 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 37569 (mod 65536): B = 88637075218 (mod 154618822656), clock 34, endpoint 5996521631 + 10460353203 z. -/
def route245 : Chain :=
  ⟨⟨88637075218, 154618822656⟩, 34, [], 34⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88637075218 154618822656 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 37654 (mod 65536): B = 88837615378 (mod 154618822656), clock 34, endpoint 2003362895 + 3486784401 z. -/
def route246 : Chain :=
  ⟨⟨88837615378, 154618822656⟩, 34, [], 34⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88837615378 154618822656 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 37711 (mod 65536): B = 88972095250 (mod 154618822656), clock 34, endpoint 222932837 + 387420489 z. -/
def route247 : Chain :=
  ⟨⟨88972095250, 154618822656⟩, 34, [], 34⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88972095250 154618822656 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 37768 (mod 65536): B = 89106575122 (mod 154618822656), clock 34, endpoint 223269797 + 387420489 z. -/
def route248 : Chain :=
  ⟨⟨89106575122, 154618822656⟩, 34, [], 34⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89106575122 154618822656 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 37879 (mod 65536): B = 89368456978 (mod 154618822656), clock 34, endpoint 671777939 + 1162261467 z. -/
def route249 : Chain :=
  ⟨⟨89368456978, 154618822656⟩, 34, [], 34⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89368456978 154618822656 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 38078 (mod 65536): B = 89837956882 (mod 154618822656), clock 34, endpoint 6077764307 + 10460353203 z. -/
def route250 : Chain :=
  ⟨⟨89837956882, 154618822656⟩, 34, [], 34⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89837956882 154618822656 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 38164 (mod 65536): B = 90040856338 (mod 154618822656), clock 34, endpoint 225610778 + 387420489 z. -/
def route251 : Chain :=
  ⟨⟨90040856338, 154618822656⟩, 34, [], 34⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90040856338 154618822656 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 38257 (mod 65536): B = 90260270866 (mod 154618822656), clock 34, endpoint 2035444970 + 3486784401 z. -/
def route252 : Chain :=
  ⟨⟨90260270866, 154618822656⟩, 34, [], 34⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90260270866 154618822656 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 38455 (mod 65536): B = 90727411474 (mod 154618822656), clock 34, endpoint 681993128 + 1162261467 z. -/
def route253 : Chain :=
  ⟨⟨90727411474, 154618822656⟩, 34, [], 34⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90727411474 154618822656 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 38484 (mod 65536): B = 90795831058 (mod 154618822656), clock 34, endpoint 227502479 + 387420489 z. -/
def route254 : Chain :=
  ⟨⟨90795831058, 154618822656⟩, 34, [], 34⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90795831058 154618822656 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 38664 (mod 65536): B = 91220504338 (mod 154618822656), clock 34, endpoint 76188854 + 129140163 z. -/
def route255 : Chain :=
  ⟨⟨91220504338, 154618822656⟩, 34, [], 34⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91220504338 154618822656 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 38710 (mod 65536): B = 91329031954 (mod 154618822656), clock 34, endpoint 228838493 + 387420489 z. -/
def route256 : Chain :=
  ⟨⟨91329031954, 154618822656⟩, 34, [], 34⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91329031954 154618822656 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 38788 (mod 65536): B = 91513057042 (mod 154618822656), clock 34, endpoint 687898784 + 1162261467 z. -/
def route257 : Chain :=
  ⟨⟨91513057042, 154618822656⟩, 34, [], 34⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91513057042 154618822656 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 38842 (mod 65536): B = 91640459026 (mod 154618822656), clock 34, endpoint 229618820 + 387420489 z. -/
def route258 : Chain :=
  ⟨⟨91640459026, 154618822656⟩, 34, [], 34⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91640459026 154618822656 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 38870 (mod 65536): B = 91706519314 (mod 154618822656), clock 34, endpoint 689353031 + 1162261467 z. -/
def route259 : Chain :=
  ⟨⟨91706519314, 154618822656⟩, 34, [], 34⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91706519314 154618822656 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 39380 (mod 65536): B = 92909760274 (mod 154618822656), clock 34, endpoint 77599748 + 129140163 z. -/
def route260 : Chain :=
  ⟨⟨92909760274, 154618822656⟩, 34, [], 34⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 92909760274 154618822656 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 40120 (mod 65536): B = 94655639314 (mod 154618822656), clock 34, endpoint 711521408 + 1162261467 z. -/
def route261 : Chain :=
  ⟨⟨94655639314, 154618822656⟩, 34, [], 34⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94655639314 154618822656 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 40145 (mod 65536): B = 94714621714 (mod 154618822656), clock 34, endpoint 711964775 + 1162261467 z. -/
def route262 : Chain :=
  ⟨⟨94714621714, 154618822656⟩, 34, [], 34⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94714621714 154618822656 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 40224 (mod 65536): B = 94901006098 (mod 154618822656), clock 34, endpoint 237788606 + 387420489 z. -/
def route263 : Chain :=
  ⟨⟨94901006098, 154618822656⟩, 34, [], 34⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94901006098 154618822656 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 40321 (mod 65536): B = 95129857810 (mod 154618822656), clock 34, endpoint 715086083 + 1162261467 z. -/
def route264 : Chain :=
  ⟨⟨95129857810, 154618822656⟩, 34, [], 34⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95129857810 154618822656 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 40657 (mod 65536): B = 95922581266 (mod 154618822656), clock 34, endpoint 2163134828 + 3486784401 z. -/
def route265 : Chain :=
  ⟨⟨95922581266, 154618822656⟩, 34, [], 34⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95922581266 154618822656 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 40736 (mod 65536): B = 96108965650 (mod 154618822656), clock 34, endpoint 722445986 + 1162261467 z. -/
def route266 : Chain :=
  ⟨⟨96108965650, 154618822656⟩, 34, [], 34⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96108965650 154618822656 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 40990 (mod 65536): B = 96708226834 (mod 154618822656), clock 34, endpoint 19627666166 + 31381059609 z. -/
def route267 : Chain :=
  ⟨⟨96708226834, 154618822656⟩, 34, [], 34⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96708226834 154618822656 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 41194 (mod 65536): B = 97189523218 (mod 154618822656), clock 34, endpoint 2191705433 + 3486784401 z. -/
def route268 : Chain :=
  ⟨⟨97189523218, 154618822656⟩, 34, [], 34⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97189523218 154618822656 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 41198 (mod 65536): B = 97198960402 (mod 154618822656), clock 34, endpoint 243546473 + 387420489 z. -/
def route269 : Chain :=
  ⟨⟨97198960402, 154618822656⟩, 34, [], 34⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97198960402 154618822656 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 41265 (mod 65536): B = 97357033234 (mod 154618822656), clock 34, endpoint 2195482925 + 3486784401 z. -/
def route270 : Chain :=
  ⟨⟨97357033234, 154618822656⟩, 34, [], 34⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97357033234 154618822656 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 41358 (mod 65536): B = 97576447762 (mod 154618822656), clock 34, endpoint 733476971 + 1162261467 z. -/
def route271 : Chain :=
  ⟨⟨97576447762, 154618822656⟩, 34, [], 34⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97576447762 154618822656 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 41359 (mod 65536): B = 97578807058 (mod 154618822656), clock 34, endpoint 81499412 + 129140163 z. -/
def route272 : Chain :=
  ⟨⟨97578807058, 154618822656⟩, 34, [], 34⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97578807058 154618822656 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 41537 (mod 65536): B = 97998761746 (mod 154618822656), clock 34, endpoint 245550494 + 387420489 z. -/
def route273 : Chain :=
  ⟨⟨97998761746, 154618822656⟩, 34, [], 34⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97998761746 154618822656 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 41713 (mod 65536): B = 98413997842 (mod 154618822656), clock 34, endpoint 246590930 + 387420489 z. -/
def route274 : Chain :=
  ⟨⟨98413997842, 154618822656⟩, 34, [], 34⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98413997842 154618822656 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 42208 (mod 65536): B = 99581849362 (mod 154618822656), clock 34, endpoint 83172386 + 129140163 z. -/
def route275 : Chain :=
  ⟨⟨99581849362, 154618822656⟩, 34, [], 34⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99581849362 154618822656 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 42216 (mod 65536): B = 99600723730 (mod 154618822656), clock 34, endpoint 249564449 + 387420489 z. -/
def route276 : Chain :=
  ⟨⟨99600723730, 154618822656⟩, 34, [], 34⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99600723730 154618822656 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 42522 (mod 65536): B = 100322668306 (mod 154618822656), clock 34, endpoint 754120163 + 1162261467 z. -/
def route277 : Chain :=
  ⟨⟨100322668306, 154618822656⟩, 34, [], 34⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100322668306 154618822656 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 42523 (mod 65536): B = 100325027602 (mod 154618822656), clock 34, endpoint 2262413693 + 3486784401 z. -/
def route278 : Chain :=
  ⟨⟨100325027602, 154618822656⟩, 34, [], 34⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100325027602 154618822656 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 42772 (mod 65536): B = 100912492306 (mod 154618822656), clock 34, endpoint 758553842 + 1162261467 z. -/
def route279 : Chain :=
  ⟨⟨100912492306, 154618822656⟩, 34, [], 34⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100912492306 154618822656 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 42939 (mod 65536): B = 101306494738 (mod 154618822656), clock 34, endpoint 2284546601 + 3486784401 z. -/
def route280 : Chain :=
  ⟨⟨101306494738, 154618822656⟩, 34, [], 34⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101306494738 154618822656 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 42986 (mod 65536): B = 101417381650 (mod 154618822656), clock 34, endpoint 2287047194 + 3486784401 z. -/
def route281 : Chain :=
  ⟨⟨101417381650, 154618822656⟩, 34, [], 34⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101417381650 154618822656 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 43035 (mod 65536): B = 101532987154 (mod 154618822656), clock 34, endpoint 6868962587 + 10460353203 z. -/
def route282 : Chain :=
  ⟨⟨101532987154, 154618822656⟩, 34, [], 34⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101532987154 154618822656 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 43073 (mod 65536): B = 101622640402 (mod 154618822656), clock 34, endpoint 763891985 + 1162261467 z. -/
def route283 : Chain :=
  ⟨⟨101622640402, 154618822656⟩, 34, [], 34⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101622640402 154618822656 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 43112 (mod 65536): B = 101714652946 (mod 154618822656), clock 34, endpoint 84953738 + 129140163 z. -/
def route284 : Chain :=
  ⟨⟨101714652946, 154618822656⟩, 34, [], 34⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101714652946 154618822656 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 43224 (mod 65536): B = 101978894098 (mod 154618822656), clock 34, endpoint 766569926 + 1162261467 z. -/
def route285 : Chain :=
  ⟨⟨101978894098, 154618822656⟩, 34, [], 34⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101978894098 154618822656 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 43315 (mod 65536): B = 102193590034 (mod 154618822656), clock 34, endpoint 256061261 + 387420489 z. -/
def route286 : Chain :=
  ⟨⟨102193590034, 154618822656⟩, 34, [], 34⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102193590034 154618822656 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 43582 (mod 65536): B = 102823522066 (mod 154618822656), clock 34, endpoint 772918949 + 1162261467 z. -/
def route287 : Chain :=
  ⟨⟨102823522066, 154618822656⟩, 34, [], 34⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102823522066 154618822656 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 43676 (mod 65536): B = 103045295890 (mod 154618822656), clock 34, endpoint 6971274092 + 10460353203 z. -/
def route288 : Chain :=
  ⟨⟨103045295890, 154618822656⟩, 34, [], 34⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103045295890 154618822656 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 43767 (mod 65536): B = 103259991826 (mod 154618822656), clock 34, endpoint 2328599603 + 3486784401 z. -/
def route289 : Chain :=
  ⟨⟨103259991826, 154618822656⟩, 34, [], 34⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103259991826 154618822656 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 44201 (mod 65536): B = 104283926290 (mod 154618822656), clock 34, endpoint 261298910 + 387420489 z. -/
def route290 : Chain :=
  ⟨⟨104283926290, 154618822656⟩, 34, [], 34⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104283926290 154618822656 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 44314 (mod 65536): B = 104550526738 (mod 154618822656), clock 34, endpoint 261966917 + 387420489 z. -/
def route291 : Chain :=
  ⟨⟨104550526738, 154618822656⟩, 34, [], 34⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104550526738 154618822656 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 44386 (mod 65536): B = 104720396050 (mod 154618822656), clock 34, endpoint 787177649 + 1162261467 z. -/
def route292 : Chain :=
  ⟨⟨104720396050, 154618822656⟩, 34, [], 34⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104720396050 154618822656 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 44553 (mod 65536): B = 105114398482 (mod 154618822656), clock 34, endpoint 263379782 + 387420489 z. -/
def route293 : Chain :=
  ⟨⟨105114398482, 154618822656⟩, 34, [], 34⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105114398482 154618822656 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 44601 (mod 65536): B = 105227644690 (mod 154618822656), clock 34, endpoint 87887846 + 129140163 z. -/
def route294 : Chain :=
  ⟨⟨105227644690, 154618822656⟩, 34, [], 34⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105227644690 154618822656 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 44631 (mod 65536): B = 105298423570 (mod 154618822656), clock 34, endpoint 791522651 + 1162261467 z. -/
def route295 : Chain :=
  ⟨⟨105298423570, 154618822656⟩, 34, [], 34⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105298423570 154618822656 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 45033 (mod 65536): B = 106246860562 (mod 154618822656), clock 34, endpoint 7187868011 + 10460353203 z. -/
def route296 : Chain :=
  ⟨⟨106246860562, 154618822656⟩, 34, [], 34⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106246860562 154618822656 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 45118 (mod 65536): B = 106447400722 (mod 154618822656), clock 34, endpoint 2400478355 + 3486784401 z. -/
def route297 : Chain :=
  ⟨⟨106447400722, 154618822656⟩, 34, [], 34⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106447400722 154618822656 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 45156 (mod 65536): B = 106537053970 (mod 154618822656), clock 34, endpoint 266944457 + 387420489 z. -/
def route298 : Chain :=
  ⟨⟨106537053970, 154618822656⟩, 34, [], 34⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106537053970 154618822656 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 45457 (mod 65536): B = 107247202066 (mod 154618822656), clock 34, endpoint 21766630898 + 31381059609 z. -/
def route299 : Chain :=
  ⟨⟨107247202066, 154618822656⟩, 34, [], 34⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107247202066 154618822656 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 45690 (mod 65536): B = 107796918034 (mod 154618822656), clock 34, endpoint 270101234 + 387420489 z. -/
def route300 : Chain :=
  ⟨⟨107796918034, 154618822656⟩, 34, [], 34⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107796918034 154618822656 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 45967 (mod 65536): B = 108450443026 (mod 154618822656), clock 34, endpoint 271738739 + 387420489 z. -/
def route301 : Chain :=
  ⟨⟨108450443026, 154618822656⟩, 34, [], 34⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108450443026 154618822656 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 46298 (mod 65536): B = 109231370002 (mod 154618822656), clock 34, endpoint 821086400 + 1162261467 z. -/
def route302 : Chain :=
  ⟨⟨109231370002, 154618822656⟩, 34, [], 34⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109231370002 154618822656 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 46334 (mod 65536): B = 109316304658 (mod 154618822656), clock 34, endpoint 821724851 + 1162261467 z. -/
def route303 : Chain :=
  ⟨⟨109316304658, 154618822656⟩, 34, [], 34⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109316304658 154618822656 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 46343 (mod 65536): B = 109337538322 (mod 154618822656), clock 34, endpoint 2465653385 + 3486784401 z. -/
def route304 : Chain :=
  ⟨⟨109337538322, 154618822656⟩, 34, [], 34⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109337538322 154618822656 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 46588 (mod 65536): B = 109915565842 (mod 154618822656), clock 34, endpoint 22308195521 + 31381059609 z. -/
def route305 : Chain :=
  ⟨⟨109915565842, 154618822656⟩, 34, [], 34⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109915565842 154618822656 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 46692 (mod 65536): B = 110160932626 (mod 154618822656), clock 34, endpoint 828073874 + 1162261467 z. -/
def route306 : Chain :=
  ⟨⟨110160932626, 154618822656⟩, 34, [], 34⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110160932626 154618822656 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 46796 (mod 65536): B = 110406299410 (mod 154618822656), clock 34, endpoint 276639428 + 387420489 z. -/
def route307 : Chain :=
  ⟨⟨110406299410, 154618822656⟩, 34, [], 34⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110406299410 154618822656 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 46874 (mod 65536): B = 110590324498 (mod 154618822656), clock 34, endpoint 831301589 + 1162261467 z. -/
def route308 : Chain :=
  ⟨⟨110590324498, 154618822656⟩, 34, [], 34⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110590324498 154618822656 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 46956 (mod 65536): B = 110783786770 (mod 154618822656), clock 34, endpoint 832755836 + 1162261467 z. -/
def route309 : Chain :=
  ⟨⟨110783786770, 154618822656⟩, 34, [], 34⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110783786770 154618822656 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 47598 (mod 65536): B = 112298454802 (mod 154618822656), clock 34, endpoint 93793502 + 129140163 z. -/
def route310 : Chain :=
  ⟨⟨112298454802, 154618822656⟩, 34, [], 34⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112298454802 154618822656 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 47720 (mod 65536): B = 112586288914 (mod 154618822656), clock 34, endpoint 282101717 + 387420489 z. -/
def route311 : Chain :=
  ⟨⟨112586288914, 154618822656⟩, 34, [], 34⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112586288914 154618822656 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 48118 (mod 65536): B = 113525288722 (mod 154618822656), clock 34, endpoint 853363559 + 1162261467 z. -/
def route312 : Chain :=
  ⟨⟨113525288722, 154618822656⟩, 34, [], 34⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113525288722 154618822656 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 48497 (mod 65536): B = 114419461906 (mod 154618822656), clock 34, endpoint 860085011 + 1162261467 z. -/
def route313 : Chain :=
  ⟨⟨114419461906, 154618822656⟩, 34, [], 34⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114419461906 154618822656 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 48662 (mod 65536): B = 114808745746 (mod 154618822656), clock 34, endpoint 287670413 + 387420489 z. -/
def route314 : Chain :=
  ⟨⟨114808745746, 154618822656⟩, 34, [], 34⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114808745746 154618822656 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 48987 (mod 65536): B = 115575516946 (mod 154618822656), clock 34, endpoint 868775015 + 1162261467 z. -/
def route315 : Chain :=
  ⟨⟨115575516946, 154618822656⟩, 34, [], 34⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115575516946 154618822656 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 49001 (mod 65536): B = 115608547090 (mod 154618822656), clock 34, endpoint 289674434 + 387420489 z. -/
def route316 : Chain :=
  ⟨⟨115608547090, 154618822656⟩, 34, [], 34⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115608547090 154618822656 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 49024 (mod 65536): B = 115662810898 (mod 154618822656), clock 34, endpoint 32201156 + 43046721 z. -/
def route317 : Chain :=
  ⟨⟨115662810898, 154618822656⟩, 34, [], 34⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115662810898 154618822656 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 49177 (mod 65536): B = 116023783186 (mod 154618822656), clock 34, endpoint 290714870 + 387420489 z. -/
def route318 : Chain :=
  ⟨⟨116023783186, 154618822656⟩, 34, [], 34⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116023783186 154618822656 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 49180 (mod 65536): B = 116030861074 (mod 154618822656), clock 34, endpoint 872197814 + 1162261467 z. -/
def route319 : Chain :=
  ⟨⟨116030861074, 154618822656⟩, 34, [], 34⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116030861074 154618822656 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 49422 (mod 65536): B = 116601810706 (mod 154618822656), clock 34, endpoint 292163204 + 387420489 z. -/
def route320 : Chain :=
  ⟨⟨116601810706, 154618822656⟩, 34, [], 34⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116601810706 154618822656 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 49542 (mod 65536): B = 116884926226 (mod 154618822656), clock 34, endpoint 878617775 + 1162261467 z. -/
def route321 : Chain :=
  ⟨⟨116884926226, 154618822656⟩, 34, [], 34⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116884926226 154618822656 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 49607 (mod 65536): B = 117038280466 (mod 154618822656), clock 34, endpoint 879770531 + 1162261467 z. -/
def route322 : Chain :=
  ⟨⟨117038280466, 154618822656⟩, 34, [], 34⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117038280466 154618822656 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 49610 (mod 65536): B = 117045358354 (mod 154618822656), clock 34, endpoint 2639471204 + 3486784401 z. -/
def route323 : Chain :=
  ⟨⟨117045358354, 154618822656⟩, 34, [], 34⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117045358354 154618822656 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 49672 (mod 65536): B = 117191634706 (mod 154618822656), clock 34, endpoint 97880366 + 129140163 z. -/
def route324 : Chain :=
  ⟨⟨117191634706, 154618822656⟩, 34, [], 34⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117191634706 154618822656 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 49912 (mod 65536): B = 117757865746 (mod 154618822656), clock 34, endpoint 295059872 + 387420489 z. -/
def route325 : Chain :=
  ⟨⟨117757865746, 154618822656⟩, 34, [], 34⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117757865746 154618822656 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 50097 (mod 65536): B = 118194335506 (mod 154618822656), clock 34, endpoint 888460535 + 1162261467 z. -/
def route326 : Chain :=
  ⟨⟨118194335506, 154618822656⟩, 34, [], 34⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118194335506 154618822656 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 50116 (mod 65536): B = 118239162130 (mod 154618822656), clock 34, endpoint 888797495 + 1162261467 z. -/
def route327 : Chain :=
  ⟨⟨118239162130, 154618822656⟩, 34, [], 34⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118239162130 154618822656 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 50151 (mod 65536): B = 118321737490 (mod 154618822656), clock 34, endpoint 296472737 + 387420489 z. -/
def route328 : Chain :=
  ⟨⟨118321737490, 154618822656⟩, 34, [], 34⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118321737490 154618822656 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 50231 (mod 65536): B = 118510481170 (mod 154618822656), clock 34, endpoint 890836985 + 1162261467 z. -/
def route329 : Chain :=
  ⟨⟨118510481170, 154618822656⟩, 34, [], 34⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118510481170 154618822656 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 50528 (mod 65536): B = 119211192082 (mod 154618822656), clock 34, endpoint 298701398 + 387420489 z. -/
def route330 : Chain :=
  ⟨⟨119211192082, 154618822656⟩, 34, [], 34⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119211192082 154618822656 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 50534 (mod 65536): B = 119225347858 (mod 154618822656), clock 34, endpoint 298736867 + 387420489 z. -/
def route331 : Chain :=
  ⟨⟨119225347858, 154618822656⟩, 34, [], 34⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119225347858 154618822656 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 50537 (mod 65536): B = 119232425746 (mod 154618822656), clock 34, endpoint 896263805 + 1162261467 z. -/
def route332 : Chain :=
  ⟨⟨119232425746, 154618822656⟩, 34, [], 34⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119232425746 154618822656 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 50716 (mod 65536): B = 119654739730 (mod 154618822656), clock 34, endpoint 2698314950 + 3486784401 z. -/
def route333 : Chain :=
  ⟨⟨119654739730, 154618822656⟩, 34, [], 34⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119654739730 154618822656 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 50779 (mod 65536): B = 119803375378 (mod 154618822656), clock 34, endpoint 300185201 + 387420489 z. -/
def route334 : Chain :=
  ⟨⟨119803375378, 154618822656⟩, 34, [], 34⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119803375378 154618822656 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 50786 (mod 65536): B = 119819890450 (mod 154618822656), clock 34, endpoint 900679745 + 1162261467 z. -/
def route335 : Chain :=
  ⟨⟨119819890450, 154618822656⟩, 34, [], 34⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119819890450 154618822656 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 50811 (mod 65536): B = 119878872850 (mod 154618822656), clock 34, endpoint 8110108010 + 10460353203 z. -/
def route336 : Chain :=
  ⟨⟨119878872850, 154618822656⟩, 34, [], 34⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119878872850 154618822656 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 50897 (mod 65536): B = 120081772306 (mod 154618822656), clock 34, endpoint 902648297 + 1162261467 z. -/
def route337 : Chain :=
  ⟨⟨120081772306, 154618822656⟩, 34, [], 34⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 120081772306 154618822656 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 51210 (mod 65536): B = 120820231954 (mod 154618822656), clock 34, endpoint 2724597776 + 3486784401 z. -/
def route338 : Chain :=
  ⟨⟨120820231954, 154618822656⟩, 34, [], 34⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 120820231954 154618822656 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 51288 (mod 65536): B = 121004257042 (mod 154618822656), clock 34, endpoint 303194189 + 387420489 z. -/
def route339 : Chain :=
  ⟨⟨121004257042, 154618822656⟩, 34, [], 34⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121004257042 154618822656 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 51319 (mod 65536): B = 121077395218 (mod 154618822656), clock 34, endpoint 2730397025 + 3486784401 z. -/
def route340 : Chain :=
  ⟨⟨121077395218, 154618822656⟩, 34, [], 34⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121077395218 154618822656 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 51473 (mod 65536): B = 121440726802 (mod 154618822656), clock 34, endpoint 912863486 + 1162261467 z. -/
def route341 : Chain :=
  ⟨⟨121440726802, 154618822656⟩, 34, [], 34⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121440726802 154618822656 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 51932 (mod 65536): B = 122523643666 (mod 154618822656), clock 34, endpoint 921003716 + 1162261467 z. -/
def route342 : Chain :=
  ⟨⟨122523643666, 154618822656⟩, 34, [], 34⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122523643666 154618822656 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 51979 (mod 65536): B = 122634530578 (mod 154618822656), clock 34, endpoint 307279082 + 387420489 z. -/
def route343 : Chain :=
  ⟨⟨122634530578, 154618822656⟩, 34, [], 34⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122634530578 154618822656 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 51998 (mod 65536): B = 122679357202 (mod 154618822656), clock 34, endpoint 307391402 + 387420489 z. -/
def route344 : Chain :=
  ⟨⟨122679357202, 154618822656⟩, 34, [], 34⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122679357202 154618822656 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 52097 (mod 65536): B = 122912927506 (mod 154618822656), clock 34, endpoint 923929940 + 1162261467 z. -/
def route345 : Chain :=
  ⟨⟨122912927506, 154618822656⟩, 34, [], 34⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122912927506 154618822656 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 52281 (mod 65536): B = 123347037970 (mod 154618822656), clock 34, endpoint 309064376 + 387420489 z. -/
def route346 : Chain :=
  ⟨⟨123347037970, 154618822656⟩, 34, [], 34⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123347037970 154618822656 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 52763 (mod 65536): B = 124484218642 (mod 154618822656), clock 34, endpoint 935741252 + 1162261467 z. -/
def route347 : Chain :=
  ⟨⟨124484218642, 154618822656⟩, 34, [], 34⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 124484218642 154618822656 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 53094 (mod 65536): B = 125265145618 (mod 154618822656), clock 34, endpoint 941611439 + 1162261467 z. -/
def route348 : Chain :=
  ⟨⟨125265145618, 154618822656⟩, 34, [], 34⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125265145618 154618822656 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 53154 (mod 65536): B = 125406703378 (mod 154618822656), clock 34, endpoint 314225174 + 387420489 z. -/
def route349 : Chain :=
  ⟨⟨125406703378, 154618822656⟩, 34, [], 34⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125406703378 154618822656 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 53185 (mod 65536): B = 125479841554 (mod 154618822656), clock 34, endpoint 2829675890 + 3486784401 z. -/
def route350 : Chain :=
  ⟨⟨125479841554, 154618822656⟩, 34, [], 34⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125479841554 154618822656 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 53196 (mod 65536): B = 125505793810 (mod 154618822656), clock 34, endpoint 104824487 + 129140163 z. -/
def route351 : Chain :=
  ⟨⟨125505793810, 154618822656⟩, 34, [], 34⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125505793810 154618822656 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 53339 (mod 65536): B = 125843173138 (mod 154618822656), clock 34, endpoint 945956441 + 1162261467 z. -/
def route352 : Chain :=
  ⟨⟨125843173138, 154618822656⟩, 34, [], 34⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125843173138 154618822656 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 53800 (mod 65536): B = 126930808594 (mod 154618822656), clock 34, endpoint 106014683 + 129140163 z. -/
def route353 : Chain :=
  ⟨⟨126930808594, 154618822656⟩, 34, [], 34⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126930808594 154618822656 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 53889 (mod 65536): B = 127140785938 (mod 154618822656), clock 34, endpoint 318570176 + 387420489 z. -/
def route354 : Chain :=
  ⟨⟨127140785938, 154618822656⟩, 34, [], 34⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127140785938 154618822656 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 53961 (mod 65536): B = 127310655250 (mod 154618822656), clock 34, endpoint 956987426 + 1162261467 z. -/
def route355 : Chain :=
  ⟨⟨127310655250, 154618822656⟩, 34, [], 34⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127310655250 154618822656 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 54007 (mod 65536): B = 127419182866 (mod 154618822656), clock 34, endpoint 957803222 + 1162261467 z. -/
def route356 : Chain :=
  ⟨⟨127419182866, 154618822656⟩, 34, [], 34⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127419182866 154618822656 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 54266 (mod 65536): B = 128030240530 (mod 154618822656), clock 34, endpoint 320798837 + 387420489 z. -/
def route357 : Chain :=
  ⟨⟨128030240530, 154618822656⟩, 34, [], 34⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128030240530 154618822656 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 54518 (mod 65536): B = 128624783122 (mod 154618822656), clock 34, endpoint 966865655 + 1162261467 z. -/
def route358 : Chain :=
  ⟨⟨128624783122, 154618822656⟩, 34, [], 34⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128624783122 154618822656 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 54609 (mod 65536): B = 128839479058 (mod 154618822656), clock 34, endpoint 2905438538 + 3486784401 z. -/
def route359 : Chain :=
  ⟨⟨128839479058, 154618822656⟩, 34, [], 34⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128839479058 154618822656 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 55020 (mod 65536): B = 129809149714 (mod 154618822656), clock 34, endpoint 325256159 + 387420489 z. -/
def route360 : Chain :=
  ⟨⟨129809149714, 154618822656⟩, 34, [], 34⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129809149714 154618822656 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 55163 (mod 65536): B = 130146529042 (mod 154618822656), clock 34, endpoint 978304538 + 1162261467 z. -/
def route361 : Chain :=
  ⟨⟨130146529042, 154618822656⟩, 34, [], 34⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 130146529042 154618822656 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 55510 (mod 65536): B = 130965204754 (mod 154618822656), clock 34, endpoint 328152827 + 387420489 z. -/
def route362 : Chain :=
  ⟨⟨130965204754, 154618822656⟩, 34, [], 34⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 130965204754 154618822656 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 55636 (mod 65536): B = 131262476050 (mod 154618822656), clock 34, endpoint 328897685 + 387420489 z. -/
def route363 : Chain :=
  ⟨⟨131262476050, 154618822656⟩, 34, [], 34⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131262476050 154618822656 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 56119 (mod 65536): B = 132402016018 (mod 154618822656), clock 34, endpoint 2985776741 + 3486784401 z. -/
def route364 : Chain :=
  ⟨⟨132402016018, 154618822656⟩, 34, [], 34⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132402016018 154618822656 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 56126 (mod 65536): B = 132418531090 (mod 154618822656), clock 34, endpoint 331794353 + 387420489 z. -/
def route365 : Chain :=
  ⟨⟨132418531090, 154618822656⟩, 34, [], 34⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132418531090 154618822656 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 56135 (mod 65536): B = 132439764754 (mod 154618822656), clock 34, endpoint 995542670 + 1162261467 z. -/
def route366 : Chain :=
  ⟨⟨132439764754, 154618822656⟩, 34, [], 34⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132439764754 154618822656 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 56162 (mod 65536): B = 132503465746 (mod 154618822656), clock 34, endpoint 996021506 + 1162261467 z. -/
def route367 : Chain :=
  ⟨⟨132503465746, 154618822656⟩, 34, [], 34⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132503465746 154618822656 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 56449 (mod 65536): B = 133180583698 (mod 154618822656), clock 34, endpoint 1001111366 + 1162261467 z. -/
def route368 : Chain :=
  ⟨⟨133180583698, 154618822656⟩, 34, [], 34⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133180583698 154618822656 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 56465 (mod 65536): B = 133218332434 (mod 154618822656), clock 34, endpoint 333798374 + 387420489 z. -/
def route369 : Chain :=
  ⟨⟨133218332434, 154618822656⟩, 34, [], 34⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133218332434 154618822656 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 56826 (mod 65536): B = 134070038290 (mod 154618822656), clock 34, endpoint 1007797349 + 1162261467 z. -/
def route370 : Chain :=
  ⟨⟨134070038290, 154618822656⟩, 34, [], 34⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 134070038290 154618822656 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 56886 (mod 65536): B = 134211596050 (mod 154618822656), clock 34, endpoint 336287144 + 387420489 z. -/
def route371 : Chain :=
  ⟨⟨134211596050, 154618822656⟩, 34, [], 34⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 134211596050 154618822656 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 56928 (mod 65536): B = 134310686482 (mod 154618822656), clock 34, endpoint 112178477 + 129140163 z. -/
def route372 : Chain :=
  ⟨⟨134310686482, 154618822656⟩, 34, [], 34⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 134310686482 154618822656 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 56964 (mod 65536): B = 134395621138 (mod 154618822656), clock 34, endpoint 81829823717 + 94143178827 z. -/
def route373 : Chain :=
  ⟨⟨134395621138, 154618822656⟩, 34, [], 34⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 134395621138 154618822656 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 57162 (mod 65536): B = 134862761746 (mod 154618822656), clock 34, endpoint 3041268626 + 3486784401 z. -/
def route374 : Chain :=
  ⟨⟨134862761746, 154618822656⟩, 34, [], 34⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 134862761746 154618822656 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 57483 (mod 65536): B = 135620095762 (mod 154618822656), clock 34, endpoint 339816350 + 387420489 z. -/
def route375 : Chain :=
  ⟨⟨135620095762, 154618822656⟩, 34, [], 34⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135620095762 154618822656 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 57502 (mod 65536): B = 135664922386 (mod 154618822656), clock 34, endpoint 339928670 + 387420489 z. -/
def route376 : Chain :=
  ⟨⟨135664922386, 154618822656⟩, 34, [], 34⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135664922386 154618822656 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 57550 (mod 65536): B = 135778168594 (mod 154618822656), clock 34, endpoint 113404142 + 129140163 z. -/
def route377 : Chain :=
  ⟨⟨135778168594, 154618822656⟩, 34, [], 34⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135778168594 154618822656 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 57561 (mod 65536): B = 135804120850 (mod 154618822656), clock 34, endpoint 1020832355 + 1162261467 z. -/
def route378 : Chain :=
  ⟨⟨135804120850, 154618822656⟩, 34, [], 34⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135804120850 154618822656 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 57596 (mod 65536): B = 135886696210 (mod 154618822656), clock 34, endpoint 340484357 + 387420489 z. -/
def route379 : Chain :=
  ⟨⟨135886696210, 154618822656⟩, 34, [], 34⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135886696210 154618822656 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 57671 (mod 65536): B = 136063643410 (mod 154618822656), clock 34, endpoint 3068349518 + 3486784401 z. -/
def route380 : Chain :=
  ⟨⟨136063643410, 154618822656⟩, 34, [], 34⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136063643410 154618822656 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 57897 (mod 65536): B = 136596844306 (mod 154618822656), clock 34, endpoint 27723362798 + 31381059609 z. -/
def route381 : Chain :=
  ⟨⟨136596844306, 154618822656⟩, 34, [], 34⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136596844306 154618822656 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 57992 (mod 65536): B = 136820977426 (mod 154618822656), clock 34, endpoint 342825338 + 387420489 z. -/
def route382 : Chain :=
  ⟨⟨136820977426, 154618822656⟩, 34, [], 34⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136820977426 154618822656 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 57998 (mod 65536): B = 136835133202 (mod 154618822656), clock 34, endpoint 342860807 + 387420489 z. -/
def route383 : Chain :=
  ⟨⟨136835133202, 154618822656⟩, 34, [], 34⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136835133202 154618822656 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 58199 (mod 65536): B = 137309351698 (mod 154618822656), clock 34, endpoint 344049032 + 387420489 z. -/
def route384 : Chain :=
  ⟨⟨137309351698, 154618822656⟩, 34, [], 34⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137309351698 154618822656 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 58273 (mod 65536): B = 137483939602 (mod 154618822656), clock 34, endpoint 1033459463 + 1162261467 z. -/
def route385 : Chain :=
  ⟨⟨137483939602, 154618822656⟩, 34, [], 34⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137483939602 154618822656 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 58811 (mod 65536): B = 138753240850 (mod 154618822656), clock 34, endpoint 3129002198 + 3486784401 z. -/
def route386 : Chain :=
  ⟨⟨138753240850, 154618822656⟩, 34, [], 34⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138753240850 154618822656 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 58849 (mod 65536): B = 138842894098 (mod 154618822656), clock 34, endpoint 1043674652 + 1162261467 z. -/
def route387 : Chain :=
  ⟨⟨138842894098, 154618822656⟩, 34, [], 34⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138842894098 154618822656 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 59185 (mod 65536): B = 139635617554 (mod 154618822656), clock 34, endpoint 3148900535 + 3486784401 z. -/
def route388 : Chain :=
  ⟨⟨139635617554, 154618822656⟩, 34, [], 34⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139635617554 154618822656 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 59416 (mod 65536): B = 140180614930 (mod 154618822656), clock 34, endpoint 117081137 + 129140163 z. -/
def route389 : Chain :=
  ⟨⟨140180614930, 154618822656⟩, 34, [], 34⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140180614930 154618822656 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 59735 (mod 65536): B = 140933230354 (mod 154618822656), clock 34, endpoint 1059387599 + 1162261467 z. -/
def route390 : Chain :=
  ⟨⟨140933230354, 154618822656⟩, 34, [], 34⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140933230354 154618822656 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 59850 (mod 65536): B = 141204549394 (mod 154618822656), clock 34, endpoint 1061427089 + 1162261467 z. -/
def route391 : Chain :=
  ⟨⟨141204549394, 154618822656⟩, 34, [], 34⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141204549394 154618822656 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 59864 (mod 65536): B = 141237579538 (mod 154618822656), clock 34, endpoint 353891792 + 387420489 z. -/
def route392 : Chain :=
  ⟨⟨141237579538, 154618822656⟩, 34, [], 34⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141237579538 154618822656 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 59894 (mod 65536): B = 141308358418 (mod 154618822656), clock 34, endpoint 1062207416 + 1162261467 z. -/
def route393 : Chain :=
  ⟨⟨141308358418, 154618822656⟩, 34, [], 34⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141308358418 154618822656 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 60486 (mod 65536): B = 142705061650 (mod 154618822656), clock 34, endpoint 357568787 + 387420489 z. -/
def route394 : Chain :=
  ⟨⟨142705061650, 154618822656⟩, 34, [], 34⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142705061650 154618822656 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 60489 (mod 65536): B = 142712139538 (mod 154618822656), clock 34, endpoint 1072759565 + 1162261467 z. -/
def route395 : Chain :=
  ⟨⟨142712139538, 154618822656⟩, 34, [], 34⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142712139538 154618822656 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 60583 (mod 65536): B = 142933913362 (mod 154618822656), clock 34, endpoint 9669839636 + 10460353203 z. -/
def route396 : Chain :=
  ⟨⟨142933913362, 154618822656⟩, 34, [], 34⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142933913362 154618822656 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 60649 (mod 65536): B = 143089626898 (mod 154618822656), clock 34, endpoint 3226791350 + 3486784401 z. -/
def route397 : Chain :=
  ⟨⟨143089626898, 154618822656⟩, 34, [], 34⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143089626898 154618822656 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 60778 (mod 65536): B = 143393976082 (mod 154618822656), clock 34, endpoint 3233654678 + 3486784401 z. -/
def route398 : Chain :=
  ⟨⟨143393976082, 154618822656⟩, 34, [], 34⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143393976082 154618822656 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 60856 (mod 65536): B = 143578001170 (mod 154618822656), clock 34, endpoint 1079268200 + 1162261467 z. -/
def route399 : Chain :=
  ⟨⟨143578001170, 154618822656⟩, 34, [], 34⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143578001170 154618822656 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 60886 (mod 65536): B = 143648780050 (mod 154618822656), clock 34, endpoint 119977805 + 129140163 z. -/
def route400 : Chain :=
  ⟨⟨143648780050, 154618822656⟩, 34, [], 34⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143648780050 154618822656 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 61240 (mod 65536): B = 144483970834 (mod 154618822656), clock 34, endpoint 362026109 + 387420489 z. -/
def route401 : Chain :=
  ⟨⟨144483970834, 154618822656⟩, 34, [], 34⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144483970834 154618822656 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 61262 (mod 65536): B = 144535875346 (mod 154618822656), clock 34, endpoint 1086468491 + 1162261467 z. -/
def route402 : Chain :=
  ⟨⟨144535875346, 154618822656⟩, 34, [], 34⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144535875346 154618822656 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 61425 (mod 65536): B = 144920440594 (mod 154618822656), clock 34, endpoint 1089359246 + 1162261467 z. -/
def route403 : Chain :=
  ⟨⟨144920440594, 154618822656⟩, 34, [], 34⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144920440594 154618822656 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 61670 (mod 65536): B = 145498468114 (mod 154618822656), clock 34, endpoint 1093704248 + 1162261467 z. -/
def route404 : Chain :=
  ⟨⟨145498468114, 154618822656⟩, 34, [], 34⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145498468114 154618822656 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 61724 (mod 65536): B = 145625870098 (mod 154618822656), clock 34, endpoint 364887308 + 387420489 z. -/
def route405 : Chain :=
  ⟨⟨145625870098, 154618822656⟩, 34, [], 34⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145625870098 154618822656 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 61730 (mod 65536): B = 145640025874 (mod 154618822656), clock 34, endpoint 364922777 + 387420489 z. -/
def route406 : Chain :=
  ⟨⟨145640025874, 154618822656⟩, 34, [], 34⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145640025874 154618822656 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 62025 (mod 65536): B = 146336018194 (mod 154618822656), clock 34, endpoint 3300000203 + 3486784401 z. -/
def route407 : Chain :=
  ⟨⟨146336018194, 154618822656⟩, 34, [], 34⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146336018194 154618822656 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 62468 (mod 65536): B = 147381186322 (mod 154618822656), clock 34, endpoint 1107856541 + 1162261467 z. -/
def route408 : Chain :=
  ⟨⟨147381186322, 154618822656⟩, 34, [], 34⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147381186322 154618822656 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 62974 (mod 65536): B = 148574990098 (mod 154618822656), clock 34, endpoint 372276767 + 387420489 z. -/
def route409 : Chain :=
  ⟨⟨148574990098, 154618822656⟩, 34, [], 34⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148574990098 154618822656 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 63100 (mod 65536): B = 148872261394 (mod 154618822656), clock 34, endpoint 373021625 + 387420489 z. -/
def route410 : Chain :=
  ⟨⟨148872261394, 154618822656⟩, 34, [], 34⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148872261394 154618822656 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 63128 (mod 65536): B = 148938321682 (mod 154618822656), clock 34, endpoint 1119561446 + 1162261467 z. -/
def route411 : Chain :=
  ⟨⟨148938321682, 154618822656⟩, 34, [], 34⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148938321682 154618822656 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 63148 (mod 65536): B = 148985507602 (mod 154618822656), clock 34, endpoint 124435127 + 129140163 z. -/
def route412 : Chain :=
  ⟨⟨148985507602, 154618822656⟩, 34, [], 34⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148985507602 154618822656 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 63175 (mod 65536): B = 149049208594 (mod 154618822656), clock 34, endpoint 373464992 + 387420489 z. -/
def route413 : Chain :=
  ⟨⟨149049208594, 154618822656⟩, 34, [], 34⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149049208594 154618822656 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 63374 (mod 65536): B = 149518708498 (mod 154618822656), clock 34, endpoint 124880465 + 129140163 z. -/
def route414 : Chain :=
  ⟨⟨149518708498, 154618822656⟩, 34, [], 34⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149518708498 154618822656 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 63596 (mod 65536): B = 150042472210 (mod 154618822656), clock 34, endpoint 375953762 + 387420489 z. -/
def route415 : Chain :=
  ⟨⟨150042472210, 154618822656⟩, 34, [], 34⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150042472210 154618822656 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 63638 (mod 65536): B = 150141562642 (mod 154618822656), clock 34, endpoint 125400683 + 129140163 z. -/
def route416 : Chain :=
  ⟨⟨150141562642, 154618822656⟩, 34, [], 34⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150141562642 154618822656 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 63929 (mod 65536): B = 150828117778 (mod 154618822656), clock 34, endpoint 377922314 + 387420489 z. -/
def route417 : Chain :=
  ⟨⟨150828117778, 154618822656⟩, 34, [], 34⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150828117778 154618822656 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 64161 (mod 65536): B = 151375474450 (mod 154618822656), clock 34, endpoint 3413644175 + 3486784401 z. -/
def route418 : Chain :=
  ⟨⟨151375474450, 154618822656⟩, 34, [], 34⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151375474450 154618822656 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 64251 (mod 65536): B = 151587811090 (mod 154618822656), clock 34, endpoint 3418432544 + 3486784401 z. -/
def route419 : Chain :=
  ⟨⟨151587811090, 154618822656⟩, 34, [], 34⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151587811090 154618822656 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 64392 (mod 65536): B = 151920471826 (mod 154618822656), clock 34, endpoint 126886457 + 129140163 z. -/
def route420 : Chain :=
  ⟨⟨151920471826, 154618822656⟩, 34, [], 34⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151920471826 154618822656 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 64673 (mod 65536): B = 152583434002 (mod 154618822656), clock 34, endpoint 10322654033 + 10460353203 z. -/
def route421 : Chain :=
  ⟨⟨152583434002, 154618822656⟩, 34, [], 34⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 152583434002 154618822656 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 64711 (mod 65536): B = 152673087250 (mod 154618822656), clock 34, endpoint 1147635479 + 1162261467 z. -/
def route422 : Chain :=
  ⟨⟨152673087250, 154618822656⟩, 34, [], 34⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 152673087250 154618822656 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 64788 (mod 65536): B = 152854753042 (mod 154618822656), clock 34, endpoint 127666784 + 129140163 z. -/
def route423 : Chain :=
  ⟨⟨152854753042, 154618822656⟩, 34, [], 34⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 152854753042 154618822656 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 65220 (mod 65536): B = 153873968914 (mod 154618822656), clock 34, endpoint 1156662443 + 1162261467 z. -/
def route424 : Chain :=
  ⟨⟨153873968914, 154618822656⟩, 34, [], 34⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 153873968914 154618822656 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 65240 (mod 65536): B = 153921154834 (mod 154618822656), clock 34, endpoint 128557460 + 129140163 z. -/
def route425 : Chain :=
  ⟨⟨153921154834, 154618822656⟩, 34, [], 34⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 153921154834 154618822656 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 65418 (mod 65536): B = 154341109522 (mod 154618822656), clock 34, endpoint 386724638 + 387420489 z. -/
def route426 : Chain :=
  ⟨⟨154341109522, 154618822656⟩, 34, [], 34⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 154341109522 154618822656 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 65462 (mod 65536): B = 154444918546 (mod 154618822656), clock 34, endpoint 386984747 + 387420489 z. -/
def route427 : Chain :=
  ⟨⟨154444918546, 154618822656⟩, 34, [], 34⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 154444918546 154618822656 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 65465 (mod 65536): B = 154451996434 (mod 154618822656), clock 34, endpoint 1161007445 + 1162261467 z. -/
def route428 : Chain :=
  ⟨⟨154451996434, 154618822656⟩, 34, [], 34⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 154451996434 154618822656 :=
  path (face J) hinv route428 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow12Depth16
