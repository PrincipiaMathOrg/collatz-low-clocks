import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,4) depth 17: 741 merged classes

Row (2,4) is `B = 6418 + 9216 n` (mali's V J map n-70e7a5cbda).
Depth <= 16 merged classes were formalized separately
(UnifiedMergedRow4, UnifiedMergedRow4Depth12, UnifiedMergedRow4Depth13,
UnifiedMergedRow4Depth14, UnifiedMergedRow4Depth15,
UnifiedMergedRow4Depth17); these are the
minimal equal-clock merged classes at depth 17, excluding largest
subclasses:
n = 540, 628, 908, 997, 1248, 1362, 1448, 1455, 1474, 1501, 1554, 1666, 1669, 1783, 2005, 2026, 2057, 2095, 2215, 2344, 2587, 2682, 2730, 2889, 2962, 3029, 3643, 4037, 4320, 4483, 4573, 4666, 5092, 5113, 5289, 5507, 5621, 5657, 5658, 5741, 6018, 6021, 6191, 6305, 6699, 6815, 6866, 7042, 7184, 7185, 7439, 7636, 7941, 8058, 8061, 8467, 8901, 9582, 9925, 10431, 10465, 10603, 10727, 10824, 10919, 11050, 11133, 11181, 11200, 11295, 11507, 11678, 11741, 11849, 11961, 12104, 12581, 13317, 13537, 13783, 14109, 14330, 14649, 14874, 15008, 15227, 15232, 15241, 15405, 15609, 16309, 16401, 16402, 16655, 16992, 17055, 17118, 17803, 17929, 18098, 18301, 18514, 18533, 18573, 18681, 18706, 19288, 19503, 19589, 20265, 20417, 20778, 20781, 21076, 21113, 21282, 21342, 21437, 21454, 21459, 21853, 22377, 22754, 23209, 23840, 24104, 24225, 24253, 24449, 24451, 24510, 24736, 24745, 24927, 24941, 24971, 25079, 25525, 25619, 25757, 25835, 25978, 26209, 26287, 26437, 26718, 26889, 26895, 27712, 27869, 28013, 28050, 28309, 28314, 28354, 28505, 28923, 29013, 29032, 29125, 29146, 29317, 29429, 29634, 29657, 30055, 30059, 30338, 30381, 30389, 30878, 30963, 31016, 31104, 31381, 31413, 31977, 32047, 32272, 32838, 32847, 32997, 33057, 33165, 33183, 33216, 33289, 33311, 33408, 33442, 33618, 33669, 33860, 33950, 33953, 34345, 34408, 34429, 34693, 34835, 35371, 35706, 35878, 36035, 36127, 36237, 36318, 36329, 36445, 36496, 36845, 36898, 36929, 36948, 37179, 37373, 38249, 38254, 38701, 38836, 38962, 39102, 39103, 39157, 39209, 39246, 39484, 39517, 40125, 40229, 40233, 40282, 40321, 40680, 41253, 41363, 41489, 41529, 41872, 42174, 42324, 42433, 42625, 42752, 42782, 42809, 43023, 43405, 43625, 43712, 44186, 44269, 44581, 44638, 44864, 45035, 45213, 45231, 45335, 45713, 45824, 45830, 46015, 46069, 46089, 46146, 46496, 46562, 46685, 46784, 46898, 47245, 47571, 48375, 48429, 48462, 48562, 48594, 48788, 48827, 49342, 49450, 49562, 49897, 49990, 50190, 50206, 50523, 50525, 50599, 50680, 50768, 51089, 51424, 51472, 51538, 51650, 51969, 51999, 52100, 52295, 52328, 52929, 52948, 53074, 53182, 53408, 54081, 54366, 54400, 54447, 54671, 54763, 55035, 55041, 55334, 55713, 55939, 56001, 56005, 56210, 56290, 56354, 56381, 56745, 56800, 57076, 57285, 57454, 57989, 58550, 58667, 58855, 58866, 58869, 59206, 59321, 59433, 59513, 59625, 59765, 59792, 59985, 60186, 60189, 60245, 60526, 60641, 60669, 60689, 60921, 61186, 61269, 61839, 61938, 62056, 62117, 62285, 62625, 62674, 63072, 63202, 63298, 63616, 63617, 63977, 64068, 64258, 64378, 64825, 64899, 65001, 65189, 65370, 65565, 65734, 65757, 65954, 66017, 67538, 67539, 67767, 67829, 67831, 68222, 68283, 68562, 68650, 69009, 69044, 69077, 69102, 69309, 69362, 69520, 69554, 69818, 69917, 70514, 70517, 70541, 71221, 71288, 71471, 71722, 71896, 71942, 71957, 72004, 72289, 72317, 72357, 72833, 72846, 73090, 73197, 73243, 73550, 73797, 73821, 74361, 74720, 75003, 75020, 75029, 75117, 75170, 75736, 75741, 75951, 76002, 76057, 76437, 76473, 76478, 76665, 76980, 77056, 77101, 77493, 77508, 77888, 78226, 78318, 78402, 78737, 78770, 78773, 78996, 79123, 79134, 79189, 79241, 79301, 79418, 79716, 80147, 80298, 80493, 80524, 80687, 80713, 80911, 81054, 81183, 81963, 82197, 82301, 82365, 82411, 82484, 83038, 83259, 83435, 83578, 83596, 83623, 83937, 84439, 84448, 84655, 84962, 85074, 85437, 85695, 86009, 86216, 86273, 86313, 86430, 86650, 86932, 87105, 87222, 87367, 87443, 87471, 87593, 87669, 87762, 88297, 88299, 88354, 88397, 88485, 88635, 88722, 88837, 89024, 89514, 89707, 89997, 90324, 90728, 90949, 91042, 91401, 91468, 91577, 91677, 91720, 91794, 91909, 91910, 92436, 92750, 92819, 92928, 92987, 93277, 93378, 93530, 93665, 94226, 94239, 94334, 94792, 94857, 95490, 95741, 95934, 96168, 96301, 96322, 96439, 96743, 96783, 96921, 96997, 97311, 97338, 97562, 97565, 97858, 98192, 98241, 98304, 98325, 98413, 98453, 98589, 98869, 99091, 99322, 99373, 99493, 100002, 100511, 100741, 100845, 101419, 101618, 101869, 102145, 102191, 102238, 102567, 102664, 102770, 103406, 103494, 104105, 104183, 104299, 104350, 104518, 104521, 104549, 104857, 105090, 105151, 105197, 105310, 105429, 105763, 105768, 106053, 106170, 106196, 106402, 106503, 106521, 106553, 106782, 107066, 107100, 107301, 107349, 107371, 107409, 107458, 107521, 107630, 107806, 107949, 108141, 108365, 108500, 108928, 109173, 109333, 109442, 109497, 109609, 109928, 110042, 110813, 111033, 111134, 111362, 111367, 111645, 111783, 111814, 112322, 112613, 112615, 112725, 113000, 113006, 113120, 113346, 113434, 113461, 113886, 114078, 114112, 114124, 114169, 114249, 114302, 114313, 114539, 114602, 114642, 114725, 114747, 114828, 115546, 115738, 115922, 116533, 116738, 116825, 117165, 117190, 117373, 117392, 117437, 117844, 118145, 118296, 118379, 118560, 118567, 118826, 118949, 119145, 119202, 119897, 120181, 120421, 120464, 120633, 120635, 120693, 120916, 121029, 121161, 121257, 121597, 121659, 121902, 122217, 122337, 122606, 123010, 123102, 123141, 123329, 123462, 123688, 123701, 123913, 123973, 124202, 125082, 125320, 125497, 125509, 125672, 125735, 125967, 126024, 126042, 126521, 126609, 126724, 127194, 127321, 127513, 127541, 127777, 128154, 128160, 128473, 128671, 128789, 128826, 129040, 129085, 129114, 129311, 129492, 129681, 129858, 130027, 130493, 130700, 130926, 131049 (mod 131072).
Arms `B` and `9B-1` meet at equal clock 27, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 741/131072 of row parameter,
pairwise disjoint, disjoint from depth <= 16 classes and from mali's
largest paid row-4 class `n = 239 (mod 256)` (the 4 further depth-17
minimal classes n = 6383, 36591, 120047, 124143 excluded as largest subclasses). Ternary overlap not computed, no
net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow4Depth17
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 540 (mod 131072): B = 4983058 (mod 1207959552), clock 27, endpoint 1598183 + 387420489 z. -/
def route0 : Chain :=
  ⟨⟨4983058, 1207959552⟩, 27, [], 27⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4983058 1207959552 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 628 (mod 131072): B = 5794066 (mod 1207959552), clock 27, endpoint 1858292 + 387420489 z. -/
def route1 : Chain :=
  ⟨⟨5794066, 1207959552⟩, 27, [], 27⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5794066 1207959552 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 908 (mod 131072): B = 8374546 (mod 1207959552), clock 27, endpoint 895304 + 129140163 z. -/
def route2 : Chain :=
  ⟨⟨8374546, 1207959552⟩, 27, [], 27⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8374546 1207959552 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 997 (mod 131072): B = 9194770 (mod 1207959552), clock 27, endpoint 327665 + 43046721 z. -/
def route3 : Chain :=
  ⟨⟨9194770, 1207959552⟩, 27, [], 27⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9194770 1207959552 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 1248 (mod 131072): B = 11507986 (mod 1207959552), clock 27, endpoint 1230293 + 129140163 z. -/
def route4 : Chain :=
  ⟨⟨11507986, 1207959552⟩, 27, [], 27⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11507986 1207959552 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1362 (mod 131072): B = 12558610 (mod 1207959552), clock 27, endpoint 1342613 + 129140163 z. -/
def route5 : Chain :=
  ⟨⟨12558610, 1207959552⟩, 27, [], 27⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12558610 1207959552 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1448 (mod 131072): B = 13351186 (mod 1207959552), clock 27, endpoint 1427345 + 129140163 z. -/
def route6 : Chain :=
  ⟨⟨13351186, 1207959552⟩, 27, [], 27⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13351186 1207959552 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1455 (mod 131072): B = 13415698 (mod 1207959552), clock 27, endpoint 478082 + 43046721 z. -/
def route7 : Chain :=
  ⟨⟨13415698, 1207959552⟩, 27, [], 27⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13415698 1207959552 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1474 (mod 131072): B = 13590802 (mod 1207959552), clock 27, endpoint 1452962 + 129140163 z. -/
def route8 : Chain :=
  ⟨⟨13590802, 1207959552⟩, 27, [], 27⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13590802 1207959552 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1501 (mod 131072): B = 13839634 (mod 1207959552), clock 27, endpoint 1479566 + 129140163 z. -/
def route9 : Chain :=
  ⟨⟨13839634, 1207959552⟩, 27, [], 27⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13839634 1207959552 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 1554 (mod 131072): B = 14328082 (mod 1207959552), clock 27, endpoint 4595348 + 387420489 z. -/
def route10 : Chain :=
  ⟨⟨14328082, 1207959552⟩, 27, [], 27⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14328082 1207959552 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 1666 (mod 131072): B = 15360274 (mod 1207959552), clock 27, endpoint 1642133 + 129140163 z. -/
def route11 : Chain :=
  ⟨⟨15360274, 1207959552⟩, 27, [], 27⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15360274 1207959552 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 1669 (mod 131072): B = 15387922 (mod 1207959552), clock 27, endpoint 548363 + 43046721 z. -/
def route12 : Chain :=
  ⟨⟨15387922, 1207959552⟩, 27, [], 27⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15387922 1207959552 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 1783 (mod 131072): B = 16438546 (mod 1207959552), clock 27, endpoint 585803 + 43046721 z. -/
def route13 : Chain :=
  ⟨⟨16438546, 1207959552⟩, 27, [], 27⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16438546 1207959552 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 2005 (mod 131072): B = 18484498 (mod 1207959552), clock 27, endpoint 5928410 + 387420489 z. -/
def route14 : Chain :=
  ⟨⟨18484498, 1207959552⟩, 27, [], 27⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18484498 1207959552 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 2026 (mod 131072): B = 18678034 (mod 1207959552), clock 27, endpoint 221870 + 14348907 z. -/
def route15 : Chain :=
  ⟨⟨18678034, 1207959552⟩, 27, [], 27⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18678034 1207959552 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 2057 (mod 131072): B = 18963730 (mod 1207959552), clock 27, endpoint 18246323 + 1162261467 z. -/
def route16 : Chain :=
  ⟨⟨18963730, 1207959552⟩, 27, [], 27⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18963730 1207959552 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 2095 (mod 131072): B = 19313938 (mod 1207959552), clock 27, endpoint 76475 + 4782969 z. -/
def route17 : Chain :=
  ⟨⟨19313938, 1207959552⟩, 27, [], 27⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19313938 1207959552 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 2215 (mod 131072): B = 20419858 (mod 1207959552), clock 27, endpoint 242561 + 14348907 z. -/
def route18 : Chain :=
  ⟨⟨20419858, 1207959552⟩, 27, [], 27⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20419858 1207959552 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 2344 (mod 131072): B = 21608722 (mod 1207959552), clock 27, endpoint 2310140 + 129140163 z. -/
def route19 : Chain :=
  ⟨⟨21608722, 1207959552⟩, 27, [], 27⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21608722 1207959552 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 2587 (mod 131072): B = 23848210 (mod 1207959552), clock 27, endpoint 2549558 + 129140163 z. -/
def route20 : Chain :=
  ⟨⟨23848210, 1207959552⟩, 27, [], 27⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23848210 1207959552 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 2682 (mod 131072): B = 24723730 (mod 1207959552), clock 27, endpoint 2643158 + 129140163 z. -/
def route21 : Chain :=
  ⟨⟨24723730, 1207959552⟩, 27, [], 27⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24723730 1207959552 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 2730 (mod 131072): B = 25166098 (mod 1207959552), clock 27, endpoint 2690450 + 129140163 z. -/
def route22 : Chain :=
  ⟨⟨25166098, 1207959552⟩, 27, [], 27⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25166098 1207959552 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 2889 (mod 131072): B = 26631442 (mod 1207959552), clock 27, endpoint 2847107 + 129140163 z. -/
def route23 : Chain :=
  ⟨⟨26631442, 1207959552⟩, 27, [], 27⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26631442 1207959552 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 2962 (mod 131072): B = 27304210 (mod 1207959552), clock 27, endpoint 8757092 + 387420489 z. -/
def route24 : Chain :=
  ⟨⟨27304210, 1207959552⟩, 27, [], 27⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27304210 1207959552 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 3029 (mod 131072): B = 27921682 (mod 1207959552), clock 27, endpoint 995015 + 43046721 z. -/
def route25 : Chain :=
  ⟨⟨27921682, 1207959552⟩, 27, [], 27⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27921682 1207959552 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 3643 (mod 131072): B = 33580306 (mod 1207959552), clock 27, endpoint 3589994 + 129140163 z. -/
def route26 : Chain :=
  ⟨⟨33580306, 1207959552⟩, 27, [], 27⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33580306 1207959552 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 4037 (mod 131072): B = 37211410 (mod 1207959552), clock 27, endpoint 11934560 + 387420489 z. -/
def route27 : Chain :=
  ⟨⟨37211410, 1207959552⟩, 27, [], 27⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37211410 1207959552 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 4320 (mod 131072): B = 39819538 (mod 1207959552), clock 27, endpoint 12771047 + 387420489 z. -/
def route28 : Chain :=
  ⟨⟨39819538, 1207959552⟩, 27, [], 27⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39819538 1207959552 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 4483 (mod 131072): B = 41321746 (mod 1207959552), clock 27, endpoint 4417613 + 129140163 z. -/
def route29 : Chain :=
  ⟨⟨41321746, 1207959552⟩, 27, [], 27⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41321746 1207959552 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 4573 (mod 131072): B = 42151186 (mod 1207959552), clock 27, endpoint 500699 + 14348907 z. -/
def route30 : Chain :=
  ⟨⟨42151186, 1207959552⟩, 27, [], 27⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42151186 1207959552 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 4666 (mod 131072): B = 43008274 (mod 1207959552), clock 27, endpoint 1532639 + 43046721 z. -/
def route31 : Chain :=
  ⟨⟨43008274, 1207959552⟩, 27, [], 27⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43008274 1207959552 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 5092 (mod 131072): B = 46934290 (mod 1207959552), clock 27, endpoint 5017637 + 129140163 z. -/
def route32 : Chain :=
  ⟨⟨46934290, 1207959552⟩, 27, [], 27⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46934290 1207959552 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 5113 (mod 131072): B = 47127826 (mod 1207959552), clock 27, endpoint 5038328 + 129140163 z. -/
def route33 : Chain :=
  ⟨⟨47127826, 1207959552⟩, 27, [], 27⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47127826 1207959552 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 5289 (mod 131072): B = 48749842 (mod 1207959552), clock 27, endpoint 1737245 + 43046721 z. -/
def route34 : Chain :=
  ⟨⟨48749842, 1207959552⟩, 27, [], 27⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48749842 1207959552 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 5507 (mod 131072): B = 50758930 (mod 1207959552), clock 27, endpoint 16279562 + 387420489 z. -/
def route35 : Chain :=
  ⟨⟨50758930, 1207959552⟩, 27, [], 27⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50758930 1207959552 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 5621 (mod 131072): B = 51809554 (mod 1207959552), clock 27, endpoint 16616522 + 387420489 z. -/
def route36 : Chain :=
  ⟨⟨51809554, 1207959552⟩, 27, [], 27⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51809554 1207959552 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 5657 (mod 131072): B = 52141330 (mod 1207959552), clock 27, endpoint 16722929 + 387420489 z. -/
def route37 : Chain :=
  ⟨⟨52141330, 1207959552⟩, 27, [], 27⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52141330 1207959552 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 5658 (mod 131072): B = 52150546 (mod 1207959552), clock 27, endpoint 5575295 + 129140163 z. -/
def route38 : Chain :=
  ⟨⟨52150546, 1207959552⟩, 27, [], 27⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52150546 1207959552 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 5741 (mod 131072): B = 52915474 (mod 1207959552), clock 27, endpoint 1885691 + 43046721 z. -/
def route39 : Chain :=
  ⟨⟨52915474, 1207959552⟩, 27, [], 27⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52915474 1207959552 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 6018 (mod 131072): B = 55468306 (mod 1207959552), clock 27, endpoint 17789969 + 387420489 z. -/
def route40 : Chain :=
  ⟨⟨55468306, 1207959552⟩, 27, [], 27⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55468306 1207959552 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 6021 (mod 131072): B = 55495954 (mod 1207959552), clock 27, endpoint 5932946 + 129140163 z. -/
def route41 : Chain :=
  ⟨⟨55495954, 1207959552⟩, 27, [], 27⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55495954 1207959552 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 6191 (mod 131072): B = 57062674 (mod 1207959552), clock 27, endpoint 677828 + 14348907 z. -/
def route42 : Chain :=
  ⟨⟨57062674, 1207959552⟩, 27, [], 27⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57062674 1207959552 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 6305 (mod 131072): B = 58113298 (mod 1207959552), clock 27, endpoint 2070920 + 43046721 z. -/
def route43 : Chain :=
  ⟨⟨58113298, 1207959552⟩, 27, [], 27⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58113298 1207959552 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 6699 (mod 131072): B = 61744402 (mod 1207959552), clock 27, endpoint 6600953 + 129140163 z. -/
def route44 : Chain :=
  ⟨⟨61744402, 1207959552⟩, 27, [], 27⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61744402 1207959552 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 6815 (mod 131072): B = 62813458 (mod 1207959552), clock 27, endpoint 6715244 + 129140163 z. -/
def route45 : Chain :=
  ⟨⟨62813458, 1207959552⟩, 27, [], 27⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62813458 1207959552 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 6866 (mod 131072): B = 63283474 (mod 1207959552), clock 27, endpoint 6765491 + 129140163 z. -/
def route46 : Chain :=
  ⟨⟨63283474, 1207959552⟩, 27, [], 27⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63283474 1207959552 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 7042 (mod 131072): B = 64905490 (mod 1207959552), clock 27, endpoint 2312966 + 43046721 z. -/
def route47 : Chain :=
  ⟨⟨64905490, 1207959552⟩, 27, [], 27⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64905490 1207959552 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 7184 (mod 131072): B = 66214162 (mod 1207959552), clock 27, endpoint 21236411 + 387420489 z. -/
def route48 : Chain :=
  ⟨⟨66214162, 1207959552⟩, 27, [], 27⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66214162 1207959552 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 7185 (mod 131072): B = 66223378 (mod 1207959552), clock 27, endpoint 7079789 + 129140163 z. -/
def route49 : Chain :=
  ⟨⟨66223378, 1207959552⟩, 27, [], 27⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66223378 1207959552 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 7439 (mod 131072): B = 68564242 (mod 1207959552), clock 27, endpoint 2443349 + 43046721 z. -/
def route50 : Chain :=
  ⟨⟨68564242, 1207959552⟩, 27, [], 27⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68564242 1207959552 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 7636 (mod 131072): B = 70379794 (mod 1207959552), clock 27, endpoint 22572425 + 387420489 z. -/
def route51 : Chain :=
  ⟨⟨70379794, 1207959552⟩, 27, [], 27⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70379794 1207959552 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 7941 (mod 131072): B = 73190674 (mod 1207959552), clock 27, endpoint 7824647 + 129140163 z. -/
def route52 : Chain :=
  ⟨⟨73190674, 1207959552⟩, 27, [], 27⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73190674 1207959552 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 8058 (mod 131072): B = 74268946 (mod 1207959552), clock 27, endpoint 2646641 + 43046721 z. -/
def route53 : Chain :=
  ⟨⟨74268946, 1207959552⟩, 27, [], 27⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74268946 1207959552 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 8061 (mod 131072): B = 74296594 (mod 1207959552), clock 27, endpoint 7942880 + 129140163 z. -/
def route54 : Chain :=
  ⟨⟨74296594, 1207959552⟩, 27, [], 27⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74296594 1207959552 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 8467 (mod 131072): B = 78038290 (mod 1207959552), clock 27, endpoint 8342894 + 129140163 z. -/
def route55 : Chain :=
  ⟨⟨78038290, 1207959552⟩, 27, [], 27⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78038290 1207959552 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 8901 (mod 131072): B = 82038034 (mod 1207959552), clock 27, endpoint 26311493 + 387420489 z. -/
def route56 : Chain :=
  ⟨⟨82038034, 1207959552⟩, 27, [], 27⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82038034 1207959552 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 9582 (mod 131072): B = 88314130 (mod 1207959552), clock 27, endpoint 9441461 + 129140163 z. -/
def route57 : Chain :=
  ⟨⟨88314130, 1207959552⟩, 27, [], 27⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88314130 1207959552 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 9925 (mod 131072): B = 91475218 (mod 1207959552), clock 27, endpoint 3259802 + 43046721 z. -/
def route58 : Chain :=
  ⟨⟨91475218, 1207959552⟩, 27, [], 27⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91475218 1207959552 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 10431 (mod 131072): B = 96138514 (mod 1207959552), clock 27, endpoint 10277948 + 129140163 z. -/
def route59 : Chain :=
  ⟨⟨96138514, 1207959552⟩, 27, [], 27⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96138514 1207959552 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 10465 (mod 131072): B = 96451858 (mod 1207959552), clock 27, endpoint 10311446 + 129140163 z. -/
def route60 : Chain :=
  ⟨⟨96451858, 1207959552⟩, 27, [], 27⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96451858 1207959552 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 10603 (mod 131072): B = 97723666 (mod 1207959552), clock 27, endpoint 3482471 + 43046721 z. -/
def route61 : Chain :=
  ⟨⟨97723666, 1207959552⟩, 27, [], 27⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97723666 1207959552 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 10727 (mod 131072): B = 98866450 (mod 1207959552), clock 27, endpoint 3523196 + 43046721 z. -/
def route62 : Chain :=
  ⟨⟨98866450, 1207959552⟩, 27, [], 27⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98866450 1207959552 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 10824 (mod 131072): B = 99760402 (mod 1207959552), clock 27, endpoint 10665155 + 129140163 z. -/
def route63 : Chain :=
  ⟨⟨99760402, 1207959552⟩, 27, [], 27⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99760402 1207959552 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 10919 (mod 131072): B = 100635922 (mod 1207959552), clock 27, endpoint 1195418 + 14348907 z. -/
def route64 : Chain :=
  ⟨⟨100635922, 1207959552⟩, 27, [], 27⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100635922 1207959552 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 11050 (mod 131072): B = 101843218 (mod 1207959552), clock 27, endpoint 10887824 + 129140163 z. -/
def route65 : Chain :=
  ⟨⟨101843218, 1207959552⟩, 27, [], 27⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101843218 1207959552 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 11133 (mod 131072): B = 102608146 (mod 1207959552), clock 27, endpoint 1218845 + 14348907 z. -/
def route66 : Chain :=
  ⟨⟨102608146, 1207959552⟩, 27, [], 27⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102608146 1207959552 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 11181 (mod 131072): B = 103050514 (mod 1207959552), clock 27, endpoint 11016893 + 129140163 z. -/
def route67 : Chain :=
  ⟨⟨103050514, 1207959552⟩, 27, [], 27⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103050514 1207959552 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 11200 (mod 131072): B = 103225618 (mod 1207959552), clock 27, endpoint 11035613 + 129140163 z. -/
def route68 : Chain :=
  ⟨⟨103225618, 1207959552⟩, 27, [], 27⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103225618 1207959552 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 11295 (mod 131072): B = 104101138 (mod 1207959552), clock 27, endpoint 3709739 + 43046721 z. -/
def route69 : Chain :=
  ⟨⟨104101138, 1207959552⟩, 27, [], 27⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104101138 1207959552 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 11507 (mod 131072): B = 106054930 (mod 1207959552), clock 27, endpoint 3779363 + 43046721 z. -/
def route70 : Chain :=
  ⟨⟨106054930, 1207959552⟩, 27, [], 27⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106054930 1207959552 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 11678 (mod 131072): B = 107630866 (mod 1207959552), clock 27, endpoint 3835523 + 43046721 z. -/
def route71 : Chain :=
  ⟨⟨107630866, 1207959552⟩, 27, [], 27⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107630866 1207959552 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 11741 (mod 131072): B = 108211474 (mod 1207959552), clock 27, endpoint 3856214 + 43046721 z. -/
def route72 : Chain :=
  ⟨⟨108211474, 1207959552⟩, 27, [], 27⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108211474 1207959552 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 11849 (mod 131072): B = 109206802 (mod 1207959552), clock 27, endpoint 3891683 + 43046721 z. -/
def route73 : Chain :=
  ⟨⟨109206802, 1207959552⟩, 27, [], 27⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109206802 1207959552 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 11961 (mod 131072): B = 110238994 (mod 1207959552), clock 27, endpoint 3928466 + 43046721 z. -/
def route74 : Chain :=
  ⟨⟨110238994, 1207959552⟩, 27, [], 27⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110238994 1207959552 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 12104 (mod 131072): B = 111556882 (mod 1207959552), clock 27, endpoint 11926289 + 129140163 z. -/
def route75 : Chain :=
  ⟨⟨111556882, 1207959552⟩, 27, [], 27⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111556882 1207959552 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 12581 (mod 131072): B = 115952914 (mod 1207959552), clock 27, endpoint 12396260 + 129140163 z. -/
def route76 : Chain :=
  ⟨⟨115952914, 1207959552⟩, 27, [], 27⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115952914 1207959552 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 13317 (mod 131072): B = 122735890 (mod 1207959552), clock 27, endpoint 4373804 + 43046721 z. -/
def route77 : Chain :=
  ⟨⟨122735890, 1207959552⟩, 27, [], 27⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122735890 1207959552 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 13537 (mod 131072): B = 124763410 (mod 1207959552), clock 27, endpoint 40014506 + 387420489 z. -/
def route78 : Chain :=
  ⟨⟨124763410, 1207959552⟩, 27, [], 27⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 124763410 1207959552 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 13783 (mod 131072): B = 127030546 (mod 1207959552), clock 27, endpoint 13580543 + 129140163 z. -/
def route79 : Chain :=
  ⟨⟨127030546, 1207959552⟩, 27, [], 27⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127030546 1207959552 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 14109 (mod 131072): B = 130034962 (mod 1207959552), clock 27, endpoint 4633913 + 43046721 z. -/
def route80 : Chain :=
  ⟨⟨130034962, 1207959552⟩, 27, [], 27⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 130034962 1207959552 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 14330 (mod 131072): B = 132071698 (mod 1207959552), clock 27, endpoint 14119481 + 129140163 z. -/
def route81 : Chain :=
  ⟨⟨132071698, 1207959552⟩, 27, [], 27⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132071698 1207959552 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 14649 (mod 131072): B = 135011602 (mod 1207959552), clock 27, endpoint 14433779 + 129140163 z. -/
def route82 : Chain :=
  ⟨⟨135011602, 1207959552⟩, 27, [], 27⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135011602 1207959552 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 14874 (mod 131072): B = 137085202 (mod 1207959552), clock 27, endpoint 43966388 + 387420489 z. -/
def route83 : Chain :=
  ⟨⟨137085202, 1207959552⟩, 27, [], 27⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137085202 1207959552 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 15008 (mod 131072): B = 138320146 (mod 1207959552), clock 27, endpoint 14787488 + 129140163 z. -/
def route84 : Chain :=
  ⟨⟨138320146, 1207959552⟩, 27, [], 27⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138320146 1207959552 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 15227 (mod 131072): B = 140338450 (mod 1207959552), clock 27, endpoint 15003260 + 129140163 z. -/
def route85 : Chain :=
  ⟨⟨140338450, 1207959552⟩, 27, [], 27⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140338450 1207959552 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 15232 (mod 131072): B = 140384530 (mod 1207959552), clock 27, endpoint 135073676 + 1162261467 z. -/
def route86 : Chain :=
  ⟨⟨140384530, 1207959552⟩, 27, [], 27⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140384530 1207959552 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 15241 (mod 131072): B = 140467474 (mod 1207959552), clock 27, endpoint 5005685 + 43046721 z. -/
def route87 : Chain :=
  ⟨⟨140467474, 1207959552⟩, 27, [], 27⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140467474 1207959552 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 15405 (mod 131072): B = 141978898 (mod 1207959552), clock 27, endpoint 15178637 + 129140163 z. -/
def route88 : Chain :=
  ⟨⟨141978898, 1207959552⟩, 27, [], 27⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141978898 1207959552 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 15609 (mod 131072): B = 143858962 (mod 1207959552), clock 27, endpoint 46138889 + 387420489 z. -/
def route89 : Chain :=
  ⟨⟨143858962, 1207959552⟩, 27, [], 27⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143858962 1207959552 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 16309 (mod 131072): B = 150310162 (mod 1207959552), clock 27, endpoint 16069313 + 129140163 z. -/
def route90 : Chain :=
  ⟨⟨150310162, 1207959552⟩, 27, [], 27⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150310162 1207959552 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 16401 (mod 131072): B = 151158034 (mod 1207959552), clock 27, endpoint 48479870 + 387420489 z. -/
def route91 : Chain :=
  ⟨⟨151158034, 1207959552⟩, 27, [], 27⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151158034 1207959552 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 16402 (mod 131072): B = 151167250 (mod 1207959552), clock 27, endpoint 16160942 + 129140163 z. -/
def route92 : Chain :=
  ⟨⟨151167250, 1207959552⟩, 27, [], 27⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151167250 1207959552 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 16655 (mod 131072): B = 153498898 (mod 1207959552), clock 27, endpoint 16410215 + 129140163 z. -/
def route93 : Chain :=
  ⟨⟨153498898, 1207959552⟩, 27, [], 27⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 153498898 1207959552 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 16992 (mod 131072): B = 156604690 (mod 1207959552), clock 27, endpoint 5580749 + 43046721 z. -/
def route94 : Chain :=
  ⟨⟨156604690, 1207959552⟩, 27, [], 27⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 156604690 1207959552 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 17055 (mod 131072): B = 157185298 (mod 1207959552), clock 27, endpoint 5601440 + 43046721 z. -/
def route95 : Chain :=
  ⟨⟨157185298, 1207959552⟩, 27, [], 27⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 157185298 1207959552 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 17118 (mod 131072): B = 157765906 (mod 1207959552), clock 27, endpoint 16866389 + 129140163 z. -/
def route96 : Chain :=
  ⟨⟨157765906, 1207959552⟩, 27, [], 27⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 157765906 1207959552 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 17803 (mod 131072): B = 164078866 (mod 1207959552), clock 27, endpoint 1949033 + 14348907 z. -/
def route97 : Chain :=
  ⟨⟨164078866, 1207959552⟩, 27, [], 27⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 164078866 1207959552 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 17929 (mod 131072): B = 165240082 (mod 1207959552), clock 27, endpoint 17665436 + 129140163 z. -/
def route98 : Chain :=
  ⟨⟨165240082, 1207959552⟩, 27, [], 27⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 165240082 1207959552 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 18098 (mod 131072): B = 166797586 (mod 1207959552), clock 27, endpoint 17831945 + 129140163 z. -/
def route99 : Chain :=
  ⟨⟨166797586, 1207959552⟩, 27, [], 27⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 166797586 1207959552 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 18301 (mod 131072): B = 168668434 (mod 1207959552), clock 27, endpoint 6010652 + 43046721 z. -/
def route100 : Chain :=
  ⟨⟨168668434, 1207959552⟩, 27, [], 27⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 168668434 1207959552 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 18514 (mod 131072): B = 170631442 (mod 1207959552), clock 27, endpoint 18241814 + 129140163 z. -/
def route101 : Chain :=
  ⟨⟨170631442, 1207959552⟩, 27, [], 27⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 170631442 1207959552 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 18533 (mod 131072): B = 170806546 (mod 1207959552), clock 27, endpoint 6086846 + 43046721 z. -/
def route102 : Chain :=
  ⟨⟨170806546, 1207959552⟩, 27, [], 27⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 170806546 1207959552 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 18573 (mod 131072): B = 171175186 (mod 1207959552), clock 27, endpoint 18299945 + 129140163 z. -/
def route103 : Chain :=
  ⟨⟨171175186, 1207959552⟩, 27, [], 27⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 171175186 1207959552 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 18681 (mod 131072): B = 172170514 (mod 1207959552), clock 27, endpoint 165657170 + 1162261467 z. -/
def route104 : Chain :=
  ⟨⟨172170514, 1207959552⟩, 27, [], 27⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 172170514 1207959552 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 18706 (mod 131072): B = 172400914 (mod 1207959552), clock 27, endpoint 55292951 + 387420489 z. -/
def route105 : Chain :=
  ⟨⟨172400914, 1207959552⟩, 27, [], 27⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 172400914 1207959552 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 19288 (mod 131072): B = 177764626 (mod 1207959552), clock 27, endpoint 57013217 + 387420489 z. -/
def route106 : Chain :=
  ⟨⟨177764626, 1207959552⟩, 27, [], 27⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 177764626 1207959552 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 19503 (mod 131072): B = 179746066 (mod 1207959552), clock 27, endpoint 711713 + 4782969 z. -/
def route107 : Chain :=
  ⟨⟨179746066, 1207959552⟩, 27, [], 27⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 179746066 1207959552 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 19589 (mod 131072): B = 180538642 (mod 1207959552), clock 27, endpoint 19300970 + 129140163 z. -/
def route108 : Chain :=
  ⟨⟨180538642, 1207959552⟩, 27, [], 27⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 180538642 1207959552 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 20265 (mod 131072): B = 186768658 (mod 1207959552), clock 27, endpoint 179703056 + 1162261467 z. -/
def route109 : Chain :=
  ⟨⟨186768658, 1207959552⟩, 27, [], 27⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 186768658 1207959552 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 20417 (mod 131072): B = 188169490 (mod 1207959552), clock 27, endpoint 20116766 + 129140163 z. -/
def route110 : Chain :=
  ⟨⟨188169490, 1207959552⟩, 27, [], 27⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 188169490 1207959552 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 20778 (mod 131072): B = 191496466 (mod 1207959552), clock 27, endpoint 20472446 + 129140163 z. -/
def route111 : Chain :=
  ⟨⟨191496466, 1207959552⟩, 27, [], 27⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 191496466 1207959552 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 20781 (mod 131072): B = 191524114 (mod 1207959552), clock 27, endpoint 6825134 + 43046721 z. -/
def route112 : Chain :=
  ⟨⟨191524114, 1207959552⟩, 27, [], 27⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 191524114 1207959552 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 21076 (mod 131072): B = 194242834 (mod 1207959552), clock 27, endpoint 20766053 + 129140163 z. -/
def route113 : Chain :=
  ⟨⟨194242834, 1207959552⟩, 27, [], 27⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 194242834 1207959552 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 21113 (mod 131072): B = 194583826 (mod 1207959552), clock 27, endpoint 62407523 + 387420489 z. -/
def route114 : Chain :=
  ⟨⟨194583826, 1207959552⟩, 27, [], 27⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 194583826 1207959552 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 21282 (mod 131072): B = 196141330 (mod 1207959552), clock 27, endpoint 566163452 + 3486784401 z. -/
def route115 : Chain :=
  ⟨⟨196141330, 1207959552⟩, 27, [], 27⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 196141330 1207959552 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 21342 (mod 131072): B = 196694290 (mod 1207959552), clock 27, endpoint 21028133 + 129140163 z. -/
def route116 : Chain :=
  ⟨⟨196694290, 1207959552⟩, 27, [], 27⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 196694290 1207959552 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 21437 (mod 131072): B = 197569810 (mod 1207959552), clock 27, endpoint 2346860 + 14348907 z. -/
def route117 : Chain :=
  ⟨⟨197569810, 1207959552⟩, 27, [], 27⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 197569810 1207959552 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 21454 (mod 131072): B = 197726482 (mod 1207959552), clock 27, endpoint 21138482 + 129140163 z. -/
def route118 : Chain :=
  ⟨⟨197726482, 1207959552⟩, 27, [], 27⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 197726482 1207959552 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 21459 (mod 131072): B = 197772562 (mod 1207959552), clock 27, endpoint 7047803 + 43046721 z. -/
def route119 : Chain :=
  ⟨⟨197772562, 1207959552⟩, 27, [], 27⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 197772562 1207959552 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 21853 (mod 131072): B = 201403666 (mod 1207959552), clock 27, endpoint 21531602 + 129140163 z. -/
def route120 : Chain :=
  ⟨⟨201403666, 1207959552⟩, 27, [], 27⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 201403666 1207959552 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 22377 (mod 131072): B = 206232850 (mod 1207959552), clock 27, endpoint 22047878 + 129140163 z. -/
def route121 : Chain :=
  ⟨⟨206232850, 1207959552⟩, 27, [], 27⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 206232850 1207959552 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 22754 (mod 131072): B = 209707282 (mod 1207959552), clock 27, endpoint 67257965 + 387420489 z. -/
def route122 : Chain :=
  ⟨⟨209707282, 1207959552⟩, 27, [], 27⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 209707282 1207959552 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 23209 (mod 131072): B = 213900562 (mod 1207959552), clock 27, endpoint 22867616 + 129140163 z. -/
def route123 : Chain :=
  ⟨⟨213900562, 1207959552⟩, 27, [], 27⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 213900562 1207959552 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 23840 (mod 131072): B = 219715858 (mod 1207959552), clock 27, endpoint 23489315 + 129140163 z. -/
def route124 : Chain :=
  ⟨⟨219715858, 1207959552⟩, 27, [], 27⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 219715858 1207959552 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 24104 (mod 131072): B = 222148882 (mod 1207959552), clock 27, endpoint 23749424 + 129140163 z. -/
def route125 : Chain :=
  ⟨⟨222148882, 1207959552⟩, 27, [], 27⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 222148882 1207959552 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 24225 (mod 131072): B = 223264018 (mod 1207959552), clock 27, endpoint 23868641 + 129140163 z. -/
def route126 : Chain :=
  ⟨⟨223264018, 1207959552⟩, 27, [], 27⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 223264018 1207959552 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 24253 (mod 131072): B = 223522066 (mod 1207959552), clock 27, endpoint 2655137 + 14348907 z. -/
def route127 : Chain :=
  ⟨⟨223522066, 1207959552⟩, 27, [], 27⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 223522066 1207959552 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 24449 (mod 131072): B = 225328402 (mod 1207959552), clock 27, endpoint 216804053 + 1162261467 z. -/
def route128 : Chain :=
  ⟨⟨225328402, 1207959552⟩, 27, [], 27⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 225328402 1207959552 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 24451 (mod 131072): B = 225346834 (mod 1207959552), clock 27, endpoint 24091310 + 129140163 z. -/
def route129 : Chain :=
  ⟨⟨225346834, 1207959552⟩, 27, [], 27⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 225346834 1207959552 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 24510 (mod 131072): B = 225890578 (mod 1207959552), clock 27, endpoint 24149441 + 129140163 z. -/
def route130 : Chain :=
  ⟨⟨225890578, 1207959552⟩, 27, [], 27⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 225890578 1207959552 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 24736 (mod 131072): B = 227973394 (mod 1207959552), clock 27, endpoint 24372110 + 129140163 z. -/
def route131 : Chain :=
  ⟨⟨227973394, 1207959552⟩, 27, [], 27⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 227973394 1207959552 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 24745 (mod 131072): B = 228056338 (mod 1207959552), clock 27, endpoint 8126993 + 43046721 z. -/
def route132 : Chain :=
  ⟨⟨228056338, 1207959552⟩, 27, [], 27⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 228056338 1207959552 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 24927 (mod 131072): B = 229733650 (mod 1207959552), clock 27, endpoint 909641 + 4782969 z. -/
def route133 : Chain :=
  ⟨⟨229733650, 1207959552⟩, 27, [], 27⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 229733650 1207959552 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 24941 (mod 131072): B = 229862674 (mod 1207959552), clock 27, endpoint 24574088 + 129140163 z. -/
def route134 : Chain :=
  ⟨⟨229862674, 1207959552⟩, 27, [], 27⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 229862674 1207959552 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 24971 (mod 131072): B = 230139154 (mod 1207959552), clock 27, endpoint 8201216 + 43046721 z. -/
def route135 : Chain :=
  ⟨⟨230139154, 1207959552⟩, 27, [], 27⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 230139154 1207959552 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 25079 (mod 131072): B = 231134482 (mod 1207959552), clock 27, endpoint 8236685 + 43046721 z. -/
def route136 : Chain :=
  ⟨⟨231134482, 1207959552⟩, 27, [], 27⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 231134482 1207959552 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 25525 (mod 131072): B = 235244818 (mod 1207959552), clock 27, endpoint 75448442 + 387420489 z. -/
def route137 : Chain :=
  ⟨⟨235244818, 1207959552⟩, 27, [], 27⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 235244818 1207959552 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 25619 (mod 131072): B = 236111122 (mod 1207959552), clock 27, endpoint 25242095 + 129140163 z. -/
def route138 : Chain :=
  ⟨⟨236111122, 1207959552⟩, 27, [], 27⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 236111122 1207959552 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 25757 (mod 131072): B = 237382930 (mod 1207959552), clock 27, endpoint 8459354 + 43046721 z. -/
def route139 : Chain :=
  ⟨⟨237382930, 1207959552⟩, 27, [], 27⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 237382930 1207959552 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 25835 (mod 131072): B = 238101778 (mod 1207959552), clock 27, endpoint 2828324 + 14348907 z. -/
def route140 : Chain :=
  ⟨⟨238101778, 1207959552⟩, 27, [], 27⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 238101778 1207959552 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 25978 (mod 131072): B = 239419666 (mod 1207959552), clock 27, endpoint 25595804 + 129140163 z. -/
def route141 : Chain :=
  ⟨⟨239419666, 1207959552⟩, 27, [], 27⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 239419666 1207959552 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 26209 (mod 131072): B = 241548562 (mod 1207959552), clock 27, endpoint 8607800 + 43046721 z. -/
def route142 : Chain :=
  ⟨⟨241548562, 1207959552⟩, 27, [], 27⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 241548562 1207959552 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 26287 (mod 131072): B = 242267410 (mod 1207959552), clock 27, endpoint 2877806 + 14348907 z. -/
def route143 : Chain :=
  ⟨⟨242267410, 1207959552⟩, 27, [], 27⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 242267410 1207959552 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 26437 (mod 131072): B = 243649810 (mod 1207959552), clock 27, endpoint 8682680 + 43046721 z. -/
def route144 : Chain :=
  ⟨⟨243649810, 1207959552⟩, 27, [], 27⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 243649810 1207959552 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 26718 (mod 131072): B = 246239506 (mod 1207959552), clock 27, endpoint 8774966 + 43046721 z. -/
def route145 : Chain :=
  ⟨⟨246239506, 1207959552⟩, 27, [], 27⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 246239506 1207959552 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 26889 (mod 131072): B = 247815442 (mod 1207959552), clock 27, endpoint 8831126 + 43046721 z. -/
def route146 : Chain :=
  ⟨⟨247815442, 1207959552⟩, 27, [], 27⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 247815442 1207959552 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 26895 (mod 131072): B = 247870738 (mod 1207959552), clock 27, endpoint 8833097 + 43046721 z. -/
def route147 : Chain :=
  ⟨⟨247870738, 1207959552⟩, 27, [], 27⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 247870738 1207959552 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 27712 (mod 131072): B = 255400210 (mod 1207959552), clock 27, endpoint 27304247 + 129140163 z. -/
def route148 : Chain :=
  ⟨⟨255400210, 1207959552⟩, 27, [], 27⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 255400210 1207959552 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 27869 (mod 131072): B = 256847122 (mod 1207959552), clock 27, endpoint 3050993 + 14348907 z. -/
def route149 : Chain :=
  ⟨⟨256847122, 1207959552⟩, 27, [], 27⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 256847122 1207959552 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 28013 (mod 131072): B = 258174226 (mod 1207959552), clock 27, endpoint 82802432 + 387420489 z. -/
def route150 : Chain :=
  ⟨⟨258174226, 1207959552⟩, 27, [], 27⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 258174226 1207959552 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 28050 (mod 131072): B = 258515218 (mod 1207959552), clock 27, endpoint 27637265 + 129140163 z. -/
def route151 : Chain :=
  ⟨⟨258515218, 1207959552⟩, 27, [], 27⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 258515218 1207959552 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 28309 (mod 131072): B = 260902162 (mod 1207959552), clock 27, endpoint 27892451 + 129140163 z. -/
def route152 : Chain :=
  ⟨⟨260902162, 1207959552⟩, 27, [], 27⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 260902162 1207959552 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 28314 (mod 131072): B = 260948242 (mod 1207959552), clock 27, endpoint 27897374 + 129140163 z. -/
def route153 : Chain :=
  ⟨⟨260948242, 1207959552⟩, 27, [], 27⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 260948242 1207959552 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 28354 (mod 131072): B = 261316882 (mod 1207959552), clock 27, endpoint 27936785 + 129140163 z. -/
def route154 : Chain :=
  ⟨⟨261316882, 1207959552⟩, 27, [], 27⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 261316882 1207959552 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 28505 (mod 131072): B = 262708498 (mod 1207959552), clock 27, endpoint 84256676 + 387420489 z. -/
def route155 : Chain :=
  ⟨⟨262708498, 1207959552⟩, 27, [], 27⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 262708498 1207959552 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 28923 (mod 131072): B = 266560786 (mod 1207959552), clock 27, endpoint 9499133 + 43046721 z. -/
def route156 : Chain :=
  ⟨⟨266560786, 1207959552⟩, 27, [], 27⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 266560786 1207959552 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 29013 (mod 131072): B = 267390226 (mod 1207959552), clock 27, endpoint 28586072 + 129140163 z. -/
def route157 : Chain :=
  ⟨⟨267390226, 1207959552⟩, 27, [], 27⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 267390226 1207959552 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 29032 (mod 131072): B = 267565330 (mod 1207959552), clock 27, endpoint 28604792 + 129140163 z. -/
def route158 : Chain :=
  ⟨⟨267565330, 1207959552⟩, 27, [], 27⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 267565330 1207959552 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 29125 (mod 131072): B = 268422418 (mod 1207959552), clock 27, endpoint 28696421 + 129140163 z. -/
def route159 : Chain :=
  ⟨⟨268422418, 1207959552⟩, 27, [], 27⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 268422418 1207959552 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 29146 (mod 131072): B = 268615954 (mod 1207959552), clock 27, endpoint 28717112 + 129140163 z. -/
def route160 : Chain :=
  ⟨⟨268615954, 1207959552⟩, 27, [], 27⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 268615954 1207959552 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 29317 (mod 131072): B = 270191890 (mod 1207959552), clock 27, endpoint 28885592 + 129140163 z. -/
def route161 : Chain :=
  ⟨⟨270191890, 1207959552⟩, 27, [], 27⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 270191890 1207959552 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 29429 (mod 131072): B = 271224082 (mod 1207959552), clock 27, endpoint 28995941 + 129140163 z. -/
def route162 : Chain :=
  ⟨⟨271224082, 1207959552⟩, 27, [], 27⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 271224082 1207959552 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 29634 (mod 131072): B = 273113362 (mod 1207959552), clock 27, endpoint 29197919 + 129140163 z. -/
def route163 : Chain :=
  ⟨⟨273113362, 1207959552⟩, 27, [], 27⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 273113362 1207959552 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 29657 (mod 131072): B = 273325330 (mod 1207959552), clock 27, endpoint 87661739 + 387420489 z. -/
def route164 : Chain :=
  ⟨⟨273325330, 1207959552⟩, 27, [], 27⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 273325330 1207959552 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 30055 (mod 131072): B = 276993298 (mod 1207959552), clock 27, endpoint 9870905 + 43046721 z. -/
def route165 : Chain :=
  ⟨⟨276993298, 1207959552⟩, 27, [], 27⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 276993298 1207959552 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 30059 (mod 131072): B = 277030162 (mod 1207959552), clock 27, endpoint 9872219 + 43046721 z. -/
def route166 : Chain :=
  ⟨⟨277030162, 1207959552⟩, 27, [], 27⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 277030162 1207959552 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 30338 (mod 131072): B = 279601426 (mod 1207959552), clock 27, endpoint 9963848 + 43046721 z. -/
def route167 : Chain :=
  ⟨⟨279601426, 1207959552⟩, 27, [], 27⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 279601426 1207959552 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 30381 (mod 131072): B = 279997714 (mod 1207959552), clock 27, endpoint 29933909 + 129140163 z. -/
def route168 : Chain :=
  ⟨⟨279997714, 1207959552⟩, 27, [], 27⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 279997714 1207959552 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 30389 (mod 131072): B = 280071442 (mod 1207959552), clock 27, endpoint 89825375 + 387420489 z. -/
def route169 : Chain :=
  ⟨⟨280071442, 1207959552⟩, 27, [], 27⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 280071442 1207959552 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 30878 (mod 131072): B = 284578066 (mod 1207959552), clock 27, endpoint 30423584 + 129140163 z. -/
def route170 : Chain :=
  ⟨⟨284578066, 1207959552⟩, 27, [], 27⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 284578066 1207959552 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 30963 (mod 131072): B = 285361426 (mod 1207959552), clock 27, endpoint 10169111 + 43046721 z. -/
def route171 : Chain :=
  ⟨⟨285361426, 1207959552⟩, 27, [], 27⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 285361426 1207959552 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 31016 (mod 131072): B = 285849874 (mod 1207959552), clock 27, endpoint 10186517 + 43046721 z. -/
def route172 : Chain :=
  ⟨⟨285849874, 1207959552⟩, 27, [], 27⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 285849874 1207959552 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 31104 (mod 131072): B = 286660882 (mod 1207959552), clock 27, endpoint 30646253 + 129140163 z. -/
def route173 : Chain :=
  ⟨⟨286660882, 1207959552⟩, 27, [], 27⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 286660882 1207959552 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 31381 (mod 131072): B = 289213714 (mod 1207959552), clock 27, endpoint 3435464 + 14348907 z. -/
def route174 : Chain :=
  ⟨⟨289213714, 1207959552⟩, 27, [], 27⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 289213714 1207959552 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 31413 (mod 131072): B = 289508626 (mod 1207959552), clock 27, endpoint 10316900 + 43046721 z. -/
def route175 : Chain :=
  ⟨⟨289508626, 1207959552⟩, 27, [], 27⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 289508626 1207959552 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 31977 (mod 131072): B = 294706450 (mod 1207959552), clock 27, endpoint 10502129 + 43046721 z. -/
def route176 : Chain :=
  ⟨⟨294706450, 1207959552⟩, 27, [], 27⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 294706450 1207959552 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 32047 (mod 131072): B = 295351570 (mod 1207959552), clock 27, endpoint 31575359 + 129140163 z. -/
def route177 : Chain :=
  ⟨⟨295351570, 1207959552⟩, 27, [], 27⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 295351570 1207959552 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 32272 (mod 131072): B = 297425170 (mod 1207959552), clock 27, endpoint 31797038 + 129140163 z. -/
def route178 : Chain :=
  ⟨⟨297425170, 1207959552⟩, 27, [], 27⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 297425170 1207959552 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 32838 (mod 131072): B = 302641426 (mod 1207959552), clock 27, endpoint 32354696 + 129140163 z. -/
def route179 : Chain :=
  ⟨⟨302641426, 1207959552⟩, 27, [], 27⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 302641426 1207959552 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 32847 (mod 131072): B = 302724370 (mod 1207959552), clock 27, endpoint 3595952 + 14348907 z. -/
def route180 : Chain :=
  ⟨⟨302724370, 1207959552⟩, 27, [], 27⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 302724370 1207959552 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 32997 (mod 131072): B = 304106770 (mod 1207959552), clock 27, endpoint 10837118 + 43046721 z. -/
def route181 : Chain :=
  ⟨⟨304106770, 1207959552⟩, 27, [], 27⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 304106770 1207959552 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 33057 (mod 131072): B = 304659730 (mod 1207959552), clock 27, endpoint 32570468 + 129140163 z. -/
def route182 : Chain :=
  ⟨⟨304659730, 1207959552⟩, 27, [], 27⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 304659730 1207959552 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 33165 (mod 131072): B = 305655058 (mod 1207959552), clock 27, endpoint 32676878 + 129140163 z. -/
def route183 : Chain :=
  ⟨⟨305655058, 1207959552⟩, 27, [], 27⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 305655058 1207959552 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 33183 (mod 131072): B = 305820946 (mod 1207959552), clock 27, endpoint 3632735 + 14348907 z. -/
def route184 : Chain :=
  ⟨⟨305820946, 1207959552⟩, 27, [], 27⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 305820946 1207959552 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 33216 (mod 131072): B = 306125074 (mod 1207959552), clock 27, endpoint 32727125 + 129140163 z. -/
def route185 : Chain :=
  ⟨⟨306125074, 1207959552⟩, 27, [], 27⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 306125074 1207959552 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 33289 (mod 131072): B = 306797842 (mod 1207959552), clock 27, endpoint 98397146 + 387420489 z. -/
def route186 : Chain :=
  ⟨⟨306797842, 1207959552⟩, 27, [], 27⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 306797842 1207959552 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 33311 (mod 131072): B = 307000594 (mod 1207959552), clock 27, endpoint 3646748 + 14348907 z. -/
def route187 : Chain :=
  ⟨⟨307000594, 1207959552⟩, 27, [], 27⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 307000594 1207959552 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 33408 (mod 131072): B = 307894546 (mod 1207959552), clock 27, endpoint 98748884 + 387420489 z. -/
def route188 : Chain :=
  ⟨⟨307894546, 1207959552⟩, 27, [], 27⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 307894546 1207959552 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 33442 (mod 131072): B = 308207890 (mod 1207959552), clock 27, endpoint 32949794 + 129140163 z. -/
def route189 : Chain :=
  ⟨⟨308207890, 1207959552⟩, 27, [], 27⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 308207890 1207959552 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 33618 (mod 131072): B = 309829906 (mod 1207959552), clock 27, endpoint 11041067 + 43046721 z. -/
def route190 : Chain :=
  ⟨⟨309829906, 1207959552⟩, 27, [], 27⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 309829906 1207959552 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 33669 (mod 131072): B = 310299922 (mod 1207959552), clock 27, endpoint 99520346 + 387420489 z. -/
def route191 : Chain :=
  ⟨⟨310299922, 1207959552⟩, 27, [], 27⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 310299922 1207959552 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 33860 (mod 131072): B = 312060178 (mod 1207959552), clock 27, endpoint 100084898 + 387420489 z. -/
def route192 : Chain :=
  ⟨⟨312060178, 1207959552⟩, 27, [], 27⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 312060178 1207959552 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 33950 (mod 131072): B = 312889618 (mod 1207959552), clock 27, endpoint 100350920 + 387420489 z. -/
def route193 : Chain :=
  ⟨⟨312889618, 1207959552⟩, 27, [], 27⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 312889618 1207959552 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 33953 (mod 131072): B = 312917266 (mod 1207959552), clock 27, endpoint 33453263 + 129140163 z. -/
def route194 : Chain :=
  ⟨⟨312917266, 1207959552⟩, 27, [], 27⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 312917266 1207959552 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 34345 (mod 131072): B = 316529938 (mod 1207959552), clock 27, endpoint 101518454 + 387420489 z. -/
def route195 : Chain :=
  ⟨⟨316529938, 1207959552⟩, 27, [], 27⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 316529938 1207959552 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 34408 (mod 131072): B = 317110546 (mod 1207959552), clock 27, endpoint 11300519 + 43046721 z. -/
def route196 : Chain :=
  ⟨⟨317110546, 1207959552⟩, 27, [], 27⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 317110546 1207959552 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 34429 (mod 131072): B = 317304082 (mod 1207959552), clock 27, endpoint 3769139 + 14348907 z. -/
def route197 : Chain :=
  ⟨⟨317304082, 1207959552⟩, 27, [], 27⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 317304082 1207959552 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 34693 (mod 131072): B = 319737106 (mod 1207959552), clock 27, endpoint 11394119 + 43046721 z. -/
def route198 : Chain :=
  ⟨⟨319737106, 1207959552⟩, 27, [], 27⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 319737106 1207959552 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 34835 (mod 131072): B = 321045778 (mod 1207959552), clock 27, endpoint 102966788 + 387420489 z. -/
def route199 : Chain :=
  ⟨⟨321045778, 1207959552⟩, 27, [], 27⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 321045778 1207959552 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 35371 (mod 131072): B = 325985554 (mod 1207959552), clock 27, endpoint 11616788 + 43046721 z. -/
def route200 : Chain :=
  ⟨⟨325985554, 1207959552⟩, 27, [], 27⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 325985554 1207959552 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 35706 (mod 131072): B = 329072914 (mod 1207959552), clock 27, endpoint 35180426 + 129140163 z. -/
def route201 : Chain :=
  ⟨⟨329072914, 1207959552⟩, 27, [], 27⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 329072914 1207959552 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 35878 (mod 131072): B = 330658066 (mod 1207959552), clock 27, endpoint 11783297 + 43046721 z. -/
def route202 : Chain :=
  ⟨⟨330658066, 1207959552⟩, 27, [], 27⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 330658066 1207959552 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 36035 (mod 131072): B = 332104978 (mod 1207959552), clock 27, endpoint 35504576 + 129140163 z. -/
def route203 : Chain :=
  ⟨⟨332104978, 1207959552⟩, 27, [], 27⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 332104978 1207959552 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 36127 (mod 131072): B = 332952850 (mod 1207959552), clock 27, endpoint 3955025 + 14348907 z. -/
def route204 : Chain :=
  ⟨⟨332952850, 1207959552⟩, 27, [], 27⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 332952850 1207959552 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 36237 (mod 131072): B = 333966610 (mod 1207959552), clock 27, endpoint 3967067 + 14348907 z. -/
def route205 : Chain :=
  ⟨⟨333966610, 1207959552⟩, 27, [], 27⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 333966610 1207959552 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 36318 (mod 131072): B = 334713106 (mod 1207959552), clock 27, endpoint 35783405 + 129140163 z. -/
def route206 : Chain :=
  ⟨⟨334713106, 1207959552⟩, 27, [], 27⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 334713106 1207959552 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 36329 (mod 131072): B = 334814482 (mod 1207959552), clock 27, endpoint 35794244 + 129140163 z. -/
def route207 : Chain :=
  ⟨⟨334814482, 1207959552⟩, 27, [], 27⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 334814482 1207959552 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 36445 (mod 131072): B = 335883538 (mod 1207959552), clock 27, endpoint 35908535 + 129140163 z. -/
def route208 : Chain :=
  ⟨⟨335883538, 1207959552⟩, 27, [], 27⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 335883538 1207959552 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 36496 (mod 131072): B = 336353554 (mod 1207959552), clock 27, endpoint 35958782 + 129140163 z. -/
def route209 : Chain :=
  ⟨⟨336353554, 1207959552⟩, 27, [], 27⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 336353554 1207959552 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 36845 (mod 131072): B = 339569938 (mod 1207959552), clock 27, endpoint 12100880 + 43046721 z. -/
def route210 : Chain :=
  ⟨⟨339569938, 1207959552⟩, 27, [], 27⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 339569938 1207959552 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 36898 (mod 131072): B = 340058386 (mod 1207959552), clock 27, endpoint 12118286 + 43046721 z. -/
def route211 : Chain :=
  ⟨⟨340058386, 1207959552⟩, 27, [], 27⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 340058386 1207959552 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 36929 (mod 131072): B = 340344082 (mod 1207959552), clock 27, endpoint 36385400 + 129140163 z. -/
def route212 : Chain :=
  ⟨⟨340344082, 1207959552⟩, 27, [], 27⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 340344082 1207959552 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 36948 (mod 131072): B = 340519186 (mod 1207959552), clock 27, endpoint 36404120 + 129140163 z. -/
def route213 : Chain :=
  ⟨⟨340519186, 1207959552⟩, 27, [], 27⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 340519186 1207959552 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 37179 (mod 131072): B = 342648082 (mod 1207959552), clock 27, endpoint 12210572 + 43046721 z. -/
def route214 : Chain :=
  ⟨⟨342648082, 1207959552⟩, 27, [], 27⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 342648082 1207959552 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 37373 (mod 131072): B = 344435986 (mod 1207959552), clock 27, endpoint 4091429 + 14348907 z. -/
def route215 : Chain :=
  ⟨⟨344435986, 1207959552⟩, 27, [], 27⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 344435986 1207959552 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 38249 (mod 131072): B = 352509202 (mod 1207959552), clock 27, endpoint 37685945 + 129140163 z. -/
def route216 : Chain :=
  ⟨⟨352509202, 1207959552⟩, 27, [], 27⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 352509202 1207959552 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 38254 (mod 131072): B = 352555282 (mod 1207959552), clock 27, endpoint 12563624 + 43046721 z. -/
def route217 : Chain :=
  ⟨⟨352555282, 1207959552⟩, 27, [], 27⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 352555282 1207959552 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 38701 (mod 131072): B = 356674834 (mod 1207959552), clock 27, endpoint 38131283 + 129140163 z. -/
def route218 : Chain :=
  ⟨⟨356674834, 1207959552⟩, 27, [], 27⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 356674834 1207959552 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 38836 (mod 131072): B = 357918994 (mod 1207959552), clock 27, endpoint 114792878 + 387420489 z. -/
def route219 : Chain :=
  ⟨⟨357918994, 1207959552⟩, 27, [], 27⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 357918994 1207959552 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 38962 (mod 131072): B = 359080210 (mod 1207959552), clock 27, endpoint 115165307 + 387420489 z. -/
def route220 : Chain :=
  ⟨⟨359080210, 1207959552⟩, 27, [], 27⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 359080210 1207959552 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 39102 (mod 131072): B = 360370450 (mod 1207959552), clock 27, endpoint 38526374 + 129140163 z. -/
def route221 : Chain :=
  ⟨⟨360370450, 1207959552⟩, 27, [], 27⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 360370450 1207959552 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 39103 (mod 131072): B = 360379666 (mod 1207959552), clock 27, endpoint 12842453 + 43046721 z. -/
def route222 : Chain :=
  ⟨⟨360379666, 1207959552⟩, 27, [], 27⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 360379666 1207959552 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 39157 (mod 131072): B = 360877330 (mod 1207959552), clock 27, endpoint 38580563 + 129140163 z. -/
def route223 : Chain :=
  ⟨⟨360877330, 1207959552⟩, 27, [], 27⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 360877330 1207959552 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 39209 (mod 131072): B = 361356562 (mod 1207959552), clock 27, endpoint 115895387 + 387420489 z. -/
def route224 : Chain :=
  ⟨⟨361356562, 1207959552⟩, 27, [], 27⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 361356562 1207959552 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 39246 (mod 131072): B = 361697554 (mod 1207959552), clock 27, endpoint 38668250 + 129140163 z. -/
def route225 : Chain :=
  ⟨⟨361697554, 1207959552⟩, 27, [], 27⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 361697554 1207959552 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 39484 (mod 131072): B = 363890962 (mod 1207959552), clock 27, endpoint 38902742 + 129140163 z. -/
def route226 : Chain :=
  ⟨⟨363890962, 1207959552⟩, 27, [], 27⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 363890962 1207959552 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 39517 (mod 131072): B = 364195090 (mod 1207959552), clock 27, endpoint 4326140 + 14348907 z. -/
def route227 : Chain :=
  ⟨⟨364195090, 1207959552⟩, 27, [], 27⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 364195090 1207959552 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 40125 (mod 131072): B = 369798418 (mod 1207959552), clock 27, endpoint 13178099 + 43046721 z. -/
def route228 : Chain :=
  ⟨⟨369798418, 1207959552⟩, 27, [], 27⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 369798418 1207959552 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 40229 (mod 131072): B = 370756882 (mod 1207959552), clock 27, endpoint 118910288 + 387420489 z. -/
def route229 : Chain :=
  ⟨⟨370756882, 1207959552⟩, 27, [], 27⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 370756882 1207959552 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 40233 (mod 131072): B = 370793746 (mod 1207959552), clock 27, endpoint 13213568 + 43046721 z. -/
def route230 : Chain :=
  ⟨⟨370793746, 1207959552⟩, 27, [], 27⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 370793746 1207959552 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 40282 (mod 131072): B = 371245330 (mod 1207959552), clock 27, endpoint 119066942 + 387420489 z. -/
def route231 : Chain :=
  ⟨⟨371245330, 1207959552⟩, 27, [], 27⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 371245330 1207959552 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 40321 (mod 131072): B = 371604754 (mod 1207959552), clock 27, endpoint 39727406 + 129140163 z. -/
def route232 : Chain :=
  ⟨⟨371604754, 1207959552⟩, 27, [], 27⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 371604754 1207959552 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 40680 (mod 131072): B = 374913298 (mod 1207959552), clock 27, endpoint 40081115 + 129140163 z. -/
def route233 : Chain :=
  ⟨⟨374913298, 1207959552⟩, 27, [], 27⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 374913298 1207959552 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 41253 (mod 131072): B = 380194066 (mod 1207959552), clock 27, endpoint 13548557 + 43046721 z. -/
def route234 : Chain :=
  ⟨⟨380194066, 1207959552⟩, 27, [], 27⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 380194066 1207959552 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 41363 (mod 131072): B = 381207826 (mod 1207959552), clock 27, endpoint 13584683 + 43046721 z. -/
def route235 : Chain :=
  ⟨⟨381207826, 1207959552⟩, 27, [], 27⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 381207826 1207959552 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 41489 (mod 131072): B = 382369042 (mod 1207959552), clock 27, endpoint 40878191 + 129140163 z. -/
def route236 : Chain :=
  ⟨⟨382369042, 1207959552⟩, 27, [], 27⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 382369042 1207959552 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 41529 (mod 131072): B = 382737682 (mod 1207959552), clock 27, endpoint 40917602 + 129140163 z. -/
def route237 : Chain :=
  ⟨⟨382737682, 1207959552⟩, 27, [], 27⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 382737682 1207959552 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 41872 (mod 131072): B = 385898770 (mod 1207959552), clock 27, endpoint 13751849 + 43046721 z. -/
def route238 : Chain :=
  ⟨⟨385898770, 1207959552⟩, 27, [], 27⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 385898770 1207959552 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 42174 (mod 131072): B = 388682002 (mod 1207959552), clock 27, endpoint 4617011 + 14348907 z. -/
def route239 : Chain :=
  ⟨⟨388682002, 1207959552⟩, 27, [], 27⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 388682002 1207959552 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 42324 (mod 131072): B = 390064402 (mod 1207959552), clock 27, endpoint 13900295 + 43046721 z. -/
def route240 : Chain :=
  ⟨⟨390064402, 1207959552⟩, 27, [], 27⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 390064402 1207959552 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 42433 (mod 131072): B = 391068946 (mod 1207959552), clock 27, endpoint 41808278 + 129140163 z. -/
def route241 : Chain :=
  ⟨⟨391068946, 1207959552⟩, 27, [], 27⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 391068946 1207959552 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 42625 (mod 131072): B = 392838418 (mod 1207959552), clock 27, endpoint 125992343 + 387420489 z. -/
def route242 : Chain :=
  ⟨⟨392838418, 1207959552⟩, 27, [], 27⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 392838418 1207959552 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 42752 (mod 131072): B = 394008850 (mod 1207959552), clock 27, endpoint 42122576 + 129140163 z. -/
def route243 : Chain :=
  ⟨⟨394008850, 1207959552⟩, 27, [], 27⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 394008850 1207959552 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 42782 (mod 131072): B = 394285330 (mod 1207959552), clock 27, endpoint 14050712 + 43046721 z. -/
def route244 : Chain :=
  ⟨⟨394285330, 1207959552⟩, 27, [], 27⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 394285330 1207959552 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 42809 (mod 131072): B = 394534162 (mod 1207959552), clock 27, endpoint 42178736 + 129140163 z. -/
def route245 : Chain :=
  ⟨⟨394534162, 1207959552⟩, 27, [], 27⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 394534162 1207959552 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 43023 (mod 131072): B = 396506386 (mod 1207959552), clock 27, endpoint 4709954 + 14348907 z. -/
def route246 : Chain :=
  ⟨⟨396506386, 1207959552⟩, 27, [], 27⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 396506386 1207959552 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 43405 (mod 131072): B = 400026898 (mod 1207959552), clock 27, endpoint 14255318 + 43046721 z. -/
def route247 : Chain :=
  ⟨⟨400026898, 1207959552⟩, 27, [], 27⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 400026898 1207959552 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 43625 (mod 131072): B = 402054418 (mod 1207959552), clock 27, endpoint 14327570 + 43046721 z. -/
def route248 : Chain :=
  ⟨⟨402054418, 1207959552⟩, 27, [], 27⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 402054418 1207959552 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 43712 (mod 131072): B = 402856210 (mod 1207959552), clock 27, endpoint 129205280 + 387420489 z. -/
def route249 : Chain :=
  ⟨⟨402856210, 1207959552⟩, 27, [], 27⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 402856210 1207959552 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 44186 (mod 131072): B = 407224594 (mod 1207959552), clock 27, endpoint 43535441 + 129140163 z. -/
def route250 : Chain :=
  ⟨⟨407224594, 1207959552⟩, 27, [], 27⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 407224594 1207959552 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 44269 (mod 131072): B = 407989522 (mod 1207959552), clock 27, endpoint 4846358 + 14348907 z. -/
def route251 : Chain :=
  ⟨⟨407989522, 1207959552⟩, 27, [], 27⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 407989522 1207959552 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 44581 (mod 131072): B = 410864914 (mod 1207959552), clock 27, endpoint 395321573 + 1162261467 z. -/
def route252 : Chain :=
  ⟨⟨410864914, 1207959552⟩, 27, [], 27⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 410864914 1207959552 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 44638 (mod 131072): B = 411390226 (mod 1207959552), clock 27, endpoint 43980779 + 129140163 z. -/
def route253 : Chain :=
  ⟨⟨411390226, 1207959552⟩, 27, [], 27⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 411390226 1207959552 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 44864 (mod 131072): B = 413473042 (mod 1207959552), clock 27, endpoint 44203448 + 129140163 z. -/
def route254 : Chain :=
  ⟨⟨413473042, 1207959552⟩, 27, [], 27⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 413473042 1207959552 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 45035 (mod 131072): B = 415048978 (mod 1207959552), clock 27, endpoint 44371928 + 129140163 z. -/
def route255 : Chain :=
  ⟨⟨415048978, 1207959552⟩, 27, [], 27⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 415048978 1207959552 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 45213 (mod 131072): B = 416689426 (mod 1207959552), clock 27, endpoint 14849102 + 43046721 z. -/
def route256 : Chain :=
  ⟨⟨416689426, 1207959552⟩, 27, [], 27⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 416689426 1207959552 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 45231 (mod 131072): B = 416855314 (mod 1207959552), clock 27, endpoint 14855015 + 43046721 z. -/
def route257 : Chain :=
  ⟨⟨416855314, 1207959552⟩, 27, [], 27⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 416855314 1207959552 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 45335 (mod 131072): B = 417813778 (mod 1207959552), clock 27, endpoint 44667506 + 129140163 z. -/
def route258 : Chain :=
  ⟨⟨417813778, 1207959552⟩, 27, [], 27⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 417813778 1207959552 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 45713 (mod 131072): B = 421297426 (mod 1207959552), clock 27, endpoint 45039935 + 129140163 z. -/
def route259 : Chain :=
  ⟨⟨421297426, 1207959552⟩, 27, [], 27⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 421297426 1207959552 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 45824 (mod 131072): B = 422320402 (mod 1207959552), clock 27, endpoint 135447896 + 387420489 z. -/
def route260 : Chain :=
  ⟨⟨422320402, 1207959552⟩, 27, [], 27⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 422320402 1207959552 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 45830 (mod 131072): B = 422375698 (mod 1207959552), clock 27, endpoint 15051737 + 43046721 z. -/
def route261 : Chain :=
  ⟨⟨422375698, 1207959552⟩, 27, [], 27⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 422375698 1207959552 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 46015 (mod 131072): B = 424080658 (mod 1207959552), clock 27, endpoint 45337484 + 129140163 z. -/
def route262 : Chain :=
  ⟨⟨424080658, 1207959552⟩, 27, [], 27⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 424080658 1207959552 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 46069 (mod 131072): B = 424578322 (mod 1207959552), clock 27, endpoint 136172063 + 387420489 z. -/
def route263 : Chain :=
  ⟨⟨424578322, 1207959552⟩, 27, [], 27⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 424578322 1207959552 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 46089 (mod 131072): B = 424762642 (mod 1207959552), clock 27, endpoint 45410393 + 129140163 z. -/
def route264 : Chain :=
  ⟨⟨424762642, 1207959552⟩, 27, [], 27⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 424762642 1207959552 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 46146 (mod 131072): B = 425287954 (mod 1207959552), clock 27, endpoint 45466553 + 129140163 z. -/
def route265 : Chain :=
  ⟨⟨425287954, 1207959552⟩, 27, [], 27⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 425287954 1207959552 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 46496 (mod 131072): B = 428513554 (mod 1207959552), clock 27, endpoint 45811394 + 129140163 z. -/
def route266 : Chain :=
  ⟨⟨428513554, 1207959552⟩, 27, [], 27⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 428513554 1207959552 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 46562 (mod 131072): B = 429121810 (mod 1207959552), clock 27, endpoint 45876422 + 129140163 z. -/
def route267 : Chain :=
  ⟨⟨429121810, 1207959552⟩, 27, [], 27⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 429121810 1207959552 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 46685 (mod 131072): B = 430255378 (mod 1207959552), clock 27, endpoint 15332537 + 43046721 z. -/
def route268 : Chain :=
  ⟨⟨430255378, 1207959552⟩, 27, [], 27⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 430255378 1207959552 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 46784 (mod 131072): B = 431167762 (mod 1207959552), clock 27, endpoint 414856343 + 1162261467 z. -/
def route269 : Chain :=
  ⟨⟨431167762, 1207959552⟩, 27, [], 27⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 431167762 1207959552 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 46898 (mod 131072): B = 432218386 (mod 1207959552), clock 27, endpoint 46207469 + 129140163 z. -/
def route270 : Chain :=
  ⟨⟨432218386, 1207959552⟩, 27, [], 27⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 432218386 1207959552 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 47245 (mod 131072): B = 435416338 (mod 1207959552), clock 27, endpoint 15516452 + 43046721 z. -/
def route271 : Chain :=
  ⟨⟨435416338, 1207959552⟩, 27, [], 27⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 435416338 1207959552 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 47571 (mod 131072): B = 438420754 (mod 1207959552), clock 27, endpoint 46870550 + 129140163 z. -/
def route272 : Chain :=
  ⟨⟨438420754, 1207959552⟩, 27, [], 27⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 438420754 1207959552 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 48375 (mod 131072): B = 445830418 (mod 1207959552), clock 27, endpoint 15887567 + 43046721 z. -/
def route273 : Chain :=
  ⟨⟨445830418, 1207959552⟩, 27, [], 27⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 445830418 1207959552 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 48429 (mod 131072): B = 446328082 (mod 1207959552), clock 27, endpoint 47715905 + 129140163 z. -/
def route274 : Chain :=
  ⟨⟨446328082, 1207959552⟩, 27, [], 27⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 446328082 1207959552 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 48462 (mod 131072): B = 446632210 (mod 1207959552), clock 27, endpoint 143245253 + 387420489 z. -/
def route275 : Chain :=
  ⟨⟨446632210, 1207959552⟩, 27, [], 27⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 446632210 1207959552 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 48562 (mod 131072): B = 447553810 (mod 1207959552), clock 27, endpoint 143540831 + 387420489 z. -/
def route276 : Chain :=
  ⟨⟨447553810, 1207959552⟩, 27, [], 27⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 447553810 1207959552 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 48594 (mod 131072): B = 447848722 (mod 1207959552), clock 27, endpoint 430906250 + 1162261467 z. -/
def route277 : Chain :=
  ⟨⟨447848722, 1207959552⟩, 27, [], 27⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 447848722 1207959552 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 48788 (mod 131072): B = 449636626 (mod 1207959552), clock 27, endpoint 144208838 + 387420489 z. -/
def route278 : Chain :=
  ⟨⟨449636626, 1207959552⟩, 27, [], 27⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 449636626 1207959552 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 48827 (mod 131072): B = 449996050 (mod 1207959552), clock 27, endpoint 16036013 + 43046721 z. -/
def route279 : Chain :=
  ⟨⟨449996050, 1207959552⟩, 27, [], 27⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 449996050 1207959552 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 49342 (mod 131072): B = 454742290 (mod 1207959552), clock 27, endpoint 16205150 + 43046721 z. -/
def route280 : Chain :=
  ⟨⟨454742290, 1207959552⟩, 27, [], 27⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 454742290 1207959552 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 49450 (mod 131072): B = 455737618 (mod 1207959552), clock 27, endpoint 16240619 + 43046721 z. -/
def route281 : Chain :=
  ⟨⟨455737618, 1207959552⟩, 27, [], 27⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 455737618 1207959552 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 49562 (mod 131072): B = 456769810 (mod 1207959552), clock 27, endpoint 16277402 + 43046721 z. -/
def route282 : Chain :=
  ⟨⟨456769810, 1207959552⟩, 27, [], 27⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 456769810 1207959552 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 49897 (mod 131072): B = 459857170 (mod 1207959552), clock 27, endpoint 49162268 + 129140163 z. -/
def route283 : Chain :=
  ⟨⟨459857170, 1207959552⟩, 27, [], 27⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 459857170 1207959552 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 49990 (mod 131072): B = 460714258 (mod 1207959552), clock 27, endpoint 49253897 + 129140163 z. -/
def route284 : Chain :=
  ⟨⟨460714258, 1207959552⟩, 27, [], 27⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 460714258 1207959552 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 50190 (mod 131072): B = 462557458 (mod 1207959552), clock 27, endpoint 49450949 + 129140163 z. -/
def route285 : Chain :=
  ⟨⟨462557458, 1207959552⟩, 27, [], 27⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 462557458 1207959552 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 50206 (mod 131072): B = 462704914 (mod 1207959552), clock 27, endpoint 5496302 + 14348907 z. -/
def route286 : Chain :=
  ⟨⟨462704914, 1207959552⟩, 27, [], 27⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 462704914 1207959552 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 50523 (mod 131072): B = 465626386 (mod 1207959552), clock 27, endpoint 16593014 + 43046721 z. -/
def route287 : Chain :=
  ⟨⟨465626386, 1207959552⟩, 27, [], 27⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 465626386 1207959552 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 50525 (mod 131072): B = 465644818 (mod 1207959552), clock 27, endpoint 16593671 + 43046721 z. -/
def route288 : Chain :=
  ⟨⟨465644818, 1207959552⟩, 27, [], 27⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 465644818 1207959552 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 50599 (mod 131072): B = 466326802 (mod 1207959552), clock 27, endpoint 1846442 + 4782969 z. -/
def route289 : Chain :=
  ⟨⟨466326802, 1207959552⟩, 27, [], 27⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 466326802 1207959552 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 50680 (mod 131072): B = 467073298 (mod 1207959552), clock 27, endpoint 49933727 + 129140163 z. -/
def route290 : Chain :=
  ⟨⟨467073298, 1207959552⟩, 27, [], 27⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 467073298 1207959552 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 50768 (mod 131072): B = 467884306 (mod 1207959552), clock 27, endpoint 5557826 + 14348907 z. -/
def route291 : Chain :=
  ⟨⟨467884306, 1207959552⟩, 27, [], 27⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 467884306 1207959552 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 51089 (mod 131072): B = 470842642 (mod 1207959552), clock 27, endpoint 16778900 + 43046721 z. -/
def route292 : Chain :=
  ⟨⟨470842642, 1207959552⟩, 27, [], 27⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 470842642 1207959552 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 51424 (mod 131072): B = 473930002 (mod 1207959552), clock 27, endpoint 50666762 + 129140163 z. -/
def route293 : Chain :=
  ⟨⟨473930002, 1207959552⟩, 27, [], 27⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 473930002 1207959552 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 51472 (mod 131072): B = 474372370 (mod 1207959552), clock 27, endpoint 50714054 + 129140163 z. -/
def route294 : Chain :=
  ⟨⟨474372370, 1207959552⟩, 27, [], 27⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 474372370 1207959552 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 51538 (mod 131072): B = 474980626 (mod 1207959552), clock 27, endpoint 50779082 + 129140163 z. -/
def route295 : Chain :=
  ⟨⟨474980626, 1207959552⟩, 27, [], 27⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 474980626 1207959552 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 51650 (mod 131072): B = 476012818 (mod 1207959552), clock 27, endpoint 50889431 + 129140163 z. -/
def route296 : Chain :=
  ⟨⟨476012818, 1207959552⟩, 27, [], 27⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 476012818 1207959552 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 51969 (mod 131072): B = 478952722 (mod 1207959552), clock 27, endpoint 51203729 + 129140163 z. -/
def route297 : Chain :=
  ⟨⟨478952722, 1207959552⟩, 27, [], 27⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 478952722 1207959552 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 51999 (mod 131072): B = 479229202 (mod 1207959552), clock 27, endpoint 17077763 + 43046721 z. -/
def route298 : Chain :=
  ⟨⟨479229202, 1207959552⟩, 27, [], 27⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 479229202 1207959552 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 52100 (mod 131072): B = 480160018 (mod 1207959552), clock 27, endpoint 51332798 + 129140163 z. -/
def route299 : Chain :=
  ⟨⟨480160018, 1207959552⟩, 27, [], 27⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 480160018 1207959552 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 52295 (mod 131072): B = 481957138 (mod 1207959552), clock 27, endpoint 5724992 + 14348907 z. -/
def route300 : Chain :=
  ⟨⟨481957138, 1207959552⟩, 27, [], 27⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 481957138 1207959552 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 52328 (mod 131072): B = 482261266 (mod 1207959552), clock 27, endpoint 51557438 + 129140163 z. -/
def route301 : Chain :=
  ⟨⟨482261266, 1207959552⟩, 27, [], 27⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 482261266 1207959552 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 52929 (mod 131072): B = 487800082 (mod 1207959552), clock 27, endpoint 156448739 + 387420489 z. -/
def route302 : Chain :=
  ⟨⟨487800082, 1207959552⟩, 27, [], 27⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 487800082 1207959552 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 52948 (mod 131072): B = 487975186 (mod 1207959552), clock 27, endpoint 156504899 + 387420489 z. -/
def route303 : Chain :=
  ⟨⟨487975186, 1207959552⟩, 27, [], 27⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 487975186 1207959552 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 53074 (mod 131072): B = 489136402 (mod 1207959552), clock 27, endpoint 17430815 + 43046721 z. -/
def route304 : Chain :=
  ⟨⟨489136402, 1207959552⟩, 27, [], 27⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 489136402 1207959552 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 53182 (mod 131072): B = 490131730 (mod 1207959552), clock 27, endpoint 17466284 + 43046721 z. -/
def route305 : Chain :=
  ⟨⟨490131730, 1207959552⟩, 27, [], 27⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 490131730 1207959552 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 53408 (mod 131072): B = 492214546 (mod 1207959552), clock 27, endpoint 17540507 + 43046721 z. -/
def route306 : Chain :=
  ⟨⟨492214546, 1207959552⟩, 27, [], 27⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 492214546 1207959552 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 54081 (mod 131072): B = 498416914 (mod 1207959552), clock 27, endpoint 53284601 + 129140163 z. -/
def route307 : Chain :=
  ⟨⟨498416914, 1207959552⟩, 27, [], 27⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 498416914 1207959552 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 54366 (mod 131072): B = 501043474 (mod 1207959552), clock 27, endpoint 53565401 + 129140163 z. -/
def route308 : Chain :=
  ⟨⟨501043474, 1207959552⟩, 27, [], 27⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 501043474 1207959552 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 54400 (mod 131072): B = 501356818 (mod 1207959552), clock 27, endpoint 53598899 + 129140163 z. -/
def route309 : Chain :=
  ⟨⟨501356818, 1207959552⟩, 27, [], 27⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 501356818 1207959552 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 54447 (mod 131072): B = 501789970 (mod 1207959552), clock 27, endpoint 1986860 + 4782969 z. -/
def route310 : Chain :=
  ⟨⟨501789970, 1207959552⟩, 27, [], 27⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 501789970 1207959552 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 54671 (mod 131072): B = 503854354 (mod 1207959552), clock 27, endpoint 5985101 + 14348907 z. -/
def route311 : Chain :=
  ⟨⟨503854354, 1207959552⟩, 27, [], 27⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 503854354 1207959552 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 54763 (mod 131072): B = 504702226 (mod 1207959552), clock 27, endpoint 53956550 + 129140163 z. -/
def route312 : Chain :=
  ⟨⟨504702226, 1207959552⟩, 27, [], 27⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 504702226 1207959552 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 55035 (mod 131072): B = 507208978 (mod 1207959552), clock 27, endpoint 54224540 + 129140163 z. -/
def route313 : Chain :=
  ⟨⟨507208978, 1207959552⟩, 27, [], 27⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 507208978 1207959552 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 55041 (mod 131072): B = 507264274 (mod 1207959552), clock 27, endpoint 162691355 + 387420489 z. -/
def route314 : Chain :=
  ⟨⟨507264274, 1207959552⟩, 27, [], 27⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 507264274 1207959552 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 55334 (mod 131072): B = 509964562 (mod 1207959552), clock 27, endpoint 18173045 + 43046721 z. -/
def route315 : Chain :=
  ⟨⟨509964562, 1207959552⟩, 27, [], 27⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 509964562 1207959552 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 55713 (mod 131072): B = 513457426 (mod 1207959552), clock 27, endpoint 54892547 + 129140163 z. -/
def route316 : Chain :=
  ⟨⟨513457426, 1207959552⟩, 27, [], 27⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 513457426 1207959552 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 55939 (mod 131072): B = 515540242 (mod 1207959552), clock 27, endpoint 55115216 + 129140163 z. -/
def route317 : Chain :=
  ⟨⟨515540242, 1207959552⟩, 27, [], 27⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 515540242 1207959552 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 56001 (mod 131072): B = 516111634 (mod 1207959552), clock 27, endpoint 496586720 + 1162261467 z. -/
def route318 : Chain :=
  ⟨⟨516111634, 1207959552⟩, 27, [], 27⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 516111634 1207959552 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 56005 (mod 131072): B = 516148498 (mod 1207959552), clock 27, endpoint 55180244 + 129140163 z. -/
def route319 : Chain :=
  ⟨⟨516148498, 1207959552⟩, 27, [], 27⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 516148498 1207959552 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 56210 (mod 131072): B = 518037778 (mod 1207959552), clock 27, endpoint 55382222 + 129140163 z. -/
def route320 : Chain :=
  ⟨⟨518037778, 1207959552⟩, 27, [], 27⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 518037778 1207959552 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 56290 (mod 131072): B = 518775058 (mod 1207959552), clock 27, endpoint 55461044 + 129140163 z. -/
def route321 : Chain :=
  ⟨⟨518775058, 1207959552⟩, 27, [], 27⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 518775058 1207959552 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 56354 (mod 131072): B = 519364882 (mod 1207959552), clock 27, endpoint 18508034 + 43046721 z. -/
def route322 : Chain :=
  ⟨⟨519364882, 1207959552⟩, 27, [], 27⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 519364882 1207959552 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 56381 (mod 131072): B = 519613714 (mod 1207959552), clock 27, endpoint 6172301 + 14348907 z. -/
def route323 : Chain :=
  ⟨⟨519613714, 1207959552⟩, 27, [], 27⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 519613714 1207959552 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 56745 (mod 131072): B = 522968338 (mod 1207959552), clock 27, endpoint 18636446 + 43046721 z. -/
def route324 : Chain :=
  ⟨⟨522968338, 1207959552⟩, 27, [], 27⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 522968338 1207959552 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 56800 (mod 131072): B = 523475218 (mod 1207959552), clock 27, endpoint 18654509 + 43046721 z. -/
def route325 : Chain :=
  ⟨⟨523475218, 1207959552⟩, 27, [], 27⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 523475218 1207959552 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 57076 (mod 131072): B = 526018834 (mod 1207959552), clock 27, endpoint 56235458 + 129140163 z. -/
def route326 : Chain :=
  ⟨⟨526018834, 1207959552⟩, 27, [], 27⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 526018834 1207959552 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 57285 (mod 131072): B = 527944978 (mod 1207959552), clock 27, endpoint 56441378 + 129140163 z. -/
def route327 : Chain :=
  ⟨⟨527944978, 1207959552⟩, 27, [], 27⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 527944978 1207959552 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 57454 (mod 131072): B = 529502482 (mod 1207959552), clock 27, endpoint 56607887 + 129140163 z. -/
def route328 : Chain :=
  ⟨⟨529502482, 1207959552⟩, 27, [], 27⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 529502482 1207959552 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 57989 (mod 131072): B = 534433042 (mod 1207959552), clock 27, endpoint 19045001 + 43046721 z. -/
def route329 : Chain :=
  ⟨⟨534433042, 1207959552⟩, 27, [], 27⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 534433042 1207959552 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 58550 (mod 131072): B = 539603218 (mod 1207959552), clock 27, endpoint 57687734 + 129140163 z. -/
def route330 : Chain :=
  ⟨⟨539603218, 1207959552⟩, 27, [], 27⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 539603218 1207959552 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 58667 (mod 131072): B = 540681490 (mod 1207959552), clock 27, endpoint 19267670 + 43046721 z. -/
def route331 : Chain :=
  ⟨⟨540681490, 1207959552⟩, 27, [], 27⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 540681490 1207959552 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 58855 (mod 131072): B = 542414098 (mod 1207959552), clock 27, endpoint 6443138 + 14348907 z. -/
def route332 : Chain :=
  ⟨⟨542414098, 1207959552⟩, 27, [], 27⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 542414098 1207959552 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 58866 (mod 131072): B = 542515474 (mod 1207959552), clock 27, endpoint 173997227 + 387420489 z. -/
def route333 : Chain :=
  ⟨⟨542515474, 1207959552⟩, 27, [], 27⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 542515474 1207959552 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 58869 (mod 131072): B = 542543122 (mod 1207959552), clock 27, endpoint 58002032 + 129140163 z. -/
def route334 : Chain :=
  ⟨⟨542543122, 1207959552⟩, 27, [], 27⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 542543122 1207959552 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 59206 (mod 131072): B = 545648914 (mod 1207959552), clock 27, endpoint 175002194 + 387420489 z. -/
def route335 : Chain :=
  ⟨⟨545648914, 1207959552⟩, 27, [], 27⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 545648914 1207959552 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 59321 (mod 131072): B = 546708754 (mod 1207959552), clock 27, endpoint 58447370 + 129140163 z. -/
def route336 : Chain :=
  ⟨⟨546708754, 1207959552⟩, 27, [], 27⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 546708754 1207959552 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 59433 (mod 131072): B = 547740946 (mod 1207959552), clock 27, endpoint 58557719 + 129140163 z. -/
def route337 : Chain :=
  ⟨⟨547740946, 1207959552⟩, 27, [], 27⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 547740946 1207959552 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 59513 (mod 131072): B = 548478226 (mod 1207959552), clock 27, endpoint 175909619 + 387420489 z. -/
def route338 : Chain :=
  ⟨⟨548478226, 1207959552⟩, 27, [], 27⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 548478226 1207959552 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 59625 (mod 131072): B = 549510418 (mod 1207959552), clock 27, endpoint 58746890 + 129140163 z. -/
def route339 : Chain :=
  ⟨⟨549510418, 1207959552⟩, 27, [], 27⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 549510418 1207959552 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 59765 (mod 131072): B = 550800658 (mod 1207959552), clock 27, endpoint 176654477 + 387420489 z. -/
def route340 : Chain :=
  ⟨⟨550800658, 1207959552⟩, 27, [], 27⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 550800658 1207959552 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 59792 (mod 131072): B = 551049490 (mod 1207959552), clock 27, endpoint 58911428 + 129140163 z. -/
def route341 : Chain :=
  ⟨⟨551049490, 1207959552⟩, 27, [], 27⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 551049490 1207959552 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 59985 (mod 131072): B = 552828178 (mod 1207959552), clock 27, endpoint 6566843 + 14348907 z. -/
def route342 : Chain :=
  ⟨⟨552828178, 1207959552⟩, 27, [], 27⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 552828178 1207959552 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 60186 (mod 131072): B = 554680594 (mod 1207959552), clock 27, endpoint 177898862 + 387420489 z. -/
def route343 : Chain :=
  ⟨⟨554680594, 1207959552⟩, 27, [], 27⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 554680594 1207959552 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 60189 (mod 131072): B = 554708242 (mod 1207959552), clock 27, endpoint 59302577 + 129140163 z. -/
def route344 : Chain :=
  ⟨⟨554708242, 1207959552⟩, 27, [], 27⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 554708242 1207959552 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 60245 (mod 131072): B = 555224338 (mod 1207959552), clock 27, endpoint 178073255 + 387420489 z. -/
def route345 : Chain :=
  ⟨⟨555224338, 1207959552⟩, 27, [], 27⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 555224338 1207959552 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 60526 (mod 131072): B = 557814034 (mod 1207959552), clock 27, endpoint 178903829 + 387420489 z. -/
def route346 : Chain :=
  ⟨⟨557814034, 1207959552⟩, 27, [], 27⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 557814034 1207959552 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 60641 (mod 131072): B = 558873874 (mod 1207959552), clock 27, endpoint 59747915 + 129140163 z. -/
def route347 : Chain :=
  ⟨⟨558873874, 1207959552⟩, 27, [], 27⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 558873874 1207959552 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 60669 (mod 131072): B = 559131922 (mod 1207959552), clock 27, endpoint 6641723 + 14348907 z. -/
def route348 : Chain :=
  ⟨⟨559131922, 1207959552⟩, 27, [], 27⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 559131922 1207959552 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 60689 (mod 131072): B = 559316242 (mod 1207959552), clock 27, endpoint 59795207 + 129140163 z. -/
def route349 : Chain :=
  ⟨⟨559316242, 1207959552⟩, 27, [], 27⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 559316242 1207959552 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 60921 (mod 131072): B = 561454354 (mod 1207959552), clock 27, endpoint 180071363 + 387420489 z. -/
def route350 : Chain :=
  ⟨⟨561454354, 1207959552⟩, 27, [], 27⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 561454354 1207959552 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 61186 (mod 131072): B = 563896594 (mod 1207959552), clock 27, endpoint 60284882 + 129140163 z. -/
def route351 : Chain :=
  ⟨⟨563896594, 1207959552⟩, 27, [], 27⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 563896594 1207959552 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 61269 (mod 131072): B = 564661522 (mod 1207959552), clock 27, endpoint 20122220 + 43046721 z. -/
def route352 : Chain :=
  ⟨⟨564661522, 1207959552⟩, 27, [], 27⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 564661522 1207959552 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 61839 (mod 131072): B = 569914642 (mod 1207959552), clock 27, endpoint 20309420 + 43046721 z. -/
def route353 : Chain :=
  ⟨⟨569914642, 1207959552⟩, 27, [], 27⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 569914642 1207959552 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 61938 (mod 131072): B = 570827026 (mod 1207959552), clock 27, endpoint 549232184 + 1162261467 z. -/
def route354 : Chain :=
  ⟨⟨570827026, 1207959552⟩, 27, [], 27⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 570827026 1207959552 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 62056 (mod 131072): B = 571914514 (mod 1207959552), clock 27, endpoint 61142060 + 129140163 z. -/
def route355 : Chain :=
  ⟨⟨571914514, 1207959552⟩, 27, [], 27⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 571914514 1207959552 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 62117 (mod 131072): B = 572476690 (mod 1207959552), clock 27, endpoint 61202162 + 129140163 z. -/
def route356 : Chain :=
  ⟨⟨572476690, 1207959552⟩, 27, [], 27⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 572476690 1207959552 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 62285 (mod 131072): B = 574024978 (mod 1207959552), clock 27, endpoint 20455895 + 43046721 z. -/
def route357 : Chain :=
  ⟨⟨574024978, 1207959552⟩, 27, [], 27⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 574024978 1207959552 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 62625 (mod 131072): B = 577158418 (mod 1207959552), clock 27, endpoint 20567558 + 43046721 z. -/
def route358 : Chain :=
  ⟨⟨577158418, 1207959552⟩, 27, [], 27⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 577158418 1207959552 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 62674 (mod 131072): B = 577610002 (mod 1207959552), clock 27, endpoint 185252852 + 387420489 z. -/
def route359 : Chain :=
  ⟨⟨577610002, 1207959552⟩, 27, [], 27⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 577610002 1207959552 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 63072 (mod 131072): B = 581277970 (mod 1207959552), clock 27, endpoint 62143085 + 129140163 z. -/
def route360 : Chain :=
  ⟨⟨581277970, 1207959552⟩, 27, [], 27⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 581277970 1207959552 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 63202 (mod 131072): B = 582476050 (mod 1207959552), clock 27, endpoint 186813506 + 387420489 z. -/
def route361 : Chain :=
  ⟨⟨582476050, 1207959552⟩, 27, [], 27⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 582476050 1207959552 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 63298 (mod 131072): B = 583360786 (mod 1207959552), clock 27, endpoint 62365754 + 129140163 z. -/
def route362 : Chain :=
  ⟨⟨583360786, 1207959552⟩, 27, [], 27⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 583360786 1207959552 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 63616 (mod 131072): B = 586291474 (mod 1207959552), clock 27, endpoint 188037200 + 387420489 z. -/
def route363 : Chain :=
  ⟨⟨586291474, 1207959552⟩, 27, [], 27⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 586291474 1207959552 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 63617 (mod 131072): B = 586300690 (mod 1207959552), clock 27, endpoint 62680052 + 129140163 z. -/
def route364 : Chain :=
  ⟨⟨586300690, 1207959552⟩, 27, [], 27⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 586300690 1207959552 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 63977 (mod 131072): B = 589618450 (mod 1207959552), clock 27, endpoint 189104240 + 387420489 z. -/
def route365 : Chain :=
  ⟨⟨589618450, 1207959552⟩, 27, [], 27⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 589618450 1207959552 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 64068 (mod 131072): B = 590457106 (mod 1207959552), clock 27, endpoint 189373214 + 387420489 z. -/
def route366 : Chain :=
  ⟨⟨590457106, 1207959552⟩, 27, [], 27⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 590457106 1207959552 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 64258 (mod 131072): B = 592208146 (mod 1207959552), clock 27, endpoint 189934814 + 387420489 z. -/
def route367 : Chain :=
  ⟨⟨592208146, 1207959552⟩, 27, [], 27⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 592208146 1207959552 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 64378 (mod 131072): B = 593314066 (mod 1207959552), clock 27, endpoint 21143279 + 43046721 z. -/
def route368 : Chain :=
  ⟨⟨593314066, 1207959552⟩, 27, [], 27⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 593314066 1207959552 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 64825 (mod 131072): B = 597433618 (mod 1207959552), clock 27, endpoint 63870248 + 129140163 z. -/
def route369 : Chain :=
  ⟨⟨597433618, 1207959552⟩, 27, [], 27⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 597433618 1207959552 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 64899 (mod 131072): B = 598115602 (mod 1207959552), clock 27, endpoint 63943157 + 129140163 z. -/
def route370 : Chain :=
  ⟨⟨598115602, 1207959552⟩, 27, [], 27⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 598115602 1207959552 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 65001 (mod 131072): B = 599055634 (mod 1207959552), clock 27, endpoint 21347885 + 43046721 z. -/
def route371 : Chain :=
  ⟨⟨599055634, 1207959552⟩, 27, [], 27⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 599055634 1207959552 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 65189 (mod 131072): B = 600788242 (mod 1207959552), clock 27, endpoint 7136543 + 14348907 z. -/
def route372 : Chain :=
  ⟨⟨600788242, 1207959552⟩, 27, [], 27⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 600788242 1207959552 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 65370 (mod 131072): B = 602456338 (mod 1207959552), clock 27, endpoint 64407215 + 129140163 z. -/
def route373 : Chain :=
  ⟨⟨602456338, 1207959552⟩, 27, [], 27⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 602456338 1207959552 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 65565 (mod 131072): B = 604253458 (mod 1207959552), clock 27, endpoint 21533114 + 43046721 z. -/
def route374 : Chain :=
  ⟨⟨604253458, 1207959552⟩, 27, [], 27⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 604253458 1207959552 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 65734 (mod 131072): B = 605810962 (mod 1207959552), clock 27, endpoint 21588617 + 43046721 z. -/
def route375 : Chain :=
  ⟨⟨605810962, 1207959552⟩, 27, [], 27⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 605810962 1207959552 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 65757 (mod 131072): B = 606022930 (mod 1207959552), clock 27, endpoint 7198724 + 14348907 z. -/
def route376 : Chain :=
  ⟨⟨606022930, 1207959552⟩, 27, [], 27⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 606022930 1207959552 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 65954 (mod 131072): B = 607838482 (mod 1207959552), clock 27, endpoint 194947823 + 387420489 z. -/
def route377 : Chain :=
  ⟨⟨607838482, 1207959552⟩, 27, [], 27⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 607838482 1207959552 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 66017 (mod 131072): B = 608419090 (mod 1207959552), clock 27, endpoint 21681560 + 43046721 z. -/
def route378 : Chain :=
  ⟨⟨608419090, 1207959552⟩, 27, [], 27⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 608419090 1207959552 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 67538 (mod 131072): B = 622436626 (mod 1207959552), clock 27, endpoint 199629785 + 387420489 z. -/
def route379 : Chain :=
  ⟨⟨622436626, 1207959552⟩, 27, [], 27⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 622436626 1207959552 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 67539 (mod 131072): B = 622445842 (mod 1207959552), clock 27, endpoint 66544247 + 129140163 z. -/
def route380 : Chain :=
  ⟨⟨622445842, 1207959552⟩, 27, [], 27⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 622445842 1207959552 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 67767 (mod 131072): B = 624547090 (mod 1207959552), clock 27, endpoint 66768887 + 129140163 z. -/
def route381 : Chain :=
  ⟨⟨624547090, 1207959552⟩, 27, [], 27⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 624547090 1207959552 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 67829 (mod 131072): B = 625118482 (mod 1207959552), clock 27, endpoint 22276658 + 43046721 z. -/
def route382 : Chain :=
  ⟨⟨625118482, 1207959552⟩, 27, [], 27⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 625118482 1207959552 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 67831 (mod 131072): B = 625136914 (mod 1207959552), clock 27, endpoint 22277315 + 43046721 z. -/
def route383 : Chain :=
  ⟨⟨625136914, 1207959552⟩, 27, [], 27⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 625136914 1207959552 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 68222 (mod 131072): B = 628740370 (mod 1207959552), clock 27, endpoint 22405727 + 43046721 z. -/
def route384 : Chain :=
  ⟨⟨628740370, 1207959552⟩, 27, [], 27⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 628740370 1207959552 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 68283 (mod 131072): B = 629302546 (mod 1207959552), clock 27, endpoint 22425761 + 43046721 z. -/
def route385 : Chain :=
  ⟨⟨629302546, 1207959552⟩, 27, [], 27⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 629302546 1207959552 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 68562 (mod 131072): B = 631873810 (mod 1207959552), clock 27, endpoint 22517390 + 43046721 z. -/
def route386 : Chain :=
  ⟨⟨631873810, 1207959552⟩, 27, [], 27⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 631873810 1207959552 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 68650 (mod 131072): B = 632684818 (mod 1207959552), clock 27, endpoint 67638872 + 129140163 z. -/
def route387 : Chain :=
  ⟨⟨632684818, 1207959552⟩, 27, [], 27⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 632684818 1207959552 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 69009 (mod 131072): B = 635993362 (mod 1207959552), clock 27, endpoint 67992581 + 129140163 z. -/
def route388 : Chain :=
  ⟨⟨635993362, 1207959552⟩, 27, [], 27⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 635993362 1207959552 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 69044 (mod 131072): B = 636315922 (mod 1207959552), clock 27, endpoint 204081194 + 387420489 z. -/
def route389 : Chain :=
  ⟨⟨636315922, 1207959552⟩, 27, [], 27⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 636315922 1207959552 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 69077 (mod 131072): B = 636620050 (mod 1207959552), clock 27, endpoint 22686527 + 43046721 z. -/
def route390 : Chain :=
  ⟨⟨636620050, 1207959552⟩, 27, [], 27⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 636620050 1207959552 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 69102 (mod 131072): B = 636850450 (mod 1207959552), clock 27, endpoint 68084210 + 129140163 z. -/
def route391 : Chain :=
  ⟨⟨636850450, 1207959552⟩, 27, [], 27⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 636850450 1207959552 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 69309 (mod 131072): B = 638758162 (mod 1207959552), clock 27, endpoint 22762721 + 43046721 z. -/
def route392 : Chain :=
  ⟨⟨638758162, 1207959552⟩, 27, [], 27⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 638758162 1207959552 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 69362 (mod 131072): B = 639246610 (mod 1207959552), clock 27, endpoint 205021133 + 387420489 z. -/
def route393 : Chain :=
  ⟨⟨639246610, 1207959552⟩, 27, [], 27⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 639246610 1207959552 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 69520 (mod 131072): B = 640702738 (mod 1207959552), clock 27, endpoint 68496050 + 129140163 z. -/
def route394 : Chain :=
  ⟨⟨640702738, 1207959552⟩, 27, [], 27⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 640702738 1207959552 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 69554 (mod 131072): B = 641016082 (mod 1207959552), clock 27, endpoint 68529548 + 129140163 z. -/
def route395 : Chain :=
  ⟨⟨641016082, 1207959552⟩, 27, [], 27⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 641016082 1207959552 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 69818 (mod 131072): B = 643449106 (mod 1207959552), clock 27, endpoint 68789657 + 129140163 z. -/
def route396 : Chain :=
  ⟨⟨643449106, 1207959552⟩, 27, [], 27⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 643449106 1207959552 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 69917 (mod 131072): B = 644361490 (mod 1207959552), clock 27, endpoint 68887199 + 129140163 z. -/
def route397 : Chain :=
  ⟨⟨644361490, 1207959552⟩, 27, [], 27⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 644361490 1207959552 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 70514 (mod 131072): B = 649863442 (mod 1207959552), clock 27, endpoint 208426196 + 387420489 z. -/
def route398 : Chain :=
  ⟨⟨649863442, 1207959552⟩, 27, [], 27⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 649863442 1207959552 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 70517 (mod 131072): B = 649891090 (mod 1207959552), clock 27, endpoint 69478355 + 129140163 z. -/
def route399 : Chain :=
  ⟨⟨649891090, 1207959552⟩, 27, [], 27⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 649891090 1207959552 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 70541 (mod 131072): B = 650112274 (mod 1207959552), clock 27, endpoint 23167334 + 43046721 z. -/
def route400 : Chain :=
  ⟨⟨650112274, 1207959552⟩, 27, [], 27⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 650112274 1207959552 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 71221 (mod 131072): B = 656379154 (mod 1207959552), clock 27, endpoint 23390660 + 43046721 z. -/
def route401 : Chain :=
  ⟨⟨656379154, 1207959552⟩, 27, [], 27⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 656379154 1207959552 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 71288 (mod 131072): B = 656996626 (mod 1207959552), clock 27, endpoint 70237991 + 129140163 z. -/
def route402 : Chain :=
  ⟨⟨656996626, 1207959552⟩, 27, [], 27⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 656996626 1207959552 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 71471 (mod 131072): B = 658683154 (mod 1207959552), clock 27, endpoint 23472767 + 43046721 z. -/
def route403 : Chain :=
  ⟨⟨658683154, 1207959552⟩, 27, [], 27⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 658683154 1207959552 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 71722 (mod 131072): B = 660996370 (mod 1207959552), clock 27, endpoint 211996784 + 387420489 z. -/
def route404 : Chain :=
  ⟨⟨660996370, 1207959552⟩, 27, [], 27⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 660996370 1207959552 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 71896 (mod 131072): B = 662599954 (mod 1207959552), clock 27, endpoint 212511089 + 387420489 z. -/
def route405 : Chain :=
  ⟨⟨662599954, 1207959552⟩, 27, [], 27⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 662599954 1207959552 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 71942 (mod 131072): B = 663023890 (mod 1207959552), clock 27, endpoint 70882352 + 129140163 z. -/
def route406 : Chain :=
  ⟨⟨663023890, 1207959552⟩, 27, [], 27⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 663023890 1207959552 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 71957 (mod 131072): B = 663162130 (mod 1207959552), clock 27, endpoint 70897133 + 129140163 z. -/
def route407 : Chain :=
  ⟨⟨663162130, 1207959552⟩, 27, [], 27⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 663162130 1207959552 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 72004 (mod 131072): B = 663595282 (mod 1207959552), clock 27, endpoint 70943438 + 129140163 z. -/
def route408 : Chain :=
  ⟨⟨663595282, 1207959552⟩, 27, [], 27⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 663595282 1207959552 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 72289 (mod 131072): B = 666221842 (mod 1207959552), clock 27, endpoint 71224238 + 129140163 z. -/
def route409 : Chain :=
  ⟨⟨666221842, 1207959552⟩, 27, [], 27⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 666221842 1207959552 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 72317 (mod 131072): B = 666479890 (mod 1207959552), clock 27, endpoint 7916870 + 14348907 z. -/
def route410 : Chain :=
  ⟨⟨666479890, 1207959552⟩, 27, [], 27⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 666479890 1207959552 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 72357 (mod 131072): B = 666848530 (mod 1207959552), clock 27, endpoint 23763746 + 43046721 z. -/
def route411 : Chain :=
  ⟨⟨666848530, 1207959552⟩, 27, [], 27⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 666848530 1207959552 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 72833 (mod 131072): B = 671235346 (mod 1207959552), clock 27, endpoint 215280659 + 387420489 z. -/
def route412 : Chain :=
  ⟨⟨671235346, 1207959552⟩, 27, [], 27⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 671235346 1207959552 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 72846 (mod 131072): B = 671355154 (mod 1207959552), clock 27, endpoint 71773028 + 129140163 z. -/
def route413 : Chain :=
  ⟨⟨671355154, 1207959552⟩, 27, [], 27⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 671355154 1207959552 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 73090 (mod 131072): B = 673603858 (mod 1207959552), clock 27, endpoint 24004478 + 43046721 z. -/
def route414 : Chain :=
  ⟨⟨673603858, 1207959552⟩, 27, [], 27⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 673603858 1207959552 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 73197 (mod 131072): B = 674589970 (mod 1207959552), clock 27, endpoint 72118856 + 129140163 z. -/
def route415 : Chain :=
  ⟨⟨674589970, 1207959552⟩, 27, [], 27⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 674589970 1207959552 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 73243 (mod 131072): B = 675013906 (mod 1207959552), clock 27, endpoint 72164177 + 129140163 z. -/
def route416 : Chain :=
  ⟨⟨675013906, 1207959552⟩, 27, [], 27⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 675013906 1207959552 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 73550 (mod 131072): B = 677843218 (mod 1207959552), clock 27, endpoint 72466652 + 129140163 z. -/
def route417 : Chain :=
  ⟨⟨677843218, 1207959552⟩, 27, [], 27⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 677843218 1207959552 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 73797 (mod 131072): B = 680119570 (mod 1207959552), clock 27, endpoint 72710012 + 129140163 z. -/
def route418 : Chain :=
  ⟨⟨680119570, 1207959552⟩, 27, [], 27⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 680119570 1207959552 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 73821 (mod 131072): B = 680340754 (mod 1207959552), clock 27, endpoint 24244553 + 43046721 z. -/
def route419 : Chain :=
  ⟨⟨680340754, 1207959552⟩, 27, [], 27⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 680340754 1207959552 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 74361 (mod 131072): B = 685317394 (mod 1207959552), clock 27, endpoint 73265699 + 129140163 z. -/
def route420 : Chain :=
  ⟨⟨685317394, 1207959552⟩, 27, [], 27⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 685317394 1207959552 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 74720 (mod 131072): B = 688625938 (mod 1207959552), clock 27, endpoint 73619408 + 129140163 z. -/
def route421 : Chain :=
  ⟨⟨688625938, 1207959552⟩, 27, [], 27⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 688625938 1207959552 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 75003 (mod 131072): B = 691234066 (mod 1207959552), clock 27, endpoint 73898237 + 129140163 z. -/
def route422 : Chain :=
  ⟨⟨691234066, 1207959552⟩, 27, [], 27⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 691234066 1207959552 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 75020 (mod 131072): B = 691390738 (mod 1207959552), clock 27, endpoint 73914986 + 129140163 z. -/
def route423 : Chain :=
  ⟨⟨691390738, 1207959552⟩, 27, [], 27⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 691390738 1207959552 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 75029 (mod 131072): B = 691473682 (mod 1207959552), clock 27, endpoint 8213762 + 14348907 z. -/
def route424 : Chain :=
  ⟨⟨691473682, 1207959552⟩, 27, [], 27⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 691473682 1207959552 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 75117 (mod 131072): B = 692284690 (mod 1207959552), clock 27, endpoint 74010557 + 129140163 z. -/
def route425 : Chain :=
  ⟨⟨692284690, 1207959552⟩, 27, [], 27⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 692284690 1207959552 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 75170 (mod 131072): B = 692773138 (mod 1207959552), clock 27, endpoint 666564977 + 1162261467 z. -/
def route426 : Chain :=
  ⟨⟨692773138, 1207959552⟩, 27, [], 27⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 692773138 1207959552 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 75736 (mod 131072): B = 697989394 (mod 1207959552), clock 27, endpoint 74620433 + 129140163 z. -/
def route427 : Chain :=
  ⟨⟨697989394, 1207959552⟩, 27, [], 27⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 697989394 1207959552 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 75741 (mod 131072): B = 698035474 (mod 1207959552), clock 27, endpoint 223876082 + 387420489 z. -/
def route428 : Chain :=
  ⟨⟨698035474, 1207959552⟩, 27, [], 27⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 698035474 1207959552 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 75951 (mod 131072): B = 699970834 (mod 1207959552), clock 27, endpoint 8314697 + 14348907 z. -/
def route429 : Chain :=
  ⟨⟨699970834, 1207959552⟩, 27, [], 27⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 699970834 1207959552 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 76002 (mod 131072): B = 700440850 (mod 1207959552), clock 27, endpoint 74882513 + 129140163 z. -/
def route430 : Chain :=
  ⟨⟨700440850, 1207959552⟩, 27, [], 27⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 700440850 1207959552 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 76057 (mod 131072): B = 700947730 (mod 1207959552), clock 27, endpoint 74936702 + 129140163 z. -/
def route431 : Chain :=
  ⟨⟨700947730, 1207959552⟩, 27, [], 27⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 700947730 1207959552 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 76437 (mod 131072): B = 704449810 (mod 1207959552), clock 27, endpoint 25103702 + 43046721 z. -/
def route432 : Chain :=
  ⟨⟨704449810, 1207959552⟩, 27, [], 27⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 704449810 1207959552 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 76473 (mod 131072): B = 704781586 (mod 1207959552), clock 27, endpoint 75346571 + 129140163 z. -/
def route433 : Chain :=
  ⟨⟨704781586, 1207959552⟩, 27, [], 27⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 704781586 1207959552 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 76478 (mod 131072): B = 704827666 (mod 1207959552), clock 27, endpoint 25117166 + 43046721 z. -/
def route434 : Chain :=
  ⟨⟨704827666, 1207959552⟩, 27, [], 27⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 704827666 1207959552 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 76665 (mod 131072): B = 706551058 (mod 1207959552), clock 27, endpoint 226607222 + 387420489 z. -/
def route435 : Chain :=
  ⟨⟨706551058, 1207959552⟩, 27, [], 27⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 706551058 1207959552 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 76980 (mod 131072): B = 709454098 (mod 1207959552), clock 27, endpoint 75846098 + 129140163 z. -/
def route436 : Chain :=
  ⟨⟨709454098, 1207959552⟩, 27, [], 27⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 709454098 1207959552 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 77056 (mod 131072): B = 710154514 (mod 1207959552), clock 27, endpoint 75920978 + 129140163 z. -/
def route437 : Chain :=
  ⟨⟨710154514, 1207959552⟩, 27, [], 27⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 710154514 1207959552 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 77101 (mod 131072): B = 710569234 (mod 1207959552), clock 27, endpoint 25321772 + 43046721 z. -/
def route438 : Chain :=
  ⟨⟨710569234, 1207959552⟩, 27, [], 27⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 710569234 1207959552 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 77493 (mod 131072): B = 714181906 (mod 1207959552), clock 27, endpoint 76351538 + 129140163 z. -/
def route439 : Chain :=
  ⟨⟨714181906, 1207959552⟩, 27, [], 27⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 714181906 1207959552 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 77508 (mod 131072): B = 714320146 (mod 1207959552), clock 27, endpoint 76366316 + 129140163 z. -/
def route440 : Chain :=
  ⟨⟨714320146, 1207959552⟩, 27, [], 27⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 714320146 1207959552 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 77888 (mod 131072): B = 717822226 (mod 1207959552), clock 27, endpoint 76740716 + 129140163 z. -/
def route441 : Chain :=
  ⟨⟨717822226, 1207959552⟩, 27, [], 27⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 717822226 1207959552 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 78226 (mod 131072): B = 720937234 (mod 1207959552), clock 27, endpoint 77073734 + 129140163 z. -/
def route442 : Chain :=
  ⟨⟨720937234, 1207959552⟩, 27, [], 27⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 720937234 1207959552 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 78318 (mod 131072): B = 721785106 (mod 1207959552), clock 27, endpoint 231493133 + 387420489 z. -/
def route443 : Chain :=
  ⟨⟨721785106, 1207959552⟩, 27, [], 27⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 721785106 1207959552 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 78402 (mod 131072): B = 722559250 (mod 1207959552), clock 27, endpoint 25749047 + 43046721 z. -/
def route444 : Chain :=
  ⟨⟨722559250, 1207959552⟩, 27, [], 27⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 722559250 1207959552 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 78737 (mod 131072): B = 725646610 (mod 1207959552), clock 27, endpoint 77577203 + 129140163 z. -/
def route445 : Chain :=
  ⟨⟨725646610, 1207959552⟩, 27, [], 27⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 725646610 1207959552 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 78770 (mod 131072): B = 725950738 (mod 1207959552), clock 27, endpoint 232829147 + 387420489 z. -/
def route446 : Chain :=
  ⟨⟨725950738, 1207959552⟩, 27, [], 27⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 725950738 1207959552 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 78773 (mod 131072): B = 725978386 (mod 1207959552), clock 27, endpoint 77612672 + 129140163 z. -/
def route447 : Chain :=
  ⟨⟨725978386, 1207959552⟩, 27, [], 27⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 725978386 1207959552 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 78996 (mod 131072): B = 728033554 (mod 1207959552), clock 27, endpoint 233497154 + 387420489 z. -/
def route448 : Chain :=
  ⟨⟨728033554, 1207959552⟩, 27, [], 27⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 728033554 1207959552 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 79123 (mod 131072): B = 729203986 (mod 1207959552), clock 27, endpoint 77957513 + 129140163 z. -/
def route449 : Chain :=
  ⟨⟨729203986, 1207959552⟩, 27, [], 27⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 729203986 1207959552 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 79134 (mod 131072): B = 729305362 (mod 1207959552), clock 27, endpoint 77968352 + 129140163 z. -/
def route450 : Chain :=
  ⟨⟨729305362, 1207959552⟩, 27, [], 27⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 729305362 1207959552 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 79189 (mod 131072): B = 729812242 (mod 1207959552), clock 27, endpoint 78022541 + 129140163 z. -/
def route451 : Chain :=
  ⟨⟨729812242, 1207959552⟩, 27, [], 27⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 729812242 1207959552 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 79241 (mod 131072): B = 730291474 (mod 1207959552), clock 27, endpoint 2107991891 + 3486784401 z. -/
def route452 : Chain :=
  ⟨⟨730291474, 1207959552⟩, 27, [], 27⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 730291474 1207959552 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 79301 (mod 131072): B = 730844434 (mod 1207959552), clock 27, endpoint 78132890 + 129140163 z. -/
def route453 : Chain :=
  ⟨⟨730844434, 1207959552⟩, 27, [], 27⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 730844434 1207959552 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 79418 (mod 131072): B = 731922706 (mod 1207959552), clock 27, endpoint 26082722 + 43046721 z. -/
def route454 : Chain :=
  ⟨⟨731922706, 1207959552⟩, 27, [], 27⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 731922706 1207959552 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 79716 (mod 131072): B = 734669074 (mod 1207959552), clock 27, endpoint 235625318 + 387420489 z. -/
def route455 : Chain :=
  ⟨⟨734669074, 1207959552⟩, 27, [], 27⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 734669074 1207959552 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 80147 (mod 131072): B = 738641170 (mod 1207959552), clock 27, endpoint 236899262 + 387420489 z. -/
def route456 : Chain :=
  ⟨⟨738641170, 1207959552⟩, 27, [], 27⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 738641170 1207959552 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 80298 (mod 131072): B = 740032786 (mod 1207959552), clock 27, endpoint 79115195 + 129140163 z. -/
def route457 : Chain :=
  ⟨⟨740032786, 1207959552⟩, 27, [], 27⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 740032786 1207959552 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 80493 (mod 131072): B = 741829906 (mod 1207959552), clock 27, endpoint 26435774 + 43046721 z. -/
def route458 : Chain :=
  ⟨⟨741829906, 1207959552⟩, 27, [], 27⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 741829906 1207959552 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 80524 (mod 131072): B = 742115602 (mod 1207959552), clock 27, endpoint 79337864 + 129140163 z. -/
def route459 : Chain :=
  ⟨⟨742115602, 1207959552⟩, 27, [], 27⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 742115602 1207959552 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 80687 (mod 131072): B = 743617810 (mod 1207959552), clock 27, endpoint 2944388 + 4782969 z. -/
def route460 : Chain :=
  ⟨⟨743617810, 1207959552⟩, 27, [], 27⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 743617810 1207959552 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 80713 (mod 131072): B = 743857426 (mod 1207959552), clock 27, endpoint 238572236 + 387420489 z. -/
def route461 : Chain :=
  ⟨⟨743857426, 1207959552⟩, 27, [], 27⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 743857426 1207959552 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 80911 (mod 131072): B = 745682194 (mod 1207959552), clock 27, endpoint 8857685 + 14348907 z. -/
def route462 : Chain :=
  ⟨⟨745682194, 1207959552⟩, 27, [], 27⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 745682194 1207959552 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 81054 (mod 131072): B = 747000082 (mod 1207959552), clock 27, endpoint 79860053 + 129140163 z. -/
def route463 : Chain :=
  ⟨⟨747000082, 1207959552⟩, 27, [], 27⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 747000082 1207959552 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 81183 (mod 131072): B = 748188946 (mod 1207959552), clock 27, endpoint 26662385 + 43046721 z. -/
def route464 : Chain :=
  ⟨⟨748188946, 1207959552⟩, 27, [], 27⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 748188946 1207959552 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 81963 (mod 131072): B = 755377426 (mod 1207959552), clock 27, endpoint 26918552 + 43046721 z. -/
def route465 : Chain :=
  ⟨⟨755377426, 1207959552⟩, 27, [], 27⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 755377426 1207959552 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 82197 (mod 131072): B = 757533970 (mod 1207959552), clock 27, endpoint 26995403 + 43046721 z. -/
def route466 : Chain :=
  ⟨⟨757533970, 1207959552⟩, 27, [], 27⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 757533970 1207959552 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 82301 (mod 131072): B = 758492434 (mod 1207959552), clock 27, endpoint 243266024 + 387420489 z. -/
def route467 : Chain :=
  ⟨⟨758492434, 1207959552⟩, 27, [], 27⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 758492434 1207959552 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 82365 (mod 131072): B = 759082258 (mod 1207959552), clock 27, endpoint 81151733 + 129140163 z. -/
def route468 : Chain :=
  ⟨⟨759082258, 1207959552⟩, 27, [], 27⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 759082258 1207959552 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 82411 (mod 131072): B = 759506194 (mod 1207959552), clock 27, endpoint 243591158 + 387420489 z. -/
def route469 : Chain :=
  ⟨⟨759506194, 1207959552⟩, 27, [], 27⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 759506194 1207959552 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 82484 (mod 131072): B = 760178962 (mod 1207959552), clock 27, endpoint 81268976 + 129140163 z. -/
def route470 : Chain :=
  ⟨⟨760178962, 1207959552⟩, 27, [], 27⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 760178962 1207959552 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 83038 (mod 131072): B = 765284626 (mod 1207959552), clock 27, endpoint 27271604 + 43046721 z. -/
def route471 : Chain :=
  ⟨⟨765284626, 1207959552⟩, 27, [], 27⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 765284626 1207959552 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 83259 (mod 131072): B = 767321362 (mod 1207959552), clock 27, endpoint 82032554 + 129140163 z. -/
def route472 : Chain :=
  ⟨⟨767321362, 1207959552⟩, 27, [], 27⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 767321362 1207959552 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 83435 (mod 131072): B = 768943378 (mod 1207959552), clock 27, endpoint 27401987 + 43046721 z. -/
def route473 : Chain :=
  ⟨⟨768943378, 1207959552⟩, 27, [], 27⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 768943378 1207959552 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 83578 (mod 131072): B = 770261266 (mod 1207959552), clock 27, endpoint 82346852 + 129140163 z. -/
def route474 : Chain :=
  ⟨⟨770261266, 1207959552⟩, 27, [], 27⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 770261266 1207959552 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 83596 (mod 131072): B = 770427154 (mod 1207959552), clock 27, endpoint 247093760 + 387420489 z. -/
def route475 : Chain :=
  ⟨⟨770427154, 1207959552⟩, 27, [], 27⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 770427154 1207959552 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 83623 (mod 131072): B = 770675986 (mod 1207959552), clock 27, endpoint 9154577 + 14348907 z. -/
def route476 : Chain :=
  ⟨⟨770675986, 1207959552⟩, 27, [], 27⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 770675986 1207959552 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 83937 (mod 131072): B = 773569810 (mod 1207959552), clock 27, endpoint 82700561 + 129140163 z. -/
def route477 : Chain :=
  ⟨⟨773569810, 1207959552⟩, 27, [], 27⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 773569810 1207959552 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 84439 (mod 131072): B = 778196242 (mod 1207959552), clock 27, endpoint 83195162 + 129140163 z. -/
def route478 : Chain :=
  ⟨⟨778196242, 1207959552⟩, 27, [], 27⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 778196242 1207959552 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 84448 (mod 131072): B = 778279186 (mod 1207959552), clock 27, endpoint 83204030 + 129140163 z. -/
def route479 : Chain :=
  ⟨⟨778279186, 1207959552⟩, 27, [], 27⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 778279186 1207959552 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 84655 (mod 131072): B = 780186898 (mod 1207959552), clock 27, endpoint 9267554 + 14348907 z. -/
def route480 : Chain :=
  ⟨⟨780186898, 1207959552⟩, 27, [], 27⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 780186898 1207959552 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 84962 (mod 131072): B = 783016210 (mod 1207959552), clock 27, endpoint 27903485 + 43046721 z. -/
def route481 : Chain :=
  ⟨⟨783016210, 1207959552⟩, 27, [], 27⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 783016210 1207959552 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 85074 (mod 131072): B = 784048402 (mod 1207959552), clock 27, endpoint 27940268 + 43046721 z. -/
def route482 : Chain :=
  ⟨⟨784048402, 1207959552⟩, 27, [], 27⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 784048402 1207959552 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 85437 (mod 131072): B = 787393810 (mod 1207959552), clock 27, endpoint 9353162 + 14348907 z. -/
def route483 : Chain :=
  ⟨⟨787393810, 1207959552⟩, 27, [], 27⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 787393810 1207959552 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 85695 (mod 131072): B = 789771538 (mod 1207959552), clock 27, endpoint 28144217 + 43046721 z. -/
def route484 : Chain :=
  ⟨⟨789771538, 1207959552⟩, 27, [], 27⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 789771538 1207959552 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 86009 (mod 131072): B = 792665362 (mod 1207959552), clock 27, endpoint 84742022 + 129140163 z. -/
def route485 : Chain :=
  ⟨⟨792665362, 1207959552⟩, 27, [], 27⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 792665362 1207959552 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 86216 (mod 131072): B = 794573074 (mod 1207959552), clock 27, endpoint 84945971 + 129140163 z. -/
def route486 : Chain :=
  ⟨⟨794573074, 1207959552⟩, 27, [], 27⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 794573074 1207959552 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 86273 (mod 131072): B = 795098386 (mod 1207959552), clock 27, endpoint 85002131 + 129140163 z. -/
def route487 : Chain :=
  ⟨⟨795098386, 1207959552⟩, 27, [], 27⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 795098386 1207959552 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 86313 (mod 131072): B = 795467026 (mod 1207959552), clock 27, endpoint 85041542 + 129140163 z. -/
def route488 : Chain :=
  ⟨⟨795467026, 1207959552⟩, 27, [], 27⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 795467026 1207959552 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 86430 (mod 131072): B = 796545298 (mod 1207959552), clock 27, endpoint 28385606 + 43046721 z. -/
def route489 : Chain :=
  ⟨⟨796545298, 1207959552⟩, 27, [], 27⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 796545298 1207959552 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 86650 (mod 131072): B = 798572818 (mod 1207959552), clock 27, endpoint 256120724 + 387420489 z. -/
def route490 : Chain :=
  ⟨⟨798572818, 1207959552⟩, 27, [], 27⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 798572818 1207959552 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 86932 (mod 131072): B = 801171730 (mod 1207959552), clock 27, endpoint 85651418 + 129140163 z. -/
def route491 : Chain :=
  ⟨⟨801171730, 1207959552⟩, 27, [], 27⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 801171730 1207959552 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 87105 (mod 131072): B = 802766098 (mod 1207959552), clock 27, endpoint 85821869 + 129140163 z. -/
def route492 : Chain :=
  ⟨⟨802766098, 1207959552⟩, 27, [], 27⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 802766098 1207959552 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 87222 (mod 131072): B = 803844370 (mod 1207959552), clock 27, endpoint 28645715 + 43046721 z. -/
def route493 : Chain :=
  ⟨⟨803844370, 1207959552⟩, 27, [], 27⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 803844370 1207959552 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 87367 (mod 131072): B = 805180690 (mod 1207959552), clock 27, endpoint 9564446 + 14348907 z. -/
def route494 : Chain :=
  ⟨⟨805180690, 1207959552⟩, 27, [], 27⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 805180690 1207959552 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 87443 (mod 131072): B = 805881106 (mod 1207959552), clock 27, endpoint 86154887 + 129140163 z. -/
def route495 : Chain :=
  ⟨⟨805881106, 1207959552⟩, 27, [], 27⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 805881106 1207959552 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 87471 (mod 131072): B = 806139154 (mod 1207959552), clock 27, endpoint 9575831 + 14348907 z. -/
def route496 : Chain :=
  ⟨⟨806139154, 1207959552⟩, 27, [], 27⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 806139154 1207959552 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 87593 (mod 131072): B = 807263506 (mod 1207959552), clock 27, endpoint 86302676 + 129140163 z. -/
def route497 : Chain :=
  ⟨⟨807263506, 1207959552⟩, 27, [], 27⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 807263506 1207959552 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 87669 (mod 131072): B = 807963922 (mod 1207959552), clock 27, endpoint 86377556 + 129140163 z. -/
def route498 : Chain :=
  ⟨⟨807963922, 1207959552⟩, 27, [], 27⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 807963922 1207959552 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 87762 (mod 131072): B = 808821010 (mod 1207959552), clock 27, endpoint 86469185 + 129140163 z. -/
def route499 : Chain :=
  ⟨⟨808821010, 1207959552⟩, 27, [], 27⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 808821010 1207959552 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 88297 (mod 131072): B = 813751570 (mod 1207959552), clock 27, endpoint 28998767 + 43046721 z. -/
def route500 : Chain :=
  ⟨⟨813751570, 1207959552⟩, 27, [], 27⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 813751570 1207959552 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 88299 (mod 131072): B = 813770002 (mod 1207959552), clock 27, endpoint 28999424 + 43046721 z. -/
def route501 : Chain :=
  ⟨⟨813770002, 1207959552⟩, 27, [], 27⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 813770002 1207959552 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 88354 (mod 131072): B = 814276882 (mod 1207959552), clock 27, endpoint 29017487 + 43046721 z. -/
def route502 : Chain :=
  ⟨⟨814276882, 1207959552⟩, 27, [], 27⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 814276882 1207959552 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 88397 (mod 131072): B = 814673170 (mod 1207959552), clock 27, endpoint 87094826 + 129140163 z. -/
def route503 : Chain :=
  ⟨⟨814673170, 1207959552⟩, 27, [], 27⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 814673170 1207959552 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 88485 (mod 131072): B = 815484178 (mod 1207959552), clock 27, endpoint 9686837 + 14348907 z. -/
def route504 : Chain :=
  ⟨⟨815484178, 1207959552⟩, 27, [], 27⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 815484178 1207959552 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 88635 (mod 131072): B = 816866578 (mod 1207959552), clock 27, endpoint 29109773 + 43046721 z. -/
def route505 : Chain :=
  ⟨⟨816866578, 1207959552⟩, 27, [], 27⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 816866578 1207959552 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 88722 (mod 131072): B = 817668370 (mod 1207959552), clock 27, endpoint 262245107 + 387420489 z. -/
def route506 : Chain :=
  ⟨⟨817668370, 1207959552⟩, 27, [], 27⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 817668370 1207959552 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 88837 (mod 131072): B = 818728210 (mod 1207959552), clock 27, endpoint 87528341 + 129140163 z. -/
def route507 : Chain :=
  ⟨⟨818728210, 1207959552⟩, 27, [], 27⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 818728210 1207959552 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 89024 (mod 131072): B = 820451602 (mod 1207959552), clock 27, endpoint 263137754 + 387420489 z. -/
def route508 : Chain :=
  ⟨⟨820451602, 1207959552⟩, 27, [], 27⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 820451602 1207959552 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 89514 (mod 131072): B = 824967442 (mod 1207959552), clock 27, endpoint 264586088 + 387420489 z. -/
def route509 : Chain :=
  ⟨⟨824967442, 1207959552⟩, 27, [], 27⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 824967442 1207959552 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 89707 (mod 131072): B = 826746130 (mod 1207959552), clock 27, endpoint 88385519 + 129140163 z. -/
def route510 : Chain :=
  ⟨⟨826746130, 1207959552⟩, 27, [], 27⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 826746130 1207959552 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 89997 (mod 131072): B = 829418770 (mod 1207959552), clock 27, endpoint 29557082 + 43046721 z. -/
def route511 : Chain :=
  ⟨⟨829418770, 1207959552⟩, 27, [], 27⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 829418770 1207959552 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 90324 (mod 131072): B = 832432402 (mod 1207959552), clock 27, endpoint 800940818 + 1162261467 z. -/
def route512 : Chain :=
  ⟨⟨832432402, 1207959552⟩, 27, [], 27⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 832432402 1207959552 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 90728 (mod 131072): B = 836155666 (mod 1207959552), clock 27, endpoint 29797157 + 43046721 z. -/
def route513 : Chain :=
  ⟨⟨836155666, 1207959552⟩, 27, [], 27⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 836155666 1207959552 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 90949 (mod 131072): B = 838192402 (mod 1207959552), clock 27, endpoint 89609213 + 129140163 z. -/
def route514 : Chain :=
  ⟨⟨838192402, 1207959552⟩, 27, [], 27⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 838192402 1207959552 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 91042 (mod 131072): B = 839049490 (mod 1207959552), clock 27, endpoint 89700842 + 129140163 z. -/
def route515 : Chain :=
  ⟨⟨839049490, 1207959552⟩, 27, [], 27⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 839049490 1207959552 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 91401 (mod 131072): B = 842358034 (mod 1207959552), clock 27, endpoint 90054551 + 129140163 z. -/
def route516 : Chain :=
  ⟨⟨842358034, 1207959552⟩, 27, [], 27⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 842358034 1207959552 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 91468 (mod 131072): B = 842975506 (mod 1207959552), clock 27, endpoint 90120563 + 129140163 z. -/
def route517 : Chain :=
  ⟨⟨842975506, 1207959552⟩, 27, [], 27⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 842975506 1207959552 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 91577 (mod 131072): B = 843980050 (mod 1207959552), clock 27, endpoint 30075986 + 43046721 z. -/
def route518 : Chain :=
  ⟨⟨843980050, 1207959552⟩, 27, [], 27⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 843980050 1207959552 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 91677 (mod 131072): B = 844901650 (mod 1207959552), clock 27, endpoint 90326483 + 129140163 z. -/
def route519 : Chain :=
  ⟨⟨844901650, 1207959552⟩, 27, [], 27⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 844901650 1207959552 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 91720 (mod 131072): B = 845297938 (mod 1207959552), clock 27, endpoint 90368849 + 129140163 z. -/
def route520 : Chain :=
  ⟨⟨845297938, 1207959552⟩, 27, [], 27⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 845297938 1207959552 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 91794 (mod 131072): B = 845979922 (mod 1207959552), clock 27, endpoint 813975824 + 1162261467 z. -/
def route521 : Chain :=
  ⟨⟨845979922, 1207959552⟩, 27, [], 27⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 845979922 1207959552 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 91909 (mod 131072): B = 847039762 (mod 1207959552), clock 27, endpoint 271665191 + 387420489 z. -/
def route522 : Chain :=
  ⟨⟨847039762, 1207959552⟩, 27, [], 27⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 847039762 1207959552 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 91910 (mod 131072): B = 847048978 (mod 1207959552), clock 27, endpoint 90556049 + 129140163 z. -/
def route523 : Chain :=
  ⟨⟨847048978, 1207959552⟩, 27, [], 27⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 847048978 1207959552 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 92436 (mod 131072): B = 851896594 (mod 1207959552), clock 27, endpoint 91074296 + 129140163 z. -/
def route524 : Chain :=
  ⟨⟨851896594, 1207959552⟩, 27, [], 27⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 851896594 1207959552 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 92750 (mod 131072): B = 854790418 (mod 1207959552), clock 27, endpoint 91383668 + 129140163 z. -/
def route525 : Chain :=
  ⟨⟨854790418, 1207959552⟩, 27, [], 27⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 854790418 1207959552 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 92819 (mod 131072): B = 855426322 (mod 1207959552), clock 27, endpoint 30483884 + 43046721 z. -/
def route526 : Chain :=
  ⟨⟨855426322, 1207959552⟩, 27, [], 27⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 855426322 1207959552 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 92928 (mod 131072): B = 856430866 (mod 1207959552), clock 27, endpoint 91559045 + 129140163 z. -/
def route527 : Chain :=
  ⟨⟨856430866, 1207959552⟩, 27, [], 27⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 856430866 1207959552 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 92987 (mod 131072): B = 856974610 (mod 1207959552), clock 27, endpoint 91617176 + 129140163 z. -/
def route528 : Chain :=
  ⟨⟨856974610, 1207959552⟩, 27, [], 27⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 856974610 1207959552 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 93277 (mod 131072): B = 859647250 (mod 1207959552), clock 27, endpoint 30634301 + 43046721 z. -/
def route529 : Chain :=
  ⟨⟨859647250, 1207959552⟩, 27, [], 27⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 859647250 1207959552 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 93378 (mod 131072): B = 860578066 (mod 1207959552), clock 27, endpoint 828021710 + 1162261467 z. -/
def route530 : Chain :=
  ⟨⟨860578066, 1207959552⟩, 27, [], 27⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 860578066 1207959552 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 93530 (mod 131072): B = 861978898 (mod 1207959552), clock 27, endpoint 92152172 + 129140163 z. -/
def route531 : Chain :=
  ⟨⟨861978898, 1207959552⟩, 27, [], 27⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 861978898 1207959552 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 93665 (mod 131072): B = 863223058 (mod 1207959552), clock 27, endpoint 92285183 + 129140163 z. -/
def route532 : Chain :=
  ⟨⟨863223058, 1207959552⟩, 27, [], 27⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 863223058 1207959552 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 94226 (mod 131072): B = 868393234 (mod 1207959552), clock 27, endpoint 278513741 + 387420489 z. -/
def route533 : Chain :=
  ⟨⟨868393234, 1207959552⟩, 27, [], 27⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 868393234 1207959552 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 94239 (mod 131072): B = 868513042 (mod 1207959552), clock 27, endpoint 92850725 + 129140163 z. -/
def route534 : Chain :=
  ⟨⟨868513042, 1207959552⟩, 27, [], 27⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 868513042 1207959552 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 94334 (mod 131072): B = 869388562 (mod 1207959552), clock 27, endpoint 92944322 + 129140163 z. -/
def route535 : Chain :=
  ⟨⟨869388562, 1207959552⟩, 27, [], 27⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 869388562 1207959552 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 94792 (mod 131072): B = 873609490 (mod 1207959552), clock 27, endpoint 280186715 + 387420489 z. -/
def route536 : Chain :=
  ⟨⟨873609490, 1207959552⟩, 27, [], 27⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 873609490 1207959552 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 94857 (mod 131072): B = 874208530 (mod 1207959552), clock 27, endpoint 31153205 + 43046721 z. -/
def route537 : Chain :=
  ⟨⟨874208530, 1207959552⟩, 27, [], 27⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 874208530 1207959552 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 95490 (mod 131072): B = 880042258 (mod 1207959552), clock 27, endpoint 94083284 + 129140163 z. -/
def route538 : Chain :=
  ⟨⟨880042258, 1207959552⟩, 27, [], 27⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 880042258 1207959552 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 95741 (mod 131072): B = 882355474 (mod 1207959552), clock 27, endpoint 10481177 + 14348907 z. -/
def route539 : Chain :=
  ⟨⟨882355474, 1207959552⟩, 27, [], 27⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 882355474 1207959552 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 95934 (mod 131072): B = 884134162 (mod 1207959552), clock 27, endpoint 31506914 + 43046721 z. -/
def route540 : Chain :=
  ⟨⟨884134162, 1207959552⟩, 27, [], 27⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 884134162 1207959552 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 96168 (mod 131072): B = 886290706 (mod 1207959552), clock 27, endpoint 94751291 + 129140163 z. -/
def route541 : Chain :=
  ⟨⟨886290706, 1207959552⟩, 27, [], 27⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 886290706 1207959552 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 96301 (mod 131072): B = 887516434 (mod 1207959552), clock 27, endpoint 94882331 + 129140163 z. -/
def route542 : Chain :=
  ⟨⟨887516434, 1207959552⟩, 27, [], 27⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 887516434 1207959552 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 96322 (mod 131072): B = 887709970 (mod 1207959552), clock 27, endpoint 94903022 + 129140163 z. -/
def route543 : Chain :=
  ⟨⟨887709970, 1207959552⟩, 27, [], 27⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 887709970 1207959552 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 96439 (mod 131072): B = 888788242 (mod 1207959552), clock 27, endpoint 31672766 + 43046721 z. -/
def route544 : Chain :=
  ⟨⟨888788242, 1207959552⟩, 27, [], 27⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 888788242 1207959552 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 96743 (mod 131072): B = 891589906 (mod 1207959552), clock 27, endpoint 10590869 + 14348907 z. -/
def route545 : Chain :=
  ⟨⟨891589906, 1207959552⟩, 27, [], 27⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 891589906 1207959552 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 96783 (mod 131072): B = 891958546 (mod 1207959552), clock 27, endpoint 31785743 + 43046721 z. -/
def route546 : Chain :=
  ⟨⟨891958546, 1207959552⟩, 27, [], 27⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 891958546 1207959552 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 96921 (mod 131072): B = 893230354 (mod 1207959552), clock 27, endpoint 286479578 + 387420489 z. -/
def route547 : Chain :=
  ⟨⟨893230354, 1207959552⟩, 27, [], 27⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 893230354 1207959552 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 96997 (mod 131072): B = 893930770 (mod 1207959552), clock 27, endpoint 2580337964 + 3486784401 z. -/
def route548 : Chain :=
  ⟨⟨893930770, 1207959552⟩, 27, [], 27⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 893930770 1207959552 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 97311 (mod 131072): B = 896824594 (mod 1207959552), clock 27, endpoint 10653050 + 14348907 z. -/
def route549 : Chain :=
  ⟨⟨896824594, 1207959552⟩, 27, [], 27⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 896824594 1207959552 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 97338 (mod 131072): B = 897073426 (mod 1207959552), clock 27, endpoint 95904047 + 129140163 z. -/
def route550 : Chain :=
  ⟨⟨897073426, 1207959552⟩, 27, [], 27⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 897073426 1207959552 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 97562 (mod 131072): B = 899137810 (mod 1207959552), clock 27, endpoint 865122707 + 1162261467 z. -/
def route551 : Chain :=
  ⟨⟨899137810, 1207959552⟩, 27, [], 27⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 899137810 1207959552 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 97565 (mod 131072): B = 899165458 (mod 1207959552), clock 27, endpoint 288383105 + 387420489 z. -/
def route552 : Chain :=
  ⟨⟨899165458, 1207959552⟩, 27, [], 27⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 899165458 1207959552 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 97858 (mod 131072): B = 901865746 (mod 1207959552), clock 27, endpoint 32138795 + 43046721 z. -/
def route553 : Chain :=
  ⟨⟨901865746, 1207959552⟩, 27, [], 27⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 901865746 1207959552 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 98192 (mod 131072): B = 904943890 (mod 1207959552), clock 27, endpoint 32248487 + 43046721 z. -/
def route554 : Chain :=
  ⟨⟨904943890, 1207959552⟩, 27, [], 27⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 904943890 1207959552 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 98241 (mod 131072): B = 905395474 (mod 1207959552), clock 27, endpoint 290381213 + 387420489 z. -/
def route555 : Chain :=
  ⟨⟨905395474, 1207959552⟩, 27, [], 27⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 905395474 1207959552 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 98304 (mod 131072): B = 905976082 (mod 1207959552), clock 27, endpoint 32285270 + 43046721 z. -/
def route556 : Chain :=
  ⟨⟨905976082, 1207959552⟩, 27, [], 27⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 905976082 1207959552 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 98325 (mod 131072): B = 906169618 (mod 1207959552), clock 27, endpoint 10764056 + 14348907 z. -/
def route557 : Chain :=
  ⟨⟨906169618, 1207959552⟩, 27, [], 27⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 906169618 1207959552 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 98413 (mod 131072): B = 906980626 (mod 1207959552), clock 27, endpoint 96963203 + 129140163 z. -/
def route558 : Chain :=
  ⟨⟨906980626, 1207959552⟩, 27, [], 27⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 906980626 1207959552 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 98453 (mod 131072): B = 907349266 (mod 1207959552), clock 27, endpoint 10778069 + 14348907 z. -/
def route559 : Chain :=
  ⟨⟨907349266, 1207959552⟩, 27, [], 27⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 907349266 1207959552 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 98589 (mod 131072): B = 908602642 (mod 1207959552), clock 27, endpoint 32378870 + 43046721 z. -/
def route560 : Chain :=
  ⟨⟨908602642, 1207959552⟩, 27, [], 27⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 908602642 1207959552 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 98869 (mod 131072): B = 911183122 (mod 1207959552), clock 27, endpoint 97412483 + 129140163 z. -/
def route561 : Chain :=
  ⟨⟨911183122, 1207959552⟩, 27, [], 27⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 911183122 1207959552 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 99091 (mod 131072): B = 913229074 (mod 1207959552), clock 27, endpoint 97631210 + 129140163 z. -/
def route562 : Chain :=
  ⟨⟨913229074, 1207959552⟩, 27, [], 27⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 913229074 1207959552 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 99322 (mod 131072): B = 915357970 (mod 1207959552), clock 27, endpoint 32619602 + 43046721 z. -/
def route563 : Chain :=
  ⟨⟨915357970, 1207959552⟩, 27, [], 27⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 915357970 1207959552 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 99373 (mod 131072): B = 915827986 (mod 1207959552), clock 27, endpoint 293727161 + 387420489 z. -/
def route564 : Chain :=
  ⟨⟨915827986, 1207959552⟩, 27, [], 27⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 915827986 1207959552 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 99493 (mod 131072): B = 916933906 (mod 1207959552), clock 27, endpoint 32675762 + 43046721 z. -/
def route565 : Chain :=
  ⟨⟨916933906, 1207959552⟩, 27, [], 27⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 916933906 1207959552 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 100002 (mod 131072): B = 921624850 (mod 1207959552), clock 27, endpoint 32842928 + 43046721 z. -/
def route566 : Chain :=
  ⟨⟨921624850, 1207959552⟩, 27, [], 27⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 921624850 1207959552 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 100511 (mod 131072): B = 926315794 (mod 1207959552), clock 27, endpoint 33010094 + 43046721 z. -/
def route567 : Chain :=
  ⟨⟨926315794, 1207959552⟩, 27, [], 27⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 926315794 1207959552 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 100741 (mod 131072): B = 928435474 (mod 1207959552), clock 27, endpoint 33085631 + 43046721 z. -/
def route568 : Chain :=
  ⟨⟨928435474, 1207959552⟩, 27, [], 27⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 928435474 1207959552 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 100845 (mod 131072): B = 929393938 (mod 1207959552), clock 27, endpoint 298078076 + 387420489 z. -/
def route569 : Chain :=
  ⟨⟨929393938, 1207959552⟩, 27, [], 27⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 929393938 1207959552 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 101419 (mod 131072): B = 934683922 (mod 1207959552), clock 27, endpoint 33308300 + 43046721 z. -/
def route570 : Chain :=
  ⟨⟨934683922, 1207959552⟩, 27, [], 27⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 934683922 1207959552 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 101618 (mod 131072): B = 936517906 (mod 1207959552), clock 27, endpoint 300362894 + 387420489 z. -/
def route571 : Chain :=
  ⟨⟨936517906, 1207959552⟩, 27, [], 27⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 936517906 1207959552 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 101869 (mod 131072): B = 938831122 (mod 1207959552), clock 27, endpoint 33456089 + 43046721 z. -/
def route572 : Chain :=
  ⟨⟨938831122, 1207959552⟩, 27, [], 27⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 938831122 1207959552 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 102145 (mod 131072): B = 941374738 (mod 1207959552), clock 27, endpoint 100640198 + 129140163 z. -/
def route573 : Chain :=
  ⟨⟨941374738, 1207959552⟩, 27, [], 27⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 941374738 1207959552 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 102191 (mod 131072): B = 941798674 (mod 1207959552), clock 27, endpoint 11187281 + 14348907 z. -/
def route574 : Chain :=
  ⟨⟨941798674, 1207959552⟩, 27, [], 27⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 941798674 1207959552 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 102238 (mod 131072): B = 942231826 (mod 1207959552), clock 27, endpoint 100731827 + 129140163 z. -/
def route575 : Chain :=
  ⟨⟨942231826, 1207959552⟩, 27, [], 27⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 942231826 1207959552 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 102567 (mod 131072): B = 945263890 (mod 1207959552), clock 27, endpoint 33685328 + 43046721 z. -/
def route576 : Chain :=
  ⟨⟨945263890, 1207959552⟩, 27, [], 27⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 945263890 1207959552 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 102664 (mod 131072): B = 946157842 (mod 1207959552), clock 27, endpoint 101151548 + 129140163 z. -/
def route577 : Chain :=
  ⟨⟨946157842, 1207959552⟩, 27, [], 27⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 946157842 1207959552 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 102770 (mod 131072): B = 947134738 (mod 1207959552), clock 27, endpoint 303767957 + 387420489 z. -/
def route578 : Chain :=
  ⟨⟨947134738, 1207959552⟩, 27, [], 27⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 947134738 1207959552 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 103406 (mod 131072): B = 952996114 (mod 1207959552), clock 27, endpoint 101882612 + 129140163 z. -/
def route579 : Chain :=
  ⟨⟨952996114, 1207959552⟩, 27, [], 27⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 952996114 1207959552 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 103494 (mod 131072): B = 953807122 (mod 1207959552), clock 27, endpoint 101969315 + 129140163 z. -/
def route580 : Chain :=
  ⟨⟨953807122, 1207959552⟩, 27, [], 27⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 953807122 1207959552 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 104105 (mod 131072): B = 959438098 (mod 1207959552), clock 27, endpoint 102571310 + 129140163 z. -/
def route581 : Chain :=
  ⟨⟨959438098, 1207959552⟩, 27, [], 27⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 959438098 1207959552 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 104183 (mod 131072): B = 960156946 (mod 1207959552), clock 27, endpoint 102648161 + 129140163 z. -/
def route582 : Chain :=
  ⟨⟨960156946, 1207959552⟩, 27, [], 27⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 960156946 1207959552 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 104299 (mod 131072): B = 961226002 (mod 1207959552), clock 27, endpoint 102762452 + 129140163 z. -/
def route583 : Chain :=
  ⟨⟨961226002, 1207959552⟩, 27, [], 27⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 961226002 1207959552 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 104350 (mod 131072): B = 961696018 (mod 1207959552), clock 27, endpoint 102812699 + 129140163 z. -/
def route584 : Chain :=
  ⟨⟨961696018, 1207959552⟩, 27, [], 27⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 961696018 1207959552 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 104518 (mod 131072): B = 963244306 (mod 1207959552), clock 27, endpoint 308934668 + 387420489 z. -/
def route585 : Chain :=
  ⟨⟨963244306, 1207959552⟩, 27, [], 27⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 963244306 1207959552 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 104521 (mod 131072): B = 963271954 (mod 1207959552), clock 27, endpoint 102981179 + 129140163 z. -/
def route586 : Chain :=
  ⟨⟨963271954, 1207959552⟩, 27, [], 27⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 963271954 1207959552 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 104549 (mod 131072): B = 963530002 (mod 1207959552), clock 27, endpoint 11445419 + 14348907 z. -/
def route587 : Chain :=
  ⟨⟨963530002, 1207959552⟩, 27, [], 27⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 963530002 1207959552 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 104857 (mod 131072): B = 966368530 (mod 1207959552), clock 27, endpoint 103312226 + 129140163 z. -/
def route588 : Chain :=
  ⟨⟨966368530, 1207959552⟩, 27, [], 27⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 966368530 1207959552 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 105090 (mod 131072): B = 968515858 (mod 1207959552), clock 27, endpoint 34513931 + 43046721 z. -/
def route589 : Chain :=
  ⟨⟨968515858, 1207959552⟩, 27, [], 27⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 968515858 1207959552 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 105151 (mod 131072): B = 969078034 (mod 1207959552), clock 27, endpoint 34533965 + 43046721 z. -/
def route590 : Chain :=
  ⟨⟨969078034, 1207959552⟩, 27, [], 27⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 969078034 1207959552 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 105197 (mod 131072): B = 969501970 (mod 1207959552), clock 27, endpoint 932824937 + 1162261467 z. -/
def route591 : Chain :=
  ⟨⟨969501970, 1207959552⟩, 27, [], 27⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 969501970 1207959552 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 105310 (mod 131072): B = 970543378 (mod 1207959552), clock 27, endpoint 311275649 + 387420489 z. -/
def route592 : Chain :=
  ⟨⟨970543378, 1207959552⟩, 27, [], 27⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 970543378 1207959552 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 105429 (mod 131072): B = 971640082 (mod 1207959552), clock 27, endpoint 103875797 + 129140163 z. -/
def route593 : Chain :=
  ⟨⟨971640082, 1207959552⟩, 27, [], 27⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 971640082 1207959552 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 105763 (mod 131072): B = 974718226 (mod 1207959552), clock 27, endpoint 104204873 + 129140163 z. -/
def route594 : Chain :=
  ⟨⟨974718226, 1207959552⟩, 27, [], 27⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 974718226 1207959552 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 105768 (mod 131072): B = 974764306 (mod 1207959552), clock 27, endpoint 34736600 + 43046721 z. -/
def route595 : Chain :=
  ⟨⟨974764306, 1207959552⟩, 27, [], 27⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 974764306 1207959552 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 106053 (mod 131072): B = 977390866 (mod 1207959552), clock 27, endpoint 34830200 + 43046721 z. -/
def route596 : Chain :=
  ⟨⟨977390866, 1207959552⟩, 27, [], 27⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 977390866 1207959552 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 106170 (mod 131072): B = 978469138 (mod 1207959552), clock 27, endpoint 104605874 + 129140163 z. -/
def route597 : Chain :=
  ⟨⟨978469138, 1207959552⟩, 27, [], 27⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 978469138 1207959552 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 106196 (mod 131072): B = 978708754 (mod 1207959552), clock 27, endpoint 104631491 + 129140163 z. -/
def route598 : Chain :=
  ⟨⟨978708754, 1207959552⟩, 27, [], 27⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 978708754 1207959552 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 106402 (mod 131072): B = 980607250 (mod 1207959552), clock 27, endpoint 314503364 + 387420489 z. -/
def route599 : Chain :=
  ⟨⟨980607250, 1207959552⟩, 27, [], 27⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 980607250 1207959552 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 106503 (mod 131072): B = 981538066 (mod 1207959552), clock 27, endpoint 34977989 + 43046721 z. -/
def route600 : Chain :=
  ⟨⟨981538066, 1207959552⟩, 27, [], 27⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 981538066 1207959552 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 106521 (mod 131072): B = 981703954 (mod 1207959552), clock 27, endpoint 314855102 + 387420489 z. -/
def route601 : Chain :=
  ⟨⟨981703954, 1207959552⟩, 27, [], 27⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 981703954 1207959552 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 106553 (mod 131072): B = 981998866 (mod 1207959552), clock 27, endpoint 944849063 + 1162261467 z. -/
def route602 : Chain :=
  ⟨⟨981998866, 1207959552⟩, 27, [], 27⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 981998866 1207959552 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 106782 (mod 131072): B = 984109330 (mod 1207959552), clock 27, endpoint 315626564 + 387420489 z. -/
def route603 : Chain :=
  ⟨⟨984109330, 1207959552⟩, 27, [], 27⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 984109330 1207959552 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 107066 (mod 131072): B = 986726674 (mod 1207959552), clock 27, endpoint 105488669 + 129140163 z. -/
def route604 : Chain :=
  ⟨⟨986726674, 1207959552⟩, 27, [], 27⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 986726674 1207959552 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 107100 (mod 131072): B = 987040018 (mod 1207959552), clock 27, endpoint 105522167 + 129140163 z. -/
def route605 : Chain :=
  ⟨⟨987040018, 1207959552⟩, 27, [], 27⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 987040018 1207959552 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 107301 (mod 131072): B = 988892434 (mod 1207959552), clock 27, endpoint 35240069 + 43046721 z. -/
def route606 : Chain :=
  ⟨⟨988892434, 1207959552⟩, 27, [], 27⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 988892434 1207959552 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 107349 (mod 131072): B = 989334802 (mod 1207959552), clock 27, endpoint 105767498 + 129140163 z. -/
def route607 : Chain :=
  ⟨⟨989334802, 1207959552⟩, 27, [], 27⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 989334802 1207959552 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 107371 (mod 131072): B = 989537554 (mod 1207959552), clock 27, endpoint 11754353 + 14348907 z. -/
def route608 : Chain :=
  ⟨⟨989537554, 1207959552⟩, 27, [], 27⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 989537554 1207959552 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 107409 (mod 131072): B = 989887762 (mod 1207959552), clock 27, endpoint 35275538 + 43046721 z. -/
def route609 : Chain :=
  ⟨⟨989887762, 1207959552⟩, 27, [], 27⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 989887762 1207959552 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 107458 (mod 131072): B = 990339346 (mod 1207959552), clock 27, endpoint 317624672 + 387420489 z. -/
def route610 : Chain :=
  ⟨⟨990339346, 1207959552⟩, 27, [], 27⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 990339346 1207959552 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 107521 (mod 131072): B = 990919954 (mod 1207959552), clock 27, endpoint 35312321 + 43046721 z. -/
def route611 : Chain :=
  ⟨⟨990919954, 1207959552⟩, 27, [], 27⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 990919954 1207959552 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 107630 (mod 131072): B = 991924498 (mod 1207959552), clock 27, endpoint 106044356 + 129140163 z. -/
def route612 : Chain :=
  ⟨⟨991924498, 1207959552⟩, 27, [], 27⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 991924498 1207959552 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 107806 (mod 131072): B = 993546514 (mod 1207959552), clock 27, endpoint 35405921 + 43046721 z. -/
def route613 : Chain :=
  ⟨⟨993546514, 1207959552⟩, 27, [], 27⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 993546514 1207959552 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 107949 (mod 131072): B = 994864402 (mod 1207959552), clock 27, endpoint 106358654 + 129140163 z. -/
def route614 : Chain :=
  ⟨⟨994864402, 1207959552⟩, 27, [], 27⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 994864402 1207959552 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 108141 (mod 131072): B = 996633874 (mod 1207959552), clock 27, endpoint 106547825 + 129140163 z. -/
def route615 : Chain :=
  ⟨⟨996633874, 1207959552⟩, 27, [], 27⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 996633874 1207959552 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 108365 (mod 131072): B = 998698258 (mod 1207959552), clock 27, endpoint 106768523 + 129140163 z. -/
def route616 : Chain :=
  ⟨⟨998698258, 1207959552⟩, 27, [], 27⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 998698258 1207959552 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 108500 (mod 131072): B = 999942418 (mod 1207959552), clock 27, endpoint 320704598 + 387420489 z. -/
def route617 : Chain :=
  ⟨⟨999942418, 1207959552⟩, 27, [], 27⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 999942418 1207959552 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 108928 (mod 131072): B = 1003886866 (mod 1207959552), clock 27, endpoint 321969674 + 387420489 z. -/
def route618 : Chain :=
  ⟨⟨1003886866, 1207959552⟩, 27, [], 27⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1003886866 1207959552 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 109173 (mod 131072): B = 1006144786 (mod 1207959552), clock 27, endpoint 322693841 + 387420489 z. -/
def route619 : Chain :=
  ⟨⟨1006144786, 1207959552⟩, 27, [], 27⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1006144786 1207959552 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 109333 (mod 131072): B = 1007619346 (mod 1207959552), clock 27, endpoint 35907419 + 43046721 z. -/
def route620 : Chain :=
  ⟨⟨1007619346, 1207959552⟩, 27, [], 27⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1007619346 1207959552 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 109442 (mod 131072): B = 1008623890 (mod 1207959552), clock 27, endpoint 107829650 + 129140163 z. -/
def route621 : Chain :=
  ⟨⟨1008623890, 1207959552⟩, 27, [], 27⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1008623890 1207959552 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 109497 (mod 131072): B = 1009130770 (mod 1207959552), clock 27, endpoint 107883839 + 129140163 z. -/
def route622 : Chain :=
  ⟨⟨1009130770, 1207959552⟩, 27, [], 27⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1009130770 1207959552 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 109609 (mod 131072): B = 1010162962 (mod 1207959552), clock 27, endpoint 107994188 + 129140163 z. -/
def route623 : Chain :=
  ⟨⟨1010162962, 1207959552⟩, 27, [], 27⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1010162962 1207959552 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 109928 (mod 131072): B = 1013102866 (mod 1207959552), clock 27, endpoint 108308486 + 129140163 z. -/
def route624 : Chain :=
  ⟨⟨1013102866, 1207959552⟩, 27, [], 27⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1013102866 1207959552 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 110042 (mod 131072): B = 1014153490 (mod 1207959552), clock 27, endpoint 108420806 + 129140163 z. -/
def route625 : Chain :=
  ⟨⟨1014153490, 1207959552⟩, 27, [], 27⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1014153490 1207959552 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 110813 (mod 131072): B = 1021259026 (mod 1207959552), clock 27, endpoint 36393482 + 43046721 z. -/
def route626 : Chain :=
  ⟨⟨1021259026, 1207959552⟩, 27, [], 27⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1021259026 1207959552 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 111033 (mod 131072): B = 1023286546 (mod 1207959552), clock 27, endpoint 36465734 + 43046721 z. -/
def route627 : Chain :=
  ⟨⟨1023286546, 1207959552⟩, 27, [], 27⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1023286546 1207959552 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 111134 (mod 131072): B = 1024217362 (mod 1207959552), clock 27, endpoint 985470401 + 1162261467 z. -/
def route628 : Chain :=
  ⟨⟨1024217362, 1207959552⟩, 27, [], 27⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1024217362 1207959552 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 111362 (mod 131072): B = 1026318610 (mod 1207959552), clock 27, endpoint 109721351 + 129140163 z. -/
def route629 : Chain :=
  ⟨⟨1026318610, 1207959552⟩, 27, [], 27⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1026318610 1207959552 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 111367 (mod 131072): B = 1026364690 (mod 1207959552), clock 27, endpoint 36575426 + 43046721 z. -/
def route630 : Chain :=
  ⟨⟨1026364690, 1207959552⟩, 27, [], 27⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1026364690 1207959552 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 111645 (mod 131072): B = 1028926738 (mod 1207959552), clock 27, endpoint 110000180 + 129140163 z. -/
def route631 : Chain :=
  ⟨⟨1028926738, 1207959552⟩, 27, [], 27⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1028926738 1207959552 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 111783 (mod 131072): B = 1030198546 (mod 1207959552), clock 27, endpoint 4079117 + 4782969 z. -/
def route632 : Chain :=
  ⟨⟨1030198546, 1207959552⟩, 27, [], 27⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1030198546 1207959552 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 111814 (mod 131072): B = 1030484242 (mod 1207959552), clock 27, endpoint 110166689 + 129140163 z. -/
def route633 : Chain :=
  ⟨⟨1030484242, 1207959552⟩, 27, [], 27⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1030484242 1207959552 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 112322 (mod 131072): B = 1035165970 (mod 1207959552), clock 27, endpoint 332001605 + 387420489 z. -/
def route634 : Chain :=
  ⟨⟨1035165970, 1207959552⟩, 27, [], 27⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1035165970 1207959552 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 112613 (mod 131072): B = 1037847826 (mod 1207959552), clock 27, endpoint 36984638 + 43046721 z. -/
def route635 : Chain :=
  ⟨⟨1037847826, 1207959552⟩, 27, [], 27⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1037847826 1207959552 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 112615 (mod 131072): B = 1037866258 (mod 1207959552), clock 27, endpoint 36985295 + 43046721 z. -/
def route636 : Chain :=
  ⟨⟨1037866258, 1207959552⟩, 27, [], 27⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1037866258 1207959552 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 112725 (mod 131072): B = 1038880018 (mod 1207959552), clock 27, endpoint 37021421 + 43046721 z. -/
def route637 : Chain :=
  ⟨⟨1038880018, 1207959552⟩, 27, [], 27⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1038880018 1207959552 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 113000 (mod 131072): B = 1041414418 (mod 1207959552), clock 27, endpoint 334005626 + 387420489 z. -/
def route638 : Chain :=
  ⟨⟨1041414418, 1207959552⟩, 27, [], 27⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1041414418 1207959552 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 113006 (mod 131072): B = 1041469714 (mod 1207959552), clock 27, endpoint 37113707 + 43046721 z. -/
def route639 : Chain :=
  ⟨⟨1041469714, 1207959552⟩, 27, [], 27⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1041469714 1207959552 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 113120 (mod 131072): B = 1042520338 (mod 1207959552), clock 27, endpoint 37151147 + 43046721 z. -/
def route640 : Chain :=
  ⟨⟨1042520338, 1207959552⟩, 27, [], 27⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1042520338 1207959552 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 113346 (mod 131072): B = 1044603154 (mod 1207959552), clock 27, endpoint 37225370 + 43046721 z. -/
def route641 : Chain :=
  ⟨⟨1044603154, 1207959552⟩, 27, [], 27⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1044603154 1207959552 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 113434 (mod 131072): B = 1045414162 (mod 1207959552), clock 27, endpoint 111762812 + 129140163 z. -/
def route642 : Chain :=
  ⟨⟨1045414162, 1207959552⟩, 27, [], 27⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1045414162 1207959552 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 113461 (mod 131072): B = 1045662994 (mod 1207959552), clock 27, endpoint 111789416 + 129140163 z. -/
def route643 : Chain :=
  ⟨⟨1045662994, 1207959552⟩, 27, [], 27⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1045662994 1207959552 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 113886 (mod 131072): B = 1049579794 (mod 1207959552), clock 27, endpoint 112208150 + 129140163 z. -/
def route644 : Chain :=
  ⟨⟨1049579794, 1207959552⟩, 27, [], 27⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1049579794 1207959552 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 114078 (mod 131072): B = 1051349266 (mod 1207959552), clock 27, endpoint 112397321 + 129140163 z. -/
def route645 : Chain :=
  ⟨⟨1051349266, 1207959552⟩, 27, [], 27⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1051349266 1207959552 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 114112 (mod 131072): B = 1051662610 (mod 1207959552), clock 27, endpoint 112430819 + 129140163 z. -/
def route646 : Chain :=
  ⟨⟨1051662610, 1207959552⟩, 27, [], 27⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1051662610 1207959552 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 114124 (mod 131072): B = 1051773202 (mod 1207959552), clock 27, endpoint 112442642 + 129140163 z. -/
def route647 : Chain :=
  ⟨⟨1051773202, 1207959552⟩, 27, [], 27⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1051773202 1207959552 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 114169 (mod 131072): B = 1052187922 (mod 1207959552), clock 27, endpoint 112486979 + 129140163 z. -/
def route648 : Chain :=
  ⟨⟨1052187922, 1207959552⟩, 27, [], 27⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1052187922 1207959552 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 114249 (mod 131072): B = 1052925202 (mod 1207959552), clock 27, endpoint 112565801 + 129140163 z. -/
def route649 : Chain :=
  ⟨⟨1052925202, 1207959552⟩, 27, [], 27⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1052925202 1207959552 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 114302 (mod 131072): B = 1053413650 (mod 1207959552), clock 27, endpoint 112618019 + 129140163 z. -/
def route650 : Chain :=
  ⟨⟨1053413650, 1207959552⟩, 27, [], 27⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1053413650 1207959552 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 114313 (mod 131072): B = 1053515026 (mod 1207959552), clock 27, endpoint 37542953 + 43046721 z. -/
def route651 : Chain :=
  ⟨⟨1053515026, 1207959552⟩, 27, [], 27⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1053515026 1207959552 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 114539 (mod 131072): B = 1055597842 (mod 1207959552), clock 27, endpoint 37617176 + 43046721 z. -/
def route652 : Chain :=
  ⟨⟨1055597842, 1207959552⟩, 27, [], 27⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1055597842 1207959552 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 114602 (mod 131072): B = 1056178450 (mod 1207959552), clock 27, endpoint 112913597 + 129140163 z. -/
def route653 : Chain :=
  ⟨⟨1056178450, 1207959552⟩, 27, [], 27⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1056178450 1207959552 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 114642 (mod 131072): B = 1056547090 (mod 1207959552), clock 27, endpoint 112953008 + 129140163 z. -/
def route654 : Chain :=
  ⟨⟨1056547090, 1207959552⟩, 27, [], 27⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1056547090 1207959552 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 114725 (mod 131072): B = 1057312018 (mod 1207959552), clock 27, endpoint 12559421 + 14348907 z. -/
def route655 : Chain :=
  ⟨⟨1057312018, 1207959552⟩, 27, [], 27⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1057312018 1207959552 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 114747 (mod 131072): B = 1057514770 (mod 1207959552), clock 27, endpoint 113056460 + 129140163 z. -/
def route656 : Chain :=
  ⟨⟨1057514770, 1207959552⟩, 27, [], 27⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1057514770 1207959552 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 114828 (mod 131072): B = 1058261266 (mod 1207959552), clock 27, endpoint 113136266 + 129140163 z. -/
def route657 : Chain :=
  ⟨⟨1058261266, 1207959552⟩, 27, [], 27⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1058261266 1207959552 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 115546 (mod 131072): B = 1064878354 (mod 1207959552), clock 27, endpoint 113843684 + 129140163 z. -/
def route658 : Chain :=
  ⟨⟨1064878354, 1207959552⟩, 27, [], 27⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1064878354 1207959552 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 115738 (mod 131072): B = 1066647826 (mod 1207959552), clock 27, endpoint 342098561 + 387420489 z. -/
def route659 : Chain :=
  ⟨⟨1066647826, 1207959552⟩, 27, [], 27⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1066647826 1207959552 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 115922 (mod 131072): B = 1068343570 (mod 1207959552), clock 27, endpoint 114214142 + 129140163 z. -/
def route660 : Chain :=
  ⟨⟨1068343570, 1207959552⟩, 27, [], 27⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1068343570 1207959552 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 116533 (mod 131072): B = 1073974546 (mod 1207959552), clock 27, endpoint 12757349 + 14348907 z. -/
def route661 : Chain :=
  ⟨⟨1073974546, 1207959552⟩, 27, [], 27⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1073974546 1207959552 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 116738 (mod 131072): B = 1075863826 (mod 1207959552), clock 27, endpoint 38339372 + 43046721 z. -/
def route662 : Chain :=
  ⟨⟨1075863826, 1207959552⟩, 27, [], 27⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1075863826 1207959552 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 116825 (mod 131072): B = 1076665618 (mod 1207959552), clock 27, endpoint 345311498 + 387420489 z. -/
def route663 : Chain :=
  ⟨⟨1076665618, 1207959552⟩, 27, [], 27⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1076665618 1207959552 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 117165 (mod 131072): B = 1079799058 (mod 1207959552), clock 27, endpoint 346316465 + 387420489 z. -/
def route664 : Chain :=
  ⟨⟨1079799058, 1207959552⟩, 27, [], 27⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1079799058 1207959552 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 117190 (mod 131072): B = 1080029458 (mod 1207959552), clock 27, endpoint 38487818 + 43046721 z. -/
def route665 : Chain :=
  ⟨⟨1080029458, 1207959552⟩, 27, [], 27⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1080029458 1207959552 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 117373 (mod 131072): B = 1081715986 (mod 1207959552), clock 27, endpoint 38547920 + 43046721 z. -/
def route666 : Chain :=
  ⟨⟨1081715986, 1207959552⟩, 27, [], 27⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1081715986 1207959552 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 117392 (mod 131072): B = 1081891090 (mod 1207959552), clock 27, endpoint 115662476 + 129140163 z. -/
def route667 : Chain :=
  ⟨⟨1081891090, 1207959552⟩, 27, [], 27⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1081891090 1207959552 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 117437 (mod 131072): B = 1082305810 (mod 1207959552), clock 27, endpoint 12856313 + 14348907 z. -/
def route668 : Chain :=
  ⟨⟨1082305810, 1207959552⟩, 27, [], 27⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1082305810 1207959552 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 117844 (mod 131072): B = 1086056722 (mod 1207959552), clock 27, endpoint 116107814 + 129140163 z. -/
def route669 : Chain :=
  ⟨⟨1086056722, 1207959552⟩, 27, [], 27⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1086056722 1207959552 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 118145 (mod 131072): B = 1088830738 (mod 1207959552), clock 27, endpoint 349213133 + 387420489 z. -/
def route670 : Chain :=
  ⟨⟨1088830738, 1207959552⟩, 27, [], 27⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1088830738 1207959552 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 118296 (mod 131072): B = 1090222354 (mod 1207959552), clock 27, endpoint 116553152 + 129140163 z. -/
def route671 : Chain :=
  ⟨⟨1090222354, 1207959552⟩, 27, [], 27⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1090222354 1207959552 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 118379 (mod 131072): B = 1090987282 (mod 1207959552), clock 27, endpoint 38878310 + 43046721 z. -/
def route672 : Chain :=
  ⟨⟨1090987282, 1207959552⟩, 27, [], 27⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1090987282 1207959552 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 118560 (mod 131072): B = 1092655378 (mod 1207959552), clock 27, endpoint 116813261 + 129140163 z. -/
def route673 : Chain :=
  ⟨⟨1092655378, 1207959552⟩, 27, [], 27⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1092655378 1207959552 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 118567 (mod 131072): B = 1092719890 (mod 1207959552), clock 27, endpoint 12980018 + 14348907 z. -/
def route674 : Chain :=
  ⟨⟨1092719890, 1207959552⟩, 27, [], 27⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1092719890 1207959552 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 118826 (mod 131072): B = 1095106834 (mod 1207959552), clock 27, endpoint 117075341 + 129140163 z. -/
def route675 : Chain :=
  ⟨⟨1095106834, 1207959552⟩, 27, [], 27⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1095106834 1207959552 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 118949 (mod 131072): B = 1096240402 (mod 1207959552), clock 27, endpoint 39065510 + 43046721 z. -/
def route676 : Chain :=
  ⟨⟨1096240402, 1207959552⟩, 27, [], 27⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1096240402 1207959552 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 119145 (mod 131072): B = 1098046738 (mod 1207959552), clock 27, endpoint 117389639 + 129140163 z. -/
def route677 : Chain :=
  ⟨⟨1098046738, 1207959552⟩, 27, [], 27⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1098046738 1207959552 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 119202 (mod 131072): B = 1098572050 (mod 1207959552), clock 27, endpoint 117445799 + 129140163 z. -/
def route678 : Chain :=
  ⟨⟨1098572050, 1207959552⟩, 27, [], 27⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1098572050 1207959552 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 119897 (mod 131072): B = 1104977170 (mod 1207959552), clock 27, endpoint 1063174997 + 1162261467 z. -/
def route679 : Chain :=
  ⟨⟨1104977170, 1207959552⟩, 27, [], 27⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1104977170 1207959552 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 120181 (mod 131072): B = 1107594514 (mod 1207959552), clock 27, endpoint 355231109 + 387420489 z. -/
def route680 : Chain :=
  ⟨⟨1107594514, 1207959552⟩, 27, [], 27⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1107594514 1207959552 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 120421 (mod 131072): B = 1109806354 (mod 1207959552), clock 27, endpoint 39548945 + 43046721 z. -/
def route681 : Chain :=
  ⟨⟨1109806354, 1207959552⟩, 27, [], 27⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1109806354 1207959552 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 120464 (mod 131072): B = 1110202642 (mod 1207959552), clock 27, endpoint 356067596 + 387420489 z. -/
def route682 : Chain :=
  ⟨⟨1110202642, 1207959552⟩, 27, [], 27⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1110202642 1207959552 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 120633 (mod 131072): B = 1111760146 (mod 1207959552), clock 27, endpoint 356567123 + 387420489 z. -/
def route683 : Chain :=
  ⟨⟨1111760146, 1207959552⟩, 27, [], 27⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1111760146 1207959552 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 120635 (mod 131072): B = 1111778578 (mod 1207959552), clock 27, endpoint 356573036 + 387420489 z. -/
def route684 : Chain :=
  ⟨⟨1111778578, 1207959552⟩, 27, [], 27⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1111778578 1207959552 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 120693 (mod 131072): B = 1112313106 (mod 1207959552), clock 27, endpoint 118914824 + 129140163 z. -/
def route685 : Chain :=
  ⟨⟨1112313106, 1207959552⟩, 27, [], 27⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1112313106 1207959552 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 120916 (mod 131072): B = 1114368274 (mod 1207959552), clock 27, endpoint 357403610 + 387420489 z. -/
def route686 : Chain :=
  ⟨⟨1114368274, 1207959552⟩, 27, [], 27⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1114368274 1207959552 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 121029 (mod 131072): B = 1115409682 (mod 1207959552), clock 27, endpoint 1073212841 + 1162261467 z. -/
def route687 : Chain :=
  ⟨⟨1115409682, 1207959552⟩, 27, [], 27⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1115409682 1207959552 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 121161 (mod 131072): B = 1116626194 (mod 1207959552), clock 27, endpoint 358127777 + 387420489 z. -/
def route688 : Chain :=
  ⟨⟨1116626194, 1207959552⟩, 27, [], 27⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1116626194 1207959552 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 121257 (mod 131072): B = 1117510930 (mod 1207959552), clock 27, endpoint 119470511 + 129140163 z. -/
def route689 : Chain :=
  ⟨⟨1117510930, 1207959552⟩, 27, [], 27⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1117510930 1207959552 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 121597 (mod 131072): B = 1120644370 (mod 1207959552), clock 27, endpoint 1078249502 + 1162261467 z. -/
def route690 : Chain :=
  ⟨⟨1120644370, 1207959552⟩, 27, [], 27⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1120644370 1207959552 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 121659 (mod 131072): B = 1121215762 (mod 1207959552), clock 27, endpoint 39955529 + 43046721 z. -/
def route691 : Chain :=
  ⟨⟨1121215762, 1207959552⟩, 27, [], 27⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1121215762 1207959552 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 121902 (mod 131072): B = 1123455250 (mod 1207959552), clock 27, endpoint 13345112 + 14348907 z. -/
def route692 : Chain :=
  ⟨⟨1123455250, 1207959552⟩, 27, [], 27⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1123455250 1207959552 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 122217 (mod 131072): B = 1126358290 (mod 1207959552), clock 27, endpoint 361249085 + 387420489 z. -/
def route693 : Chain :=
  ⟨⟨1126358290, 1207959552⟩, 27, [], 27⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1126358290 1207959552 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 122337 (mod 131072): B = 1127464210 (mod 1207959552), clock 27, endpoint 40178198 + 43046721 z. -/
def route694 : Chain :=
  ⟨⟨1127464210, 1207959552⟩, 27, [], 27⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1127464210 1207959552 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 122606 (mod 131072): B = 1129943314 (mod 1207959552), clock 27, endpoint 120799628 + 129140163 z. -/
def route695 : Chain :=
  ⟨⟨1129943314, 1207959552⟩, 27, [], 27⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1129943314 1207959552 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 123010 (mod 131072): B = 1133666578 (mod 1207959552), clock 27, endpoint 121197674 + 129140163 z. -/
def route696 : Chain :=
  ⟨⟨1133666578, 1207959552⟩, 27, [], 27⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1133666578 1207959552 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 123102 (mod 131072): B = 1134514450 (mod 1207959552), clock 27, endpoint 363864953 + 387420489 z. -/
def route697 : Chain :=
  ⟨⟨1134514450, 1207959552⟩, 27, [], 27⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1134514450 1207959552 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 123141 (mod 131072): B = 1134873874 (mod 1207959552), clock 27, endpoint 121326743 + 129140163 z. -/
def route698 : Chain :=
  ⟨⟨1134873874, 1207959552⟩, 27, [], 27⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1134873874 1207959552 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 123329 (mod 131072): B = 1136606482 (mod 1207959552), clock 27, endpoint 121511972 + 129140163 z. -/
def route699 : Chain :=
  ⟨⟨1136606482, 1207959552⟩, 27, [], 27⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1136606482 1207959552 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 123462 (mod 131072): B = 1137832210 (mod 1207959552), clock 27, endpoint 121643012 + 129140163 z. -/
def route700 : Chain :=
  ⟨⟨1137832210, 1207959552⟩, 27, [], 27⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1137832210 1207959552 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 123688 (mod 131072): B = 1139915026 (mod 1207959552), clock 27, endpoint 121865681 + 129140163 z. -/
def route701 : Chain :=
  ⟨⟨1139915026, 1207959552⟩, 27, [], 27⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1139915026 1207959552 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 123701 (mod 131072): B = 1140034834 (mod 1207959552), clock 27, endpoint 40626164 + 43046721 z. -/
def route702 : Chain :=
  ⟨⟨1140034834, 1207959552⟩, 27, [], 27⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1140034834 1207959552 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 123913 (mod 131072): B = 1141988626 (mod 1207959552), clock 27, endpoint 366262094 + 387420489 z. -/
def route703 : Chain :=
  ⟨⟨1141988626, 1207959552⟩, 27, [], 27⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1141988626 1207959552 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 123973 (mod 131072): B = 1142541586 (mod 1207959552), clock 27, endpoint 122146481 + 129140163 z. -/
def route704 : Chain :=
  ⟨⟨1142541586, 1207959552⟩, 27, [], 27⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1142541586 1207959552 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 124202 (mod 131072): B = 1144652050 (mod 1207959552), clock 27, endpoint 40790702 + 43046721 z. -/
def route705 : Chain :=
  ⟨⟨1144652050, 1207959552⟩, 27, [], 27⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1144652050 1207959552 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 125082 (mod 131072): B = 1152762130 (mod 1207959552), clock 27, endpoint 123239135 + 129140163 z. -/
def route706 : Chain :=
  ⟨⟨1152762130, 1207959552⟩, 27, [], 27⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1152762130 1207959552 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 125320 (mod 131072): B = 1154955538 (mod 1207959552), clock 27, endpoint 123473627 + 129140163 z. -/
def route707 : Chain :=
  ⟨⟨1154955538, 1207959552⟩, 27, [], 27⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1154955538 1207959552 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 125497 (mod 131072): B = 1156586770 (mod 1207959552), clock 27, endpoint 370944056 + 387420489 z. -/
def route708 : Chain :=
  ⟨⟨1156586770, 1207959552⟩, 27, [], 27⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1156586770 1207959552 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 125509 (mod 131072): B = 1156697362 (mod 1207959552), clock 27, endpoint 41219948 + 43046721 z. -/
def route709 : Chain :=
  ⟨⟨1156697362, 1207959552⟩, 27, [], 27⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1156697362 1207959552 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 125672 (mod 131072): B = 1158199570 (mod 1207959552), clock 27, endpoint 41273480 + 43046721 z. -/
def route710 : Chain :=
  ⟨⟨1158199570, 1207959552⟩, 27, [], 27⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1158199570 1207959552 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 125735 (mod 131072): B = 1158780178 (mod 1207959552), clock 27, endpoint 41294171 + 43046721 z. -/
def route711 : Chain :=
  ⟨⟨1158780178, 1207959552⟩, 27, [], 27⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1158780178 1207959552 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 125967 (mod 131072): B = 1160918290 (mod 1207959552), clock 27, endpoint 41370365 + 43046721 z. -/
def route712 : Chain :=
  ⟨⟨1160918290, 1207959552⟩, 27, [], 27⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1160918290 1207959552 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 126024 (mod 131072): B = 1161443602 (mod 1207959552), clock 27, endpoint 124167251 + 129140163 z. -/
def route713 : Chain :=
  ⟨⟨1161443602, 1207959552⟩, 27, [], 27⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1161443602 1207959552 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 126042 (mod 131072): B = 1161609490 (mod 1207959552), clock 27, endpoint 372554957 + 387420489 z. -/
def route714 : Chain :=
  ⟨⟨1161609490, 1207959552⟩, 27, [], 27⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1161609490 1207959552 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 126521 (mod 131072): B = 1166023954 (mod 1207959552), clock 27, endpoint 41552309 + 43046721 z. -/
def route715 : Chain :=
  ⟨⟨1166023954, 1207959552⟩, 27, [], 27⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1166023954 1207959552 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 126609 (mod 131072): B = 1166834962 (mod 1207959552), clock 27, endpoint 124743629 + 129140163 z. -/
def route716 : Chain :=
  ⟨⟨1166834962, 1207959552⟩, 27, [], 27⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1166834962 1207959552 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 126724 (mod 131072): B = 1167894802 (mod 1207959552), clock 27, endpoint 374570801 + 387420489 z. -/
def route717 : Chain :=
  ⟨⟨1167894802, 1207959552⟩, 27, [], 27⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1167894802 1207959552 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 127194 (mod 131072): B = 1172226322 (mod 1207959552), clock 27, endpoint 125320007 + 129140163 z. -/
def route718 : Chain :=
  ⟨⟨1172226322, 1207959552⟩, 27, [], 27⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1172226322 1207959552 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 127321 (mod 131072): B = 1173396754 (mod 1207959552), clock 27, endpoint 376335404 + 387420489 z. -/
def route719 : Chain :=
  ⟨⟨1173396754, 1207959552⟩, 27, [], 27⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1173396754 1207959552 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 127513 (mod 131072): B = 1175166226 (mod 1207959552), clock 27, endpoint 125634305 + 129140163 z. -/
def route720 : Chain :=
  ⟨⟨1175166226, 1207959552⟩, 27, [], 27⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1175166226 1207959552 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 127541 (mod 131072): B = 1175424274 (mod 1207959552), clock 27, endpoint 41887298 + 43046721 z. -/
def route721 : Chain :=
  ⟨⟨1175424274, 1207959552⟩, 27, [], 27⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1175424274 1207959552 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 127777 (mod 131072): B = 1177599250 (mod 1207959552), clock 27, endpoint 125894414 + 129140163 z. -/
def route722 : Chain :=
  ⟨⟨1177599250, 1207959552⟩, 27, [], 27⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1177599250 1207959552 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 128154 (mod 131072): B = 1181073682 (mod 1207959552), clock 27, endpoint 378797573 + 387420489 z. -/
def route723 : Chain :=
  ⟨⟨1181073682, 1207959552⟩, 27, [], 27⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1181073682 1207959552 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 128160 (mod 131072): B = 1181128978 (mod 1207959552), clock 27, endpoint 42090590 + 43046721 z. -/
def route724 : Chain :=
  ⟨⟨1181128978, 1207959552⟩, 27, [], 27⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1181128978 1207959552 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 128473 (mod 131072): B = 1184013586 (mod 1207959552), clock 27, endpoint 379740467 + 387420489 z. -/
def route725 : Chain :=
  ⟨⟨1184013586, 1207959552⟩, 27, [], 27⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1184013586 1207959552 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 128671 (mod 131072): B = 1185838354 (mod 1207959552), clock 27, endpoint 42258413 + 43046721 z. -/
def route726 : Chain :=
  ⟨⟨1185838354, 1207959552⟩, 27, [], 27⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1185838354 1207959552 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 128789 (mod 131072): B = 1186925842 (mod 1207959552), clock 27, endpoint 42297167 + 43046721 z. -/
def route727 : Chain :=
  ⟨⟨1186925842, 1207959552⟩, 27, [], 27⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1186925842 1207959552 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 128826 (mod 131072): B = 1187266834 (mod 1207959552), clock 27, endpoint 126927953 + 129140163 z. -/
def route728 : Chain :=
  ⟨⟨1187266834, 1207959552⟩, 27, [], 27⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1187266834 1207959552 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 129040 (mod 131072): B = 1189239058 (mod 1207959552), clock 27, endpoint 127138799 + 129140163 z. -/
def route729 : Chain :=
  ⟨⟨1189239058, 1207959552⟩, 27, [], 27⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1189239058 1207959552 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 129085 (mod 131072): B = 1189653778 (mod 1207959552), clock 27, endpoint 14131460 + 14348907 z. -/
def route730 : Chain :=
  ⟨⟨1189653778, 1207959552⟩, 27, [], 27⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1189653778 1207959552 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 129114 (mod 131072): B = 1189921042 (mod 1207959552), clock 27, endpoint 1144905374 + 1162261467 z. -/
def route731 : Chain :=
  ⟨⟨1189921042, 1207959552⟩, 27, [], 27⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1189921042 1207959552 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 129311 (mod 131072): B = 1191736594 (mod 1207959552), clock 27, endpoint 14156201 + 14348907 z. -/
def route732 : Chain :=
  ⟨⟨1191736594, 1207959552⟩, 27, [], 27⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1191736594 1207959552 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 129492 (mod 131072): B = 1193404690 (mod 1207959552), clock 27, endpoint 127584137 + 129140163 z. -/
def route733 : Chain :=
  ⟨⟨1193404690, 1207959552⟩, 27, [], 27⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1193404690 1207959552 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 129681 (mod 131072): B = 1195146514 (mod 1207959552), clock 27, endpoint 383311055 + 387420489 z. -/
def route734 : Chain :=
  ⟨⟨1195146514, 1207959552⟩, 27, [], 27⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1195146514 1207959552 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 129858 (mod 131072): B = 1196777746 (mod 1207959552), clock 27, endpoint 42648248 + 43046721 z. -/
def route735 : Chain :=
  ⟨⟨1196777746, 1207959552⟩, 27, [], 27⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1196777746 1207959552 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 130027 (mod 131072): B = 1198335250 (mod 1207959552), clock 27, endpoint 42703751 + 43046721 z. -/
def route736 : Chain :=
  ⟨⟨1198335250, 1207959552⟩, 27, [], 27⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1198335250 1207959552 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 130493 (mod 131072): B = 1202629906 (mod 1207959552), clock 27, endpoint 42856796 + 43046721 z. -/
def route737 : Chain :=
  ⟨⟨1202629906, 1207959552⟩, 27, [], 27⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1202629906 1207959552 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 130700 (mod 131072): B = 1204537618 (mod 1207959552), clock 27, endpoint 128774333 + 129140163 z. -/
def route738 : Chain :=
  ⟨⟨1204537618, 1207959552⟩, 27, [], 27⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1204537618 1207959552 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 130926 (mod 131072): B = 1206620434 (mod 1207959552), clock 27, endpoint 128997002 + 129140163 z. -/
def route739 : Chain :=
  ⟨⟨1206620434, 1207959552⟩, 27, [], 27⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1206620434 1207959552 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 131049 (mod 131072): B = 1207754002 (mod 1207959552), clock 27, endpoint 43039397 + 43046721 z. -/
def route740 : Chain :=
  ⟨⟨1207754002, 1207959552⟩, 27, [], 27⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1207754002 1207959552 :=
  path (face J) hinv route740 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow4Depth17
