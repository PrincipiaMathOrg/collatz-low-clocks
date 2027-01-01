import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,2) depth 17: 619 merged classes

Row (2,2) is `B = 658 + 2304 n` (mali's V J map n-70e7a5cbda).
Depth <= 16 merged classes were formalized separately
(UnifiedMergedRow2, UnifiedMergedRow2Depth12, UnifiedMergedRow2Depth13,
UnifiedMergedRow2Depth14, UnifiedMergedRow2Depth15,
UnifiedMergedRow2Depth16); these are the
minimal equal-clock merged classes at depth 17, excluding largest
subclasses:
n = 120, 154, 165, 277, 291, 452, 458, 678, 1091, 1400, 1734, 1806, 2015, 2143, 2162, 2942, 3070, 3098, 3486, 3666, 3766, 4072, 4344, 4554, 4642, 4819, 5150, 5434, 5443, 6258, 6350, 6714, 7184, 7299, 7329, 7390, 7462, 8070, 8080, 8227, 8915, 9166, 9386, 9502, 9658, 9838, 10114, 10198, 10330, 10632, 10904, 10950, 11710, 11762, 11838, 12320, 12323, 12387, 12498, 12552, 12616, 12771, 12776, 12790, 13199, 13222, 13401, 13950, 14184, 14366, 14531, 14659, 15109, 15198, 15430, 15512, 15946, 16113, 16400, 16802, 16886, 17078, 17369, 17866, 18078, 18090, 18104, 18224, 18536, 18755, 19459, 19928, 20926, 21054, 21150, 21190, 21678, 21714, 21823, 22200, 23080, 23418, 23538, 24322, 24808, 25038, 25150, 25310, 25487, 25682, 26030, 26056, 26203, 26406, 26846, 27514, 27930, 28318, 28440, 29176, 29190, 29338, 29558, 30122, 30198, 30584, 30766, 30882, 30894, 30931, 31377, 31448, 31884, 32091, 32158, 32306, 32419, 33286, 33406, 33539, 33936, 34490, 34541, 34872, 34963, 34990, 34997, 35512, 35622, 35694, 35870, 35898, 35903, 36054, 36080, 36200, 36707, 36977, 37055, 37270, 37318, 37446, 37472, 37544, 37904, 38193, 38280, 38395, 38408, 38737, 39030, 39419, 40186, 40264, 40771, 40826, 41230, 41294, 41394, 41522, 42076, 42291, 42430, 42481, 42584, 42595, 42628, 42742, 42760, 42904, 42934, 43218, 43263, 43594, 43722, 43867, 44051, 44179, 44197, 44344, 44379, 44382, 45285, 45618, 45920, 46554, 46874, 46928, 47286, 47312, 47390, 47410, 47624, 48056, 48074, 48120, 48275, 48450, 49128, 49200, 49424, 49658, 49774, 49969, 50067, 50446, 50481, 51134, 51185, 51234, 51720, 52022, 52150, 52209, 52523, 52646, 52710, 52938, 53296, 53370, 53382, 53434, 53891, 54222, 54442, 54738, 54844, 55237, 55577, 55714, 55715, 55760, 55843, 56004, 56090, 56246, 57034, 57126, 57224, 57336, 57501, 57922, 57960, 58075, 58128, 58371, 58563, 58661, 58710, 58757, 58846, 59314, 59718, 59856, 59993, 60579, 60735, 61030, 61074, 61119, 61274, 61826, 61862, 61971, 62275, 62399, 62485, 62538, 62650, 62806, 63442, 63998, 64024, 64355, 64483, 64853, 65118, 65170, 65830, 66581, 66608, 66960, 67070, 67176, 67278, 67780, 68120, 68292, 68514, 68646, 68703, 69000, 69154, 70235, 70291, 70350, 70370, 70914, 70949, 71042, 71144, 71171, 71225, 71248, 71474, 71811, 71830, 71922, 71950, 72306, 73168, 73394, 73626, 73699, 74175, 74314, 74606, 74687, 74798, 74846, 74872, 74963, 75138, 75206, 75926, 76182, 76458, 76504, 76678, 76806, 76930, 77144, 77594, 77768, 77795, 77913, 78207, 78482, 78694, 78840, 78885, 79359, 79587, 79622, 79893, 80186, 80754, 81240, 81496, 81498, 81766, 82146, 82166, 82658, 82902, 83062, 83362, 83366, 83411, 83523, 84154, 84315, 84850, 84881, 85426, 86019, 86298, 86856, 86984, 87406, 87480, 87544, 87686, 87955, 88083, 88216, 88376, 88680, 88767, 88834, 89065, 89114, 89238, 89682, 90256, 90360, 90417, 90470, 90609, 90787, 90814, 90928, 91078, 91080, 91198, 91382, 91795, 92446, 92794, 92858, 92872, 93361, 93690, 94480, 94552, 95075, 95120, 95266, 95494, 95674, 96054, 96242, 96531, 96696, 96730, 96816, 97638, 97923, 97930, 98162, 98226, 98374, 98386, 98400, 98832, 98876, 98896, 99024, 99353, 99794, 100200, 100587, 100627, 100883, 100994, 101038, 101055, 101446, 101533, 101552, 101954, 102010, 102254, 102350, 102496, 102914, 102926, 103244, 103376, 103518, 103537, 103651, 103714, 103830, 104025, 104146, 104611, 104776, 104945, 106198, 106206, 106326, 106371, 106536, 106910, 107022, 107142, 107646, 107810, 108066, 108228, 108240, 108378, 108543, 108690, 108851, 108863, 108904, 108918, 109144, 109147, 109486, 109658, 109730, 110101, 110418, 110467, 110632, 110659, 110718, 110723, 110885, 110938, 111430, 111512, 111640, 111666, 111669, 111750, 112126, 112282, 112336, 112387, 112473, 112886, 113528, 113582, 113702, 113766, 113998, 114232, 114342, 114456, 114623, 114946, 115354, 115406, 116418, 116496, 116569, 116600, 116825, 116936, 117384, 117567, 117768, 117840, 117886, 118106, 118200, 118438, 118576, 118842, 118856, 118921, 119075, 119546, 119644, 120262, 120280, 120334, 120934, 121810, 121855, 121914, 122018, 122294, 122520, 122587, 122594, 122698, 123056, 123082, 123154, 123358, 123514, 123803, 123838, 123890, 123944, 124018, 124058, 124512, 124632, 124675, 124677, 124678, 125304, 125328, 125414, 125874, 126033, 126051, 126216, 126822, 126894, 127746, 127810, 128069, 128194, 128370, 128531, 128622, 128706, 128985, 129496, 129616, 129946, 130147, 130312, 130328, 130343, 130398, 130467, 130618, 130742, 130851, 130888, 130895 (mod 131072).
Arms `B` and `9B-1` meet at equal clock 25, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 619/131072 of row parameter,
pairwise disjoint, disjoint from depth <= 16 classes and from mali's
largest paid row-2 class `n = 20 (mod 32)`; the 21 further depth-17
minimal classes n = 116, 7476, 11572, 33588, 37620, 44948, 46708, 46836, 50932, 52724, 64628, 72948, 77620, 86068, 90612, 90740, 94452, 99188, 103284, 103540, 111508 (mod 131072) are largest subclasses and were
excluded. Ternary overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow2Depth17
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 120 (mod 131072): B = 277138 (mod 301989888), clock 25, endpoint 13169 + 14348907 z. -/
def route0 : Chain :=
  ⟨⟨277138, 301989888⟩, 25, [], 25⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 277138 301989888 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 154 (mod 131072): B = 355474 (mod 301989888), clock 25, endpoint 50672 + 43046721 z. -/
def route1 : Chain :=
  ⟨⟨355474, 301989888⟩, 25, [], 25⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 355474 301989888 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 165 (mod 131072): B = 380818 (mod 301989888), clock 25, endpoint 6032 + 4782969 z. -/
def route2 : Chain :=
  ⟨⟨380818, 301989888⟩, 25, [], 25⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 380818 301989888 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 277 (mod 131072): B = 638866 (mod 301989888), clock 25, endpoint 30356 + 14348907 z. -/
def route3 : Chain :=
  ⟨⟨638866, 301989888⟩, 25, [], 25⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 638866 301989888 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 291 (mod 131072): B = 671122 (mod 301989888), clock 25, endpoint 10631 + 4782969 z. -/
def route4 : Chain :=
  ⟨⟨671122, 301989888⟩, 25, [], 25⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 671122 301989888 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 452 (mod 131072): B = 1042066 (mod 301989888), clock 25, endpoint 16505 + 4782969 z. -/
def route5 : Chain :=
  ⟨⟨1042066, 301989888⟩, 25, [], 25⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1042066 301989888 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 458 (mod 131072): B = 1055890 (mod 301989888), clock 25, endpoint 16724 + 4782969 z. -/
def route6 : Chain :=
  ⟨⟨1055890, 301989888⟩, 25, [], 25⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1055890 301989888 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 678 (mod 131072): B = 1562770 (mod 301989888), clock 25, endpoint 24752 + 4782969 z. -/
def route7 : Chain :=
  ⟨⟨1562770, 301989888⟩, 25, [], 25⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1562770 301989888 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1091 (mod 131072): B = 2514322 (mod 301989888), clock 25, endpoint 119468 + 14348907 z. -/
def route8 : Chain :=
  ⟨⟨2514322, 301989888⟩, 25, [], 25⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2514322 301989888 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1400 (mod 131072): B = 3226258 (mod 301989888), clock 25, endpoint 459884 + 43046721 z. -/
def route9 : Chain :=
  ⟨⟨3226258, 301989888⟩, 25, [], 25⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3226258 301989888 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 1734 (mod 131072): B = 3995794 (mod 301989888), clock 25, endpoint 569576 + 43046721 z. -/
def route10 : Chain :=
  ⟨⟨3995794, 301989888⟩, 25, [], 25⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3995794 301989888 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 1806 (mod 131072): B = 4161682 (mod 301989888), clock 25, endpoint 1779671 + 129140163 z. -/
def route11 : Chain :=
  ⟨⟨4161682, 301989888⟩, 25, [], 25⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4161682 301989888 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 2015 (mod 131072): B = 4643218 (mod 301989888), clock 25, endpoint 73541 + 4782969 z. -/
def route12 : Chain :=
  ⟨⟨4643218, 301989888⟩, 25, [], 25⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4643218 301989888 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 2143 (mod 131072): B = 4938130 (mod 301989888), clock 25, endpoint 78212 + 4782969 z. -/
def route13 : Chain :=
  ⟨⟨4938130, 301989888⟩, 25, [], 25⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4938130 301989888 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 2162 (mod 131072): B = 4981906 (mod 301989888), clock 25, endpoint 78905 + 4782969 z. -/
def route14 : Chain :=
  ⟨⟨4981906, 301989888⟩, 25, [], 25⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4981906 301989888 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 2942 (mod 131072): B = 6779026 (mod 301989888), clock 25, endpoint 322103 + 14348907 z. -/
def route15 : Chain :=
  ⟨⟨6779026, 301989888⟩, 25, [], 25⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6779026 301989888 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 3070 (mod 131072): B = 7073938 (mod 301989888), clock 25, endpoint 336116 + 14348907 z. -/
def route16 : Chain :=
  ⟨⟨7073938, 301989888⟩, 25, [], 25⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7073938 301989888 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 3098 (mod 131072): B = 7138450 (mod 301989888), clock 25, endpoint 1017542 + 43046721 z. -/
def route17 : Chain :=
  ⟨⟨7138450, 301989888⟩, 25, [], 25⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7138450 301989888 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 3486 (mod 131072): B = 8032402 (mod 301989888), clock 25, endpoint 3434906 + 129140163 z. -/
def route18 : Chain :=
  ⟨⟨8032402, 301989888⟩, 25, [], 25⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8032402 301989888 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 3666 (mod 131072): B = 8447122 (mod 301989888), clock 25, endpoint 1204085 + 43046721 z. -/
def route19 : Chain :=
  ⟨⟨8447122, 301989888⟩, 25, [], 25⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8447122 301989888 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 3766 (mod 131072): B = 8677522 (mod 301989888), clock 25, endpoint 412310 + 14348907 z. -/
def route20 : Chain :=
  ⟨⟨8677522, 301989888⟩, 25, [], 25⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8677522 301989888 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 4072 (mod 131072): B = 9382546 (mod 301989888), clock 25, endpoint 445808 + 14348907 z. -/
def route21 : Chain :=
  ⟨⟨9382546, 301989888⟩, 25, [], 25⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9382546 301989888 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 4344 (mod 131072): B = 10009234 (mod 301989888), clock 25, endpoint 1426754 + 43046721 z. -/
def route22 : Chain :=
  ⟨⟨10009234, 301989888⟩, 25, [], 25⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10009234 301989888 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 4554 (mod 131072): B = 10493074 (mod 301989888), clock 25, endpoint 498575 + 14348907 z. -/
def route23 : Chain :=
  ⟨⟨10493074, 301989888⟩, 25, [], 25⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10493074 301989888 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 4642 (mod 131072): B = 10695826 (mod 301989888), clock 25, endpoint 56468 + 1594323 z. -/
def route24 : Chain :=
  ⟨⟨10695826, 301989888⟩, 25, [], 25⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10695826 301989888 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 4819 (mod 131072): B = 11103634 (mod 301989888), clock 25, endpoint 175862 + 4782969 z. -/
def route25 : Chain :=
  ⟨⟨11103634, 301989888⟩, 25, [], 25⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11103634 301989888 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 5150 (mod 131072): B = 11866258 (mod 301989888), clock 25, endpoint 1691462 + 43046721 z. -/
def route26 : Chain :=
  ⟨⟨11866258, 301989888⟩, 25, [], 25⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11866258 301989888 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 5434 (mod 131072): B = 12520594 (mod 301989888), clock 25, endpoint 594911 + 14348907 z. -/
def route27 : Chain :=
  ⟨⟨12520594, 301989888⟩, 25, [], 25⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12520594 301989888 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 5443 (mod 131072): B = 12541330 (mod 301989888), clock 25, endpoint 1787690 + 43046721 z. -/
def route28 : Chain :=
  ⟨⟨12541330, 301989888⟩, 25, [], 25⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12541330 301989888 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 6258 (mod 131072): B = 14419090 (mod 301989888), clock 25, endpoint 685118 + 14348907 z. -/
def route29 : Chain :=
  ⟨⟨14419090, 301989888⟩, 25, [], 25⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14419090 301989888 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 6350 (mod 131072): B = 14631058 (mod 301989888), clock 25, endpoint 695189 + 14348907 z. -/
def route30 : Chain :=
  ⟨⟨14631058, 301989888⟩, 25, [], 25⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14631058 301989888 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 6714 (mod 131072): B = 15469714 (mod 301989888), clock 25, endpoint 2205110 + 43046721 z. -/
def route31 : Chain :=
  ⟨⟨15469714, 301989888⟩, 25, [], 25⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15469714 301989888 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 7184 (mod 131072): B = 16552594 (mod 301989888), clock 25, endpoint 2359469 + 43046721 z. -/
def route32 : Chain :=
  ⟨⟨16552594, 301989888⟩, 25, [], 25⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16552594 301989888 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 7299 (mod 131072): B = 16817554 (mod 301989888), clock 25, endpoint 88787 + 1594323 z. -/
def route33 : Chain :=
  ⟨⟨16817554, 301989888⟩, 25, [], 25⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16817554 301989888 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 7329 (mod 131072): B = 16886674 (mod 301989888), clock 25, endpoint 267455 + 4782969 z. -/
def route34 : Chain :=
  ⟨⟨16886674, 301989888⟩, 25, [], 25⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16886674 301989888 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 7390 (mod 131072): B = 17027218 (mod 301989888), clock 25, endpoint 2427122 + 43046721 z. -/
def route35 : Chain :=
  ⟨⟨17027218, 301989888⟩, 25, [], 25⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17027218 301989888 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 7462 (mod 131072): B = 17193106 (mod 301989888), clock 25, endpoint 816923 + 14348907 z. -/
def route36 : Chain :=
  ⟨⟨17193106, 301989888⟩, 25, [], 25⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17193106 301989888 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 8070 (mod 131072): B = 18593938 (mod 301989888), clock 25, endpoint 2650448 + 43046721 z. -/
def route37 : Chain :=
  ⟨⟨18593938, 301989888⟩, 25, [], 25⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18593938 301989888 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 8080 (mod 131072): B = 18616978 (mod 301989888), clock 25, endpoint 294860 + 4782969 z. -/
def route38 : Chain :=
  ⟨⟨18616978, 301989888⟩, 25, [], 25⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18616978 301989888 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 8227 (mod 131072): B = 18955666 (mod 301989888), clock 25, endpoint 300224 + 4782969 z. -/
def route39 : Chain :=
  ⟨⟨18955666, 301989888⟩, 25, [], 25⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18955666 301989888 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 8915 (mod 131072): B = 20540818 (mod 301989888), clock 25, endpoint 975989 + 14348907 z. -/
def route40 : Chain :=
  ⟨⟨20540818, 301989888⟩, 25, [], 25⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20540818 301989888 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 9166 (mod 131072): B = 21119122 (mod 301989888), clock 25, endpoint 1003466 + 14348907 z. -/
def route41 : Chain :=
  ⟨⟨21119122, 301989888⟩, 25, [], 25⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21119122 301989888 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 9386 (mod 131072): B = 21626002 (mod 301989888), clock 25, endpoint 1027550 + 14348907 z. -/
def route42 : Chain :=
  ⟨⟨21626002, 301989888⟩, 25, [], 25⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21626002 301989888 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 9502 (mod 131072): B = 21893266 (mod 301989888), clock 25, endpoint 1040249 + 14348907 z. -/
def route43 : Chain :=
  ⟨⟨21893266, 301989888⟩, 25, [], 25⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21893266 301989888 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 9658 (mod 131072): B = 22252690 (mod 301989888), clock 25, endpoint 3171980 + 43046721 z. -/
def route44 : Chain :=
  ⟨⟨22252690, 301989888⟩, 25, [], 25⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22252690 301989888 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 9838 (mod 131072): B = 22667410 (mod 301989888), clock 25, endpoint 359012 + 4782969 z. -/
def route45 : Chain :=
  ⟨⟨22667410, 301989888⟩, 25, [], 25⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22667410 301989888 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 10114 (mod 131072): B = 23303314 (mod 301989888), clock 25, endpoint 369083 + 4782969 z. -/
def route46 : Chain :=
  ⟨⟨23303314, 301989888⟩, 25, [], 25⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23303314 301989888 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 10198 (mod 131072): B = 23496850 (mod 301989888), clock 25, endpoint 1116443 + 14348907 z. -/
def route47 : Chain :=
  ⟨⟨23496850, 301989888⟩, 25, [], 25⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23496850 301989888 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 10330 (mod 131072): B = 23800978 (mod 301989888), clock 25, endpoint 3392678 + 43046721 z. -/
def route48 : Chain :=
  ⟨⟨23800978, 301989888⟩, 25, [], 25⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23800978 301989888 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 10632 (mod 131072): B = 24496786 (mod 301989888), clock 25, endpoint 1163954 + 14348907 z. -/
def route49 : Chain :=
  ⟨⟨24496786, 301989888⟩, 25, [], 25⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24496786 301989888 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 10904 (mod 131072): B = 25123474 (mod 301989888), clock 25, endpoint 3581192 + 43046721 z. -/
def route50 : Chain :=
  ⟨⟨25123474, 301989888⟩, 25, [], 25⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25123474 301989888 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 10950 (mod 131072): B = 25229458 (mod 301989888), clock 25, endpoint 10788896 + 129140163 z. -/
def route51 : Chain :=
  ⟨⟨25229458, 301989888⟩, 25, [], 25⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25229458 301989888 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 11710 (mod 131072): B = 26980498 (mod 301989888), clock 25, endpoint 3845900 + 43046721 z. -/
def route52 : Chain :=
  ⟨⟨26980498, 301989888⟩, 25, [], 25⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26980498 301989888 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 11762 (mod 131072): B = 27100306 (mod 301989888), clock 25, endpoint 1287659 + 14348907 z. -/
def route53 : Chain :=
  ⟨⟨27100306, 301989888⟩, 25, [], 25⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27100306 301989888 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 11838 (mod 131072): B = 27275410 (mod 301989888), clock 25, endpoint 3887939 + 43046721 z. -/
def route54 : Chain :=
  ⟨⟨27275410, 301989888⟩, 25, [], 25⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27275410 301989888 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 12320 (mod 131072): B = 28385938 (mod 301989888), clock 25, endpoint 149861 + 1594323 z. -/
def route55 : Chain :=
  ⟨⟨28385938, 301989888⟩, 25, [], 25⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28385938 301989888 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 12323 (mod 131072): B = 28392850 (mod 301989888), clock 25, endpoint 1349075 + 14348907 z. -/
def route56 : Chain :=
  ⟨⟨28392850, 301989888⟩, 25, [], 25⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28392850 301989888 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 12387 (mod 131072): B = 28540306 (mod 301989888), clock 25, endpoint 452027 + 4782969 z. -/
def route57 : Chain :=
  ⟨⟨28540306, 301989888⟩, 25, [], 25⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28540306 301989888 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 12498 (mod 131072): B = 28796050 (mod 301989888), clock 25, endpoint 4104695 + 43046721 z. -/
def route58 : Chain :=
  ⟨⟨28796050, 301989888⟩, 25, [], 25⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28796050 301989888 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 12552 (mod 131072): B = 28920466 (mod 301989888), clock 25, endpoint 458048 + 4782969 z. -/
def route59 : Chain :=
  ⟨⟨28920466, 301989888⟩, 25, [], 25⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28920466 301989888 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 12616 (mod 131072): B = 29067922 (mod 301989888), clock 25, endpoint 1381151 + 14348907 z. -/
def route60 : Chain :=
  ⟨⟨29067922, 301989888⟩, 25, [], 25⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29067922 301989888 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 12771 (mod 131072): B = 29425042 (mod 301989888), clock 25, endpoint 466040 + 4782969 z. -/
def route61 : Chain :=
  ⟨⟨29425042, 301989888⟩, 25, [], 25⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29425042 301989888 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 12776 (mod 131072): B = 29436562 (mod 301989888), clock 25, endpoint 1398665 + 14348907 z. -/
def route62 : Chain :=
  ⟨⟨29436562, 301989888⟩, 25, [], 25⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29436562 301989888 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 12790 (mod 131072): B = 29468818 (mod 301989888), clock 25, endpoint 466733 + 4782969 z. -/
def route63 : Chain :=
  ⟨⟨29468818, 301989888⟩, 25, [], 25⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29468818 301989888 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 13199 (mod 131072): B = 30411154 (mod 301989888), clock 25, endpoint 160553 + 1594323 z. -/
def route64 : Chain :=
  ⟨⟨30411154, 301989888⟩, 25, [], 25⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30411154 301989888 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 13222 (mod 131072): B = 30464146 (mod 301989888), clock 25, endpoint 13027412 + 129140163 z. -/
def route65 : Chain :=
  ⟨⟨30464146, 301989888⟩, 25, [], 25⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30464146 301989888 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 13401 (mod 131072): B = 30876562 (mod 301989888), clock 25, endpoint 163010 + 1594323 z. -/
def route66 : Chain :=
  ⟨⟨30876562, 301989888⟩, 25, [], 25⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30876562 301989888 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 13950 (mod 131072): B = 32141458 (mod 301989888), clock 25, endpoint 4581560 + 43046721 z. -/
def route67 : Chain :=
  ⟨⟨32141458, 301989888⟩, 25, [], 25⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32141458 301989888 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 14184 (mod 131072): B = 32680594 (mod 301989888), clock 25, endpoint 4658411 + 43046721 z. -/
def route68 : Chain :=
  ⟨⟨32680594, 301989888⟩, 25, [], 25⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32680594 301989888 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 14366 (mod 131072): B = 33099922 (mod 301989888), clock 25, endpoint 524243 + 4782969 z. -/
def route69 : Chain :=
  ⟨⟨33099922, 301989888⟩, 25, [], 25⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33099922 301989888 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 14531 (mod 131072): B = 33480082 (mod 301989888), clock 25, endpoint 530264 + 4782969 z. -/
def route70 : Chain :=
  ⟨⟨33480082, 301989888⟩, 25, [], 25⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33480082 301989888 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 14659 (mod 131072): B = 33774994 (mod 301989888), clock 25, endpoint 534935 + 4782969 z. -/
def route71 : Chain :=
  ⟨⟨33774994, 301989888⟩, 25, [], 25⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33774994 301989888 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 15109 (mod 131072): B = 34811794 (mod 301989888), clock 25, endpoint 1654067 + 14348907 z. -/
def route72 : Chain :=
  ⟨⟨34811794, 301989888⟩, 25, [], 25⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34811794 301989888 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 15198 (mod 131072): B = 35016850 (mod 301989888), clock 25, endpoint 4991429 + 43046721 z. -/
def route73 : Chain :=
  ⟨⟨35016850, 301989888⟩, 25, [], 25⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35016850 301989888 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 15430 (mod 131072): B = 35551378 (mod 301989888), clock 25, endpoint 5067623 + 43046721 z. -/
def route74 : Chain :=
  ⟨⟨35551378, 301989888⟩, 25, [], 25⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35551378 301989888 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 15512 (mod 131072): B = 35740306 (mod 301989888), clock 25, endpoint 1698185 + 14348907 z. -/
def route75 : Chain :=
  ⟨⟨35740306, 301989888⟩, 25, [], 25⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35740306 301989888 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 15946 (mod 131072): B = 36740242 (mod 301989888), clock 25, endpoint 1745696 + 14348907 z. -/
def route76 : Chain :=
  ⟨⟨36740242, 301989888⟩, 25, [], 25⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36740242 301989888 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 16113 (mod 131072): B = 37125010 (mod 301989888), clock 25, endpoint 65333 + 531441 z. -/
def route77 : Chain :=
  ⟨⟨37125010, 301989888⟩, 25, [], 25⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37125010 301989888 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 16400 (mod 131072): B = 37786258 (mod 301989888), clock 25, endpoint 598466 + 4782969 z. -/
def route78 : Chain :=
  ⟨⟨37786258, 301989888⟩, 25, [], 25⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37786258 301989888 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 16802 (mod 131072): B = 38712466 (mod 301989888), clock 25, endpoint 613136 + 4782969 z. -/
def route79 : Chain :=
  ⟨⟨38712466, 301989888⟩, 25, [], 25⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38712466 301989888 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 16886 (mod 131072): B = 38906002 (mod 301989888), clock 25, endpoint 1848602 + 14348907 z. -/
def route80 : Chain :=
  ⟨⟨38906002, 301989888⟩, 25, [], 25⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38906002 301989888 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 17078 (mod 131072): B = 39348370 (mod 301989888), clock 25, endpoint 623207 + 4782969 z. -/
def route81 : Chain :=
  ⟨⟨39348370, 301989888⟩, 25, [], 25⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39348370 301989888 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 17369 (mod 131072): B = 40018834 (mod 301989888), clock 25, endpoint 1901477 + 14348907 z. -/
def route82 : Chain :=
  ⟨⟨40018834, 301989888⟩, 25, [], 25⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40018834 301989888 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 17866 (mod 131072): B = 41163922 (mod 301989888), clock 25, endpoint 651962 + 4782969 z. -/
def route83 : Chain :=
  ⟨⟨41163922, 301989888⟩, 25, [], 25⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41163922 301989888 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 18078 (mod 131072): B = 41652370 (mod 301989888), clock 25, endpoint 17811839 + 129140163 z. -/
def route84 : Chain :=
  ⟨⟨41652370, 301989888⟩, 25, [], 25⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41652370 301989888 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 18090 (mod 131072): B = 41680018 (mod 301989888), clock 25, endpoint 1980407 + 14348907 z. -/
def route85 : Chain :=
  ⟨⟨41680018, 301989888⟩, 25, [], 25⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41680018 301989888 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 18104 (mod 131072): B = 41712274 (mod 301989888), clock 25, endpoint 660647 + 4782969 z. -/
def route86 : Chain :=
  ⟨⟨41712274, 301989888⟩, 25, [], 25⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41712274 301989888 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 18224 (mod 131072): B = 41988754 (mod 301989888), clock 25, endpoint 1995077 + 14348907 z. -/
def route87 : Chain :=
  ⟨⟨41988754, 301989888⟩, 25, [], 25⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41988754 301989888 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 18536 (mod 131072): B = 42707602 (mod 301989888), clock 25, endpoint 18263090 + 129140163 z. -/
def route88 : Chain :=
  ⟨⟨42707602, 301989888⟩, 25, [], 25⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42707602 301989888 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 18755 (mod 131072): B = 43212178 (mod 301989888), clock 25, endpoint 2053208 + 14348907 z. -/
def route89 : Chain :=
  ⟨⟨43212178, 301989888⟩, 25, [], 25⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43212178 301989888 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 19459 (mod 131072): B = 44834194 (mod 301989888), clock 25, endpoint 710093 + 4782969 z. -/
def route90 : Chain :=
  ⟨⟨44834194, 301989888⟩, 25, [], 25⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44834194 301989888 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 19928 (mod 131072): B = 45914770 (mod 301989888), clock 25, endpoint 2181620 + 14348907 z. -/
def route91 : Chain :=
  ⟨⟨45914770, 301989888⟩, 25, [], 25⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45914770 301989888 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 20926 (mod 131072): B = 48214162 (mod 301989888), clock 25, endpoint 763625 + 4782969 z. -/
def route92 : Chain :=
  ⟨⟨48214162, 301989888⟩, 25, [], 25⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48214162 301989888 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 21054 (mod 131072): B = 48509074 (mod 301989888), clock 25, endpoint 768296 + 4782969 z. -/
def route93 : Chain :=
  ⟨⟨48509074, 301989888⟩, 25, [], 25⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48509074 301989888 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 21150 (mod 131072): B = 48730258 (mod 301989888), clock 25, endpoint 2315396 + 14348907 z. -/
def route94 : Chain :=
  ⟨⟨48730258, 301989888⟩, 25, [], 25⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48730258 301989888 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 21190 (mod 131072): B = 48822418 (mod 301989888), clock 25, endpoint 6959324 + 43046721 z. -/
def route95 : Chain :=
  ⟨⟨48822418, 301989888⟩, 25, [], 25⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48822418 301989888 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 21678 (mod 131072): B = 49946770 (mod 301989888), clock 25, endpoint 7119596 + 43046721 z. -/
def route96 : Chain :=
  ⟨⟨49946770, 301989888⟩, 25, [], 25⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49946770 301989888 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 21714 (mod 131072): B = 50029714 (mod 301989888), clock 25, endpoint 792380 + 4782969 z. -/
def route97 : Chain :=
  ⟨⟨50029714, 301989888⟩, 25, [], 25⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50029714 301989888 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 21823 (mod 131072): B = 50280850 (mod 301989888), clock 25, endpoint 796358 + 4782969 z. -/
def route98 : Chain :=
  ⟨⟨50280850, 301989888⟩, 25, [], 25⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50280850 301989888 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 22200 (mod 131072): B = 51149458 (mod 301989888), clock 25, endpoint 2430344 + 14348907 z. -/
def route99 : Chain :=
  ⟨⟨51149458, 301989888⟩, 25, [], 25⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51149458 301989888 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 23080 (mod 131072): B = 53176978 (mod 301989888), clock 25, endpoint 2526680 + 14348907 z. -/
def route100 : Chain :=
  ⟨⟨53176978, 301989888⟩, 25, [], 25⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53176978 301989888 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 23418 (mod 131072): B = 53955730 (mod 301989888), clock 25, endpoint 854561 + 4782969 z. -/
def route101 : Chain :=
  ⟨⟨53955730, 301989888⟩, 25, [], 25⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53955730 301989888 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 23538 (mod 131072): B = 54232210 (mod 301989888), clock 25, endpoint 2576819 + 14348907 z. -/
def route102 : Chain :=
  ⟨⟨54232210, 301989888⟩, 25, [], 25⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54232210 301989888 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 24322 (mod 131072): B = 56038546 (mod 301989888), clock 25, endpoint 295850 + 1594323 z. -/
def route103 : Chain :=
  ⟨⟨56038546, 301989888⟩, 25, [], 25⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56038546 301989888 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 24808 (mod 131072): B = 57158290 (mod 301989888), clock 25, endpoint 8147549 + 43046721 z. -/
def route104 : Chain :=
  ⟨⟨57158290, 301989888⟩, 25, [], 25⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57158290 301989888 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 25038 (mod 131072): B = 57688210 (mod 301989888), clock 25, endpoint 8223086 + 43046721 z. -/
def route105 : Chain :=
  ⟨⟨57688210, 301989888⟩, 25, [], 25⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57688210 301989888 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 25150 (mod 131072): B = 57946258 (mod 301989888), clock 25, endpoint 2753291 + 14348907 z. -/
def route106 : Chain :=
  ⟨⟨57946258, 301989888⟩, 25, [], 25⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57946258 301989888 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 25310 (mod 131072): B = 58314898 (mod 301989888), clock 25, endpoint 24937247 + 129140163 z. -/
def route107 : Chain :=
  ⟨⟨58314898, 301989888⟩, 25, [], 25⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58314898 301989888 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 25487 (mod 131072): B = 58722706 (mod 301989888), clock 25, endpoint 930062 + 4782969 z. -/
def route108 : Chain :=
  ⟨⟨58722706, 301989888⟩, 25, [], 25⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58722706 301989888 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 25682 (mod 131072): B = 59171986 (mod 301989888), clock 25, endpoint 2811530 + 14348907 z. -/
def route109 : Chain :=
  ⟨⟨59171986, 301989888⟩, 25, [], 25⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59171986 301989888 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 26030 (mod 131072): B = 59973778 (mod 301989888), clock 25, endpoint 2849627 + 14348907 z. -/
def route110 : Chain :=
  ⟨⟨59973778, 301989888⟩, 25, [], 25⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59973778 301989888 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 26056 (mod 131072): B = 60033682 (mod 301989888), clock 25, endpoint 950825 + 4782969 z. -/
def route111 : Chain :=
  ⟨⟨60033682, 301989888⟩, 25, [], 25⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60033682 301989888 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 26203 (mod 131072): B = 60372370 (mod 301989888), clock 25, endpoint 956189 + 4782969 z. -/
def route112 : Chain :=
  ⟨⟨60372370, 301989888⟩, 25, [], 25⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60372370 301989888 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 26406 (mod 131072): B = 60840082 (mod 301989888), clock 25, endpoint 8672366 + 43046721 z. -/
def route113 : Chain :=
  ⟨⟨60840082, 301989888⟩, 25, [], 25⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60840082 301989888 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 26846 (mod 131072): B = 61853842 (mod 301989888), clock 25, endpoint 8816870 + 43046721 z. -/
def route114 : Chain :=
  ⟨⟨61853842, 301989888⟩, 25, [], 25⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61853842 301989888 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 27514 (mod 131072): B = 63392914 (mod 301989888), clock 25, endpoint 3012086 + 14348907 z. -/
def route115 : Chain :=
  ⟨⟨63392914, 301989888⟩, 25, [], 25⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63392914 301989888 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 27930 (mod 131072): B = 64351378 (mod 301989888), clock 25, endpoint 3057626 + 14348907 z. -/
def route116 : Chain :=
  ⟨⟨64351378, 301989888⟩, 25, [], 25⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64351378 301989888 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 28318 (mod 131072): B = 65245330 (mod 301989888), clock 25, endpoint 9300305 + 43046721 z. -/
def route117 : Chain :=
  ⟨⟨65245330, 301989888⟩, 25, [], 25⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65245330 301989888 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 28440 (mod 131072): B = 65526418 (mod 301989888), clock 25, endpoint 9340373 + 43046721 z. -/
def route118 : Chain :=
  ⟨⟨65526418, 301989888⟩, 25, [], 25⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65526418 301989888 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 29176 (mod 131072): B = 67222162 (mod 301989888), clock 25, endpoint 3194030 + 14348907 z. -/
def route119 : Chain :=
  ⟨⟨67222162, 301989888⟩, 25, [], 25⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67222162 301989888 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 29190 (mod 131072): B = 67254418 (mod 301989888), clock 25, endpoint 1065188 + 4782969 z. -/
def route120 : Chain :=
  ⟨⟨67254418, 301989888⟩, 25, [], 25⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67254418 301989888 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 29338 (mod 131072): B = 67595410 (mod 301989888), clock 25, endpoint 9635294 + 43046721 z. -/
def route121 : Chain :=
  ⟨⟨67595410, 301989888⟩, 25, [], 25⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67595410 301989888 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 29558 (mod 131072): B = 68102290 (mod 301989888), clock 25, endpoint 87367916 + 387420489 z. -/
def route122 : Chain :=
  ⟨⟨68102290, 301989888⟩, 25, [], 25⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68102290 301989888 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 30122 (mod 131072): B = 69401746 (mod 301989888), clock 25, endpoint 9892775 + 43046721 z. -/
def route123 : Chain :=
  ⟨⟨69401746, 301989888⟩, 25, [], 25⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69401746 301989888 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 30198 (mod 131072): B = 69576850 (mod 301989888), clock 25, endpoint 1101971 + 4782969 z. -/
def route124 : Chain :=
  ⟨⟨69576850, 301989888⟩, 25, [], 25⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69576850 301989888 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 30584 (mod 131072): B = 70466194 (mod 301989888), clock 25, endpoint 10044506 + 43046721 z. -/
def route125 : Chain :=
  ⟨⟨70466194, 301989888⟩, 25, [], 25⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70466194 301989888 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 30766 (mod 131072): B = 70885522 (mod 301989888), clock 25, endpoint 1122698 + 4782969 z. -/
def route126 : Chain :=
  ⟨⟨70885522, 301989888⟩, 25, [], 25⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70885522 301989888 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 30882 (mod 131072): B = 71152786 (mod 301989888), clock 25, endpoint 375644 + 1594323 z. -/
def route127 : Chain :=
  ⟨⟨71152786, 301989888⟩, 25, [], 25⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71152786 301989888 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 30894 (mod 131072): B = 71180434 (mod 301989888), clock 25, endpoint 1127369 + 4782969 z. -/
def route128 : Chain :=
  ⟨⟨71180434, 301989888⟩, 25, [], 25⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71180434 301989888 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 30931 (mod 131072): B = 71265682 (mod 301989888), clock 25, endpoint 1128719 + 4782969 z. -/
def route129 : Chain :=
  ⟨⟨71265682, 301989888⟩, 25, [], 25⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71265682 301989888 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 31377 (mod 131072): B = 72293266 (mod 301989888), clock 25, endpoint 381665 + 1594323 z. -/
def route130 : Chain :=
  ⟨⟨72293266, 301989888⟩, 25, [], 25⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72293266 301989888 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 31448 (mod 131072): B = 72456850 (mod 301989888), clock 25, endpoint 3442754 + 14348907 z. -/
def route131 : Chain :=
  ⟨⟨72456850, 301989888⟩, 25, [], 25⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72456850 301989888 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 31884 (mod 131072): B = 73461394 (mod 301989888), clock 25, endpoint 1163495 + 4782969 z. -/
def route132 : Chain :=
  ⟨⟨73461394, 301989888⟩, 25, [], 25⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73461394 301989888 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 32091 (mod 131072): B = 73938322 (mod 301989888), clock 25, endpoint 390350 + 1594323 z. -/
def route133 : Chain :=
  ⟨⟨73938322, 301989888⟩, 25, [], 25⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73938322 301989888 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 32158 (mod 131072): B = 74092690 (mod 301989888), clock 25, endpoint 10561439 + 43046721 z. -/
def route134 : Chain :=
  ⟨⟨74092690, 301989888⟩, 25, [], 25⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74092690 301989888 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 32306 (mod 131072): B = 74433682 (mod 301989888), clock 25, endpoint 10610048 + 43046721 z. -/
def route135 : Chain :=
  ⟨⟨74433682, 301989888⟩, 25, [], 25⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74433682 301989888 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 32419 (mod 131072): B = 74694034 (mod 301989888), clock 25, endpoint 3549053 + 14348907 z. -/
def route136 : Chain :=
  ⟨⟨74694034, 301989888⟩, 25, [], 25⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74694034 301989888 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 33286 (mod 131072): B = 76691602 (mod 301989888), clock 25, endpoint 3643967 + 14348907 z. -/
def route137 : Chain :=
  ⟨⟨76691602, 301989888⟩, 25, [], 25⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76691602 301989888 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 33406 (mod 131072): B = 76968082 (mod 301989888), clock 25, endpoint 10971308 + 43046721 z. -/
def route138 : Chain :=
  ⟨⟨76968082, 301989888⟩, 25, [], 25⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76968082 301989888 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 33539 (mod 131072): B = 77274514 (mod 301989888), clock 25, endpoint 407963 + 1594323 z. -/
def route139 : Chain :=
  ⟨⟨77274514, 301989888⟩, 25, [], 25⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77274514 301989888 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 33936 (mod 131072): B = 78189202 (mod 301989888), clock 25, endpoint 1238375 + 4782969 z. -/
def route140 : Chain :=
  ⟨⟨78189202, 301989888⟩, 25, [], 25⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78189202 301989888 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 34490 (mod 131072): B = 79465618 (mod 301989888), clock 25, endpoint 3775772 + 14348907 z. -/
def route141 : Chain :=
  ⟨⟨79465618, 301989888⟩, 25, [], 25⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79465618 301989888 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 34541 (mod 131072): B = 79583122 (mod 301989888), clock 25, endpoint 1260452 + 4782969 z. -/
def route142 : Chain :=
  ⟨⟨79583122, 301989888⟩, 25, [], 25⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79583122 301989888 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 34872 (mod 131072): B = 80345746 (mod 301989888), clock 25, endpoint 103074950 + 387420489 z. -/
def route143 : Chain :=
  ⟨⟨80345746, 301989888⟩, 25, [], 25⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80345746 301989888 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 34963 (mod 131072): B = 80555410 (mod 301989888), clock 25, endpoint 11482661 + 43046721 z. -/
def route144 : Chain :=
  ⟨⟨80555410, 301989888⟩, 25, [], 25⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80555410 301989888 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 34990 (mod 131072): B = 80617618 (mod 301989888), clock 25, endpoint 3830510 + 14348907 z. -/
def route145 : Chain :=
  ⟨⟨80617618, 301989888⟩, 25, [], 25⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80617618 301989888 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 34997 (mod 131072): B = 80633746 (mod 301989888), clock 25, endpoint 3831275 + 14348907 z. -/
def route146 : Chain :=
  ⟨⟨80633746, 301989888⟩, 25, [], 25⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80633746 301989888 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 35512 (mod 131072): B = 81820306 (mod 301989888), clock 25, endpoint 1295885 + 4782969 z. -/
def route147 : Chain :=
  ⟨⟨81820306, 301989888⟩, 25, [], 25⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81820306 301989888 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 35622 (mod 131072): B = 82073746 (mod 301989888), clock 25, endpoint 1299899 + 4782969 z. -/
def route148 : Chain :=
  ⟨⟨82073746, 301989888⟩, 25, [], 25⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82073746 301989888 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 35694 (mod 131072): B = 82239634 (mod 301989888), clock 25, endpoint 1302527 + 4782969 z. -/
def route149 : Chain :=
  ⟨⟨82239634, 301989888⟩, 25, [], 25⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82239634 301989888 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 35870 (mod 131072): B = 82645138 (mod 301989888), clock 25, endpoint 3926846 + 14348907 z. -/
def route150 : Chain :=
  ⟨⟨82645138, 301989888⟩, 25, [], 25⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82645138 301989888 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 35898 (mod 131072): B = 82709650 (mod 301989888), clock 25, endpoint 11789732 + 43046721 z. -/
def route151 : Chain :=
  ⟨⟨82709650, 301989888⟩, 25, [], 25⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82709650 301989888 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 35903 (mod 131072): B = 82721170 (mod 301989888), clock 25, endpoint 436718 + 1594323 z. -/
def route152 : Chain :=
  ⟨⟨82721170, 301989888⟩, 25, [], 25⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82721170 301989888 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 36054 (mod 131072): B = 83069074 (mod 301989888), clock 25, endpoint 319706048 + 1162261467 z. -/
def route153 : Chain :=
  ⟨⟨83069074, 301989888⟩, 25, [], 25⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83069074 301989888 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 36080 (mod 131072): B = 83128978 (mod 301989888), clock 25, endpoint 1316612 + 4782969 z. -/
def route154 : Chain :=
  ⟨⟨83128978, 301989888⟩, 25, [], 25⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83128978 301989888 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 36200 (mod 131072): B = 83405458 (mod 301989888), clock 25, endpoint 3962972 + 14348907 z. -/
def route155 : Chain :=
  ⟨⟨83405458, 301989888⟩, 25, [], 25⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83405458 301989888 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 36707 (mod 131072): B = 84573586 (mod 301989888), clock 25, endpoint 4018475 + 14348907 z. -/
def route156 : Chain :=
  ⟨⟨84573586, 301989888⟩, 25, [], 25⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84573586 301989888 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 36977 (mod 131072): B = 85195666 (mod 301989888), clock 25, endpoint 1349345 + 4782969 z. -/
def route157 : Chain :=
  ⟨⟨85195666, 301989888⟩, 25, [], 25⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85195666 301989888 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 37055 (mod 131072): B = 85375378 (mod 301989888), clock 25, endpoint 450731 + 1594323 z. -/
def route158 : Chain :=
  ⟨⟨85375378, 301989888⟩, 25, [], 25⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85375378 301989888 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 37270 (mod 131072): B = 85870738 (mod 301989888), clock 25, endpoint 1360037 + 4782969 z. -/
def route159 : Chain :=
  ⟨⟨85870738, 301989888⟩, 25, [], 25⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85870738 301989888 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 37318 (mod 131072): B = 85981330 (mod 301989888), clock 25, endpoint 4085363 + 14348907 z. -/
def route160 : Chain :=
  ⟨⟨85981330, 301989888⟩, 25, [], 25⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85981330 301989888 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 37446 (mod 131072): B = 86276242 (mod 301989888), clock 25, endpoint 4099376 + 14348907 z. -/
def route161 : Chain :=
  ⟨⟨86276242, 301989888⟩, 25, [], 25⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 86276242 301989888 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 37472 (mod 131072): B = 86336146 (mod 301989888), clock 25, endpoint 1367408 + 4782969 z. -/
def route162 : Chain :=
  ⟨⟨86336146, 301989888⟩, 25, [], 25⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 86336146 301989888 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 37544 (mod 131072): B = 86502034 (mod 301989888), clock 25, endpoint 4110104 + 14348907 z. -/
def route163 : Chain :=
  ⟨⟨86502034, 301989888⟩, 25, [], 25⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 86502034 301989888 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 37904 (mod 131072): B = 87331474 (mod 301989888), clock 25, endpoint 4149515 + 14348907 z. -/
def route164 : Chain :=
  ⟨⟨87331474, 301989888⟩, 25, [], 25⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87331474 301989888 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 38193 (mod 131072): B = 87997330 (mod 301989888), clock 25, endpoint 464573 + 1594323 z. -/
def route165 : Chain :=
  ⟨⟨87997330, 301989888⟩, 25, [], 25⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87997330 301989888 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 38280 (mod 131072): B = 88197778 (mod 301989888), clock 25, endpoint 12572030 + 43046721 z. -/
def route166 : Chain :=
  ⟨⟨88197778, 301989888⟩, 25, [], 25⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88197778 301989888 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 38395 (mod 131072): B = 88462738 (mod 301989888), clock 25, endpoint 467030 + 1594323 z. -/
def route167 : Chain :=
  ⟨⟨88462738, 301989888⟩, 25, [], 25⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88462738 301989888 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 38408 (mod 131072): B = 88492690 (mod 301989888), clock 25, endpoint 12614069 + 43046721 z. -/
def route168 : Chain :=
  ⟨⟨88492690, 301989888⟩, 25, [], 25⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88492690 301989888 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 38737 (mod 131072): B = 89250706 (mod 301989888), clock 25, endpoint 1413569 + 4782969 z. -/
def route169 : Chain :=
  ⟨⟨89250706, 301989888⟩, 25, [], 25⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89250706 301989888 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 39030 (mod 131072): B = 89925778 (mod 301989888), clock 25, endpoint 1424261 + 4782969 z. -/
def route170 : Chain :=
  ⟨⟨89925778, 301989888⟩, 25, [], 25⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89925778 301989888 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 39419 (mod 131072): B = 90822034 (mod 301989888), clock 25, endpoint 479486 + 1594323 z. -/
def route171 : Chain :=
  ⟨⟨90822034, 301989888⟩, 25, [], 25⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90822034 301989888 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 40186 (mod 131072): B = 92589202 (mod 301989888), clock 25, endpoint 118781984 + 387420489 z. -/
def route172 : Chain :=
  ⟨⟨92589202, 301989888⟩, 25, [], 25⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 92589202 301989888 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 40264 (mod 131072): B = 92768914 (mod 301989888), clock 25, endpoint 489764 + 1594323 z. -/
def route173 : Chain :=
  ⟨⟨92768914, 301989888⟩, 25, [], 25⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 92768914 301989888 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 40771 (mod 131072): B = 93937042 (mod 301989888), clock 25, endpoint 1487792 + 4782969 z. -/
def route174 : Chain :=
  ⟨⟨93937042, 301989888⟩, 25, [], 25⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93937042 301989888 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 40826 (mod 131072): B = 94063762 (mod 301989888), clock 25, endpoint 1489799 + 4782969 z. -/
def route175 : Chain :=
  ⟨⟨94063762, 301989888⟩, 25, [], 25⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94063762 301989888 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 41230 (mod 131072): B = 94994578 (mod 301989888), clock 25, endpoint 13540871 + 43046721 z. -/
def route176 : Chain :=
  ⟨⟨94994578, 301989888⟩, 25, [], 25⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94994578 301989888 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 41294 (mod 131072): B = 95142034 (mod 301989888), clock 25, endpoint 4520630 + 14348907 z. -/
def route177 : Chain :=
  ⟨⟨95142034, 301989888⟩, 25, [], 25⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95142034 301989888 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 41394 (mod 131072): B = 95372434 (mod 301989888), clock 25, endpoint 1510526 + 4782969 z. -/
def route178 : Chain :=
  ⟨⟨95372434, 301989888⟩, 25, [], 25⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95372434 301989888 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 41522 (mod 131072): B = 95667346 (mod 301989888), clock 25, endpoint 1515197 + 4782969 z. -/
def route179 : Chain :=
  ⟨⟨95667346, 301989888⟩, 25, [], 25⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95667346 301989888 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 42076 (mod 131072): B = 96943762 (mod 301989888), clock 25, endpoint 511805 + 1594323 z. -/
def route180 : Chain :=
  ⟨⟨96943762, 301989888⟩, 25, [], 25⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96943762 301989888 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 42291 (mod 131072): B = 97439122 (mod 301989888), clock 25, endpoint 1543259 + 4782969 z. -/
def route181 : Chain :=
  ⟨⟨97439122, 301989888⟩, 25, [], 25⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97439122 301989888 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 42430 (mod 131072): B = 97759378 (mod 301989888), clock 25, endpoint 4644992 + 14348907 z. -/
def route182 : Chain :=
  ⟨⟨97759378, 301989888⟩, 25, [], 25⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97759378 301989888 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 42481 (mod 131072): B = 97876882 (mod 301989888), clock 25, endpoint 172244 + 531441 z. -/
def route183 : Chain :=
  ⟨⟨97876882, 301989888⟩, 25, [], 25⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97876882 301989888 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 42584 (mod 131072): B = 98114194 (mod 301989888), clock 25, endpoint 1553951 + 4782969 z. -/
def route184 : Chain :=
  ⟨⟨98114194, 301989888⟩, 25, [], 25⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98114194 301989888 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 42595 (mod 131072): B = 98139538 (mod 301989888), clock 25, endpoint 4663055 + 14348907 z. -/
def route185 : Chain :=
  ⟨⟨98139538, 301989888⟩, 25, [], 25⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98139538 301989888 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 42628 (mod 131072): B = 98215570 (mod 301989888), clock 25, endpoint 518519 + 1594323 z. -/
def route186 : Chain :=
  ⟨⟨98215570, 301989888⟩, 25, [], 25⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98215570 301989888 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 42742 (mod 131072): B = 98478226 (mod 301989888), clock 25, endpoint 42112325 + 129140163 z. -/
def route187 : Chain :=
  ⟨⟨98478226, 301989888⟩, 25, [], 25⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98478226 301989888 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 42760 (mod 131072): B = 98519698 (mod 301989888), clock 25, endpoint 4681118 + 14348907 z. -/
def route188 : Chain :=
  ⟨⟨98519698, 301989888⟩, 25, [], 25⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98519698 301989888 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 42904 (mod 131072): B = 98851474 (mod 301989888), clock 25, endpoint 14090645 + 43046721 z. -/
def route189 : Chain :=
  ⟨⟨98851474, 301989888⟩, 25, [], 25⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98851474 301989888 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 42934 (mod 131072): B = 98920594 (mod 301989888), clock 25, endpoint 14100500 + 43046721 z. -/
def route190 : Chain :=
  ⟨⟨98920594, 301989888⟩, 25, [], 25⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98920594 301989888 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 43218 (mod 131072): B = 99574930 (mod 301989888), clock 25, endpoint 4731257 + 14348907 z. -/
def route191 : Chain :=
  ⟨⟨99574930, 301989888⟩, 25, [], 25⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99574930 301989888 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 43263 (mod 131072): B = 99678610 (mod 301989888), clock 25, endpoint 1578728 + 4782969 z. -/
def route192 : Chain :=
  ⟨⟨99678610, 301989888⟩, 25, [], 25⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99678610 301989888 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 43594 (mod 131072): B = 100441234 (mod 301989888), clock 25, endpoint 14317256 + 43046721 z. -/
def route193 : Chain :=
  ⟨⟨100441234, 301989888⟩, 25, [], 25⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100441234 301989888 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 43722 (mod 131072): B = 100736146 (mod 301989888), clock 25, endpoint 14359295 + 43046721 z. -/
def route194 : Chain :=
  ⟨⟨100736146, 301989888⟩, 25, [], 25⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100736146 301989888 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 43867 (mod 131072): B = 101070226 (mod 301989888), clock 25, endpoint 1600769 + 4782969 z. -/
def route195 : Chain :=
  ⟨⟨101070226, 301989888⟩, 25, [], 25⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101070226 301989888 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 44051 (mod 131072): B = 101494162 (mod 301989888), clock 25, endpoint 1607483 + 4782969 z. -/
def route196 : Chain :=
  ⟨⟨101494162, 301989888⟩, 25, [], 25⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101494162 301989888 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 44179 (mod 131072): B = 101789074 (mod 301989888), clock 25, endpoint 1612154 + 4782969 z. -/
def route197 : Chain :=
  ⟨⟨101789074, 301989888⟩, 25, [], 25⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101789074 301989888 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 44197 (mod 131072): B = 101830546 (mod 301989888), clock 25, endpoint 1612811 + 4782969 z. -/
def route198 : Chain :=
  ⟨⟨101830546, 301989888⟩, 25, [], 25⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101830546 301989888 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 44344 (mod 131072): B = 102169234 (mod 301989888), clock 25, endpoint 1618175 + 4782969 z. -/
def route199 : Chain :=
  ⟨⟨102169234, 301989888⟩, 25, [], 25⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102169234 301989888 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 44379 (mod 131072): B = 102249874 (mod 301989888), clock 25, endpoint 1619453 + 4782969 z. -/
def route200 : Chain :=
  ⟨⟨102249874, 301989888⟩, 25, [], 25⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102249874 301989888 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 44382 (mod 131072): B = 102256786 (mod 301989888), clock 25, endpoint 14576051 + 43046721 z. -/
def route201 : Chain :=
  ⟨⟨102256786, 301989888⟩, 25, [], 25⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102256786 301989888 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 45285 (mod 131072): B = 104337298 (mod 301989888), clock 25, endpoint 550838 + 1594323 z. -/
def route202 : Chain :=
  ⟨⟨104337298, 301989888⟩, 25, [], 25⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104337298 301989888 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 45618 (mod 131072): B = 105104530 (mod 301989888), clock 25, endpoint 4993994 + 14348907 z. -/
def route203 : Chain :=
  ⟨⟨105104530, 301989888⟩, 25, [], 25⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105104530 301989888 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 45920 (mod 131072): B = 105800338 (mod 301989888), clock 25, endpoint 1675685 + 4782969 z. -/
def route204 : Chain :=
  ⟨⟨105800338, 301989888⟩, 25, [], 25⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105800338 301989888 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 46554 (mod 131072): B = 107261074 (mod 301989888), clock 25, endpoint 15289379 + 43046721 z. -/
def route205 : Chain :=
  ⟨⟨107261074, 301989888⟩, 25, [], 25⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107261074 301989888 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 46874 (mod 131072): B = 107998354 (mod 301989888), clock 25, endpoint 15394475 + 43046721 z. -/
def route206 : Chain :=
  ⟨⟨107998354, 301989888⟩, 25, [], 25⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107998354 301989888 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 46928 (mod 131072): B = 108122770 (mod 301989888), clock 25, endpoint 1712468 + 4782969 z. -/
def route207 : Chain :=
  ⟨⟨108122770, 301989888⟩, 25, [], 25⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108122770 301989888 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 47286 (mod 131072): B = 108947602 (mod 301989888), clock 25, endpoint 5176595 + 14348907 z. -/
def route208 : Chain :=
  ⟨⟨108947602, 301989888⟩, 25, [], 25⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108947602 301989888 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 47312 (mod 131072): B = 109007506 (mod 301989888), clock 25, endpoint 1726481 + 4782969 z. -/
def route209 : Chain :=
  ⟨⟨109007506, 301989888⟩, 25, [], 25⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109007506 301989888 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 47390 (mod 131072): B = 109187218 (mod 301989888), clock 25, endpoint 5187980 + 14348907 z. -/
def route210 : Chain :=
  ⟨⟨109187218, 301989888⟩, 25, [], 25⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109187218 301989888 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 47410 (mod 131072): B = 109233298 (mod 301989888), clock 25, endpoint 576686 + 1594323 z. -/
def route211 : Chain :=
  ⟨⟨109233298, 301989888⟩, 25, [], 25⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109233298 301989888 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 47624 (mod 131072): B = 109726354 (mod 301989888), clock 25, endpoint 1737866 + 4782969 z. -/
def route212 : Chain :=
  ⟨⟨109726354, 301989888⟩, 25, [], 25⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109726354 301989888 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 48056 (mod 131072): B = 110721682 (mod 301989888), clock 25, endpoint 47348003 + 129140163 z. -/
def route213 : Chain :=
  ⟨⟨110721682, 301989888⟩, 25, [], 25⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110721682 301989888 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 48074 (mod 131072): B = 110763154 (mod 301989888), clock 25, endpoint 5262860 + 14348907 z. -/
def route214 : Chain :=
  ⟨⟨110763154, 301989888⟩, 25, [], 25⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110763154 301989888 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 48120 (mod 131072): B = 110869138 (mod 301989888), clock 25, endpoint 15803687 + 43046721 z. -/
def route215 : Chain :=
  ⟨⟨110869138, 301989888⟩, 25, [], 25⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110869138 301989888 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 48275 (mod 131072): B = 111226258 (mod 301989888), clock 25, endpoint 5284865 + 14348907 z. -/
def route216 : Chain :=
  ⟨⟨111226258, 301989888⟩, 25, [], 25⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111226258 301989888 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 48450 (mod 131072): B = 111629458 (mod 301989888), clock 25, endpoint 143208587 + 387420489 z. -/
def route217 : Chain :=
  ⟨⟨111629458, 301989888⟩, 25, [], 25⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111629458 301989888 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 49128 (mod 131072): B = 113191570 (mod 301989888), clock 25, endpoint 16134734 + 43046721 z. -/
def route218 : Chain :=
  ⟨⟨113191570, 301989888⟩, 25, [], 25⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113191570 301989888 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 49200 (mod 131072): B = 113357458 (mod 301989888), clock 25, endpoint 1795376 + 4782969 z. -/
def route219 : Chain :=
  ⟨⟨113357458, 301989888⟩, 25, [], 25⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113357458 301989888 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 49424 (mod 131072): B = 113873554 (mod 301989888), clock 25, endpoint 5410649 + 14348907 z. -/
def route220 : Chain :=
  ⟨⟨113873554, 301989888⟩, 25, [], 25⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113873554 301989888 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 49658 (mod 131072): B = 114412690 (mod 301989888), clock 25, endpoint 1812089 + 4782969 z. -/
def route221 : Chain :=
  ⟨⟨114412690, 301989888⟩, 25, [], 25⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114412690 301989888 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 49774 (mod 131072): B = 114679954 (mod 301989888), clock 25, endpoint 605441 + 1594323 z. -/
def route222 : Chain :=
  ⟨⟨114679954, 301989888⟩, 25, [], 25⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114679954 301989888 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 49969 (mod 131072): B = 115129234 (mod 301989888), clock 25, endpoint 1823438 + 4782969 z. -/
def route223 : Chain :=
  ⟨⟨115129234, 301989888⟩, 25, [], 25⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115129234 301989888 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 50067 (mod 131072): B = 115355026 (mod 301989888), clock 25, endpoint 609005 + 1594323 z. -/
def route224 : Chain :=
  ⟨⟨115355026, 301989888⟩, 25, [], 25⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115355026 301989888 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 50446 (mod 131072): B = 116228242 (mod 301989888), clock 25, endpoint 1840844 + 4782969 z. -/
def route225 : Chain :=
  ⟨⟨116228242, 301989888⟩, 25, [], 25⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116228242 301989888 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 50481 (mod 131072): B = 116308882 (mod 301989888), clock 25, endpoint 1842122 + 4782969 z. -/
def route226 : Chain :=
  ⟨⟨116308882, 301989888⟩, 25, [], 25⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116308882 301989888 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 51134 (mod 131072): B = 117813394 (mod 301989888), clock 25, endpoint 5597849 + 14348907 z. -/
def route227 : Chain :=
  ⟨⟨117813394, 301989888⟩, 25, [], 25⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117813394 301989888 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 51185 (mod 131072): B = 117930898 (mod 301989888), clock 25, endpoint 622604 + 1594323 z. -/
def route228 : Chain :=
  ⟨⟨117930898, 301989888⟩, 25, [], 25⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117930898 301989888 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 51234 (mod 131072): B = 118043794 (mod 301989888), clock 25, endpoint 1869599 + 4782969 z. -/
def route229 : Chain :=
  ⟨⟨118043794, 301989888⟩, 25, [], 25⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118043794 301989888 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 51720 (mod 131072): B = 119163538 (mod 301989888), clock 25, endpoint 5662001 + 14348907 z. -/
def route230 : Chain :=
  ⟨⟨119163538, 301989888⟩, 25, [], 25⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119163538 301989888 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 52022 (mod 131072): B = 119859346 (mod 301989888), clock 25, endpoint 1898354 + 4782969 z. -/
def route231 : Chain :=
  ⟨⟨119859346, 301989888⟩, 25, [], 25⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119859346 301989888 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 52150 (mod 131072): B = 120154258 (mod 301989888), clock 25, endpoint 1903025 + 4782969 z. -/
def route232 : Chain :=
  ⟨⟨120154258, 301989888⟩, 25, [], 25⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 120154258 301989888 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 52209 (mod 131072): B = 120290194 (mod 301989888), clock 25, endpoint 635060 + 1594323 z. -/
def route233 : Chain :=
  ⟨⟨120290194, 301989888⟩, 25, [], 25⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 120290194 301989888 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 52523 (mod 131072): B = 121013650 (mod 301989888), clock 25, endpoint 212960 + 531441 z. -/
def route234 : Chain :=
  ⟨⟨121013650, 301989888⟩, 25, [], 25⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121013650 301989888 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 52646 (mod 131072): B = 121297042 (mod 301989888), clock 25, endpoint 17290118 + 43046721 z. -/
def route235 : Chain :=
  ⟨⟨121297042, 301989888⟩, 25, [], 25⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121297042 301989888 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 52710 (mod 131072): B = 121444498 (mod 301989888), clock 25, endpoint 5770379 + 14348907 z. -/
def route236 : Chain :=
  ⟨⟨121444498, 301989888⟩, 25, [], 25⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121444498 301989888 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 52938 (mod 131072): B = 121969810 (mod 301989888), clock 25, endpoint 1931780 + 4782969 z. -/
def route237 : Chain :=
  ⟨⟨121969810, 301989888⟩, 25, [], 25⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121969810 301989888 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 53296 (mod 131072): B = 122794642 (mod 301989888), clock 25, endpoint 5834531 + 14348907 z. -/
def route238 : Chain :=
  ⟨⟨122794642, 301989888⟩, 25, [], 25⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122794642 301989888 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 53370 (mod 131072): B = 122965138 (mod 301989888), clock 25, endpoint 52583681 + 129140163 z. -/
def route239 : Chain :=
  ⟨⟨122965138, 301989888⟩, 25, [], 25⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122965138 301989888 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 53382 (mod 131072): B = 122992786 (mod 301989888), clock 25, endpoint 5843945 + 14348907 z. -/
def route240 : Chain :=
  ⟨⟨122992786, 301989888⟩, 25, [], 25⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122992786 301989888 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 53434 (mod 131072): B = 123112594 (mod 301989888), clock 25, endpoint 17548913 + 43046721 z. -/
def route241 : Chain :=
  ⟨⟨123112594, 301989888⟩, 25, [], 25⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123112594 301989888 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 53891 (mod 131072): B = 124165522 (mod 301989888), clock 25, endpoint 1966556 + 4782969 z. -/
def route242 : Chain :=
  ⟨⟨124165522, 301989888⟩, 25, [], 25⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 124165522 301989888 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 54222 (mod 131072): B = 124928146 (mod 301989888), clock 25, endpoint 17807708 + 43046721 z. -/
def route243 : Chain :=
  ⟨⟨124928146, 301989888⟩, 25, [], 25⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 124928146 301989888 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 54442 (mod 131072): B = 125435026 (mod 301989888), clock 25, endpoint 17879960 + 43046721 z. -/
def route244 : Chain :=
  ⟨⟨125435026, 301989888⟩, 25, [], 25⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125435026 301989888 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 54738 (mod 131072): B = 126117010 (mod 301989888), clock 25, endpoint 5992391 + 14348907 z. -/
def route245 : Chain :=
  ⟨⟨126117010, 301989888⟩, 25, [], 25⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126117010 301989888 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 54844 (mod 131072): B = 126361234 (mod 301989888), clock 25, endpoint 2001332 + 4782969 z. -/
def route246 : Chain :=
  ⟨⟨126361234, 301989888⟩, 25, [], 25⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126361234 301989888 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 55237 (mod 131072): B = 127266706 (mod 301989888), clock 25, endpoint 6047018 + 14348907 z. -/
def route247 : Chain :=
  ⟨⟨127266706, 301989888⟩, 25, [], 25⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127266706 301989888 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 55577 (mod 131072): B = 128050066 (mod 301989888), clock 25, endpoint 2028080 + 4782969 z. -/
def route248 : Chain :=
  ⟨⟨128050066, 301989888⟩, 25, [], 25⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128050066 301989888 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 55714 (mod 131072): B = 128365714 (mod 301989888), clock 25, endpoint 6099239 + 14348907 z. -/
def route249 : Chain :=
  ⟨⟨128365714, 301989888⟩, 25, [], 25⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128365714 301989888 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 55715 (mod 131072): B = 128368018 (mod 301989888), clock 25, endpoint 6099347 + 14348907 z. -/
def route250 : Chain :=
  ⟨⟨128368018, 301989888⟩, 25, [], 25⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128368018 301989888 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 55760 (mod 131072): B = 128471698 (mod 301989888), clock 25, endpoint 2034758 + 4782969 z. -/
def route251 : Chain :=
  ⟨⟨128471698, 301989888⟩, 25, [], 25⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128471698 301989888 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 55843 (mod 131072): B = 128662930 (mod 301989888), clock 25, endpoint 6113360 + 14348907 z. -/
def route252 : Chain :=
  ⟨⟨128662930, 301989888⟩, 25, [], 25⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128662930 301989888 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 56004 (mod 131072): B = 129033874 (mod 301989888), clock 25, endpoint 681221 + 1594323 z. -/
def route253 : Chain :=
  ⟨⟨129033874, 301989888⟩, 25, [], 25⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129033874 301989888 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 56090 (mod 131072): B = 129232018 (mod 301989888), clock 25, endpoint 2046800 + 4782969 z. -/
def route254 : Chain :=
  ⟨⟨129232018, 301989888⟩, 25, [], 25⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129232018 301989888 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 56246 (mod 131072): B = 129591442 (mod 301989888), clock 25, endpoint 6157478 + 14348907 z. -/
def route255 : Chain :=
  ⟨⟨129591442, 301989888⟩, 25, [], 25⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129591442 301989888 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 57034 (mod 131072): B = 131406994 (mod 301989888), clock 25, endpoint 6243743 + 14348907 z. -/
def route256 : Chain :=
  ⟨⟨131406994, 301989888⟩, 25, [], 25⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131406994 301989888 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 57126 (mod 131072): B = 131618962 (mod 301989888), clock 25, endpoint 6253814 + 14348907 z. -/
def route257 : Chain :=
  ⟨⟨131618962, 301989888⟩, 25, [], 25⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131618962 301989888 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 57224 (mod 131072): B = 131844754 (mod 301989888), clock 25, endpoint 6264542 + 14348907 z. -/
def route258 : Chain :=
  ⟨⟨131844754, 301989888⟩, 25, [], 25⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131844754 301989888 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 57336 (mod 131072): B = 132102802 (mod 301989888), clock 25, endpoint 2092268 + 4782969 z. -/
def route259 : Chain :=
  ⟨⟨132102802, 301989888⟩, 25, [], 25⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132102802 301989888 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 57501 (mod 131072): B = 132482962 (mod 301989888), clock 25, endpoint 2098289 + 4782969 z. -/
def route260 : Chain :=
  ⟨⟨132482962, 301989888⟩, 25, [], 25⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132482962 301989888 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 57922 (mod 131072): B = 133452946 (mod 301989888), clock 25, endpoint 2113652 + 4782969 z. -/
def route261 : Chain :=
  ⟨⟨133452946, 301989888⟩, 25, [], 25⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133452946 301989888 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 57960 (mod 131072): B = 133540498 (mod 301989888), clock 25, endpoint 19035344 + 43046721 z. -/
def route262 : Chain :=
  ⟨⟨133540498, 301989888⟩, 25, [], 25⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133540498 301989888 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 58075 (mod 131072): B = 133805458 (mod 301989888), clock 25, endpoint 706412 + 1594323 z. -/
def route263 : Chain :=
  ⟨⟨133805458, 301989888⟩, 25, [], 25⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133805458 301989888 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 58128 (mod 131072): B = 133927570 (mod 301989888), clock 25, endpoint 6363506 + 14348907 z. -/
def route264 : Chain :=
  ⟨⟨133927570, 301989888⟩, 25, [], 25⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133927570 301989888 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 58371 (mod 131072): B = 134487442 (mod 301989888), clock 25, endpoint 6390110 + 14348907 z. -/
def route265 : Chain :=
  ⟨⟨134487442, 301989888⟩, 25, [], 25⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 134487442 301989888 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 58563 (mod 131072): B = 134929810 (mod 301989888), clock 25, endpoint 2137043 + 4782969 z. -/
def route266 : Chain :=
  ⟨⟨134929810, 301989888⟩, 25, [], 25⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 134929810 301989888 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 58661 (mod 131072): B = 135155602 (mod 301989888), clock 25, endpoint 713540 + 1594323 z. -/
def route267 : Chain :=
  ⟨⟨135155602, 301989888⟩, 25, [], 25⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135155602 301989888 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 58710 (mod 131072): B = 135268498 (mod 301989888), clock 25, endpoint 2142407 + 4782969 z. -/
def route268 : Chain :=
  ⟨⟨135268498, 301989888⟩, 25, [], 25⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135268498 301989888 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 58757 (mod 131072): B = 135376786 (mod 301989888), clock 25, endpoint 6432365 + 14348907 z. -/
def route269 : Chain :=
  ⟨⟨135376786, 301989888⟩, 25, [], 25⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135376786 301989888 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 58846 (mod 131072): B = 135581842 (mod 301989888), clock 25, endpoint 19326323 + 43046721 z. -/
def route270 : Chain :=
  ⟨⟨135581842, 301989888⟩, 25, [], 25⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135581842 301989888 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 59314 (mod 131072): B = 136660114 (mod 301989888), clock 25, endpoint 2164448 + 4782969 z. -/
def route271 : Chain :=
  ⟨⟨136660114, 301989888⟩, 25, [], 25⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136660114 301989888 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 59718 (mod 131072): B = 137590930 (mod 301989888), clock 25, endpoint 2179190 + 4782969 z. -/
def route272 : Chain :=
  ⟨⟨137590930, 301989888⟩, 25, [], 25⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137590930 301989888 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 59856 (mod 131072): B = 137908882 (mod 301989888), clock 25, endpoint 6552677 + 14348907 z. -/
def route273 : Chain :=
  ⟨⟨137908882, 301989888⟩, 25, [], 25⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137908882 301989888 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 59993 (mod 131072): B = 138224530 (mod 301989888), clock 25, endpoint 2189225 + 4782969 z. -/
def route274 : Chain :=
  ⟨⟨138224530, 301989888⟩, 25, [], 25⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138224530 301989888 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 60579 (mod 131072): B = 139574674 (mod 301989888), clock 25, endpoint 2210609 + 4782969 z. -/
def route275 : Chain :=
  ⟨⟨139574674, 301989888⟩, 25, [], 25⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139574674 301989888 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 60735 (mod 131072): B = 139934098 (mod 301989888), clock 25, endpoint 6648905 + 14348907 z. -/
def route276 : Chain :=
  ⟨⟨139934098, 301989888⟩, 25, [], 25⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139934098 301989888 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 61030 (mod 131072): B = 140613778 (mod 301989888), clock 25, endpoint 20043593 + 43046721 z. -/
def route277 : Chain :=
  ⟨⟨140613778, 301989888⟩, 25, [], 25⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140613778 301989888 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 61074 (mod 131072): B = 140715154 (mod 301989888), clock 25, endpoint 2228672 + 4782969 z. -/
def route278 : Chain :=
  ⟨⟨140715154, 301989888⟩, 25, [], 25⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140715154 301989888 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 61119 (mod 131072): B = 140818834 (mod 301989888), clock 25, endpoint 6690944 + 14348907 z. -/
def route279 : Chain :=
  ⟨⟨140818834, 301989888⟩, 25, [], 25⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140818834 301989888 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 61274 (mod 131072): B = 141175954 (mod 301989888), clock 25, endpoint 60371183 + 129140163 z. -/
def route280 : Chain :=
  ⟨⟨141175954, 301989888⟩, 25, [], 25⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141175954 301989888 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 61826 (mod 131072): B = 142447762 (mod 301989888), clock 25, endpoint 20305019 + 43046721 z. -/
def route281 : Chain :=
  ⟨⟨142447762, 301989888⟩, 25, [], 25⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142447762 301989888 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 61862 (mod 131072): B = 142530706 (mod 301989888), clock 25, endpoint 2257427 + 4782969 z. -/
def route282 : Chain :=
  ⟨⟨142530706, 301989888⟩, 25, [], 25⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142530706 301989888 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 61971 (mod 131072): B = 142781842 (mod 301989888), clock 25, endpoint 2261405 + 4782969 z. -/
def route283 : Chain :=
  ⟨⟨142781842, 301989888⟩, 25, [], 25⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142781842 301989888 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 62275 (mod 131072): B = 143482258 (mod 301989888), clock 25, endpoint 6817493 + 14348907 z. -/
def route284 : Chain :=
  ⟨⟨143482258, 301989888⟩, 25, [], 25⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143482258 301989888 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 62399 (mod 131072): B = 143767954 (mod 301989888), clock 25, endpoint 759008 + 1594323 z. -/
def route285 : Chain :=
  ⟨⟨143767954, 301989888⟩, 25, [], 25⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143767954 301989888 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 62485 (mod 131072): B = 143966098 (mod 301989888), clock 25, endpoint 2280161 + 4782969 z. -/
def route286 : Chain :=
  ⟨⟨143966098, 301989888⟩, 25, [], 25⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143966098 301989888 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 62538 (mod 131072): B = 144088210 (mod 301989888), clock 25, endpoint 6846284 + 14348907 z. -/
def route287 : Chain :=
  ⟨⟨144088210, 301989888⟩, 25, [], 25⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144088210 301989888 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 62650 (mod 131072): B = 144346258 (mod 301989888), clock 25, endpoint 2286182 + 4782969 z. -/
def route288 : Chain :=
  ⟨⟨144346258, 301989888⟩, 25, [], 25⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144346258 301989888 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 62806 (mod 131072): B = 144705682 (mod 301989888), clock 25, endpoint 6875624 + 14348907 z. -/
def route289 : Chain :=
  ⟨⟨144705682, 301989888⟩, 25, [], 25⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144705682 301989888 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 63442 (mod 131072): B = 146171026 (mod 301989888), clock 25, endpoint 6945248 + 14348907 z. -/
def route290 : Chain :=
  ⟨⟨146171026, 301989888⟩, 25, [], 25⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146171026 301989888 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 63998 (mod 131072): B = 147452050 (mod 301989888), clock 25, endpoint 63055037 + 129140163 z. -/
def route291 : Chain :=
  ⟨⟨147452050, 301989888⟩, 25, [], 25⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147452050 301989888 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 64024 (mod 131072): B = 147511954 (mod 301989888), clock 25, endpoint 2336321 + 4782969 z. -/
def route292 : Chain :=
  ⟨⟨147511954, 301989888⟩, 25, [], 25⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147511954 301989888 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 64355 (mod 131072): B = 148274578 (mod 301989888), clock 25, endpoint 21135593 + 43046721 z. -/
def route293 : Chain :=
  ⟨⟨148274578, 301989888⟩, 25, [], 25⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148274578 301989888 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 64483 (mod 131072): B = 148569490 (mod 301989888), clock 25, endpoint 21177632 + 43046721 z. -/
def route294 : Chain :=
  ⟨⟨148569490, 301989888⟩, 25, [], 25⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148569490 301989888 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 64853 (mod 131072): B = 149421970 (mod 301989888), clock 25, endpoint 7099715 + 14348907 z. -/
def route295 : Chain :=
  ⟨⟨149421970, 301989888⟩, 25, [], 25⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149421970 301989888 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 65118 (mod 131072): B = 150032530 (mod 301989888), clock 25, endpoint 64158527 + 129140163 z. -/
def route296 : Chain :=
  ⟨⟨150032530, 301989888⟩, 25, [], 25⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150032530 301989888 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 65170 (mod 131072): B = 150152338 (mod 301989888), clock 25, endpoint 7134419 + 14348907 z. -/
def route297 : Chain :=
  ⟨⟨150152338, 301989888⟩, 25, [], 25⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150152338 301989888 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 65830 (mod 131072): B = 151672978 (mod 301989888), clock 25, endpoint 7206671 + 14348907 z. -/
def route298 : Chain :=
  ⟨⟨151672978, 301989888⟩, 25, [], 25⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151672978 301989888 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 66581 (mod 131072): B = 153403282 (mod 301989888), clock 25, endpoint 7288886 + 14348907 z. -/
def route299 : Chain :=
  ⟨⟨153403282, 301989888⟩, 25, [], 25⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 153403282 301989888 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 66608 (mod 131072): B = 153465490 (mod 301989888), clock 25, endpoint 2430614 + 4782969 z. -/
def route300 : Chain :=
  ⟨⟨153465490, 301989888⟩, 25, [], 25⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 153465490 301989888 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 66960 (mod 131072): B = 154276498 (mod 301989888), clock 25, endpoint 7330376 + 14348907 z. -/
def route301 : Chain :=
  ⟨⟨154276498, 301989888⟩, 25, [], 25⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 154276498 301989888 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 67070 (mod 131072): B = 154529938 (mod 301989888), clock 25, endpoint 7342418 + 14348907 z. -/
def route302 : Chain :=
  ⟨⟨154529938, 301989888⟩, 25, [], 25⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 154529938 301989888 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 67176 (mod 131072): B = 154774162 (mod 301989888), clock 25, endpoint 2451341 + 4782969 z. -/
def route303 : Chain :=
  ⟨⟨154774162, 301989888⟩, 25, [], 25⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 154774162 301989888 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 67278 (mod 131072): B = 155009170 (mod 301989888), clock 25, endpoint 66286694 + 129140163 z. -/
def route304 : Chain :=
  ⟨⟨155009170, 301989888⟩, 25, [], 25⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 155009170 301989888 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 67780 (mod 131072): B = 156165778 (mod 301989888), clock 25, endpoint 2473382 + 4782969 z. -/
def route305 : Chain :=
  ⟨⟨156165778, 301989888⟩, 25, [], 25⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 156165778 301989888 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 68120 (mod 131072): B = 156949138 (mod 301989888), clock 25, endpoint 7457366 + 14348907 z. -/
def route306 : Chain :=
  ⟨⟨156949138, 301989888⟩, 25, [], 25⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 156949138 301989888 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 68292 (mod 131072): B = 157345426 (mod 301989888), clock 25, endpoint 2492066 + 4782969 z. -/
def route307 : Chain :=
  ⟨⟨157345426, 301989888⟩, 25, [], 25⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 157345426 301989888 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 68514 (mod 131072): B = 157856914 (mod 301989888), clock 25, endpoint 22501496 + 43046721 z. -/
def route308 : Chain :=
  ⟨⟨157856914, 301989888⟩, 25, [], 25⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 157856914 301989888 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 68646 (mod 131072): B = 158161042 (mod 301989888), clock 25, endpoint 7514948 + 14348907 z. -/
def route309 : Chain :=
  ⟨⟨158161042, 301989888⟩, 25, [], 25⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 158161042 301989888 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 68703 (mod 131072): B = 158292370 (mod 301989888), clock 25, endpoint 835688 + 1594323 z. -/
def route310 : Chain :=
  ⟨⟨158292370, 301989888⟩, 25, [], 25⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 158292370 301989888 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 69000 (mod 131072): B = 158976658 (mod 301989888), clock 25, endpoint 7553702 + 14348907 z. -/
def route311 : Chain :=
  ⟨⟨158976658, 301989888⟩, 25, [], 25⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 158976658 301989888 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 69154 (mod 131072): B = 159331474 (mod 301989888), clock 25, endpoint 2523521 + 4782969 z. -/
def route312 : Chain :=
  ⟨⟨159331474, 301989888⟩, 25, [], 25⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 159331474 301989888 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 70235 (mod 131072): B = 161822098 (mod 301989888), clock 25, endpoint 2562968 + 4782969 z. -/
def route313 : Chain :=
  ⟨⟨161822098, 301989888⟩, 25, [], 25⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 161822098 301989888 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 70291 (mod 131072): B = 161951122 (mod 301989888), clock 25, endpoint 2565011 + 4782969 z. -/
def route314 : Chain :=
  ⟨⟨161951122, 301989888⟩, 25, [], 25⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 161951122 301989888 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 70350 (mod 131072): B = 162087058 (mod 301989888), clock 25, endpoint 7701491 + 14348907 z. -/
def route315 : Chain :=
  ⟨⟨162087058, 301989888⟩, 25, [], 25⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 162087058 301989888 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 70370 (mod 131072): B = 162133138 (mod 301989888), clock 25, endpoint 855965 + 1594323 z. -/
def route316 : Chain :=
  ⟨⟨162133138, 301989888⟩, 25, [], 25⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 162133138 301989888 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 70914 (mod 131072): B = 163386514 (mod 301989888), clock 25, endpoint 2587745 + 4782969 z. -/
def route317 : Chain :=
  ⟨⟨163386514, 301989888⟩, 25, [], 25⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 163386514 301989888 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 70949 (mod 131072): B = 163467154 (mod 301989888), clock 25, endpoint 2589023 + 4782969 z. -/
def route318 : Chain :=
  ⟨⟨163467154, 301989888⟩, 25, [], 25⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 163467154 301989888 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 71042 (mod 131072): B = 163681426 (mod 301989888), clock 25, endpoint 2592416 + 4782969 z. -/
def route319 : Chain :=
  ⟨⟨163681426, 301989888⟩, 25, [], 25⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 163681426 301989888 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 71144 (mod 131072): B = 163916434 (mod 301989888), clock 25, endpoint 7788413 + 14348907 z. -/
def route320 : Chain :=
  ⟨⟨163916434, 301989888⟩, 25, [], 25⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 163916434 301989888 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 71171 (mod 131072): B = 163978642 (mod 301989888), clock 25, endpoint 23374109 + 43046721 z. -/
def route321 : Chain :=
  ⟨⟨163978642, 301989888⟩, 25, [], 25⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 163978642 301989888 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 71225 (mod 131072): B = 164103058 (mod 301989888), clock 25, endpoint 2599094 + 4782969 z. -/
def route322 : Chain :=
  ⟨⟨164103058, 301989888⟩, 25, [], 25⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 164103058 301989888 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 71248 (mod 131072): B = 164156050 (mod 301989888), clock 25, endpoint 7799798 + 14348907 z. -/
def route323 : Chain :=
  ⟨⟨164156050, 301989888⟩, 25, [], 25⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 164156050 301989888 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 71474 (mod 131072): B = 164676754 (mod 301989888), clock 25, endpoint 70420853 + 129140163 z. -/
def route324 : Chain :=
  ⟨⟨164676754, 301989888⟩, 25, [], 25⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 164676754 301989888 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 71811 (mod 131072): B = 165453202 (mod 301989888), clock 25, endpoint 2620478 + 4782969 z. -/
def route325 : Chain :=
  ⟨⟨165453202, 301989888⟩, 25, [], 25⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 165453202 301989888 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 71830 (mod 131072): B = 165496978 (mod 301989888), clock 25, endpoint 2621171 + 4782969 z. -/
def route326 : Chain :=
  ⟨⟨165496978, 301989888⟩, 25, [], 25⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 165496978 301989888 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 71922 (mod 131072): B = 165708946 (mod 301989888), clock 25, endpoint 2624528 + 4782969 z. -/
def route327 : Chain :=
  ⟨⟨165708946, 301989888⟩, 25, [], 25⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 165708946 301989888 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 71950 (mod 131072): B = 165773458 (mod 301989888), clock 25, endpoint 7876649 + 14348907 z. -/
def route328 : Chain :=
  ⟨⟨165773458, 301989888⟩, 25, [], 25⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 165773458 301989888 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 72306 (mod 131072): B = 166593682 (mod 301989888), clock 25, endpoint 2638541 + 4782969 z. -/
def route329 : Chain :=
  ⟨⟨166593682, 301989888⟩, 25, [], 25⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 166593682 301989888 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 73168 (mod 131072): B = 168579730 (mod 301989888), clock 25, endpoint 2669996 + 4782969 z. -/
def route330 : Chain :=
  ⟨⟨168579730, 301989888⟩, 25, [], 25⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 168579730 301989888 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 73394 (mod 131072): B = 169100434 (mod 301989888), clock 25, endpoint 892748 + 1594323 z. -/
def route331 : Chain :=
  ⟨⟨169100434, 301989888⟩, 25, [], 25⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 169100434 301989888 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 73626 (mod 131072): B = 169634962 (mod 301989888), clock 25, endpoint 2686709 + 4782969 z. -/
def route332 : Chain :=
  ⟨⟨169634962, 301989888⟩, 25, [], 25⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 169634962 301989888 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 73699 (mod 131072): B = 169803154 (mod 301989888), clock 25, endpoint 2689373 + 4782969 z. -/
def route333 : Chain :=
  ⟨⟨169803154, 301989888⟩, 25, [], 25⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 169803154 301989888 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 74175 (mod 131072): B = 170899858 (mod 301989888), clock 25, endpoint 2706743 + 4782969 z. -/
def route334 : Chain :=
  ⟨⟨170899858, 301989888⟩, 25, [], 25⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 170899858 301989888 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 74314 (mod 131072): B = 171220114 (mod 301989888), clock 25, endpoint 8135444 + 14348907 z. -/
def route335 : Chain :=
  ⟨⟨171220114, 301989888⟩, 25, [], 25⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 171220114 301989888 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 74606 (mod 131072): B = 171892882 (mod 301989888), clock 25, endpoint 8167412 + 14348907 z. -/
def route336 : Chain :=
  ⟨⟨171892882, 301989888⟩, 25, [], 25⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 171892882 301989888 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 74687 (mod 131072): B = 172079506 (mod 301989888), clock 25, endpoint 2725427 + 4782969 z. -/
def route337 : Chain :=
  ⟨⟨172079506, 301989888⟩, 25, [], 25⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 172079506 301989888 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 74798 (mod 131072): B = 172335250 (mod 301989888), clock 25, endpoint 2729477 + 4782969 z. -/
def route338 : Chain :=
  ⟨⟨172335250, 301989888⟩, 25, [], 25⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 172335250 301989888 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 74846 (mod 131072): B = 172445842 (mod 301989888), clock 25, endpoint 73743149 + 129140163 z. -/
def route339 : Chain :=
  ⟨⟨172445842, 301989888⟩, 25, [], 25⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 172445842 301989888 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 74872 (mod 131072): B = 172505746 (mod 301989888), clock 25, endpoint 2732177 + 4782969 z. -/
def route340 : Chain :=
  ⟨⟨172505746, 301989888⟩, 25, [], 25⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 172505746 301989888 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 74963 (mod 131072): B = 172715410 (mod 301989888), clock 25, endpoint 2735498 + 4782969 z. -/
def route341 : Chain :=
  ⟨⟨172715410, 301989888⟩, 25, [], 25⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 172715410 301989888 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 75138 (mod 131072): B = 173118610 (mod 301989888), clock 25, endpoint 8225651 + 14348907 z. -/
def route342 : Chain :=
  ⟨⟨173118610, 301989888⟩, 25, [], 25⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 173118610 301989888 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 75206 (mod 131072): B = 173275282 (mod 301989888), clock 25, endpoint 8233094 + 14348907 z. -/
def route343 : Chain :=
  ⟨⟨173275282, 301989888⟩, 25, [], 25⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 173275282 301989888 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 75926 (mod 131072): B = 174934162 (mod 301989888), clock 25, endpoint 8311916 + 14348907 z. -/
def route344 : Chain :=
  ⟨⟨174934162, 301989888⟩, 25, [], 25⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 174934162 301989888 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 76182 (mod 131072): B = 175523986 (mod 301989888), clock 25, endpoint 8339942 + 14348907 z. -/
def route345 : Chain :=
  ⟨⟨175523986, 301989888⟩, 25, [], 25⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 175523986 301989888 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 76458 (mod 131072): B = 176159890 (mod 301989888), clock 25, endpoint 8370155 + 14348907 z. -/
def route346 : Chain :=
  ⟨⟨176159890, 301989888⟩, 25, [], 25⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 176159890 301989888 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 76504 (mod 131072): B = 176265874 (mod 301989888), clock 25, endpoint 25125572 + 43046721 z. -/
def route347 : Chain :=
  ⟨⟨176265874, 301989888⟩, 25, [], 25⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 176265874 301989888 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 76678 (mod 131072): B = 176666770 (mod 301989888), clock 25, endpoint 8394239 + 14348907 z. -/
def route348 : Chain :=
  ⟨⟨176666770, 301989888⟩, 25, [], 25⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 176666770 301989888 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 76806 (mod 131072): B = 176961682 (mod 301989888), clock 25, endpoint 8408252 + 14348907 z. -/
def route349 : Chain :=
  ⟨⟨176961682, 301989888⟩, 25, [], 25⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 176961682 301989888 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 76930 (mod 131072): B = 177247378 (mod 301989888), clock 25, endpoint 935759 + 1594323 z. -/
def route350 : Chain :=
  ⟨⟨177247378, 301989888⟩, 25, [], 25⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 177247378 301989888 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 77144 (mod 131072): B = 177740434 (mod 301989888), clock 25, endpoint 2815085 + 4782969 z. -/
def route351 : Chain :=
  ⟨⟨177740434, 301989888⟩, 25, [], 25⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 177740434 301989888 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 77594 (mod 131072): B = 178777234 (mod 301989888), clock 25, endpoint 8494517 + 14348907 z. -/
def route352 : Chain :=
  ⟨⟨178777234, 301989888⟩, 25, [], 25⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 178777234 301989888 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 77768 (mod 131072): B = 179178130 (mod 301989888), clock 25, endpoint 25540697 + 43046721 z. -/
def route353 : Chain :=
  ⟨⟨179178130, 301989888⟩, 25, [], 25⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 179178130 301989888 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 77795 (mod 131072): B = 179240338 (mod 301989888), clock 25, endpoint 8516522 + 14348907 z. -/
def route354 : Chain :=
  ⟨⟨179240338, 301989888⟩, 25, [], 25⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 179240338 301989888 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 77913 (mod 131072): B = 179512210 (mod 301989888), clock 25, endpoint 2843147 + 4782969 z. -/
def route355 : Chain :=
  ⟨⟨179512210, 301989888⟩, 25, [], 25⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 179512210 301989888 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 78207 (mod 131072): B = 180189586 (mod 301989888), clock 25, endpoint 2853875 + 4782969 z. -/
def route356 : Chain :=
  ⟨⟨180189586, 301989888⟩, 25, [], 25⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 180189586 301989888 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 78482 (mod 131072): B = 180823186 (mod 301989888), clock 25, endpoint 2863910 + 4782969 z. -/
def route357 : Chain :=
  ⟨⟨180823186, 301989888⟩, 25, [], 25⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 180823186 301989888 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 78694 (mod 131072): B = 181311634 (mod 301989888), clock 25, endpoint 77534435 + 129140163 z. -/
def route358 : Chain :=
  ⟨⟨181311634, 301989888⟩, 25, [], 25⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 181311634 301989888 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 78840 (mod 131072): B = 181648018 (mod 301989888), clock 25, endpoint 8630921 + 14348907 z. -/
def route359 : Chain :=
  ⟨⟨181648018, 301989888⟩, 25, [], 25⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 181648018 301989888 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 78885 (mod 131072): B = 181751698 (mod 301989888), clock 25, endpoint 2878616 + 4782969 z. -/
def route360 : Chain :=
  ⟨⟨181751698, 301989888⟩, 25, [], 25⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 181751698 301989888 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 79359 (mod 131072): B = 182843794 (mod 301989888), clock 25, endpoint 8687738 + 14348907 z. -/
def route361 : Chain :=
  ⟨⟨182843794, 301989888⟩, 25, [], 25⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 182843794 301989888 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 79587 (mod 131072): B = 183369106 (mod 301989888), clock 25, endpoint 968078 + 1594323 z. -/
def route362 : Chain :=
  ⟨⟨183369106, 301989888⟩, 25, [], 25⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 183369106 301989888 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 79622 (mod 131072): B = 183449746 (mod 301989888), clock 25, endpoint 8716529 + 14348907 z. -/
def route363 : Chain :=
  ⟨⟨183449746, 301989888⟩, 25, [], 25⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 183449746 301989888 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 79893 (mod 131072): B = 184074130 (mod 301989888), clock 25, endpoint 2915399 + 4782969 z. -/
def route364 : Chain :=
  ⟨⟨184074130, 301989888⟩, 25, [], 25⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 184074130 301989888 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 80186 (mod 131072): B = 184749202 (mod 301989888), clock 25, endpoint 2926091 + 4782969 z. -/
def route365 : Chain :=
  ⟨⟨184749202, 301989888⟩, 25, [], 25⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 184749202 301989888 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 80754 (mod 131072): B = 186057874 (mod 301989888), clock 25, endpoint 2946818 + 4782969 z. -/
def route366 : Chain :=
  ⟨⟨186057874, 301989888⟩, 25, [], 25⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 186057874 301989888 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 81240 (mod 131072): B = 187177618 (mod 301989888), clock 25, endpoint 8893658 + 14348907 z. -/
def route367 : Chain :=
  ⟨⟨187177618, 301989888⟩, 25, [], 25⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 187177618 301989888 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 81496 (mod 131072): B = 187767442 (mod 301989888), clock 25, endpoint 8921684 + 14348907 z. -/
def route368 : Chain :=
  ⟨⟨187767442, 301989888⟩, 25, [], 25⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 187767442 301989888 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 81498 (mod 131072): B = 187772050 (mod 301989888), clock 25, endpoint 26765702 + 43046721 z. -/
def route369 : Chain :=
  ⟨⟨187772050, 301989888⟩, 25, [], 25⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 187772050 301989888 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 81766 (mod 131072): B = 188389522 (mod 301989888), clock 25, endpoint 8951240 + 14348907 z. -/
def route370 : Chain :=
  ⟨⟨188389522, 301989888⟩, 25, [], 25⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 188389522 301989888 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 82146 (mod 131072): B = 189265042 (mod 301989888), clock 25, endpoint 2997614 + 4782969 z. -/
def route371 : Chain :=
  ⟨⟨189265042, 301989888⟩, 25, [], 25⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 189265042 301989888 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 82166 (mod 131072): B = 189311122 (mod 301989888), clock 25, endpoint 26985089 + 43046721 z. -/
def route372 : Chain :=
  ⟨⟨189311122, 301989888⟩, 25, [], 25⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 189311122 301989888 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 82658 (mod 131072): B = 190444690 (mod 301989888), clock 25, endpoint 3016298 + 4782969 z. -/
def route373 : Chain :=
  ⟨⟨190444690, 301989888⟩, 25, [], 25⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 190444690 301989888 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 82902 (mod 131072): B = 191006866 (mod 301989888), clock 25, endpoint 9075602 + 14348907 z. -/
def route374 : Chain :=
  ⟨⟨191006866, 301989888⟩, 25, [], 25⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 191006866 301989888 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 83062 (mod 131072): B = 191375506 (mod 301989888), clock 25, endpoint 3031040 + 4782969 z. -/
def route375 : Chain :=
  ⟨⟨191375506, 301989888⟩, 25, [], 25⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 191375506 301989888 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 83362 (mod 131072): B = 192066706 (mod 301989888), clock 25, endpoint 1013996 + 1594323 z. -/
def route376 : Chain :=
  ⟨⟨192066706, 301989888⟩, 25, [], 25⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 192066706 301989888 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 83366 (mod 131072): B = 192075922 (mod 301989888), clock 25, endpoint 9126398 + 14348907 z. -/
def route377 : Chain :=
  ⟨⟨192075922, 301989888⟩, 25, [], 25⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 192075922 301989888 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 83411 (mod 131072): B = 192179602 (mod 301989888), clock 25, endpoint 3043775 + 4782969 z. -/
def route378 : Chain :=
  ⟨⟨192179602, 301989888⟩, 25, [], 25⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 192179602 301989888 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 83523 (mod 131072): B = 192437650 (mod 301989888), clock 25, endpoint 9143585 + 14348907 z. -/
def route379 : Chain :=
  ⟨⟨192437650, 301989888⟩, 25, [], 25⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 192437650 301989888 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 84154 (mod 131072): B = 193891474 (mod 301989888), clock 25, endpoint 9212663 + 14348907 z. -/
def route380 : Chain :=
  ⟨⟨193891474, 301989888⟩, 25, [], 25⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193891474 301989888 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 84315 (mod 131072): B = 194262418 (mod 301989888), clock 25, endpoint 1025588 + 1594323 z. -/
def route381 : Chain :=
  ⟨⟨194262418, 301989888⟩, 25, [], 25⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 194262418 301989888 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 84850 (mod 131072): B = 195495058 (mod 301989888), clock 25, endpoint 9288857 + 14348907 z. -/
def route382 : Chain :=
  ⟨⟨195495058, 301989888⟩, 25, [], 25⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 195495058 301989888 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 84881 (mod 131072): B = 195566482 (mod 301989888), clock 25, endpoint 1032473 + 1594323 z. -/
def route383 : Chain :=
  ⟨⟨195566482, 301989888⟩, 25, [], 25⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 195566482 301989888 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 85426 (mod 131072): B = 196822162 (mod 301989888), clock 25, endpoint 3117305 + 4782969 z. -/
def route384 : Chain :=
  ⟨⟨196822162, 301989888⟩, 25, [], 25⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 196822162 301989888 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 86019 (mod 131072): B = 198188434 (mod 301989888), clock 25, endpoint 1046315 + 1594323 z. -/
def route385 : Chain :=
  ⟨⟨198188434, 301989888⟩, 25, [], 25⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 198188434 301989888 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 86298 (mod 131072): B = 198831250 (mod 301989888), clock 25, endpoint 9447374 + 14348907 z. -/
def route386 : Chain :=
  ⟨⟨198831250, 301989888⟩, 25, [], 25⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 198831250 301989888 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 86856 (mod 131072): B = 200116882 (mod 301989888), clock 25, endpoint 3169487 + 4782969 z. -/
def route387 : Chain :=
  ⟨⟨200116882, 301989888⟩, 25, [], 25⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 200116882 301989888 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 86984 (mod 131072): B = 200411794 (mod 301989888), clock 25, endpoint 3174158 + 4782969 z. -/
def route388 : Chain :=
  ⟨⟨200411794, 301989888⟩, 25, [], 25⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 200411794 301989888 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 87406 (mod 131072): B = 201384082 (mod 301989888), clock 25, endpoint 28706015 + 43046721 z. -/
def route389 : Chain :=
  ⟨⟨201384082, 301989888⟩, 25, [], 25⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 201384082 301989888 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 87480 (mod 131072): B = 201554578 (mod 301989888), clock 25, endpoint 28730315 + 43046721 z. -/
def route390 : Chain :=
  ⟨⟨201554578, 301989888⟩, 25, [], 25⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 201554578 301989888 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 87544 (mod 131072): B = 201702034 (mod 301989888), clock 25, endpoint 9583778 + 14348907 z. -/
def route391 : Chain :=
  ⟨⟨201702034, 301989888⟩, 25, [], 25⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 201702034 301989888 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 87686 (mod 131072): B = 202029202 (mod 301989888), clock 25, endpoint 28797968 + 43046721 z. -/
def route392 : Chain :=
  ⟨⟨202029202, 301989888⟩, 25, [], 25⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 202029202 301989888 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 87955 (mod 131072): B = 202648978 (mod 301989888), clock 25, endpoint 3209591 + 4782969 z. -/
def route393 : Chain :=
  ⟨⟨202648978, 301989888⟩, 25, [], 25⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 202648978 301989888 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 88083 (mod 131072): B = 202943890 (mod 301989888), clock 25, endpoint 3214262 + 4782969 z. -/
def route394 : Chain :=
  ⟨⟨202943890, 301989888⟩, 25, [], 25⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 202943890 301989888 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 88216 (mod 131072): B = 203250322 (mod 301989888), clock 25, endpoint 9657344 + 14348907 z. -/
def route395 : Chain :=
  ⟨⟨203250322, 301989888⟩, 25, [], 25⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 203250322 301989888 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 88376 (mod 131072): B = 203618962 (mod 301989888), clock 25, endpoint 3224954 + 4782969 z. -/
def route396 : Chain :=
  ⟨⟨203618962, 301989888⟩, 25, [], 25⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 203618962 301989888 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 88680 (mod 131072): B = 204319378 (mod 301989888), clock 25, endpoint 9708140 + 14348907 z. -/
def route397 : Chain :=
  ⟨⟨204319378, 301989888⟩, 25, [], 25⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 204319378 301989888 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 88767 (mod 131072): B = 204519826 (mod 301989888), clock 25, endpoint 1079741 + 1594323 z. -/
def route398 : Chain :=
  ⟨⟨204519826, 301989888⟩, 25, [], 25⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 204519826 301989888 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 88834 (mod 131072): B = 204674194 (mod 301989888), clock 25, endpoint 3241667 + 4782969 z. -/
def route399 : Chain :=
  ⟨⟨204674194, 301989888⟩, 25, [], 25⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 204674194 301989888 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 89065 (mod 131072): B = 205206418 (mod 301989888), clock 25, endpoint 9750287 + 14348907 z. -/
def route400 : Chain :=
  ⟨⟨205206418, 301989888⟩, 25, [], 25⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205206418 301989888 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 89114 (mod 131072): B = 205319314 (mod 301989888), clock 25, endpoint 9755651 + 14348907 z. -/
def route401 : Chain :=
  ⟨⟨205319314, 301989888⟩, 25, [], 25⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205319314 301989888 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 89238 (mod 131072): B = 205605010 (mod 301989888), clock 25, endpoint 3256409 + 4782969 z. -/
def route402 : Chain :=
  ⟨⟨205605010, 301989888⟩, 25, [], 25⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205605010 301989888 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 89682 (mod 131072): B = 206627986 (mod 301989888), clock 25, endpoint 9817832 + 14348907 z. -/
def route403 : Chain :=
  ⟨⟨206627986, 301989888⟩, 25, [], 25⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 206627986 301989888 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 90256 (mod 131072): B = 207950482 (mod 301989888), clock 25, endpoint 9880670 + 14348907 z. -/
def route404 : Chain :=
  ⟨⟨207950482, 301989888⟩, 25, [], 25⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 207950482 301989888 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 90360 (mod 131072): B = 208190098 (mod 301989888), clock 25, endpoint 9892055 + 14348907 z. -/
def route405 : Chain :=
  ⟨⟨208190098, 301989888⟩, 25, [], 25⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 208190098 301989888 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 90417 (mod 131072): B = 208321426 (mod 301989888), clock 25, endpoint 1099811 + 1594323 z. -/
def route406 : Chain :=
  ⟨⟨208321426, 301989888⟩, 25, [], 25⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 208321426 301989888 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 90470 (mod 131072): B = 208443538 (mod 301989888), clock 25, endpoint 9904097 + 14348907 z. -/
def route407 : Chain :=
  ⟨⟨208443538, 301989888⟩, 25, [], 25⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 208443538 301989888 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 90609 (mod 131072): B = 208763794 (mod 301989888), clock 25, endpoint 3306440 + 4782969 z. -/
def route408 : Chain :=
  ⟨⟨208763794, 301989888⟩, 25, [], 25⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 208763794 301989888 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 90787 (mod 131072): B = 209173906 (mod 301989888), clock 25, endpoint 9938801 + 14348907 z. -/
def route409 : Chain :=
  ⟨⟨209173906, 301989888⟩, 25, [], 25⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 209173906 301989888 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 90814 (mod 131072): B = 209236114 (mod 301989888), clock 25, endpoint 3313919 + 4782969 z. -/
def route410 : Chain :=
  ⟨⟨209236114, 301989888⟩, 25, [], 25⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 209236114 301989888 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 90928 (mod 131072): B = 209498770 (mod 301989888), clock 25, endpoint 9954236 + 14348907 z. -/
def route411 : Chain :=
  ⟨⟨209498770, 301989888⟩, 25, [], 25⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 209498770 301989888 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 91078 (mod 131072): B = 209844370 (mod 301989888), clock 25, endpoint 29911970 + 43046721 z. -/
def route412 : Chain :=
  ⟨⟨209844370, 301989888⟩, 25, [], 25⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 209844370 301989888 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 91080 (mod 131072): B = 209848978 (mod 301989888), clock 25, endpoint 9970877 + 14348907 z. -/
def route413 : Chain :=
  ⟨⟨209848978, 301989888⟩, 25, [], 25⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 209848978 301989888 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 91198 (mod 131072): B = 210120850 (mod 301989888), clock 25, endpoint 3327932 + 4782969 z. -/
def route414 : Chain :=
  ⟨⟨210120850, 301989888⟩, 25, [], 25⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 210120850 301989888 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 91382 (mod 131072): B = 210544786 (mod 301989888), clock 25, endpoint 3334646 + 4782969 z. -/
def route415 : Chain :=
  ⟨⟨210544786, 301989888⟩, 25, [], 25⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 210544786 301989888 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 91795 (mod 131072): B = 211496338 (mod 301989888), clock 25, endpoint 10049150 + 14348907 z. -/
def route416 : Chain :=
  ⟨⟨211496338, 301989888⟩, 25, [], 25⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 211496338 301989888 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 92446 (mod 131072): B = 212996242 (mod 301989888), clock 25, endpoint 30361250 + 43046721 z. -/
def route417 : Chain :=
  ⟨⟨212996242, 301989888⟩, 25, [], 25⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 212996242 301989888 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 92794 (mod 131072): B = 213798034 (mod 301989888), clock 25, endpoint 30475541 + 43046721 z. -/
def route418 : Chain :=
  ⟨⟨213798034, 301989888⟩, 25, [], 25⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 213798034 301989888 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 92858 (mod 131072): B = 213945490 (mod 301989888), clock 25, endpoint 10165520 + 14348907 z. -/
def route419 : Chain :=
  ⟨⟨213945490, 301989888⟩, 25, [], 25⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 213945490 301989888 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 92872 (mod 131072): B = 213977746 (mod 301989888), clock 25, endpoint 1129673 + 1594323 z. -/
def route420 : Chain :=
  ⟨⟨213977746, 301989888⟩, 25, [], 25⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 213977746 301989888 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 93361 (mod 131072): B = 215104402 (mod 301989888), clock 25, endpoint 3406862 + 4782969 z. -/
def route421 : Chain :=
  ⟨⟨215104402, 301989888⟩, 25, [], 25⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 215104402 301989888 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 93690 (mod 131072): B = 215862418 (mod 301989888), clock 25, endpoint 3418868 + 4782969 z. -/
def route422 : Chain :=
  ⟨⟨215862418, 301989888⟩, 25, [], 25⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 215862418 301989888 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 94480 (mod 131072): B = 217682578 (mod 301989888), clock 25, endpoint 31029257 + 43046721 z. -/
def route423 : Chain :=
  ⟨⟨217682578, 301989888⟩, 25, [], 25⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 217682578 301989888 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 94552 (mod 131072): B = 217848466 (mod 301989888), clock 25, endpoint 3450323 + 4782969 z. -/
def route424 : Chain :=
  ⟨⟨217848466, 301989888⟩, 25, [], 25⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 217848466 301989888 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 95075 (mod 131072): B = 219053458 (mod 301989888), clock 25, endpoint 10408223 + 14348907 z. -/
def route425 : Chain :=
  ⟨⟨219053458, 301989888⟩, 25, [], 25⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 219053458 301989888 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 95120 (mod 131072): B = 219157138 (mod 301989888), clock 25, endpoint 3471050 + 4782969 z. -/
def route426 : Chain :=
  ⟨⟨219157138, 301989888⟩, 25, [], 25⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 219157138 301989888 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 95266 (mod 131072): B = 219493522 (mod 301989888), clock 25, endpoint 3476378 + 4782969 z. -/
def route427 : Chain :=
  ⟨⟨219493522, 301989888⟩, 25, [], 25⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 219493522 301989888 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 95494 (mod 131072): B = 220018834 (mod 301989888), clock 25, endpoint 31362275 + 43046721 z. -/
def route428 : Chain :=
  ⟨⟨220018834, 301989888⟩, 25, [], 25⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 220018834 301989888 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 95674 (mod 131072): B = 220433554 (mod 301989888), clock 25, endpoint 10473797 + 14348907 z. -/
def route429 : Chain :=
  ⟨⟨220433554, 301989888⟩, 25, [], 25⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 220433554 301989888 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 96054 (mod 131072): B = 221309074 (mod 301989888), clock 25, endpoint 3505133 + 4782969 z. -/
def route430 : Chain :=
  ⟨⟨221309074, 301989888⟩, 25, [], 25⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 221309074 301989888 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 96242 (mod 131072): B = 221742226 (mod 301989888), clock 25, endpoint 10535978 + 14348907 z. -/
def route431 : Chain :=
  ⟨⟨221742226, 301989888⟩, 25, [], 25⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 221742226 301989888 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 96531 (mod 131072): B = 222408082 (mod 301989888), clock 25, endpoint 3522539 + 4782969 z. -/
def route432 : Chain :=
  ⟨⟨222408082, 301989888⟩, 25, [], 25⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 222408082 301989888 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 96696 (mod 131072): B = 222788242 (mod 301989888), clock 25, endpoint 3528560 + 4782969 z. -/
def route433 : Chain :=
  ⟨⟨222788242, 301989888⟩, 25, [], 25⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 222788242 301989888 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 96730 (mod 131072): B = 222866578 (mod 301989888), clock 25, endpoint 31768202 + 43046721 z. -/
def route434 : Chain :=
  ⟨⟨222866578, 301989888⟩, 25, [], 25⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 222866578 301989888 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 96816 (mod 131072): B = 223064722 (mod 301989888), clock 25, endpoint 10598816 + 14348907 z. -/
def route435 : Chain :=
  ⟨⟨223064722, 301989888⟩, 25, [], 25⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 223064722 301989888 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 97638 (mod 131072): B = 224958610 (mod 301989888), clock 25, endpoint 32066408 + 43046721 z. -/
def route436 : Chain :=
  ⟨⟨224958610, 301989888⟩, 25, [], 25⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 224958610 301989888 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 97923 (mod 131072): B = 225615250 (mod 301989888), clock 25, endpoint 3573335 + 4782969 z. -/
def route437 : Chain :=
  ⟨⟨225615250, 301989888⟩, 25, [], 25⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 225615250 301989888 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 97930 (mod 131072): B = 225631378 (mod 301989888), clock 25, endpoint 1191197 + 1594323 z. -/
def route438 : Chain :=
  ⟨⟨225631378, 301989888⟩, 25, [], 25⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 225631378 301989888 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 98162 (mod 131072): B = 226165906 (mod 301989888), clock 25, endpoint 3582056 + 4782969 z. -/
def route439 : Chain :=
  ⟨⟨226165906, 301989888⟩, 25, [], 25⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 226165906 301989888 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 98226 (mod 131072): B = 226313362 (mod 301989888), clock 25, endpoint 10753175 + 14348907 z. -/
def route440 : Chain :=
  ⟨⟨226313362, 301989888⟩, 25, [], 25⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 226313362 301989888 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 98374 (mod 131072): B = 226654354 (mod 301989888), clock 25, endpoint 96924377 + 129140163 z. -/
def route441 : Chain :=
  ⟨⟨226654354, 301989888⟩, 25, [], 25⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 226654354 301989888 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 98386 (mod 131072): B = 226682002 (mod 301989888), clock 25, endpoint 10770689 + 14348907 z. -/
def route442 : Chain :=
  ⟨⟨226682002, 301989888⟩, 25, [], 25⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 226682002 301989888 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 98400 (mod 131072): B = 226714258 (mod 301989888), clock 25, endpoint 3590741 + 4782969 z. -/
def route443 : Chain :=
  ⟨⟨226714258, 301989888⟩, 25, [], 25⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 226714258 301989888 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 98832 (mod 131072): B = 227709586 (mod 301989888), clock 25, endpoint 97375628 + 129140163 z. -/
def route444 : Chain :=
  ⟨⟨227709586, 301989888⟩, 25, [], 25⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 227709586 301989888 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 98876 (mod 131072): B = 227810962 (mod 301989888), clock 25, endpoint 3608111 + 4782969 z. -/
def route445 : Chain :=
  ⟨⟨227810962, 301989888⟩, 25, [], 25⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 227810962 301989888 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 98896 (mod 131072): B = 227857042 (mod 301989888), clock 25, endpoint 32479562 + 43046721 z. -/
def route446 : Chain :=
  ⟨⟨227857042, 301989888⟩, 25, [], 25⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 227857042 301989888 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 99024 (mod 131072): B = 228151954 (mod 301989888), clock 25, endpoint 32521601 + 43046721 z. -/
def route447 : Chain :=
  ⟨⟨228151954, 301989888⟩, 25, [], 25⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 228151954 301989888 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 99353 (mod 131072): B = 228909970 (mod 301989888), clock 25, endpoint 3625517 + 4782969 z. -/
def route448 : Chain :=
  ⟨⟨228909970, 301989888⟩, 25, [], 25⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 228909970 301989888 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 99794 (mod 131072): B = 229926034 (mod 301989888), clock 25, endpoint 32774483 + 43046721 z. -/
def route449 : Chain :=
  ⟨⟨229926034, 301989888⟩, 25, [], 25⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 229926034 301989888 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 100200 (mod 131072): B = 230861458 (mod 301989888), clock 25, endpoint 10969274 + 14348907 z. -/
def route450 : Chain :=
  ⟨⟨230861458, 301989888⟩, 25, [], 25⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 230861458 301989888 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 100587 (mod 131072): B = 231753106 (mod 301989888), clock 25, endpoint 1223516 + 1594323 z. -/
def route451 : Chain :=
  ⟨⟨231753106, 301989888⟩, 25, [], 25⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 231753106 301989888 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 100627 (mod 131072): B = 231845266 (mod 301989888), clock 25, endpoint 11016020 + 14348907 z. -/
def route452 : Chain :=
  ⟨⟨231845266, 301989888⟩, 25, [], 25⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 231845266 301989888 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 100883 (mod 131072): B = 232435090 (mod 301989888), clock 25, endpoint 11044046 + 14348907 z. -/
def route453 : Chain :=
  ⟨⟨232435090, 301989888⟩, 25, [], 25⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 232435090 301989888 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 100994 (mod 131072): B = 232690834 (mod 301989888), clock 25, endpoint 99505766 + 129140163 z. -/
def route454 : Chain :=
  ⟨⟨232690834, 301989888⟩, 25, [], 25⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 232690834 301989888 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 101038 (mod 131072): B = 232792210 (mod 301989888), clock 25, endpoint 3687005 + 4782969 z. -/
def route455 : Chain :=
  ⟨⟨232792210, 301989888⟩, 25, [], 25⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 232792210 301989888 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 101055 (mod 131072): B = 232831378 (mod 301989888), clock 25, endpoint 3687626 + 4782969 z. -/
def route456 : Chain :=
  ⟨⟨232831378, 301989888⟩, 25, [], 25⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 232831378 301989888 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 101446 (mod 131072): B = 233732242 (mod 301989888), clock 25, endpoint 11105678 + 14348907 z. -/
def route457 : Chain :=
  ⟨⟨233732242, 301989888⟩, 25, [], 25⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 233732242 301989888 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 101533 (mod 131072): B = 233932690 (mod 301989888), clock 25, endpoint 3705068 + 4782969 z. -/
def route458 : Chain :=
  ⟨⟨233932690, 301989888⟩, 25, [], 25⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 233932690 301989888 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 101552 (mod 131072): B = 233976466 (mod 301989888), clock 25, endpoint 3705761 + 4782969 z. -/
def route459 : Chain :=
  ⟨⟨233976466, 301989888⟩, 25, [], 25⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 233976466 301989888 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 101954 (mod 131072): B = 234902674 (mod 301989888), clock 25, endpoint 3720431 + 4782969 z. -/
def route460 : Chain :=
  ⟨⟨234902674, 301989888⟩, 25, [], 25⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 234902674 301989888 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 102010 (mod 131072): B = 235031698 (mod 301989888), clock 25, endpoint 3722474 + 4782969 z. -/
def route461 : Chain :=
  ⟨⟨235031698, 301989888⟩, 25, [], 25⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 235031698 301989888 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 102254 (mod 131072): B = 235593874 (mod 301989888), clock 25, endpoint 1243793 + 1594323 z. -/
def route462 : Chain :=
  ⟨⟨235593874, 301989888⟩, 25, [], 25⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 235593874 301989888 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 102350 (mod 131072): B = 235815058 (mod 301989888), clock 25, endpoint 11204642 + 14348907 z. -/
def route463 : Chain :=
  ⟨⟨235815058, 301989888⟩, 25, [], 25⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 235815058 301989888 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 102496 (mod 131072): B = 236151442 (mod 301989888), clock 25, endpoint 11220626 + 14348907 z. -/
def route464 : Chain :=
  ⟨⟨236151442, 301989888⟩, 25, [], 25⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 236151442 301989888 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 102914 (mod 131072): B = 237114514 (mod 301989888), clock 25, endpoint 1251821 + 1594323 z. -/
def route465 : Chain :=
  ⟨⟨237114514, 301989888⟩, 25, [], 25⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 237114514 301989888 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 102926 (mod 131072): B = 237142162 (mod 301989888), clock 25, endpoint 3755900 + 4782969 z. -/
def route466 : Chain :=
  ⟨⟨237142162, 301989888⟩, 25, [], 25⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 237142162 301989888 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 103244 (mod 131072): B = 237874834 (mod 301989888), clock 25, endpoint 1255835 + 1594323 z. -/
def route467 : Chain :=
  ⟨⟨237874834, 301989888⟩, 25, [], 25⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 237874834 301989888 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 103376 (mod 131072): B = 238178962 (mod 301989888), clock 25, endpoint 11316962 + 14348907 z. -/
def route468 : Chain :=
  ⟨⟨238178962, 301989888⟩, 25, [], 25⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 238178962 301989888 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 103518 (mod 131072): B = 238506130 (mod 301989888), clock 25, endpoint 33997520 + 43046721 z. -/
def route469 : Chain :=
  ⟨⟨238506130, 301989888⟩, 25, [], 25⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 238506130 301989888 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 103537 (mod 131072): B = 238549906 (mod 301989888), clock 25, endpoint 1259399 + 1594323 z. -/
def route470 : Chain :=
  ⟨⟨238549906, 301989888⟩, 25, [], 25⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 238549906 301989888 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 103651 (mod 131072): B = 238812562 (mod 301989888), clock 25, endpoint 102123605 + 129140163 z. -/
def route471 : Chain :=
  ⟨⟨238812562, 301989888⟩, 25, [], 25⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 238812562 301989888 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 103714 (mod 131072): B = 238957714 (mod 301989888), clock 25, endpoint 3784655 + 4782969 z. -/
def route472 : Chain :=
  ⟨⟨238957714, 301989888⟩, 25, [], 25⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 238957714 301989888 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 103830 (mod 131072): B = 239224978 (mod 301989888), clock 25, endpoint 1262963 + 1594323 z. -/
def route473 : Chain :=
  ⟨⟨239224978, 301989888⟩, 25, [], 25⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 239224978 301989888 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 104025 (mod 131072): B = 239674258 (mod 301989888), clock 25, endpoint 3796004 + 4782969 z. -/
def route474 : Chain :=
  ⟨⟨239674258, 301989888⟩, 25, [], 25⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 239674258 301989888 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 104146 (mod 131072): B = 239953042 (mod 301989888), clock 25, endpoint 102611306 + 129140163 z. -/
def route475 : Chain :=
  ⟨⟨239953042, 301989888⟩, 25, [], 25⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 239953042 301989888 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 104611 (mod 131072): B = 241024402 (mod 301989888), clock 25, endpoint 3817388 + 4782969 z. -/
def route476 : Chain :=
  ⟨⟨241024402, 301989888⟩, 25, [], 25⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 241024402 301989888 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 104776 (mod 131072): B = 241404562 (mod 301989888), clock 25, endpoint 3823409 + 4782969 z. -/
def route477 : Chain :=
  ⟨⟨241404562, 301989888⟩, 25, [], 25⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 241404562 301989888 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 104945 (mod 131072): B = 241793938 (mod 301989888), clock 25, endpoint 1276526 + 1594323 z. -/
def route478 : Chain :=
  ⟨⟨241793938, 301989888⟩, 25, [], 25⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 241793938 301989888 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 106198 (mod 131072): B = 244680850 (mod 301989888), clock 25, endpoint 11625896 + 14348907 z. -/
def route479 : Chain :=
  ⟨⟨244680850, 301989888⟩, 25, [], 25⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 244680850 301989888 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 106206 (mod 131072): B = 244699282 (mod 301989888), clock 25, endpoint 104640941 + 129140163 z. -/
def route480 : Chain :=
  ⟨⟨244699282, 301989888⟩, 25, [], 25⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 244699282 301989888 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 106326 (mod 131072): B = 244975762 (mod 301989888), clock 25, endpoint 11639909 + 14348907 z. -/
def route481 : Chain :=
  ⟨⟨244975762, 301989888⟩, 25, [], 25⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 244975762 301989888 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 106371 (mod 131072): B = 245079442 (mod 301989888), clock 25, endpoint 3881612 + 4782969 z. -/
def route482 : Chain :=
  ⟨⟨245079442, 301989888⟩, 25, [], 25⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 245079442 301989888 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 106536 (mod 131072): B = 245459602 (mod 301989888), clock 25, endpoint 3887633 + 4782969 z. -/
def route483 : Chain :=
  ⟨⟨245459602, 301989888⟩, 25, [], 25⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 245459602 301989888 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 106910 (mod 131072): B = 246321298 (mod 301989888), clock 25, endpoint 35111522 + 43046721 z. -/
def route484 : Chain :=
  ⟨⟨246321298, 301989888⟩, 25, [], 25⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 246321298 301989888 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 107022 (mod 131072): B = 246579346 (mod 301989888), clock 25, endpoint 11716103 + 14348907 z. -/
def route485 : Chain :=
  ⟨⟨246579346, 301989888⟩, 25, [], 25⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 246579346 301989888 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 107142 (mod 131072): B = 246855826 (mod 301989888), clock 25, endpoint 35187716 + 43046721 z. -/
def route486 : Chain :=
  ⟨⟨246855826, 301989888⟩, 25, [], 25⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 246855826 301989888 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 107646 (mod 131072): B = 248017042 (mod 301989888), clock 25, endpoint 106059719 + 129140163 z. -/
def route487 : Chain :=
  ⟨⟨248017042, 301989888⟩, 25, [], 25⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 248017042 301989888 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 107810 (mod 131072): B = 248394898 (mod 301989888), clock 25, endpoint 11802368 + 14348907 z. -/
def route488 : Chain :=
  ⟨⟨248394898, 301989888⟩, 25, [], 25⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 248394898 301989888 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 108066 (mod 131072): B = 248984722 (mod 301989888), clock 25, endpoint 11830394 + 14348907 z. -/
def route489 : Chain :=
  ⟨⟨248984722, 301989888⟩, 25, [], 25⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 248984722 301989888 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 108228 (mod 131072): B = 249357970 (mod 301989888), clock 25, endpoint 1316459 + 1594323 z. -/
def route490 : Chain :=
  ⟨⟨249357970, 301989888⟩, 25, [], 25⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 249357970 301989888 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 108240 (mod 131072): B = 249385618 (mod 301989888), clock 25, endpoint 3949814 + 4782969 z. -/
def route491 : Chain :=
  ⟨⟨249385618, 301989888⟩, 25, [], 25⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 249385618 301989888 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 108378 (mod 131072): B = 249703570 (mod 301989888), clock 25, endpoint 35593643 + 43046721 z. -/
def route492 : Chain :=
  ⟨⟨249703570, 301989888⟩, 25, [], 25⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 249703570 301989888 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 108543 (mod 131072): B = 250083730 (mod 301989888), clock 25, endpoint 11882612 + 14348907 z. -/
def route493 : Chain :=
  ⟨⟨250083730, 301989888⟩, 25, [], 25⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250083730 301989888 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 108690 (mod 131072): B = 250422418 (mod 301989888), clock 25, endpoint 11898704 + 14348907 z. -/
def route494 : Chain :=
  ⟨⟨250422418, 301989888⟩, 25, [], 25⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250422418 301989888 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 108851 (mod 131072): B = 250793362 (mod 301989888), clock 25, endpoint 1324037 + 1594323 z. -/
def route495 : Chain :=
  ⟨⟨250793362, 301989888⟩, 25, [], 25⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250793362 301989888 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 108863 (mod 131072): B = 250821010 (mod 301989888), clock 25, endpoint 3972548 + 4782969 z. -/
def route496 : Chain :=
  ⟨⟨250821010, 301989888⟩, 25, [], 25⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250821010 301989888 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 108904 (mod 131072): B = 250915474 (mod 301989888), clock 25, endpoint 11922131 + 14348907 z. -/
def route497 : Chain :=
  ⟨⟨250915474, 301989888⟩, 25, [], 25⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250915474 301989888 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 108918 (mod 131072): B = 250947730 (mod 301989888), clock 25, endpoint 3974555 + 4782969 z. -/
def route498 : Chain :=
  ⟨⟨250947730, 301989888⟩, 25, [], 25⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250947730 301989888 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 109144 (mod 131072): B = 251468434 (mod 301989888), clock 25, endpoint 1327601 + 1594323 z. -/
def route499 : Chain :=
  ⟨⟨251468434, 301989888⟩, 25, [], 25⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 251468434 301989888 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 109147 (mod 131072): B = 251475346 (mod 301989888), clock 25, endpoint 11948735 + 14348907 z. -/
def route500 : Chain :=
  ⟨⟨251475346, 301989888⟩, 25, [], 25⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 251475346 301989888 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 109486 (mod 131072): B = 252256402 (mod 301989888), clock 25, endpoint 3995282 + 4782969 z. -/
def route501 : Chain :=
  ⟨⟨252256402, 301989888⟩, 25, [], 25⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 252256402 301989888 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 109658 (mod 131072): B = 252652690 (mod 301989888), clock 25, endpoint 36014021 + 43046721 z. -/
def route502 : Chain :=
  ⟨⟨252652690, 301989888⟩, 25, [], 25⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 252652690 301989888 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 109730 (mod 131072): B = 252818578 (mod 301989888), clock 25, endpoint 1334729 + 1594323 z. -/
def route503 : Chain :=
  ⟨⟨252818578, 301989888⟩, 25, [], 25⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 252818578 301989888 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 110101 (mod 131072): B = 253673362 (mod 301989888), clock 25, endpoint 12053171 + 14348907 z. -/
def route504 : Chain :=
  ⟨⟨253673362, 301989888⟩, 25, [], 25⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 253673362 301989888 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 110418 (mod 131072): B = 254403730 (mod 301989888), clock 25, endpoint 36263621 + 43046721 z. -/
def route505 : Chain :=
  ⟨⟨254403730, 301989888⟩, 25, [], 25⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 254403730 301989888 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 110467 (mod 131072): B = 254516626 (mod 301989888), clock 25, endpoint 12093239 + 14348907 z. -/
def route506 : Chain :=
  ⟨⟨254516626, 301989888⟩, 25, [], 25⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 254516626 301989888 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 110632 (mod 131072): B = 254896786 (mod 301989888), clock 25, endpoint 12111302 + 14348907 z. -/
def route507 : Chain :=
  ⟨⟨254896786, 301989888⟩, 25, [], 25⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 254896786 301989888 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 110659 (mod 131072): B = 254958994 (mod 301989888), clock 25, endpoint 4038086 + 4782969 z. -/
def route508 : Chain :=
  ⟨⟨254958994, 301989888⟩, 25, [], 25⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 254958994 301989888 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 110718 (mod 131072): B = 255094930 (mod 301989888), clock 25, endpoint 12120716 + 14348907 z. -/
def route509 : Chain :=
  ⟨⟨255094930, 301989888⟩, 25, [], 25⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 255094930 301989888 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 110723 (mod 131072): B = 255106450 (mod 301989888), clock 25, endpoint 12121265 + 14348907 z. -/
def route510 : Chain :=
  ⟨⟨255106450, 301989888⟩, 25, [], 25⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 255106450 301989888 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 110885 (mod 131072): B = 255479698 (mod 301989888), clock 25, endpoint 1348778 + 1594323 z. -/
def route511 : Chain :=
  ⟨⟨255479698, 301989888⟩, 25, [], 25⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 255479698 301989888 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 110938 (mod 131072): B = 255601810 (mod 301989888), clock 25, endpoint 12144800 + 14348907 z. -/
def route512 : Chain :=
  ⟨⟨255601810, 301989888⟩, 25, [], 25⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 255601810 301989888 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 111430 (mod 131072): B = 256735378 (mod 301989888), clock 25, endpoint 329363840 + 387420489 z. -/
def route513 : Chain :=
  ⟨⟨256735378, 301989888⟩, 25, [], 25⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 256735378 301989888 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 111512 (mod 131072): B = 256924306 (mod 301989888), clock 25, endpoint 12207638 + 14348907 z. -/
def route514 : Chain :=
  ⟨⟨256924306, 301989888⟩, 25, [], 25⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 256924306 301989888 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 111640 (mod 131072): B = 257219218 (mod 301989888), clock 25, endpoint 12221651 + 14348907 z. -/
def route515 : Chain :=
  ⟨⟨257219218, 301989888⟩, 25, [], 25⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 257219218 301989888 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 111666 (mod 131072): B = 257279122 (mod 301989888), clock 25, endpoint 4074833 + 4782969 z. -/
def route516 : Chain :=
  ⟨⟨257279122, 301989888⟩, 25, [], 25⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 257279122 301989888 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 111669 (mod 131072): B = 257286034 (mod 301989888), clock 25, endpoint 12224825 + 14348907 z. -/
def route517 : Chain :=
  ⟨⟨257286034, 301989888⟩, 25, [], 25⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 257286034 301989888 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 111750 (mod 131072): B = 257472658 (mod 301989888), clock 25, endpoint 12233693 + 14348907 z. -/
def route518 : Chain :=
  ⟨⟨257472658, 301989888⟩, 25, [], 25⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 257472658 301989888 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 112126 (mod 131072): B = 258338962 (mod 301989888), clock 25, endpoint 36824564 + 43046721 z. -/
def route519 : Chain :=
  ⟨⟨258338962, 301989888⟩, 25, [], 25⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 258338962 301989888 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 112282 (mod 131072): B = 258698386 (mod 301989888), clock 25, endpoint 110627390 + 129140163 z. -/
def route520 : Chain :=
  ⟨⟨258698386, 301989888⟩, 25, [], 25⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 258698386 301989888 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 112336 (mod 131072): B = 258822802 (mod 301989888), clock 25, endpoint 12297845 + 14348907 z. -/
def route521 : Chain :=
  ⟨⟨258822802, 301989888⟩, 25, [], 25⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 258822802 301989888 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 112387 (mod 131072): B = 258940306 (mod 301989888), clock 25, endpoint 1367048 + 1594323 z. -/
def route522 : Chain :=
  ⟨⟨258940306, 301989888⟩, 25, [], 25⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 258940306 301989888 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 112473 (mod 131072): B = 259138450 (mod 301989888), clock 25, endpoint 4104281 + 4782969 z. -/
def route523 : Chain :=
  ⟨⟨259138450, 301989888⟩, 25, [], 25⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 259138450 301989888 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 112886 (mod 131072): B = 260090002 (mod 301989888), clock 25, endpoint 12358055 + 14348907 z. -/
def route524 : Chain :=
  ⟨⟨260090002, 301989888⟩, 25, [], 25⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 260090002 301989888 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 113528 (mod 131072): B = 261569170 (mod 301989888), clock 25, endpoint 111855026 + 129140163 z. -/
def route525 : Chain :=
  ⟨⟨261569170, 301989888⟩, 25, [], 25⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 261569170 301989888 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 113582 (mod 131072): B = 261693586 (mod 301989888), clock 25, endpoint 12434249 + 14348907 z. -/
def route526 : Chain :=
  ⟨⟨261693586, 301989888⟩, 25, [], 25⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 261693586 301989888 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 113702 (mod 131072): B = 261970066 (mod 301989888), clock 25, endpoint 37342154 + 43046721 z. -/
def route527 : Chain :=
  ⟨⟨261970066, 301989888⟩, 25, [], 25⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 261970066 301989888 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 113766 (mod 131072): B = 262117522 (mod 301989888), clock 25, endpoint 12454391 + 14348907 z. -/
def route528 : Chain :=
  ⟨⟨262117522, 301989888⟩, 25, [], 25⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 262117522 301989888 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 113998 (mod 131072): B = 262652050 (mod 301989888), clock 25, endpoint 12479789 + 14348907 z. -/
def route529 : Chain :=
  ⟨⟨262652050, 301989888⟩, 25, [], 25⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 262652050 301989888 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 114232 (mod 131072): B = 263191186 (mod 301989888), clock 25, endpoint 4168469 + 4782969 z. -/
def route530 : Chain :=
  ⟨⟨263191186, 301989888⟩, 25, [], 25⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 263191186 301989888 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 114342 (mod 131072): B = 263444626 (mod 301989888), clock 25, endpoint 4172483 + 4782969 z. -/
def route531 : Chain :=
  ⟨⟨263444626, 301989888⟩, 25, [], 25⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 263444626 301989888 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 114456 (mod 131072): B = 263707282 (mod 301989888), clock 25, endpoint 12529928 + 14348907 z. -/
def route532 : Chain :=
  ⟨⟨263707282, 301989888⟩, 25, [], 25⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 263707282 301989888 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 114623 (mod 131072): B = 264092050 (mod 301989888), clock 25, endpoint 1394246 + 1594323 z. -/
def route533 : Chain :=
  ⟨⟨264092050, 301989888⟩, 25, [], 25⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 264092050 301989888 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 114946 (mod 131072): B = 264836242 (mod 301989888), clock 25, endpoint 4194524 + 4782969 z. -/
def route534 : Chain :=
  ⟨⟨264836242, 301989888⟩, 25, [], 25⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 264836242 301989888 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 115354 (mod 131072): B = 265776274 (mod 301989888), clock 25, endpoint 12628235 + 14348907 z. -/
def route535 : Chain :=
  ⟨⟨265776274, 301989888⟩, 25, [], 25⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 265776274 301989888 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 115406 (mod 131072): B = 265896082 (mod 301989888), clock 25, endpoint 37901783 + 43046721 z. -/
def route536 : Chain :=
  ⟨⟨265896082, 301989888⟩, 25, [], 25⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 265896082 301989888 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 116418 (mod 131072): B = 268227730 (mod 301989888), clock 25, endpoint 1416080 + 1594323 z. -/
def route537 : Chain :=
  ⟨⟨268227730, 301989888⟩, 25, [], 25⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 268227730 301989888 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 116496 (mod 131072): B = 268407442 (mod 301989888), clock 25, endpoint 12753254 + 14348907 z. -/
def route538 : Chain :=
  ⟨⟨268407442, 301989888⟩, 25, [], 25⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 268407442 301989888 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 116569 (mod 131072): B = 268575634 (mod 301989888), clock 25, endpoint 12761246 + 14348907 z. -/
def route539 : Chain :=
  ⟨⟨268575634, 301989888⟩, 25, [], 25⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 268575634 301989888 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 116600 (mod 131072): B = 268647058 (mod 301989888), clock 25, endpoint 12764639 + 14348907 z. -/
def route540 : Chain :=
  ⟨⟨268647058, 301989888⟩, 25, [], 25⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 268647058 301989888 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 116825 (mod 131072): B = 269165458 (mod 301989888), clock 25, endpoint 12789272 + 14348907 z. -/
def route541 : Chain :=
  ⟨⟨269165458, 301989888⟩, 25, [], 25⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 269165458 301989888 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 116936 (mod 131072): B = 269421202 (mod 301989888), clock 25, endpoint 115212800 + 129140163 z. -/
def route542 : Chain :=
  ⟨⟨269421202, 301989888⟩, 25, [], 25⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 269421202 301989888 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 117384 (mod 131072): B = 270453394 (mod 301989888), clock 25, endpoint 4283489 + 4782969 z. -/
def route543 : Chain :=
  ⟨⟨270453394, 301989888⟩, 25, [], 25⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 270453394 301989888 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 117567 (mod 131072): B = 270875026 (mod 301989888), clock 25, endpoint 4290167 + 4782969 z. -/
def route544 : Chain :=
  ⟨⟨270875026, 301989888⟩, 25, [], 25⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 270875026 301989888 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 117768 (mod 131072): B = 271338130 (mod 301989888), clock 25, endpoint 4297502 + 4782969 z. -/
def route545 : Chain :=
  ⟨⟨271338130, 301989888⟩, 25, [], 25⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 271338130 301989888 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 117840 (mod 131072): B = 271504018 (mod 301989888), clock 25, endpoint 12900386 + 14348907 z. -/
def route546 : Chain :=
  ⟨⟨271504018, 301989888⟩, 25, [], 25⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 271504018 301989888 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 117886 (mod 131072): B = 271610002 (mod 301989888), clock 25, endpoint 38716265 + 43046721 z. -/
def route547 : Chain :=
  ⟨⟨271610002, 301989888⟩, 25, [], 25⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 271610002 301989888 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 118106 (mod 131072): B = 272116882 (mod 301989888), clock 25, endpoint 38788517 + 43046721 z. -/
def route548 : Chain :=
  ⟨⟨272116882, 301989888⟩, 25, [], 25⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 272116882 301989888 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 118200 (mod 131072): B = 272333458 (mod 301989888), clock 25, endpoint 12939797 + 14348907 z. -/
def route549 : Chain :=
  ⟨⟨272333458, 301989888⟩, 25, [], 25⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 272333458 301989888 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 118438 (mod 131072): B = 272881810 (mod 301989888), clock 25, endpoint 12965852 + 14348907 z. -/
def route550 : Chain :=
  ⟨⟨272881810, 301989888⟩, 25, [], 25⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 272881810 301989888 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 118576 (mod 131072): B = 273199762 (mod 301989888), clock 25, endpoint 38942876 + 43046721 z. -/
def route551 : Chain :=
  ⟨⟨273199762, 301989888⟩, 25, [], 25⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 273199762 301989888 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 118842 (mod 131072): B = 273812626 (mod 301989888), clock 25, endpoint 117090704 + 129140163 z. -/
def route552 : Chain :=
  ⟨⟨273812626, 301989888⟩, 25, [], 25⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 273812626 301989888 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 118856 (mod 131072): B = 273844882 (mod 301989888), clock 25, endpoint 1445735 + 1594323 z. -/
def route553 : Chain :=
  ⟨⟨273844882, 301989888⟩, 25, [], 25⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 273844882 301989888 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 118921 (mod 131072): B = 273994642 (mod 301989888), clock 25, endpoint 13018727 + 14348907 z. -/
def route554 : Chain :=
  ⟨⟨273994642, 301989888⟩, 25, [], 25⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 273994642 301989888 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 119075 (mod 131072): B = 274349458 (mod 301989888), clock 25, endpoint 1448399 + 1594323 z. -/
def route555 : Chain :=
  ⟨⟨274349458, 301989888⟩, 25, [], 25⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 274349458 301989888 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 119546 (mod 131072): B = 275434642 (mod 301989888), clock 25, endpoint 4362383 + 4782969 z. -/
def route556 : Chain :=
  ⟨⟨275434642, 301989888⟩, 25, [], 25⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 275434642 301989888 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 119644 (mod 131072): B = 275660434 (mod 301989888), clock 25, endpoint 1455320 + 1594323 z. -/
def route557 : Chain :=
  ⟨⟨275660434, 301989888⟩, 25, [], 25⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 275660434 301989888 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 120262 (mod 131072): B = 277084306 (mod 301989888), clock 25, endpoint 39496592 + 43046721 z. -/
def route558 : Chain :=
  ⟨⟨277084306, 301989888⟩, 25, [], 25⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 277084306 301989888 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 120280 (mod 131072): B = 277125778 (mod 301989888), clock 25, endpoint 39502505 + 43046721 z. -/
def route559 : Chain :=
  ⟨⟨277125778, 301989888⟩, 25, [], 25⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 277125778 301989888 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 120334 (mod 131072): B = 277250194 (mod 301989888), clock 25, endpoint 4391138 + 4782969 z. -/
def route560 : Chain :=
  ⟨⟨277250194, 301989888⟩, 25, [], 25⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 277250194 301989888 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 120934 (mod 131072): B = 278632594 (mod 301989888), clock 25, endpoint 39717290 + 43046721 z. -/
def route561 : Chain :=
  ⟨⟨278632594, 301989888⟩, 25, [], 25⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 278632594 301989888 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 121810 (mod 131072): B = 280650898 (mod 301989888), clock 25, endpoint 13334996 + 14348907 z. -/
def route562 : Chain :=
  ⟨⟨280650898, 301989888⟩, 25, [], 25⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 280650898 301989888 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 121855 (mod 131072): B = 280754578 (mod 301989888), clock 25, endpoint 4446641 + 4782969 z. -/
def route563 : Chain :=
  ⟨⟨280754578, 301989888⟩, 25, [], 25⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 280754578 301989888 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 121914 (mod 131072): B = 280890514 (mod 301989888), clock 25, endpoint 13346381 + 14348907 z. -/
def route564 : Chain :=
  ⟨⟨280890514, 301989888⟩, 25, [], 25⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 280890514 301989888 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 122018 (mod 131072): B = 281130130 (mod 301989888), clock 25, endpoint 4452590 + 4782969 z. -/
def route565 : Chain :=
  ⟨⟨281130130, 301989888⟩, 25, [], 25⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 281130130 301989888 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 122294 (mod 131072): B = 281766034 (mod 301989888), clock 25, endpoint 4462661 + 4782969 z. -/
def route566 : Chain :=
  ⟨⟨281766034, 301989888⟩, 25, [], 25⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 281766034 301989888 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 122520 (mod 131072): B = 282286738 (mod 301989888), clock 25, endpoint 40238165 + 43046721 z. -/
def route567 : Chain :=
  ⟨⟨282286738, 301989888⟩, 25, [], 25⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 282286738 301989888 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 122587 (mod 131072): B = 282441106 (mod 301989888), clock 25, endpoint 4473353 + 4782969 z. -/
def route568 : Chain :=
  ⟨⟨282441106, 301989888⟩, 25, [], 25⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 282441106 301989888 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 122594 (mod 131072): B = 282457234 (mod 301989888), clock 25, endpoint 1491203 + 1594323 z. -/
def route569 : Chain :=
  ⟨⟨282457234, 301989888⟩, 25, [], 25⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 282457234 301989888 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 122698 (mod 131072): B = 282696850 (mod 301989888), clock 25, endpoint 4477403 + 4782969 z. -/
def route570 : Chain :=
  ⟨⟨282696850, 301989888⟩, 25, [], 25⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 282696850 301989888 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 123056 (mod 131072): B = 283521682 (mod 301989888), clock 25, endpoint 13471400 + 14348907 z. -/
def route571 : Chain :=
  ⟨⟨283521682, 301989888⟩, 25, [], 25⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 283521682 301989888 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 123082 (mod 131072): B = 283581586 (mod 301989888), clock 25, endpoint 4491416 + 4782969 z. -/
def route572 : Chain :=
  ⟨⟨283581586, 301989888⟩, 25, [], 25⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 283581586 301989888 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 123154 (mod 131072): B = 283747474 (mod 301989888), clock 25, endpoint 13482128 + 14348907 z. -/
def route573 : Chain :=
  ⟨⟨283747474, 301989888⟩, 25, [], 25⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 283747474 301989888 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 123358 (mod 131072): B = 284217490 (mod 301989888), clock 25, endpoint 121540142 + 129140163 z. -/
def route574 : Chain :=
  ⟨⟨284217490, 301989888⟩, 25, [], 25⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 284217490 301989888 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 123514 (mod 131072): B = 284576914 (mod 301989888), clock 25, endpoint 13521539 + 14348907 z. -/
def route575 : Chain :=
  ⟨⟨284576914, 301989888⟩, 25, [], 25⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 284576914 301989888 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 123803 (mod 131072): B = 285242770 (mod 301989888), clock 25, endpoint 1505909 + 1594323 z. -/
def route576 : Chain :=
  ⟨⟨285242770, 301989888⟩, 25, [], 25⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 285242770 301989888 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 123838 (mod 131072): B = 285323410 (mod 301989888), clock 25, endpoint 13557008 + 14348907 z. -/
def route577 : Chain :=
  ⟨⟨285323410, 301989888⟩, 25, [], 25⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 285323410 301989888 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 123890 (mod 131072): B = 285443218 (mod 301989888), clock 25, endpoint 40688102 + 43046721 z. -/
def route578 : Chain :=
  ⟨⟨285443218, 301989888⟩, 25, [], 25⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 285443218 301989888 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 123944 (mod 131072): B = 285567634 (mod 301989888), clock 25, endpoint 4522871 + 4782969 z. -/
def route579 : Chain :=
  ⟨⟨285567634, 301989888⟩, 25, [], 25⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 285567634 301989888 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 124018 (mod 131072): B = 285738130 (mod 301989888), clock 25, endpoint 40730141 + 43046721 z. -/
def route580 : Chain :=
  ⟨⟨285738130, 301989888⟩, 25, [], 25⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 285738130 301989888 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 124058 (mod 131072): B = 285830290 (mod 301989888), clock 25, endpoint 13581092 + 14348907 z. -/
def route581 : Chain :=
  ⟨⟨285830290, 301989888⟩, 25, [], 25⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 285830290 301989888 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 124512 (mod 131072): B = 286876306 (mod 301989888), clock 25, endpoint 4543598 + 4782969 z. -/
def route582 : Chain :=
  ⟨⟨286876306, 301989888⟩, 25, [], 25⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 286876306 301989888 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 124632 (mod 131072): B = 287152786 (mod 301989888), clock 25, endpoint 13643930 + 14348907 z. -/
def route583 : Chain :=
  ⟨⟨287152786, 301989888⟩, 25, [], 25⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 287152786 301989888 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 124675 (mod 131072): B = 287251858 (mod 301989888), clock 25, endpoint 4549547 + 4782969 z. -/
def route584 : Chain :=
  ⟨⟨287251858, 301989888⟩, 25, [], 25⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 287251858 301989888 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 124677 (mod 131072): B = 287256466 (mod 301989888), clock 25, endpoint 4549619 + 4782969 z. -/
def route585 : Chain :=
  ⟨⟨287256466, 301989888⟩, 25, [], 25⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 287256466 301989888 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 124678 (mod 131072): B = 287258770 (mod 301989888), clock 25, endpoint 40946897 + 43046721 z. -/
def route586 : Chain :=
  ⟨⟨287258770, 301989888⟩, 25, [], 25⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 287258770 301989888 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 125304 (mod 131072): B = 288701074 (mod 301989888), clock 25, endpoint 13717496 + 14348907 z. -/
def route587 : Chain :=
  ⟨⟨288701074, 301989888⟩, 25, [], 25⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 288701074 301989888 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 125328 (mod 131072): B = 288756370 (mod 301989888), clock 25, endpoint 13720124 + 14348907 z. -/
def route588 : Chain :=
  ⟨⟨288756370, 301989888⟩, 25, [], 25⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 288756370 301989888 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 125414 (mod 131072): B = 288954514 (mod 301989888), clock 25, endpoint 13729538 + 14348907 z. -/
def route589 : Chain :=
  ⟨⟨288954514, 301989888⟩, 25, [], 25⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 288954514 301989888 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 125874 (mod 131072): B = 290014354 (mod 301989888), clock 25, endpoint 1531100 + 1594323 z. -/
def route590 : Chain :=
  ⟨⟨290014354, 301989888⟩, 25, [], 25⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 290014354 301989888 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 126033 (mod 131072): B = 290380690 (mod 301989888), clock 25, endpoint 4599101 + 4782969 z. -/
def route591 : Chain :=
  ⟨⟨290380690, 301989888⟩, 25, [], 25⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 290380690 301989888 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 126051 (mod 131072): B = 290422162 (mod 301989888), clock 25, endpoint 4599758 + 4782969 z. -/
def route592 : Chain :=
  ⟨⟨290422162, 301989888⟩, 25, [], 25⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 290422162 301989888 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 126216 (mod 131072): B = 290802322 (mod 301989888), clock 25, endpoint 4605779 + 4782969 z. -/
def route593 : Chain :=
  ⟨⟨290802322, 301989888⟩, 25, [], 25⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 290802322 301989888 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 126822 (mod 131072): B = 292198546 (mod 301989888), clock 25, endpoint 41651030 + 43046721 z. -/
def route594 : Chain :=
  ⟨⟨292198546, 301989888⟩, 25, [], 25⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 292198546 301989888 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 126894 (mod 131072): B = 292364434 (mod 301989888), clock 25, endpoint 4630520 + 4782969 z. -/
def route595 : Chain :=
  ⟨⟨292364434, 301989888⟩, 25, [], 25⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 292364434 301989888 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 127746 (mod 131072): B = 294327442 (mod 301989888), clock 25, endpoint 13984832 + 14348907 z. -/
def route596 : Chain :=
  ⟨⟨294327442, 301989888⟩, 25, [], 25⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 294327442 301989888 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 127810 (mod 131072): B = 294474898 (mod 301989888), clock 25, endpoint 4663946 + 4782969 z. -/
def route597 : Chain :=
  ⟨⟨294474898, 301989888⟩, 25, [], 25⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 294474898 301989888 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 128069 (mod 131072): B = 295071634 (mod 301989888), clock 25, endpoint 14020190 + 14348907 z. -/
def route598 : Chain :=
  ⟨⟨295071634, 301989888⟩, 25, [], 25⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 295071634 301989888 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 128194 (mod 131072): B = 295359634 (mod 301989888), clock 25, endpoint 4677959 + 4782969 z. -/
def route599 : Chain :=
  ⟨⟨295359634, 301989888⟩, 25, [], 25⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 295359634 301989888 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 128370 (mod 131072): B = 295765138 (mod 301989888), clock 25, endpoint 14053142 + 14348907 z. -/
def route600 : Chain :=
  ⟨⟨295765138, 301989888⟩, 25, [], 25⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 295765138 301989888 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 128531 (mod 131072): B = 296136082 (mod 301989888), clock 25, endpoint 1563419 + 1594323 z. -/
def route601 : Chain :=
  ⟨⟨296136082, 301989888⟩, 25, [], 25⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 296136082 301989888 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 128622 (mod 131072): B = 296345746 (mod 301989888), clock 25, endpoint 1564526 + 1594323 z. -/
def route602 : Chain :=
  ⟨⟨296345746, 301989888⟩, 25, [], 25⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 296345746 301989888 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 128706 (mod 131072): B = 296539282 (mod 301989888), clock 25, endpoint 4696643 + 4782969 z. -/
def route603 : Chain :=
  ⟨⟨296539282, 301989888⟩, 25, [], 25⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 296539282 301989888 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 128985 (mod 131072): B = 297182098 (mod 301989888), clock 25, endpoint 14120468 + 14348907 z. -/
def route604 : Chain :=
  ⟨⟨297182098, 301989888⟩, 25, [], 25⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 297182098 301989888 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 129496 (mod 131072): B = 298359442 (mod 301989888), clock 25, endpoint 4725470 + 4782969 z. -/
def route605 : Chain :=
  ⟨⟨298359442, 301989888⟩, 25, [], 25⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 298359442 301989888 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 129616 (mod 131072): B = 298635922 (mod 301989888), clock 25, endpoint 14189546 + 14348907 z. -/
def route606 : Chain :=
  ⟨⟨298635922, 301989888⟩, 25, [], 25⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 298635922 301989888 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 129946 (mod 131072): B = 299396242 (mod 301989888), clock 25, endpoint 14225672 + 14348907 z. -/
def route607 : Chain :=
  ⟨⟨299396242, 301989888⟩, 25, [], 25⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 299396242 301989888 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 130147 (mod 131072): B = 299859346 (mod 301989888), clock 25, endpoint 14247677 + 14348907 z. -/
def route608 : Chain :=
  ⟨⟨299859346, 301989888⟩, 25, [], 25⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 299859346 301989888 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 130312 (mod 131072): B = 300239506 (mod 301989888), clock 25, endpoint 14265740 + 14348907 z. -/
def route609 : Chain :=
  ⟨⟨300239506, 301989888⟩, 25, [], 25⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 300239506 301989888 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 130328 (mod 131072): B = 300276370 (mod 301989888), clock 25, endpoint 42802472 + 43046721 z. -/
def route610 : Chain :=
  ⟨⟨300276370, 301989888⟩, 25, [], 25⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 300276370 301989888 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 130343 (mod 131072): B = 300310930 (mod 301989888), clock 25, endpoint 1585460 + 1594323 z. -/
def route611 : Chain :=
  ⟨⟨300310930, 301989888⟩, 25, [], 25⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 300310930 301989888 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 130398 (mod 131072): B = 300437650 (mod 301989888), clock 25, endpoint 14275154 + 14348907 z. -/
def route612 : Chain :=
  ⟨⟨300437650, 301989888⟩, 25, [], 25⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 300437650 301989888 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 130467 (mod 131072): B = 300596626 (mod 301989888), clock 25, endpoint 4760903 + 4782969 z. -/
def route613 : Chain :=
  ⟨⟨300596626, 301989888⟩, 25, [], 25⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 300596626 301989888 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 130618 (mod 131072): B = 300944530 (mod 301989888), clock 25, endpoint 14299238 + 14348907 z. -/
def route614 : Chain :=
  ⟨⟨300944530, 301989888⟩, 25, [], 25⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 300944530 301989888 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 130742 (mod 131072): B = 301230226 (mod 301989888), clock 25, endpoint 4770938 + 4782969 z. -/
def route615 : Chain :=
  ⟨⟨301230226, 301989888⟩, 25, [], 25⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 301230226 301989888 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 130851 (mod 131072): B = 301481362 (mod 301989888), clock 25, endpoint 4774916 + 4782969 z. -/
def route616 : Chain :=
  ⟨⟨301481362, 301989888⟩, 25, [], 25⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 301481362 301989888 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 130888 (mod 131072): B = 301566610 (mod 301989888), clock 25, endpoint 4776266 + 4782969 z. -/
def route617 : Chain :=
  ⟨⟨301566610, 301989888⟩, 25, [], 25⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 301566610 301989888 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 130895 (mod 131072): B = 301582738 (mod 301989888), clock 25, endpoint 1592174 + 1594323 z. -/
def route618 : Chain :=
  ⟨⟨301582738, 301989888⟩, 25, [], 25⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 301582738 301989888 :=
  path (face J) hinv route618 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow2Depth17
