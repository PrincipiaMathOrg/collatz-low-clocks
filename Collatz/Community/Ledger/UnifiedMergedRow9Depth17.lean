import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,9) depth 17: 496 merged classes

Row (2,9) is `B = 241426 + 294912 n` (mali's V J map n-70e7a5cbda).
Depth <= 16 merged classes were formalized separately
(UnifiedMergedRow9Depth17 and earlier batches); these are the
minimal equal-clock merged classes at depth 17, excluding largest
subclasses:
n = 185, 1121, 1469, 1695, 2261, 2767, 3125, 3165, 3207, 4143, 4427, 4492, 4604, 5220, 5671, 5764, 5839, 6097, 6180, 6219, 6241, 6405, 6407, 6745, 7199, 7743, 7972, 8159, 8591, 8951, 9159, 9580, 9829, 9835, 9951, 10535, 10629, 10689, 10876, 10884, 11092, 11381, 11559, 11663, 11713, 12116, 12285, 12355, 12439, 12665, 12683, 12863, 12909, 13117, 13549, 13815, 14041, 14315, 14551, 14839, 15019, 15060, 15065, 15076, 15083, 15341, 15397, 15623, 16313, 16868, 17055, 17092, 17415, 17431, 18525, 18561, 18847, 19071, 19132, 19420, 19475, 20271, 20581, 21173, 21333, 21335, 21373, 21899, 22108, 22125, 22748, 23035, 23777, 23879, 24065, 24087, 24267, 24277, 25105, 25291, 25989, 26063, 26084, 26085, 26817, 26939, 27509, 27819, 27837, 28063, 28235, 28692, 28753, 28797, 29195, 29469, 29479, 29495, 29591, 29988, 30081, 30219, 30223, 30468, 30551, 31372, 31577, 31700, 31967, 32193, 32343, 32447, 32485, 32529, 32569, 32925, 32985, 33095, 33220, 33465, 33660, 33679, 34460, 34589, 34923, 35199, 35463, 35941, 36317, 36487, 37053, 37423, 37733, 38244, 39407, 39431, 39436, 39447, 39993, 40223, 40391, 41239, 41415, 41692, 41955, 42295, 42716, 42747, 42973, 43191, 43781, 44217, 44355, 44500, 44545, 44875, 44893, 45391, 45905, 46628, 46731, 47685, 48139, 48175, 48476, 48607, 48619, 49476, 50372, 50437, 50455, 50529, 50777, 51132, 51455, 51707, 51949, 51964, 52351, 52356, 52357, 52380, 52495, 52829, 53124, 53340, 54335, 54359, 54364, 54395, 54613, 55103, 55147, 55149, 55413, 55660, 55845, 56071, 56143, 56900, 56901, 57167, 57639, 57675, 57927, 58333, 58879, 58892, 58919, 58940, 59335, 59428, 59577, 60125, 60293, 60919, 61124, 61145, 61181, 61407, 62108, 62199, 62615, 63103, 63293, 63535, 63631, 63769, 64365, 64565, 64797, 65365, 65797, 65921, 65931, 66157, 66173, 66513, 66521, 66684, 67279, 67589, 67869, 68645, 68668, 68871, 69341, 69541, 69647, 69905, 70031, 70077, 70244, 70245, 70583, 70773, 70868, 70999, 71076, 71275, 71508, 72223, 72284, 72793, 72829, 73055, 73300, 73825, 75900, 76047, 76299, 76428, 76484, 76561, 76805, 77127, 77369, 78333, 78463, 78877, 79293, 79332, 80084, 80085, 80725, 81085, 81273, 81311, 81333, 81675, 82517, 83196, 83799, 83947, 83997, 84025, 84043, 84205, 84220, 84683, 85185, 85229, 85329, 85796, 85945, 86475, 86756, 87428, 87495, 87775, 87947, 88140, 88173, 88189, 88735, 88796, 89301, 89407, 89551, 89903, 89981, 90205, 90305, 90489, 90780, 90884, 91109, 91215, 91921, 92131, 92523, 92548, 92599, 92863, 92871, 93227, 93259, 93409, 93713, 93825, 93881, 94069, 94172, 94276, 94527, 94615, 95012, 95239, 95447, 95577, 95879, 96255, 96427, 96481, 96783, 96933, 96991, 97141, 97340, 97349, 97669, 97671, 97839, 98385, 98651, 99143, 99179, 99197, 99385, 99855, 100028, 100444, 100732, 100932, 101177, 101377, 101457, 101724, 101805, 102117, 102140, 102852, 102911, 102929, 103101, 103581, 103607, 103703, 103989, 104455, 104571, 104813, 104831, 105057, 105189, 105579, 105643, 106333, 106703, 107621, 109035, 109908, 110149, 110167, 110375, 110393, 110731, 110788, 111127, 111357, 112465, 112767, 113103, 113108, 113797, 113881, 114539, 115029, 115537, 116292, 117180, 117613, 117685, 118084, 118271, 118497, 118949, 119140, 119383, 119741, 119932, 120063, 120079, 120119, 121119, 121252, 121820, 121927, 122324, 122589, 122756, 123083, 123231, 123473, 123485, 123887, 124116, 124132, 124556, 124735, 125469, 125828, 126111, 126237, 126283, 126459, 127205, 127300, 127807, 128036, 128601, 128609, 128655, 128693, 129007, 129035, 129279, 129957, 130013, 130015, 130053, 130300, 130788, 130807, 130937, 130949 (mod 131072).
Arms `B` and `9B-1` meet at equal clock 32, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 496/131072 of row parameter,
pairwise disjoint, disjoint from depth <= 16 classes and from mali's
largest paid row-9 class `n = 2 (mod 4)` (further depth-17
minimal classes excluded as largest subclasses are listed in the note). Ternary overlap not computed, no
net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow9Depth17
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 185 (mod 131072): B = 54800146 (mod 38654705664), clock 32, endpoint 1647722 + 1162261467 z. -/
def route0 : Chain :=
  ⟨⟨54800146, 38654705664⟩, 32, [], 32⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54800146 38654705664 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 1121 (mod 131072): B = 330837778 (mod 38654705664), clock 32, endpoint 3315854 + 387420489 z. -/
def route1 : Chain :=
  ⟨⟨330837778, 38654705664⟩, 32, [], 32⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 330837778 38654705664 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 1469 (mod 131072): B = 433467154 (mod 38654705664), clock 32, endpoint 1448156 + 129140163 z. -/
def route2 : Chain :=
  ⟨⟨433467154, 38654705664⟩, 32, [], 32⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 433467154 38654705664 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 1695 (mod 131072): B = 500117266 (mod 38654705664), clock 32, endpoint 1670825 + 129140163 z. -/
def route3 : Chain :=
  ⟨⟨500117266, 38654705664⟩, 32, [], 32⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 500117266 38654705664 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 2261 (mod 131072): B = 667037458 (mod 38654705664), clock 32, endpoint 2228483 + 129140163 z. -/
def route4 : Chain :=
  ⟨⟨667037458, 38654705664⟩, 32, [], 32⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 667037458 38654705664 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 2767 (mod 131072): B = 816262930 (mod 38654705664), clock 32, endpoint 8181074 + 387420489 z. -/
def route5 : Chain :=
  ⟨⟨816262930, 38654705664⟩, 32, [], 32⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 816262930 38654705664 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 3125 (mod 131072): B = 921841426 (mod 38654705664), clock 32, endpoint 27717734 + 1162261467 z. -/
def route6 : Chain :=
  ⟨⟨921841426, 38654705664⟩, 32, [], 32⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 921841426 38654705664 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 3165 (mod 131072): B = 933637906 (mod 38654705664), clock 32, endpoint 3119159 + 129140163 z. -/
def route7 : Chain :=
  ⟨⟨933637906, 38654705664⟩, 32, [], 32⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 933637906 38654705664 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 3207 (mod 131072): B = 946024210 (mod 38654705664), clock 32, endpoint 9481619 + 387420489 z. -/
def route8 : Chain :=
  ⟨⟨946024210, 38654705664⟩, 32, [], 32⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 946024210 38654705664 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 4143 (mod 131072): B = 1222061842 (mod 38654705664), clock 32, endpoint 36744698 + 1162261467 z. -/
def route9 : Chain :=
  ⟨⟨1222061842, 38654705664⟩, 32, [], 32⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1222061842 38654705664 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 4427 (mod 131072): B = 1305816850 (mod 38654705664), clock 32, endpoint 13087676 + 387420489 z. -/
def route10 : Chain :=
  ⟨⟨1305816850, 38654705664⟩, 32, [], 32⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1305816850 38654705664 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 4492 (mod 131072): B = 1324986130 (mod 38654705664), clock 32, endpoint 1475534 + 43046721 z. -/
def route11 : Chain :=
  ⟨⟨1324986130, 38654705664⟩, 32, [], 32⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1324986130 38654705664 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 4604 (mod 131072): B = 1358016274 (mod 38654705664), clock 32, endpoint 1512317 + 43046721 z. -/
def route12 : Chain :=
  ⟨⟨1358016274, 38654705664⟩, 32, [], 32⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1358016274 38654705664 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 5220 (mod 131072): B = 1539682066 (mod 38654705664), clock 32, endpoint 5143871 + 129140163 z. -/
def route13 : Chain :=
  ⟨⟨1539682066, 38654705664⟩, 32, [], 32⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1539682066 38654705664 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 5671 (mod 131072): B = 1672687378 (mod 38654705664), clock 32, endpoint 16764671 + 387420489 z. -/
def route14 : Chain :=
  ⟨⟨1672687378, 38654705664⟩, 32, [], 32⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1672687378 38654705664 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 5764 (mod 131072): B = 1700114194 (mod 38654705664), clock 32, endpoint 17039558 + 387420489 z. -/
def route15 : Chain :=
  ⟨⟨1700114194, 38654705664⟩, 32, [], 32⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1700114194 38654705664 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 5839 (mod 131072): B = 1722232594 (mod 38654705664), clock 32, endpoint 51783725 + 1162261467 z. -/
def route16 : Chain :=
  ⟨⟨1722232594, 38654705664⟩, 32, [], 32⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1722232594 38654705664 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 6097 (mod 131072): B = 1798319890 (mod 38654705664), clock 32, endpoint 18023834 + 387420489 z. -/
def route17 : Chain :=
  ⟨⟨1798319890, 38654705664⟩, 32, [], 32⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1798319890 38654705664 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 6180 (mod 131072): B = 1822797586 (mod 38654705664), clock 32, endpoint 18269165 + 387420489 z. -/
def route18 : Chain :=
  ⟨⟨1822797586, 38654705664⟩, 32, [], 32⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1822797586 38654705664 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 6219 (mod 131072): B = 1834299154 (mod 38654705664), clock 32, endpoint 6128147 + 129140163 z. -/
def route19 : Chain :=
  ⟨⟨1834299154, 38654705664⟩, 32, [], 32⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1834299154 38654705664 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 6241 (mod 131072): B = 1840787218 (mod 38654705664), clock 32, endpoint 55348400 + 1162261467 z. -/
def route20 : Chain :=
  ⟨⟨1840787218, 38654705664⟩, 32, [], 32⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1840787218 38654705664 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 6405 (mod 131072): B = 1889152786 (mod 38654705664), clock 32, endpoint 56802647 + 1162261467 z. -/
def route21 : Chain :=
  ⟨⟨1889152786, 38654705664⟩, 32, [], 32⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1889152786 38654705664 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 6407 (mod 131072): B = 1889742610 (mod 38654705664), clock 32, endpoint 6313376 + 129140163 z. -/
def route22 : Chain :=
  ⟨⟨1889742610, 38654705664⟩, 32, [], 32⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1889742610 38654705664 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 6745 (mod 131072): B = 1989422866 (mod 38654705664), clock 32, endpoint 59817548 + 1162261467 z. -/
def route23 : Chain :=
  ⟨⟨1989422866, 38654705664⟩, 32, [], 32⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1989422866 38654705664 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 7199 (mod 131072): B = 2123312914 (mod 38654705664), clock 32, endpoint 7093703 + 129140163 z. -/
def route24 : Chain :=
  ⟨⟨2123312914, 38654705664⟩, 32, [], 32⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2123312914 38654705664 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 7743 (mod 131072): B = 2283745042 (mod 38654705664), clock 32, endpoint 22889054 + 387420489 z. -/
def route25 : Chain :=
  ⟨⟨2283745042, 38654705664⟩, 32, [], 32⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2283745042 38654705664 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 7972 (mod 131072): B = 2351279890 (mod 38654705664), clock 32, endpoint 7855310 + 129140163 z. -/
def route26 : Chain :=
  ⟨⟨2351279890, 38654705664⟩, 32, [], 32⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2351279890 38654705664 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 8159 (mod 131072): B = 2406428434 (mod 38654705664), clock 32, endpoint 24118661 + 387420489 z. -/
def route27 : Chain :=
  ⟨⟨2406428434, 38654705664⟩, 32, [], 32⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2406428434 38654705664 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 8591 (mod 131072): B = 2533830418 (mod 38654705664), clock 32, endpoint 76186676 + 1162261467 z. -/
def route28 : Chain :=
  ⟨⟨2533830418, 38654705664⟩, 32, [], 32⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2533830418 38654705664 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 8951 (mod 131072): B = 2639998738 (mod 38654705664), clock 32, endpoint 26459642 + 387420489 z. -/
def route29 : Chain :=
  ⟨⟨2639998738, 38654705664⟩, 32, [], 32⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2639998738 38654705664 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 9159 (mod 131072): B = 2701340434 (mod 38654705664), clock 32, endpoint 9024815 + 129140163 z. -/
def route30 : Chain :=
  ⟨⟨2701340434, 38654705664⟩, 32, [], 32⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2701340434 38654705664 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 9580 (mod 131072): B = 2825498386 (mod 38654705664), clock 32, endpoint 3146537 + 43046721 z. -/
def route31 : Chain :=
  ⟨⟨2825498386, 38654705664⟩, 32, [], 32⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2825498386 38654705664 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 9829 (mod 131072): B = 2898931474 (mod 38654705664), clock 32, endpoint 29054819 + 387420489 z. -/
def route32 : Chain :=
  ⟨⟨2898931474, 38654705664⟩, 32, [], 32⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2898931474 38654705664 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 9835 (mod 131072): B = 2900700946 (mod 38654705664), clock 32, endpoint 87217661 + 1162261467 z. -/
def route33 : Chain :=
  ⟨⟨2900700946, 38654705664⟩, 32, [], 32⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2900700946 38654705664 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 9951 (mod 131072): B = 2934910738 (mod 38654705664), clock 32, endpoint 9805142 + 129140163 z. -/
def route34 : Chain :=
  ⟨⟨2934910738, 38654705664⟩, 32, [], 32⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2934910738 38654705664 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 10535 (mod 131072): B = 3107139346 (mod 38654705664), clock 32, endpoint 31141604 + 387420489 z. -/
def route35 : Chain :=
  ⟨⟨3107139346, 38654705664⟩, 32, [], 32⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3107139346 38654705664 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 10629 (mod 131072): B = 3134861074 (mod 38654705664), clock 32, endpoint 10473149 + 129140163 z. -/
def route36 : Chain :=
  ⟨⟨3134861074, 38654705664⟩, 32, [], 32⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3134861074 38654705664 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 10689 (mod 131072): B = 3152555794 (mod 38654705664), clock 32, endpoint 94790378 + 1162261467 z. -/
def route37 : Chain :=
  ⟨⟨3152555794, 38654705664⟩, 32, [], 32⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3152555794 38654705664 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 10876 (mod 131072): B = 3207704338 (mod 38654705664), clock 32, endpoint 10716509 + 129140163 z. -/
def route38 : Chain :=
  ⟨⟨3207704338, 38654705664⟩, 32, [], 32⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3207704338 38654705664 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 10884 (mod 131072): B = 3210063634 (mod 38654705664), clock 32, endpoint 96519512 + 1162261467 z. -/
def route39 : Chain :=
  ⟨⟨3210063634, 38654705664⟩, 32, [], 32⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3210063634 38654705664 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 11092 (mod 131072): B = 3271405330 (mod 38654705664), clock 32, endpoint 32787974 + 387420489 z. -/
def route40 : Chain :=
  ⟨⟨3271405330, 38654705664⟩, 32, [], 32⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3271405330 38654705664 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 11381 (mod 131072): B = 3356634898 (mod 38654705664), clock 32, endpoint 100926587 + 1162261467 z. -/
def route41 : Chain :=
  ⟨⟨3356634898, 38654705664⟩, 32, [], 32⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3356634898 38654705664 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 11559 (mod 131072): B = 3409129234 (mod 38654705664), clock 32, endpoint 3796481 + 43046721 z. -/
def route42 : Chain :=
  ⟨⟨3409129234, 38654705664⟩, 32, [], 32⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3409129234 38654705664 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 11663 (mod 131072): B = 3439800082 (mod 38654705664), clock 32, endpoint 310281536 + 3486784401 z. -/
def route43 : Chain :=
  ⟨⟨3439800082, 38654705664⟩, 32, [], 32⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3439800082 38654705664 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 11713 (mod 131072): B = 3454545682 (mod 38654705664), clock 32, endpoint 311611637 + 3486784401 z. -/
def route44 : Chain :=
  ⟨⟨3454545682, 38654705664⟩, 32, [], 32⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3454545682 38654705664 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 12116 (mod 131072): B = 3573395218 (mod 38654705664), clock 32, endpoint 107444090 + 1162261467 z. -/
def route45 : Chain :=
  ⟨⟨3573395218, 38654705664⟩, 32, [], 32⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3573395218 38654705664 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 12285 (mod 131072): B = 3623235346 (mod 38654705664), clock 32, endpoint 980484041 + 10460353203 z. -/
def route46 : Chain :=
  ⟨⟨3623235346, 38654705664⟩, 32, [], 32⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3623235346 38654705664 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 12355 (mod 131072): B = 3643879186 (mod 38654705664), clock 32, endpoint 4057904 + 43046721 z. -/
def route47 : Chain :=
  ⟨⟨3643879186, 38654705664⟩, 32, [], 32⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3643879186 38654705664 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 12439 (mod 131072): B = 3668651794 (mod 38654705664), clock 32, endpoint 12256472 + 129140163 z. -/
def route48 : Chain :=
  ⟨⟨3668651794, 38654705664⟩, 32, [], 32⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3668651794 38654705664 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 12665 (mod 131072): B = 3735301906 (mod 38654705664), clock 32, endpoint 12479141 + 129140163 z. -/
def route49 : Chain :=
  ⟨⟨3735301906, 38654705664⟩, 32, [], 32⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3735301906 38654705664 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 12683 (mod 131072): B = 3740610322 (mod 38654705664), clock 32, endpoint 37490627 + 387420489 z. -/
def route50 : Chain :=
  ⟨⟨3740610322, 38654705664⟩, 32, [], 32⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3740610322 38654705664 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 12863 (mod 131072): B = 3793694482 (mod 38654705664), clock 32, endpoint 114068000 + 1162261467 z. -/
def route51 : Chain :=
  ⟨⟨3793694482, 38654705664⟩, 32, [], 32⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3793694482 38654705664 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 12909 (mod 131072): B = 3807260434 (mod 38654705664), clock 32, endpoint 38158634 + 387420489 z. -/
def route52 : Chain :=
  ⟨⟨3807260434, 38654705664⟩, 32, [], 32⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3807260434 38654705664 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 13117 (mod 131072): B = 3868602130 (mod 38654705664), clock 32, endpoint 12924479 + 129140163 z. -/
def route53 : Chain :=
  ⟨⟨3868602130, 38654705664⟩, 32, [], 32⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3868602130 38654705664 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 13549 (mod 131072): B = 3996004114 (mod 38654705664), clock 32, endpoint 40050335 + 387420489 z. -/
def route54 : Chain :=
  ⟨⟨3996004114, 38654705664⟩, 32, [], 32⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3996004114 38654705664 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 13815 (mod 131072): B = 4074450706 (mod 38654705664), clock 32, endpoint 40836575 + 387420489 z. -/
def route55 : Chain :=
  ⟨⟨4074450706, 38654705664⟩, 32, [], 32⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4074450706 38654705664 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 14041 (mod 131072): B = 4141100818 (mod 38654705664), clock 32, endpoint 41504582 + 387420489 z. -/
def route56 : Chain :=
  ⟨⟨4141100818, 38654705664⟩, 32, [], 32⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4141100818 38654705664 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 14315 (mod 131072): B = 4221906706 (mod 38654705664), clock 32, endpoint 42314465 + 387420489 z. -/
def route57 : Chain :=
  ⟨⟨4221906706, 38654705664⟩, 32, [], 32⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4221906706 38654705664 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 14551 (mod 131072): B = 4291505938 (mod 38654705664), clock 32, endpoint 14337344 + 129140163 z. -/
def route58 : Chain :=
  ⟨⟨4291505938, 38654705664⟩, 32, [], 32⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4291505938 38654705664 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 14839 (mod 131072): B = 4376440594 (mod 38654705664), clock 32, endpoint 4873700 + 43046721 z. -/
def route59 : Chain :=
  ⟨⟨4376440594, 38654705664⟩, 32, [], 32⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4376440594 38654705664 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 15019 (mod 131072): B = 4429524754 (mod 38654705664), clock 32, endpoint 44395337 + 387420489 z. -/
def route60 : Chain :=
  ⟨⟨4429524754, 38654705664⟩, 32, [], 32⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4429524754 38654705664 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 15060 (mod 131072): B = 4441616146 (mod 38654705664), clock 32, endpoint 14838842 + 129140163 z. -/
def route61 : Chain :=
  ⟨⟨4441616146, 38654705664⟩, 32, [], 32⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4441616146 38654705664 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 15065 (mod 131072): B = 4443090706 (mod 38654705664), clock 32, endpoint 4947923 + 43046721 z. -/
def route62 : Chain :=
  ⟨⟨4443090706, 38654705664⟩, 32, [], 32⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4443090706 38654705664 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 15076 (mod 131072): B = 4446334738 (mod 38654705664), clock 32, endpoint 44563817 + 387420489 z. -/
def route63 : Chain :=
  ⟨⟨4446334738, 38654705664⟩, 32, [], 32⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4446334738 38654705664 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 15083 (mod 131072): B = 4448399122 (mod 38654705664), clock 32, endpoint 133753520 + 1162261467 z. -/
def route64 : Chain :=
  ⟨⟨4448399122, 38654705664⟩, 32, [], 32⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4448399122 38654705664 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 15341 (mod 131072): B = 4524486418 (mod 38654705664), clock 32, endpoint 15115700 + 129140163 z. -/
def route65 : Chain :=
  ⟨⟨4524486418, 38654705664⟩, 32, [], 32⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4524486418 38654705664 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 15397 (mod 131072): B = 4541001490 (mod 38654705664), clock 32, endpoint 45512624 + 387420489 z. -/
def route66 : Chain :=
  ⟨⟨4541001490, 38654705664⟩, 32, [], 32⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4541001490 38654705664 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 15623 (mod 131072): B = 4607651602 (mod 38654705664), clock 32, endpoint 46180631 + 387420489 z. -/
def route67 : Chain :=
  ⟨⟨4607651602, 38654705664⟩, 32, [], 32⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4607651602 38654705664 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 16313 (mod 131072): B = 4811140882 (mod 38654705664), clock 32, endpoint 48220121 + 387420489 z. -/
def route68 : Chain :=
  ⟨⟨4811140882, 38654705664⟩, 32, [], 32⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4811140882 38654705664 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 16868 (mod 131072): B = 4974817042 (mod 38654705664), clock 32, endpoint 16620194 + 129140163 z. -/
def route69 : Chain :=
  ⟨⟨4974817042, 38654705664⟩, 32, [], 32⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4974817042 38654705664 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 17055 (mod 131072): B = 5029965586 (mod 38654705664), clock 32, endpoint 50413313 + 387420489 z. -/
def route70 : Chain :=
  ⟨⟨5029965586, 38654705664⟩, 32, [], 32⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5029965586 38654705664 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 17092 (mod 131072): B = 5040877330 (mod 38654705664), clock 32, endpoint 151568030 + 1162261467 z. -/
def route71 : Chain :=
  ⟨⟨5040877330, 38654705664⟩, 32, [], 32⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5040877330 38654705664 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 17415 (mod 131072): B = 5136133906 (mod 38654705664), clock 32, endpoint 17159132 + 129140163 z. -/
def route72 : Chain :=
  ⟨⟨5136133906, 38654705664⟩, 32, [], 32⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5136133906 38654705664 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 17431 (mod 131072): B = 5140852498 (mod 38654705664), clock 32, endpoint 463722185 + 3486784401 z. -/
def route73 : Chain :=
  ⟨⟨5140852498, 38654705664⟩, 32, [], 32⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5140852498 38654705664 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 18525 (mod 131072): B = 5463486226 (mod 38654705664), clock 32, endpoint 54758315 + 387420489 z. -/
def route74 : Chain :=
  ⟨⟨5463486226, 38654705664⟩, 32, [], 32⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5463486226 38654705664 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 18561 (mod 131072): B = 5474103058 (mod 38654705664), clock 32, endpoint 39996382520 + 282429536481 z. -/
def route75 : Chain :=
  ⟨⟨5474103058, 38654705664⟩, 32, [], 32⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5474103058 38654705664 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 18847 (mod 131072): B = 5558447890 (mod 38654705664), clock 32, endpoint 18570026 + 129140163 z. -/
def route76 : Chain :=
  ⟨⟨5558447890, 38654705664⟩, 32, [], 32⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5558447890 38654705664 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 19071 (mod 131072): B = 5624508178 (mod 38654705664), clock 32, endpoint 169116518 + 1162261467 z. -/
def route77 : Chain :=
  ⟨⟨5624508178, 38654705664⟩, 32, [], 32⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5624508178 38654705664 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 19132 (mod 131072): B = 5642497810 (mod 38654705664), clock 32, endpoint 18850826 + 129140163 z. -/
def route78 : Chain :=
  ⟨⟨5642497810, 38654705664⟩, 32, [], 32⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5642497810 38654705664 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 19420 (mod 131072): B = 5727432466 (mod 38654705664), clock 32, endpoint 6378194 + 43046721 z. -/
def route79 : Chain :=
  ⟨⟨5727432466, 38654705664⟩, 32, [], 32⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5727432466 38654705664 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 19475 (mod 131072): B = 5743652626 (mod 38654705664), clock 32, endpoint 6396257 + 43046721 z. -/
def route80 : Chain :=
  ⟨⟨5743652626, 38654705664⟩, 32, [], 32⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5743652626 38654705664 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 20271 (mod 131072): B = 5978402578 (mod 38654705664), clock 32, endpoint 59919113 + 387420489 z. -/
def route81 : Chain :=
  ⟨⟨5978402578, 38654705664⟩, 32, [], 32⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5978402578 38654705664 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 20581 (mod 131072): B = 6069825298 (mod 38654705664), clock 32, endpoint 20278469 + 129140163 z. -/
def route82 : Chain :=
  ⟨⟨6069825298, 38654705664⟩, 32, [], 32⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6069825298 38654705664 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 21173 (mod 131072): B = 6244413202 (mod 38654705664), clock 32, endpoint 187755689 + 1162261467 z. -/
def route83 : Chain :=
  ⟨⟨6244413202, 38654705664⟩, 32, [], 32⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6244413202 38654705664 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 21333 (mod 131072): B = 6291599122 (mod 38654705664), clock 32, endpoint 189174467 + 1162261467 z. -/
def route84 : Chain :=
  ⟨⟨6291599122, 38654705664⟩, 32, [], 32⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6291599122 38654705664 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 21335 (mod 131072): B = 6292188946 (mod 38654705664), clock 32, endpoint 21021356 + 129140163 z. -/
def route85 : Chain :=
  ⟨⟨6292188946, 38654705664⟩, 32, [], 32⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6292188946 38654705664 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 21373 (mod 131072): B = 6303395602 (mod 38654705664), clock 32, endpoint 21058796 + 129140163 z. -/
def route86 : Chain :=
  ⟨⟨6303395602, 38654705664⟩, 32, [], 32⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6303395602 38654705664 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 21899 (mod 131072): B = 6458519314 (mod 38654705664), clock 32, endpoint 194193389 + 1162261467 z. -/
def route87 : Chain :=
  ⟨⟨6458519314, 38654705664⟩, 32, [], 32⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6458519314 38654705664 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 22108 (mod 131072): B = 6520155922 (mod 38654705664), clock 32, endpoint 21782963 + 129140163 z. -/
def route88 : Chain :=
  ⟨⟨6520155922, 38654705664⟩, 32, [], 32⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6520155922 38654705664 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 22125 (mod 131072): B = 6525169426 (mod 38654705664), clock 32, endpoint 196197410 + 1162261467 z. -/
def route89 : Chain :=
  ⟨⟨6525169426, 38654705664⟩, 32, [], 32⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6525169426 38654705664 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 22748 (mod 131072): B = 6708899602 (mod 38654705664), clock 32, endpoint 201721772 + 1162261467 z. -/
def route90 : Chain :=
  ⟨⟨6708899602, 38654705664⟩, 32, [], 32⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6708899602 38654705664 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 23035 (mod 131072): B = 6793539346 (mod 38654705664), clock 32, endpoint 22696301 + 129140163 z. -/
def route91 : Chain :=
  ⟨⟨6793539346, 38654705664⟩, 32, [], 32⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6793539346 38654705664 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 23777 (mod 131072): B = 7012364050 (mod 38654705664), clock 32, endpoint 70282091 + 387420489 z. -/
def route92 : Chain :=
  ⟨⟨7012364050, 38654705664⟩, 32, [], 32⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7012364050 38654705664 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 23879 (mod 131072): B = 7042445074 (mod 38654705664), clock 32, endpoint 70583582 + 387420489 z. -/
def route93 : Chain :=
  ⟨⟨7042445074, 38654705664⟩, 32, [], 32⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7042445074 38654705664 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 24065 (mod 131072): B = 7097298706 (mod 38654705664), clock 32, endpoint 640200206 + 3486784401 z. -/
def route94 : Chain :=
  ⟨⟨7097298706, 38654705664⟩, 32, [], 32⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7097298706 38654705664 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 24087 (mod 131072): B = 7103786770 (mod 38654705664), clock 32, endpoint 23732795 + 129140163 z. -/
def route95 : Chain :=
  ⟨⟨7103786770, 38654705664⟩, 32, [], 32⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7103786770 38654705664 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 24267 (mod 131072): B = 7156870930 (mod 38654705664), clock 32, endpoint 71730425 + 387420489 z. -/
def route96 : Chain :=
  ⟨⟨7156870930, 38654705664⟩, 32, [], 32⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7156870930 38654705664 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 24277 (mod 131072): B = 7159820050 (mod 38654705664), clock 32, endpoint 23919995 + 129140163 z. -/
def route97 : Chain :=
  ⟨⟨7159820050, 38654705664⟩, 32, [], 32⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7159820050 38654705664 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 25105 (mod 131072): B = 7404007186 (mod 38654705664), clock 32, endpoint 24735791 + 129140163 z. -/
def route98 : Chain :=
  ⟨⟨7404007186, 38654705664⟩, 32, [], 32⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7404007186 38654705664 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 25291 (mod 131072): B = 7458860818 (mod 38654705664), clock 32, endpoint 224271443 + 1162261467 z. -/
def route99 : Chain :=
  ⟨⟨7458860818, 38654705664⟩, 32, [], 32⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7458860818 38654705664 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 25989 (mod 131072): B = 7664709394 (mod 38654705664), clock 32, endpoint 76820285 + 387420489 z. -/
def route100 : Chain :=
  ⟨⟨7664709394, 38654705664⟩, 32, [], 32⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7664709394 38654705664 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 26063 (mod 131072): B = 7686532882 (mod 38654705664), clock 32, endpoint 693351110 + 3486784401 z. -/
def route101 : Chain :=
  ⟨⟨7686532882, 38654705664⟩, 32, [], 32⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7686532882 38654705664 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 26084 (mod 131072): B = 7692726034 (mod 38654705664), clock 32, endpoint 77101085 + 387420489 z. -/
def route102 : Chain :=
  ⟨⟨7692726034, 38654705664⟩, 32, [], 32⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7692726034 38654705664 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 26085 (mod 131072): B = 7693020946 (mod 38654705664), clock 32, endpoint 25701347 + 129140163 z. -/
def route103 : Chain :=
  ⟨⟨7693020946, 38654705664⟩, 32, [], 32⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7693020946 38654705664 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 26817 (mod 131072): B = 7908896530 (mod 38654705664), clock 32, endpoint 713409059 + 3486784401 z. -/
def route104 : Chain :=
  ⟨⟨7908896530, 38654705664⟩, 32, [], 32⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7908896530 38654705664 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 26939 (mod 131072): B = 7944875794 (mod 38654705664), clock 32, endpoint 8847587 + 43046721 z. -/
def route105 : Chain :=
  ⟨⟨7944875794, 38654705664⟩, 32, [], 32⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7944875794 38654705664 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 27509 (mod 131072): B = 8112975634 (mod 38654705664), clock 32, endpoint 81313076 + 387420489 z. -/
def route106 : Chain :=
  ⟨⟨8112975634, 38654705664⟩, 32, [], 32⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8112975634 38654705664 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 27819 (mod 131072): B = 8204398354 (mod 38654705664), clock 32, endpoint 27409790 + 129140163 z. -/
def route107 : Chain :=
  ⟨⟨8204398354, 38654705664⟩, 32, [], 32⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8204398354 38654705664 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 27837 (mod 131072): B = 8209706770 (mod 38654705664), clock 32, endpoint 82282574 + 387420489 z. -/
def route108 : Chain :=
  ⟨⟨8209706770, 38654705664⟩, 32, [], 32⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8209706770 38654705664 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 28063 (mod 131072): B = 8276356882 (mod 38654705664), clock 32, endpoint 82950581 + 387420489 z. -/
def route109 : Chain :=
  ⟨⟨8276356882, 38654705664⟩, 32, [], 32⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8276356882 38654705664 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 28235 (mod 131072): B = 8327081746 (mod 38654705664), clock 32, endpoint 27819659 + 129140163 z. -/
def route110 : Chain :=
  ⟨⟨8327081746, 38654705664⟩, 32, [], 32⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8327081746 38654705664 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 28692 (mod 131072): B = 8461856530 (mod 38654705664), clock 32, endpoint 9423308 + 43046721 z. -/
def route111 : Chain :=
  ⟨⟨8461856530, 38654705664⟩, 32, [], 32⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8461856530 38654705664 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 28753 (mod 131072): B = 8479846162 (mod 38654705664), clock 32, endpoint 84990071 + 387420489 z. -/
def route112 : Chain :=
  ⟨⟨8479846162, 38654705664⟩, 32, [], 32⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8479846162 38654705664 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 28797 (mod 131072): B = 8492822290 (mod 38654705664), clock 32, endpoint 255360377 + 1162261467 z. -/
def route113 : Chain :=
  ⟨⟨8492822290, 38654705664⟩, 32, [], 32⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8492822290 38654705664 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 29195 (mod 131072): B = 8610197266 (mod 38654705664), clock 32, endpoint 86296529 + 387420489 z. -/
def route114 : Chain :=
  ⟨⟨8610197266, 38654705664⟩, 32, [], 32⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8610197266 38654705664 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 29469 (mod 131072): B = 8691003154 (mod 38654705664), clock 32, endpoint 87106412 + 387420489 z. -/
def route115 : Chain :=
  ⟨⟨8691003154, 38654705664⟩, 32, [], 32⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8691003154 38654705664 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 29479 (mod 131072): B = 8693952274 (mod 38654705664), clock 32, endpoint 29045324 + 129140163 z. -/
def route116 : Chain :=
  ⟨⟨8693952274, 38654705664⟩, 32, [], 32⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8693952274 38654705664 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 29495 (mod 131072): B = 8698670866 (mod 38654705664), clock 32, endpoint 87183263 + 387420489 z. -/
def route117 : Chain :=
  ⟨⟨8698670866, 38654705664⟩, 32, [], 32⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8698670866 38654705664 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 29591 (mod 131072): B = 8726982418 (mod 38654705664), clock 32, endpoint 29155673 + 129140163 z. -/
def route118 : Chain :=
  ⟨⟨8726982418, 38654705664⟩, 32, [], 32⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8726982418 38654705664 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 29988 (mod 131072): B = 8844062482 (mod 38654705664), clock 32, endpoint 29546822 + 129140163 z. -/
def route119 : Chain :=
  ⟨⟨8844062482, 38654705664⟩, 32, [], 32⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8844062482 38654705664 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 30081 (mod 131072): B = 8871489298 (mod 38654705664), clock 32, endpoint 800238161 + 3486784401 z. -/
def route120 : Chain :=
  ⟨⟨8871489298, 38654705664⟩, 32, [], 32⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8871489298 38654705664 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 30219 (mod 131072): B = 8912187154 (mod 38654705664), clock 32, endpoint 9924806 + 43046721 z. -/
def route121 : Chain :=
  ⟨⟨8912187154, 38654705664⟩, 32, [], 32⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8912187154 38654705664 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 30223 (mod 131072): B = 8913366802 (mod 38654705664), clock 32, endpoint 89335073 + 387420489 z. -/
def route122 : Chain :=
  ⟨⟨8913366802, 38654705664⟩, 32, [], 32⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8913366802 38654705664 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 30468 (mod 131072): B = 8985620242 (mod 38654705664), clock 32, endpoint 90059240 + 387420489 z. -/
def route123 : Chain :=
  ⟨⟨8985620242, 38654705664⟩, 32, [], 32⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8985620242 38654705664 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 30551 (mod 131072): B = 9010097938 (mod 38654705664), clock 32, endpoint 90304571 + 387420489 z. -/
def route124 : Chain :=
  ⟨⟨9010097938, 38654705664⟩, 32, [], 32⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9010097938 38654705664 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 31372 (mod 131072): B = 9252220690 (mod 38654705664), clock 32, endpoint 3434492 + 14348907 z. -/
def route125 : Chain :=
  ⟨⟨9252220690, 38654705664⟩, 32, [], 32⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9252220690 38654705664 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 31577 (mod 131072): B = 9312677650 (mod 38654705664), clock 32, endpoint 10370801 + 43046721 z. -/
def route126 : Chain :=
  ⟨⟨9312677650, 38654705664⟩, 32, [], 32⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9312677650 38654705664 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 31700 (mod 131072): B = 9348951826 (mod 38654705664), clock 32, endpoint 93700766 + 387420489 z. -/
def route127 : Chain :=
  ⟨⟨9348951826, 38654705664⟩, 32, [], 32⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9348951826 38654705664 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 31967 (mod 131072): B = 9427693330 (mod 38654705664), clock 32, endpoint 31496654 + 129140163 z. -/
def route128 : Chain :=
  ⟨⟨9427693330, 38654705664⟩, 32, [], 32⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9427693330 38654705664 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 32193 (mod 131072): B = 9494343442 (mod 38654705664), clock 32, endpoint 285473900 + 1162261467 z. -/
def route129 : Chain :=
  ⟨⟨9494343442, 38654705664⟩, 32, [], 32⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9494343442 38654705664 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 32343 (mod 131072): B = 9538580242 (mod 38654705664), clock 32, endpoint 31867112 + 129140163 z. -/
def route130 : Chain :=
  ⟨⟨9538580242, 38654705664⟩, 32, [], 32⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9538580242 38654705664 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 32447 (mod 131072): B = 9569251090 (mod 38654705664), clock 32, endpoint 95908736 + 387420489 z. -/
def route131 : Chain :=
  ⟨⟨9569251090, 38654705664⟩, 32, [], 32⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9569251090 38654705664 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 32485 (mod 131072): B = 9580457746 (mod 38654705664), clock 32, endpoint 96021056 + 387420489 z. -/
def route132 : Chain :=
  ⟨⟨9580457746, 38654705664⟩, 32, [], 32⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9580457746 38654705664 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 32529 (mod 131072): B = 9593433874 (mod 38654705664), clock 32, endpoint 288453332 + 1162261467 z. -/
def route133 : Chain :=
  ⟨⟨9593433874, 38654705664⟩, 32, [], 32⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9593433874 38654705664 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 32569 (mod 131072): B = 9605230354 (mod 38654705664), clock 32, endpoint 32089781 + 129140163 z. -/
def route134 : Chain :=
  ⟨⟨9605230354, 38654705664⟩, 32, [], 32⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9605230354 38654705664 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 32925 (mod 131072): B = 9710219026 (mod 38654705664), clock 32, endpoint 97321601 + 387420489 z. -/
def route135 : Chain :=
  ⟨⟨9710219026, 38654705664⟩, 32, [], 32⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9710219026 38654705664 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 32985 (mod 131072): B = 9727913746 (mod 38654705664), clock 32, endpoint 32499650 + 129140163 z. -/
def route136 : Chain :=
  ⟨⟨9727913746, 38654705664⟩, 32, [], 32⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9727913746 38654705664 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 33095 (mod 131072): B = 9760354066 (mod 38654705664), clock 32, endpoint 293472254 + 1162261467 z. -/
def route137 : Chain :=
  ⟨⟨9760354066, 38654705664⟩, 32, [], 32⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9760354066 38654705664 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 33220 (mod 131072): B = 9797218066 (mod 38654705664), clock 32, endpoint 98193557 + 387420489 z. -/
def route138 : Chain :=
  ⟨⟨9797218066, 38654705664⟩, 32, [], 32⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9797218066 38654705664 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 33465 (mod 131072): B = 9869471506 (mod 38654705664), clock 32, endpoint 98917724 + 387420489 z. -/
def route139 : Chain :=
  ⟨⟨9869471506, 38654705664⟩, 32, [], 32⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9869471506 38654705664 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 33660 (mod 131072): B = 9926979346 (mod 38654705664), clock 32, endpoint 895446920 + 3486784401 z. -/
def route140 : Chain :=
  ⟨⟨9926979346, 38654705664⟩, 32, [], 32⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9926979346 38654705664 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 33679 (mod 131072): B = 9932582674 (mod 38654705664), clock 32, endpoint 99550262 + 387420489 z. -/
def route141 : Chain :=
  ⟨⟨9932582674, 38654705664⟩, 32, [], 32⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9932582674 38654705664 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 34460 (mod 131072): B = 10162908946 (mod 38654705664), clock 32, endpoint 11317637 + 43046721 z. -/
def route142 : Chain :=
  ⟨⟨10162908946, 38654705664⟩, 32, [], 32⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10162908946 38654705664 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 34589 (mod 131072): B = 10200952594 (mod 38654705664), clock 32, endpoint 306720074 + 1162261467 z. -/
def route143 : Chain :=
  ⟨⟨10200952594, 38654705664⟩, 32, [], 32⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10200952594 38654705664 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 34923 (mod 131072): B = 10299453202 (mod 38654705664), clock 32, endpoint 103227257 + 387420489 z. -/
def route144 : Chain :=
  ⟨⟨10299453202, 38654705664⟩, 32, [], 32⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10299453202 38654705664 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 35199 (mod 131072): B = 10380848914 (mod 38654705664), clock 32, endpoint 104043053 + 387420489 z. -/
def route145 : Chain :=
  ⟨⟨10380848914, 38654705664⟩, 32, [], 32⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10380848914 38654705664 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 35463 (mod 131072): B = 10458705682 (mod 38654705664), clock 32, endpoint 104823380 + 387420489 z. -/
def route146 : Chain :=
  ⟨⟨10458705682, 38654705664⟩, 32, [], 32⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10458705682 38654705664 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 35941 (mod 131072): B = 10599673618 (mod 38654705664), clock 32, endpoint 106236245 + 387420489 z. -/
def route147 : Chain :=
  ⟨⟨10599673618, 38654705664⟩, 32, [], 32⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10599673618 38654705664 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 36317 (mod 131072): B = 10710560530 (mod 38654705664), clock 32, endpoint 966128573 + 3486784401 z. -/
def route148 : Chain :=
  ⟨⟨10710560530, 38654705664⟩, 32, [], 32⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10710560530 38654705664 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 36487 (mod 131072): B = 10760695570 (mod 38654705664), clock 32, endpoint 323550308 + 1162261467 z. -/
def route149 : Chain :=
  ⟨⟨10760695570, 38654705664⟩, 32, [], 32⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10760695570 38654705664 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 37053 (mod 131072): B = 10927615762 (mod 38654705664), clock 32, endpoint 328569230 + 1162261467 z. -/
def route150 : Chain :=
  ⟨⟨10927615762, 38654705664⟩, 32, [], 32⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10927615762 38654705664 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 37423 (mod 131072): B = 11036733202 (mod 38654705664), clock 32, endpoint 110616716 + 387420489 z. -/
def route151 : Chain :=
  ⟨⟨11036733202, 38654705664⟩, 32, [], 32⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11036733202 38654705664 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 37733 (mod 131072): B = 11128155922 (mod 38654705664), clock 32, endpoint 37177670 + 129140163 z. -/
def route152 : Chain :=
  ⟨⟨11128155922, 38654705664⟩, 32, [], 32⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11128155922 38654705664 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 38244 (mod 131072): B = 11278855954 (mod 38654705664), clock 32, endpoint 37681139 + 129140163 z. -/
def route153 : Chain :=
  ⟨⟨11278855954, 38654705664⟩, 32, [], 32⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11278855954 38654705664 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 39407 (mod 131072): B = 11621838610 (mod 38654705664), clock 32, endpoint 349442972 + 1162261467 z. -/
def route154 : Chain :=
  ⟨⟨11621838610, 38654705664⟩, 32, [], 32⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11621838610 38654705664 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 39431 (mod 131072): B = 11628916498 (mod 38654705664), clock 32, endpoint 38850644 + 129140163 z. -/
def route155 : Chain :=
  ⟨⟨11628916498, 38654705664⟩, 32, [], 32⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11628916498 38654705664 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 39436 (mod 131072): B = 11630391058 (mod 38654705664), clock 32, endpoint 12951857 + 43046721 z. -/
def route156 : Chain :=
  ⟨⟨11630391058, 38654705664⟩, 32, [], 32⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11630391058 38654705664 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 39447 (mod 131072): B = 11633635090 (mod 38654705664), clock 32, endpoint 116599223 + 387420489 z. -/
def route157 : Chain :=
  ⟨⟨11633635090, 38654705664⟩, 32, [], 32⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11633635090 38654705664 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 39993 (mod 131072): B = 11794657042 (mod 38654705664), clock 32, endpoint 354639242 + 1162261467 z. -/
def route158 : Chain :=
  ⟨⟨11794657042, 38654705664⟩, 32, [], 32⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11794657042 38654705664 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 40223 (mod 131072): B = 11862486802 (mod 38654705664), clock 32, endpoint 39630971 + 129140163 z. -/
def route159 : Chain :=
  ⟨⟨11862486802, 38654705664⟩, 32, [], 32⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11862486802 38654705664 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 40391 (mod 131072): B = 11912032018 (mod 38654705664), clock 32, endpoint 119389484 + 387420489 z. -/
def route160 : Chain :=
  ⟨⟨11912032018, 38654705664⟩, 32, [], 32⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11912032018 38654705664 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 41239 (mod 131072): B = 12162117394 (mod 38654705664), clock 32, endpoint 40631996 + 129140163 z. -/
def route161 : Chain :=
  ⟨⟨12162117394, 38654705664⟩, 32, [], 32⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12162117394 38654705664 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 41415 (mod 131072): B = 12214021906 (mod 38654705664), clock 32, endpoint 13601801 + 43046721 z. -/
def route162 : Chain :=
  ⟨⟨12214021906, 38654705664⟩, 32, [], 32⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12214021906 38654705664 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 41692 (mod 131072): B = 12295712530 (mod 38654705664), clock 32, endpoint 123234959 + 387420489 z. -/
def route163 : Chain :=
  ⟨⟨12295712530, 38654705664⟩, 32, [], 32⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12295712530 38654705664 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 41955 (mod 131072): B = 12373274386 (mod 38654705664), clock 32, endpoint 41337443 + 129140163 z. -/
def route164 : Chain :=
  ⟨⟨12373274386, 38654705664⟩, 32, [], 32⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12373274386 38654705664 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 42295 (mod 131072): B = 12473544466 (mod 38654705664), clock 32, endpoint 41672432 + 129140163 z. -/
def route165 : Chain :=
  ⟨⟨12473544466, 38654705664⟩, 32, [], 32⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12473544466 38654705664 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 42716 (mod 131072): B = 12597702418 (mod 38654705664), clock 32, endpoint 14029076 + 43046721 z. -/
def route166 : Chain :=
  ⟨⟨12597702418, 38654705664⟩, 32, [], 32⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12597702418 38654705664 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 42747 (mod 131072): B = 12606844690 (mod 38654705664), clock 32, endpoint 42117770 + 129140163 z. -/
def route167 : Chain :=
  ⟨⟨12606844690, 38654705664⟩, 32, [], 32⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12606844690 38654705664 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 42973 (mod 131072): B = 12673494802 (mod 38654705664), clock 32, endpoint 42340439 + 129140163 z. -/
def route168 : Chain :=
  ⟨⟨12673494802, 38654705664⟩, 32, [], 32⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12673494802 38654705664 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 43191 (mod 131072): B = 12737785618 (mod 38654705664), clock 32, endpoint 127665677 + 387420489 z. -/
def route169 : Chain :=
  ⟨⟨12737785618, 38654705664⟩, 32, [], 32⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12737785618 38654705664 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 43781 (mod 131072): B = 12911783698 (mod 38654705664), clock 32, endpoint 1164686303 + 3486784401 z. -/
def route170 : Chain :=
  ⟨⟨12911783698, 38654705664⟩, 32, [], 32⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12911783698 38654705664 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 44217 (mod 131072): B = 13040365330 (mod 38654705664), clock 32, endpoint 43566104 + 129140163 z. -/
def route171 : Chain :=
  ⟨⟨13040365330, 38654705664⟩, 32, [], 32⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13040365330 38654705664 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 44355 (mod 131072): B = 13081063186 (mod 38654705664), clock 32, endpoint 14567357 + 43046721 z. -/
def route172 : Chain :=
  ⟨⟨13081063186, 38654705664⟩, 32, [], 32⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13081063186 38654705664 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 44500 (mod 131072): B = 13123825426 (mod 38654705664), clock 32, endpoint 43844933 + 129140163 z. -/
def route173 : Chain :=
  ⟨⟨13123825426, 38654705664⟩, 32, [], 32⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13123825426 38654705664 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 44545 (mod 131072): B = 13137096466 (mod 38654705664), clock 32, endpoint 395003423 + 1162261467 z. -/
def route174 : Chain :=
  ⟨⟨13137096466, 38654705664⟩, 32, [], 32⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13137096466 38654705664 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 44875 (mod 131072): B = 13234417426 (mod 38654705664), clock 32, endpoint 132643217 + 387420489 z. -/
def route175 : Chain :=
  ⟨⟨13234417426, 38654705664⟩, 32, [], 32⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13234417426 38654705664 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 44893 (mod 131072): B = 13239725842 (mod 38654705664), clock 32, endpoint 398089262 + 1162261467 z. -/
def route176 : Chain :=
  ⟨⟨13239725842, 38654705664⟩, 32, [], 32⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13239725842 38654705664 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 45391 (mod 131072): B = 13386592018 (mod 38654705664), clock 32, endpoint 402505202 + 1162261467 z. -/
def route177 : Chain :=
  ⟨⟨13386592018, 38654705664⟩, 32, [], 32⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13386592018 38654705664 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 45905 (mod 131072): B = 13538176786 (mod 38654705664), clock 32, endpoint 135687674 + 387420489 z. -/
def route178 : Chain :=
  ⟨⟨13538176786, 38654705664⟩, 32, [], 32⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13538176786 38654705664 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 46628 (mod 131072): B = 13751398162 (mod 38654705664), clock 32, endpoint 137824706 + 387420489 z. -/
def route179 : Chain :=
  ⟨⟨13751398162, 38654705664⟩, 32, [], 32⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13751398162 38654705664 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 46731 (mod 131072): B = 13781774098 (mod 38654705664), clock 32, endpoint 15347684 + 43046721 z. -/
def route180 : Chain :=
  ⟨⟨13781774098, 38654705664⟩, 32, [], 32⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13781774098 38654705664 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 47685 (mod 131072): B = 14063120146 (mod 38654705664), clock 32, endpoint 46982990 + 129140163 z. -/
def route181 : Chain :=
  ⟨⟨14063120146, 38654705664⟩, 32, [], 32⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14063120146 38654705664 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 48139 (mod 131072): B = 14197010194 (mod 38654705664), clock 32, endpoint 47430299 + 129140163 z. -/
def route182 : Chain :=
  ⟨⟨14197010194, 38654705664⟩, 32, [], 32⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14197010194 38654705664 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 48175 (mod 131072): B = 14207627026 (mod 38654705664), clock 32, endpoint 47465768 + 129140163 z. -/
def route183 : Chain :=
  ⟨⟨14207627026, 38654705664⟩, 32, [], 32⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14207627026 38654705664 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 48476 (mod 131072): B = 14296395538 (mod 38654705664), clock 32, endpoint 143286995 + 387420489 z. -/
def route184 : Chain :=
  ⟨⟨14296395538, 38654705664⟩, 32, [], 32⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14296395538 38654705664 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 48607 (mod 131072): B = 14335029010 (mod 38654705664), clock 32, endpoint 143674202 + 387420489 z. -/
def route185 : Chain :=
  ⟨⟨14335029010, 38654705664⟩, 32, [], 32⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14335029010 38654705664 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 48619 (mod 131072): B = 14338567954 (mod 38654705664), clock 32, endpoint 143709671 + 387420489 z. -/
def route186 : Chain :=
  ⟨⟨14338567954, 38654705664⟩, 32, [], 32⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14338567954 38654705664 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 49476 (mod 131072): B = 14591307538 (mod 38654705664), clock 32, endpoint 48747593 + 129140163 z. -/
def route187 : Chain :=
  ⟨⟨14591307538, 38654705664⟩, 32, [], 32⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14591307538 38654705664 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 50372 (mod 131072): B = 14855548690 (mod 38654705664), clock 32, endpoint 148891160 + 387420489 z. -/
def route188 : Chain :=
  ⟨⟨14855548690, 38654705664⟩, 32, [], 32⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14855548690 38654705664 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 50437 (mod 131072): B = 14874717970 (mod 38654705664), clock 32, endpoint 49694429 + 129140163 z. -/
def route189 : Chain :=
  ⟨⟨14874717970, 38654705664⟩, 32, [], 32⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14874717970 38654705664 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 50455 (mod 131072): B = 14880026386 (mod 38654705664), clock 32, endpoint 149136491 + 387420489 z. -/
def route190 : Chain :=
  ⟨⟨14880026386, 38654705664⟩, 32, [], 32⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14880026386 38654705664 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 50529 (mod 131072): B = 14901849874 (mod 38654705664), clock 32, endpoint 149355218 + 387420489 z. -/
def route191 : Chain :=
  ⟨⟨14901849874, 38654705664⟩, 32, [], 32⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14901849874 38654705664 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 50777 (mod 131072): B = 14974988050 (mod 38654705664), clock 32, endpoint 50029418 + 129140163 z. -/
def route192 : Chain :=
  ⟨⟨14974988050, 38654705664⟩, 32, [], 32⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14974988050 38654705664 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 51132 (mod 131072): B = 15079681810 (mod 38654705664), clock 32, endpoint 4080714005 + 10460353203 z. -/
def route193 : Chain :=
  ⟨⟨15079681810, 38654705664⟩, 32, [], 32⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15079681810 38654705664 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 51455 (mod 131072): B = 15174938386 (mod 38654705664), clock 32, endpoint 50697425 + 129140163 z. -/
def route194 : Chain :=
  ⟨⟨15174938386, 38654705664⟩, 32, [], 32⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15174938386 38654705664 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 51707 (mod 131072): B = 15249256210 (mod 38654705664), clock 32, endpoint 16981904 + 43046721 z. -/
def route195 : Chain :=
  ⟨⟨15249256210, 38654705664⟩, 32, [], 32⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15249256210 38654705664 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 51949 (mod 131072): B = 15320624914 (mod 38654705664), clock 32, endpoint 153552431 + 387420489 z. -/
def route196 : Chain :=
  ⟨⟨15320624914, 38654705664⟩, 32, [], 32⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15320624914 38654705664 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 51964 (mod 131072): B = 15325048594 (mod 38654705664), clock 32, endpoint 51198923 + 129140163 z. -/
def route197 : Chain :=
  ⟨⟨15325048594, 38654705664⟩, 32, [], 32⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15325048594 38654705664 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 52351 (mod 131072): B = 15439179538 (mod 38654705664), clock 32, endpoint 154740656 + 387420489 z. -/
def route198 : Chain :=
  ⟨⟨15439179538, 38654705664⟩, 32, [], 32⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15439179538 38654705664 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 52356 (mod 131072): B = 15440654098 (mod 38654705664), clock 32, endpoint 464266304 + 1162261467 z. -/
def route199 : Chain :=
  ⟨⟨15440654098, 38654705664⟩, 32, [], 32⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15440654098 38654705664 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 52357 (mod 131072): B = 15440949010 (mod 38654705664), clock 32, endpoint 464275172 + 1162261467 z. -/
def route200 : Chain :=
  ⟨⟨15440949010, 38654705664⟩, 32, [], 32⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15440949010 38654705664 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 52380 (mod 131072): B = 15447731986 (mod 38654705664), clock 32, endpoint 51608792 + 129140163 z. -/
def route201 : Chain :=
  ⟨⟨15447731986, 38654705664⟩, 32, [], 32⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15447731986 38654705664 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 52495 (mod 131072): B = 15481646866 (mod 38654705664), clock 32, endpoint 465498866 + 1162261467 z. -/
def route202 : Chain :=
  ⟨⟨15481646866, 38654705664⟩, 32, [], 32⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15481646866 38654705664 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 52829 (mod 131072): B = 15580147474 (mod 38654705664), clock 32, endpoint 156153521 + 387420489 z. -/
def route203 : Chain :=
  ⟨⟨15580147474, 38654705664⟩, 32, [], 32⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15580147474 38654705664 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 53124 (mod 131072): B = 15667146514 (mod 38654705664), clock 32, endpoint 157025477 + 387420489 z. -/
def route204 : Chain :=
  ⟨⟨15667146514, 38654705664⟩, 32, [], 32⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15667146514 38654705664 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 53340 (mod 131072): B = 15730847506 (mod 38654705664), clock 32, endpoint 157663928 + 387420489 z. -/
def route205 : Chain :=
  ⟨⟨15730847506, 38654705664⟩, 32, [], 32⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15730847506 38654705664 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 54335 (mod 131072): B = 16024284946 (mod 38654705664), clock 32, endpoint 481814792 + 1162261467 z. -/
def route206 : Chain :=
  ⟨⟨16024284946, 38654705664⟩, 32, [], 32⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16024284946 38654705664 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 54359 (mod 131072): B = 16031362834 (mod 38654705664), clock 32, endpoint 53558624 + 129140163 z. -/
def route207 : Chain :=
  ⟨⟨16031362834, 38654705664⟩, 32, [], 32⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16031362834 38654705664 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 54364 (mod 131072): B = 16032837394 (mod 38654705664), clock 32, endpoint 17854517 + 43046721 z. -/
def route208 : Chain :=
  ⟨⟨16032837394, 38654705664⟩, 32, [], 32⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16032837394 38654705664 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 54395 (mod 131072): B = 16041979666 (mod 38654705664), clock 32, endpoint 53594093 + 129140163 z. -/
def route209 : Chain :=
  ⟨⟨16041979666, 38654705664⟩, 32, [], 32⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16041979666 38654705664 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 54613 (mod 131072): B = 16106270482 (mod 38654705664), clock 32, endpoint 161426639 + 387420489 z. -/
def route210 : Chain :=
  ⟨⟨16106270482, 38654705664⟩, 32, [], 32⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16106270482 38654705664 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 55103 (mod 131072): B = 16250777362 (mod 38654705664), clock 32, endpoint 162874973 + 387420489 z. -/
def route211 : Chain :=
  ⟨⟨16250777362, 38654705664⟩, 32, [], 32⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16250777362 38654705664 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 55147 (mod 131072): B = 16263753490 (mod 38654705664), clock 32, endpoint 489015083 + 1162261467 z. -/
def route212 : Chain :=
  ⟨⟨16263753490, 38654705664⟩, 32, [], 32⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16263753490 38654705664 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 55149 (mod 131072): B = 16264343314 (mod 38654705664), clock 32, endpoint 54336980 + 129140163 z. -/
def route213 : Chain :=
  ⟨⟨16264343314, 38654705664⟩, 32, [], 32⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16264343314 38654705664 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 55413 (mod 131072): B = 16342200082 (mod 38654705664), clock 32, endpoint 54597089 + 129140163 z. -/
def route214 : Chain :=
  ⟨⟨16342200082, 38654705664⟩, 32, [], 32⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16342200082 38654705664 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 55660 (mod 131072): B = 16415043346 (mod 38654705664), clock 32, endpoint 54840449 + 129140163 z. -/
def route215 : Chain :=
  ⟨⟨16415043346, 38654705664⟩, 32, [], 32⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16415043346 38654705664 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 55845 (mod 131072): B = 16469602066 (mod 38654705664), clock 32, endpoint 165068165 + 387420489 z. -/
def route216 : Chain :=
  ⟨⟨16469602066, 38654705664⟩, 32, [], 32⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16469602066 38654705664 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 56071 (mod 131072): B = 16536252178 (mod 38654705664), clock 32, endpoint 165736172 + 387420489 z. -/
def route217 : Chain :=
  ⟨⟨16536252178, 38654705664⟩, 32, [], 32⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16536252178 38654705664 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 56143 (mod 131072): B = 16557485842 (mod 38654705664), clock 32, endpoint 497846963 + 1162261467 z. -/
def route218 : Chain :=
  ⟨⟨16557485842, 38654705664⟩, 32, [], 32⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16557485842 38654705664 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 56900 (mod 131072): B = 16780734226 (mod 38654705664), clock 32, endpoint 504559550 + 1162261467 z. -/
def route219 : Chain :=
  ⟨⟨16780734226, 38654705664⟩, 32, [], 32⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16780734226 38654705664 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 56901 (mod 131072): B = 16781029138 (mod 38654705664), clock 32, endpoint 168189473 + 387420489 z. -/
def route220 : Chain :=
  ⟨⟨16781029138, 38654705664⟩, 32, [], 32⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16781029138 38654705664 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 57167 (mod 131072): B = 16859475730 (mod 38654705664), clock 32, endpoint 1520781392 + 3486784401 z. -/
def route221 : Chain :=
  ⟨⟨16859475730, 38654705664⟩, 32, [], 32⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16859475730 38654705664 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 57639 (mod 131072): B = 16998674194 (mod 38654705664), clock 32, endpoint 56790281 + 129140163 z. -/
def route222 : Chain :=
  ⟨⟨16998674194, 38654705664⟩, 32, [], 32⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16998674194 38654705664 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 57675 (mod 131072): B = 17009291026 (mod 38654705664), clock 32, endpoint 56825750 + 129140163 z. -/
def route223 : Chain :=
  ⟨⟨17009291026, 38654705664⟩, 32, [], 32⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17009291026 38654705664 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 57927 (mod 131072): B = 17083608850 (mod 38654705664), clock 32, endpoint 19024679 + 43046721 z. -/
def route224 : Chain :=
  ⟨⟨17083608850, 38654705664⟩, 32, [], 32⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17083608850 38654705664 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 58333 (mod 131072): B = 17203343122 (mod 38654705664), clock 32, endpoint 172422155 + 387420489 z. -/
def route225 : Chain :=
  ⟨⟨17203343122, 38654705664⟩, 32, [], 32⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17203343122 38654705664 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 58879 (mod 131072): B = 17364365074 (mod 38654705664), clock 32, endpoint 522108038 + 1162261467 z. -/
def route226 : Chain :=
  ⟨⟨17364365074, 38654705664⟩, 32, [], 32⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17364365074 38654705664 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 58892 (mod 131072): B = 17368198930 (mod 38654705664), clock 32, endpoint 19341605 + 43046721 z. -/
def route227 : Chain :=
  ⟨⟨17368198930, 38654705664⟩, 32, [], 32⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17368198930 38654705664 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 58919 (mod 131072): B = 17376161554 (mod 38654705664), clock 32, endpoint 58051415 + 129140163 z. -/
def route228 : Chain :=
  ⟨⟨17376161554, 38654705664⟩, 32, [], 32⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17376161554 38654705664 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 58940 (mod 131072): B = 17382354706 (mod 38654705664), clock 32, endpoint 58072106 + 129140163 z. -/
def route229 : Chain :=
  ⟨⟨17382354706, 38654705664⟩, 32, [], 32⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17382354706 38654705664 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 59335 (mod 131072): B = 17498844946 (mod 38654705664), clock 32, endpoint 58461284 + 129140163 z. -/
def route230 : Chain :=
  ⟨⟨17498844946, 38654705664⟩, 32, [], 32⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17498844946 38654705664 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 59428 (mod 131072): B = 17526271762 (mod 38654705664), clock 32, endpoint 58552913 + 129140163 z. -/
def route231 : Chain :=
  ⟨⟨17526271762, 38654705664⟩, 32, [], 32⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17526271762 38654705664 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 59577 (mod 131072): B = 17570213650 (mod 38654705664), clock 32, endpoint 176099150 + 387420489 z. -/
def route232 : Chain :=
  ⟨⟨17570213650, 38654705664⟩, 32, [], 32⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17570213650 38654705664 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 60125 (mod 131072): B = 17731825426 (mod 38654705664), clock 32, endpoint 59239640 + 129140163 z. -/
def route233 : Chain :=
  ⟨⟨17731825426, 38654705664⟩, 32, [], 32⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17731825426 38654705664 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 60293 (mod 131072): B = 17781370642 (mod 38654705664), clock 32, endpoint 178215491 + 387420489 z. -/
def route234 : Chain :=
  ⟨⟨17781370642, 38654705664⟩, 32, [], 32⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17781370642 38654705664 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 60919 (mod 131072): B = 17965985554 (mod 38654705664), clock 32, endpoint 60021938 + 129140163 z. -/
def route235 : Chain :=
  ⟨⟨17965985554, 38654705664⟩, 32, [], 32⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17965985554 38654705664 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 61124 (mod 131072): B = 18026442514 (mod 38654705664), clock 32, endpoint 60223916 + 129140163 z. -/
def route236 : Chain :=
  ⟨⟨18026442514, 38654705664⟩, 32, [], 32⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18026442514 38654705664 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 61145 (mod 131072): B = 18032635666 (mod 38654705664), clock 32, endpoint 60244607 + 129140163 z. -/
def route237 : Chain :=
  ⟨⟨18032635666, 38654705664⟩, 32, [], 32⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18032635666 38654705664 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 61181 (mod 131072): B = 18043252498 (mod 38654705664), clock 32, endpoint 60280076 + 129140163 z. -/
def route238 : Chain :=
  ⟨⟨18043252498, 38654705664⟩, 32, [], 32⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18043252498 38654705664 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 61407 (mod 131072): B = 18109902610 (mod 38654705664), clock 32, endpoint 60502745 + 129140163 z. -/
def route239 : Chain :=
  ⟨⟨18109902610, 38654705664⟩, 32, [], 32⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18109902610 38654705664 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 62108 (mod 131072): B = 18316635922 (mod 38654705664), clock 32, endpoint 61193414 + 129140163 z. -/
def route240 : Chain :=
  ⟨⟨18316635922, 38654705664⟩, 32, [], 32⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18316635922 38654705664 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 62199 (mod 131072): B = 18343472914 (mod 38654705664), clock 32, endpoint 61283072 + 129140163 z. -/
def route241 : Chain :=
  ⟨⟨18343472914, 38654705664⟩, 32, [], 32⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18343472914 38654705664 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 62615 (mod 131072): B = 18466156306 (mod 38654705664), clock 32, endpoint 61692941 + 129140163 z. -/
def route242 : Chain :=
  ⟨⟨18466156306, 38654705664⟩, 32, [], 32⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18466156306 38654705664 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 63103 (mod 131072): B = 18610073362 (mod 38654705664), clock 32, endpoint 62173748 + 129140163 z. -/
def route243 : Chain :=
  ⟨⟨18610073362, 38654705664⟩, 32, [], 32⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18610073362 38654705664 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 63293 (mod 131072): B = 18666106642 (mod 38654705664), clock 32, endpoint 62360948 + 129140163 z. -/
def route244 : Chain :=
  ⟨⟨18666106642, 38654705664⟩, 32, [], 32⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18666106642 38654705664 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 63535 (mod 131072): B = 18737475346 (mod 38654705664), clock 32, endpoint 187798142 + 387420489 z. -/
def route245 : Chain :=
  ⟨⟨18737475346, 38654705664⟩, 32, [], 32⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18737475346 38654705664 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 63631 (mod 131072): B = 18765786898 (mod 38654705664), clock 32, endpoint 62693966 + 129140163 z. -/
def route246 : Chain :=
  ⟨⟨18765786898, 38654705664⟩, 32, [], 32⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18765786898 38654705664 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 63769 (mod 131072): B = 18806484754 (mod 38654705664), clock 32, endpoint 6981104 + 14348907 z. -/
def route247 : Chain :=
  ⟨⟨18806484754, 38654705664⟩, 32, [], 32⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18806484754 38654705664 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 64365 (mod 131072): B = 18982252306 (mod 38654705664), clock 32, endpoint 190251443 + 387420489 z. -/
def route248 : Chain :=
  ⟨⟨18982252306, 38654705664⟩, 32, [], 32⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18982252306 38654705664 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 64565 (mod 131072): B = 19041234706 (mod 38654705664), clock 32, endpoint 190842599 + 387420489 z. -/
def route249 : Chain :=
  ⟨⟨19041234706, 38654705664⟩, 32, [], 32⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19041234706 38654705664 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 64797 (mod 131072): B = 19109654290 (mod 38654705664), clock 32, endpoint 574585022 + 1162261467 z. -/
def route250 : Chain :=
  ⟨⟨19109654290, 38654705664⟩, 32, [], 32⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19109654290 38654705664 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 65365 (mod 131072): B = 19277164306 (mod 38654705664), clock 32, endpoint 64402409 + 129140163 z. -/
def route251 : Chain :=
  ⟨⟨19277164306, 38654705664⟩, 32, [], 32⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19277164306 38654705664 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 65797 (mod 131072): B = 19404566290 (mod 38654705664), clock 32, endpoint 194484125 + 387420489 z. -/
def route252 : Chain :=
  ⟨⟨19404566290, 38654705664⟩, 32, [], 32⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19404566290 38654705664 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 65921 (mod 131072): B = 19441135378 (mod 38654705664), clock 32, endpoint 1753655771 + 3486784401 z. -/
def route253 : Chain :=
  ⟨⟨19441135378, 38654705664⟩, 32, [], 32⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19441135378 38654705664 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 65931 (mod 131072): B = 19444084498 (mod 38654705664), clock 32, endpoint 64960067 + 129140163 z. -/
def route254 : Chain :=
  ⟨⟨19444084498, 38654705664⟩, 32, [], 32⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19444084498 38654705664 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 66157 (mod 131072): B = 19510734610 (mod 38654705664), clock 32, endpoint 65182736 + 129140163 z. -/
def route255 : Chain :=
  ⟨⟨19510734610, 38654705664⟩, 32, [], 32⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19510734610 38654705664 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 66173 (mod 131072): B = 19515453202 (mod 38654705664), clock 32, endpoint 1760359493 + 3486784401 z. -/
def route256 : Chain :=
  ⟨⟨19515453202, 38654705664⟩, 32, [], 32⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19515453202 38654705664 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 66513 (mod 131072): B = 19615723282 (mod 38654705664), clock 32, endpoint 196600466 + 387420489 z. -/
def route257 : Chain :=
  ⟨⟨19615723282, 38654705664⟩, 32, [], 32⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19615723282 38654705664 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 66521 (mod 131072): B = 19618082578 (mod 38654705664), clock 32, endpoint 21847124 + 43046721 z. -/
def route258 : Chain :=
  ⟨⟨19618082578, 38654705664⟩, 32, [], 32⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19618082578 38654705664 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 66684 (mod 131072): B = 19666153234 (mod 38654705664), clock 32, endpoint 197105906 + 387420489 z. -/
def route259 : Chain :=
  ⟨⟨19666153234, 38654705664⟩, 32, [], 32⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19666153234 38654705664 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 67279 (mod 131072): B = 19841625874 (mod 38654705664), clock 32, endpoint 198864596 + 387420489 z. -/
def route260 : Chain :=
  ⟨⟨19841625874, 38654705664⟩, 32, [], 32⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19841625874 38654705664 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 67589 (mod 131072): B = 19933048594 (mod 38654705664), clock 32, endpoint 66593630 + 129140163 z. -/
def route261 : Chain :=
  ⟨⟨19933048594, 38654705664⟩, 32, [], 32⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19933048594 38654705664 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 67869 (mod 131072): B = 20015623954 (mod 38654705664), clock 32, endpoint 1805476574 + 3486784401 z. -/
def route262 : Chain :=
  ⟨⟨20015623954, 38654705664⟩, 32, [], 32⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20015623954 38654705664 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 68645 (mod 131072): B = 20244475666 (mod 38654705664), clock 32, endpoint 67634066 + 129140163 z. -/
def route263 : Chain :=
  ⟨⟨20244475666, 38654705664⟩, 32, [], 32⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20244475666 38654705664 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 68668 (mod 131072): B = 20251258642 (mod 38654705664), clock 32, endpoint 67656728 + 129140163 z. -/
def route264 : Chain :=
  ⟨⟨20251258642, 38654705664⟩, 32, [], 32⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20251258642 38654705664 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 68871 (mod 131072): B = 20311125778 (mod 38654705664), clock 32, endpoint 67856735 + 129140163 z. -/
def route265 : Chain :=
  ⟨⟨20311125778, 38654705664⟩, 32, [], 32⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20311125778 38654705664 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 69341 (mod 131072): B = 20449734418 (mod 38654705664), clock 32, endpoint 204959423 + 387420489 z. -/
def route266 : Chain :=
  ⟨⟨20449734418, 38654705664⟩, 32, [], 32⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20449734418 38654705664 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 69541 (mod 131072): B = 20508716818 (mod 38654705664), clock 32, endpoint 205550579 + 387420489 z. -/
def route267 : Chain :=
  ⟨⟨20508716818, 38654705664⟩, 32, [], 32⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20508716818 38654705664 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 69647 (mod 131072): B = 20539977490 (mod 38654705664), clock 32, endpoint 617591675 + 1162261467 z. -/
def route268 : Chain :=
  ⟨⟨20539977490, 38654705664⟩, 32, [], 32⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20539977490 38654705664 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 69905 (mod 131072): B = 20616064786 (mod 38654705664), clock 32, endpoint 1859638358 + 3486784401 z. -/
def route269 : Chain :=
  ⟨⟨20616064786, 38654705664⟩, 32, [], 32⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20616064786 38654705664 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 70031 (mod 131072): B = 20653223698 (mod 38654705664), clock 32, endpoint 206998913 + 387420489 z. -/
def route270 : Chain :=
  ⟨⟨20653223698, 38654705664⟩, 32, [], 32⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20653223698 38654705664 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 70077 (mod 131072): B = 20666789650 (mod 38654705664), clock 32, endpoint 69044960 + 129140163 z. -/
def route271 : Chain :=
  ⟨⟨20666789650, 38654705664⟩, 32, [], 32⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20666789650 38654705664 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 70244 (mod 131072): B = 20716039954 (mod 38654705664), clock 32, endpoint 5605969358 + 10460353203 z. -/
def route272 : Chain :=
  ⟨⟨20716039954, 38654705664⟩, 32, [], 32⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20716039954 38654705664 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 70245 (mod 131072): B = 20716334866 (mod 38654705664), clock 32, endpoint 207631451 + 387420489 z. -/
def route273 : Chain :=
  ⟨⟨20716334866, 38654705664⟩, 32, [], 32⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20716334866 38654705664 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 70583 (mod 131072): B = 20816015122 (mod 38654705664), clock 32, endpoint 16899070925 + 31381059609 z. -/
def route274 : Chain :=
  ⟨⟨20816015122, 38654705664⟩, 32, [], 32⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20816015122 38654705664 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 70773 (mod 131072): B = 20872048402 (mod 38654705664), clock 32, endpoint 209192105 + 387420489 z. -/
def route275 : Chain :=
  ⟨⟨20872048402, 38654705664⟩, 32, [], 32⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20872048402 38654705664 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 70868 (mod 131072): B = 20900065042 (mod 38654705664), clock 32, endpoint 209472905 + 387420489 z. -/
def route276 : Chain :=
  ⟨⟨20900065042, 38654705664⟩, 32, [], 32⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20900065042 38654705664 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 70999 (mod 131072): B = 20938698514 (mod 38654705664), clock 32, endpoint 209860112 + 387420489 z. -/
def route277 : Chain :=
  ⟨⟨20938698514, 38654705664⟩, 32, [], 32⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20938698514 38654705664 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 71076 (mod 131072): B = 20961406738 (mod 38654705664), clock 32, endpoint 70029236 + 129140163 z. -/
def route278 : Chain :=
  ⟨⟨20961406738, 38654705664⟩, 32, [], 32⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20961406738 38654705664 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 71275 (mod 131072): B = 21020094226 (mod 38654705664), clock 32, endpoint 210675908 + 387420489 z. -/
def route279 : Chain :=
  ⟨⟨21020094226, 38654705664⟩, 32, [], 32⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21020094226 38654705664 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 71508 (mod 131072): B = 21088808722 (mod 38654705664), clock 32, endpoint 211364606 + 387420489 z. -/
def route280 : Chain :=
  ⟨⟨21088808722, 38654705664⟩, 32, [], 32⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21088808722 38654705664 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 72223 (mod 131072): B = 21299670802 (mod 38654705664), clock 32, endpoint 5763905750 + 10460353203 z. -/
def route281 : Chain :=
  ⟨⟨21299670802, 38654705664⟩, 32, [], 32⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21299670802 38654705664 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 72284 (mod 131072): B = 21317660434 (mod 38654705664), clock 32, endpoint 71219432 + 129140163 z. -/
def route282 : Chain :=
  ⟨⟨21317660434, 38654705664⟩, 32, [], 32⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21317660434 38654705664 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 72793 (mod 131072): B = 21467770642 (mod 38654705664), clock 32, endpoint 71720930 + 129140163 z. -/
def route283 : Chain :=
  ⟨⟨21467770642, 38654705664⟩, 32, [], 32⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21467770642 38654705664 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 72829 (mod 131072): B = 21478387474 (mod 38654705664), clock 32, endpoint 71756399 + 129140163 z. -/
def route284 : Chain :=
  ⟨⟨21478387474, 38654705664⟩, 32, [], 32⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21478387474 38654705664 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 73055 (mod 131072): B = 21545037586 (mod 38654705664), clock 32, endpoint 71979068 + 129140163 z. -/
def route285 : Chain :=
  ⟨⟨21545037586, 38654705664⟩, 32, [], 32⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21545037586 38654705664 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 73300 (mod 131072): B = 21617291026 (mod 38654705664), clock 32, endpoint 72220457 + 129140163 z. -/
def route286 : Chain :=
  ⟨⟨21617291026, 38654705664⟩, 32, [], 32⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21617291026 38654705664 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 73825 (mod 131072): B = 21772119826 (mod 38654705664), clock 32, endpoint 1963918406 + 3486784401 z. -/
def route287 : Chain :=
  ⟨⟨21772119826, 38654705664⟩, 32, [], 32⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21772119826 38654705664 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 75900 (mod 131072): B = 22384062226 (mod 38654705664), clock 32, endpoint 673039226 + 1162261467 z. -/
def route288 : Chain :=
  ⟨⟨22384062226, 38654705664⟩, 32, [], 32⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22384062226 38654705664 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 76047 (mod 131072): B = 22427414290 (mod 38654705664), clock 32, endpoint 674342723 + 1162261467 z. -/
def route289 : Chain :=
  ⟨⟨22427414290, 38654705664⟩, 32, [], 32⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22427414290 38654705664 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 76299 (mod 131072): B = 22501732114 (mod 38654705664), clock 32, endpoint 75175256 + 129140163 z. -/
def route290 : Chain :=
  ⟨⟨22501732114, 38654705664⟩, 32, [], 32⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22501732114 38654705664 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 76428 (mod 131072): B = 22539775762 (mod 38654705664), clock 32, endpoint 25100786 + 43046721 z. -/
def route291 : Chain :=
  ⟨⟨22539775762, 38654705664⟩, 32, [], 32⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22539775762 38654705664 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 76484 (mod 131072): B = 22556290834 (mod 38654705664), clock 32, endpoint 226072586 + 387420489 z. -/
def route292 : Chain :=
  ⟨⟨22556290834, 38654705664⟩, 32, [], 32⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22556290834 38654705664 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 76561 (mod 131072): B = 22578999058 (mod 38654705664), clock 32, endpoint 75433394 + 129140163 z. -/
def route293 : Chain :=
  ⟨⟨22578999058, 38654705664⟩, 32, [], 32⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22578999058 38654705664 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 76805 (mod 131072): B = 22650957586 (mod 38654705664), clock 32, endpoint 227021393 + 387420489 z. -/
def route294 : Chain :=
  ⟨⟨22650957586, 38654705664⟩, 32, [], 32⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22650957586 38654705664 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 77127 (mod 131072): B = 22745919250 (mod 38654705664), clock 32, endpoint 75991052 + 129140163 z. -/
def route295 : Chain :=
  ⟨⟨22745919250, 38654705664⟩, 32, [], 32⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22745919250 38654705664 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 77369 (mod 131072): B = 22817287954 (mod 38654705664), clock 32, endpoint 2058196088 + 3486784401 z. -/
def route296 : Chain :=
  ⟨⟨22817287954, 38654705664⟩, 32, [], 32⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22817287954 38654705664 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 78333 (mod 131072): B = 23101583122 (mod 38654705664), clock 32, endpoint 77179277 + 129140163 z. -/
def route297 : Chain :=
  ⟨⟨23101583122, 38654705664⟩, 32, [], 32⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23101583122 38654705664 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 78463 (mod 131072): B = 23139921682 (mod 38654705664), clock 32, endpoint 231922082 + 387420489 z. -/
def route298 : Chain :=
  ⟨⟨23139921682, 38654705664⟩, 32, [], 32⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23139921682 38654705664 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 78877 (mod 131072): B = 23262015250 (mod 38654705664), clock 32, endpoint 233145776 + 387420489 z. -/
def route299 : Chain :=
  ⟨⟨23262015250, 38654705664⟩, 32, [], 32⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23262015250 38654705664 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 79293 (mod 131072): B = 23384698642 (mod 38654705664), clock 32, endpoint 234375383 + 387420489 z. -/
def route300 : Chain :=
  ⟨⟨23384698642, 38654705664⟩, 32, [], 32⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23384698642 38654705664 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 79332 (mod 131072): B = 23396200210 (mod 38654705664), clock 32, endpoint 78163553 + 129140163 z. -/
def route301 : Chain :=
  ⟨⟨23396200210, 38654705664⟩, 32, [], 32⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23396200210 38654705664 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 80084 (mod 131072): B = 23617974034 (mod 38654705664), clock 32, endpoint 710140223 + 1162261467 z. -/
def route302 : Chain :=
  ⟨⟨23617974034, 38654705664⟩, 32, [], 32⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23617974034 38654705664 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 80085 (mod 131072): B = 23618268946 (mod 38654705664), clock 32, endpoint 236716364 + 387420489 z. -/
def route303 : Chain :=
  ⟨⟨23618268946, 38654705664⟩, 32, [], 32⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23618268946 38654705664 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 80725 (mod 131072): B = 23807012626 (mod 38654705664), clock 32, endpoint 238608065 + 387420489 z. -/
def route304 : Chain :=
  ⟨⟨23807012626, 38654705664⟩, 32, [], 32⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23807012626 38654705664 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 81085 (mod 131072): B = 23913180946 (mod 38654705664), clock 32, endpoint 79890716 + 129140163 z. -/
def route305 : Chain :=
  ⟨⟨23913180946, 38654705664⟩, 32, [], 32⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23913180946 38654705664 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 81273 (mod 131072): B = 23968624402 (mod 38654705664), clock 32, endpoint 80075945 + 129140163 z. -/
def route306 : Chain :=
  ⟨⟨23968624402, 38654705664⟩, 32, [], 32⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23968624402 38654705664 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 81311 (mod 131072): B = 23979831058 (mod 38654705664), clock 32, endpoint 80113385 + 129140163 z. -/
def route307 : Chain :=
  ⟨⟨23979831058, 38654705664⟩, 32, [], 32⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23979831058 38654705664 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 81333 (mod 131072): B = 23986319122 (mod 38654705664), clock 32, endpoint 721215542 + 1162261467 z. -/
def route308 : Chain :=
  ⟨⟨23986319122, 38654705664⟩, 32, [], 32⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23986319122 38654705664 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 81675 (mod 131072): B = 24087179026 (mod 38654705664), clock 32, endpoint 26824007 + 43046721 z. -/
def route309 : Chain :=
  ⟨⟨24087179026, 38654705664⟩, 32, [], 32⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24087179026 38654705664 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 82517 (mod 131072): B = 24335494930 (mod 38654705664), clock 32, endpoint 81301610 + 129140163 z. -/
def route310 : Chain :=
  ⟨⟨24335494930, 38654705664⟩, 32, [], 32⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24335494930 38654705664 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 83196 (mod 131072): B = 24535740178 (mod 38654705664), clock 32, endpoint 245911808 + 387420489 z. -/
def route311 : Chain :=
  ⟨⟨24535740178, 38654705664⟩, 32, [], 32⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24535740178 38654705664 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 83799 (mod 131072): B = 24713572114 (mod 38654705664), clock 32, endpoint 82564715 + 129140163 z. -/
def route312 : Chain :=
  ⟨⟨24713572114, 38654705664⟩, 32, [], 32⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24713572114 38654705664 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 83947 (mod 131072): B = 24757219090 (mod 38654705664), clock 32, endpoint 744394799 + 1162261467 z. -/
def route313 : Chain :=
  ⟨⟨24757219090, 38654705664⟩, 32, [], 32⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24757219090 38654705664 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 83997 (mod 131072): B = 24771964690 (mod 38654705664), clock 32, endpoint 744838166 + 1162261467 z. -/
def route314 : Chain :=
  ⟨⟨24771964690, 38654705664⟩, 32, [], 32⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24771964690 38654705664 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 84025 (mod 131072): B = 24780222226 (mod 38654705664), clock 32, endpoint 82787384 + 129140163 z. -/
def route315 : Chain :=
  ⟨⟨24780222226, 38654705664⟩, 32, [], 32⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24780222226 38654705664 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 84043 (mod 131072): B = 24785530642 (mod 38654705664), clock 32, endpoint 248415356 + 387420489 z. -/
def route316 : Chain :=
  ⟨⟨24785530642, 38654705664⟩, 32, [], 32⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24785530642 38654705664 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 84205 (mod 131072): B = 24833306386 (mod 38654705664), clock 32, endpoint 248894192 + 387420489 z. -/
def route317 : Chain :=
  ⟨⟨24833306386, 38654705664⟩, 32, [], 32⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24833306386 38654705664 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 84220 (mod 131072): B = 24837730066 (mod 38654705664), clock 32, endpoint 27659837 + 43046721 z. -/
def route318 : Chain :=
  ⟨⟨24837730066, 38654705664⟩, 32, [], 32⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24837730066 38654705664 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 84683 (mod 131072): B = 24974274322 (mod 38654705664), clock 32, endpoint 250307057 + 387420489 z. -/
def route319 : Chain :=
  ⟨⟨24974274322, 38654705664⟩, 32, [], 32⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24974274322 38654705664 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 85185 (mod 131072): B = 25122320146 (mod 38654705664), clock 32, endpoint 251790860 + 387420489 z. -/
def route320 : Chain :=
  ⟨⟨25122320146, 38654705664⟩, 32, [], 32⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25122320146 38654705664 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 85229 (mod 131072): B = 25135296274 (mod 38654705664), clock 32, endpoint 755762744 + 1162261467 z. -/
def route321 : Chain :=
  ⟨⟨25135296274, 38654705664⟩, 32, [], 32⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25135296274 38654705664 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 85329 (mod 131072): B = 25164787474 (mod 38654705664), clock 32, endpoint 756649478 + 1162261467 z. -/
def route322 : Chain :=
  ⟨⟨25164787474, 38654705664⟩, 32, [], 32⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25164787474 38654705664 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 85796 (mod 131072): B = 25302511378 (mod 38654705664), clock 32, endpoint 253596845 + 387420489 z. -/
def route323 : Chain :=
  ⟨⟨25302511378, 38654705664⟩, 32, [], 32⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25302511378 38654705664 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 85945 (mod 131072): B = 25346453266 (mod 38654705664), clock 32, endpoint 762111767 + 1162261467 z. -/
def route324 : Chain :=
  ⟨⟨25346453266, 38654705664⟩, 32, [], 32⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25346453266 38654705664 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 86475 (mod 131072): B = 25502756626 (mod 38654705664), clock 32, endpoint 85201274 + 129140163 z. -/
def route325 : Chain :=
  ⟨⟨25502756626, 38654705664⟩, 32, [], 32⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25502756626 38654705664 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 86756 (mod 131072): B = 25585626898 (mod 38654705664), clock 32, endpoint 769303190 + 1162261467 z. -/
def route326 : Chain :=
  ⟨⟨25585626898, 38654705664⟩, 32, [], 32⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25585626898 38654705664 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 87428 (mod 131072): B = 25783807762 (mod 38654705664), clock 32, endpoint 258420683 + 387420489 z. -/
def route327 : Chain :=
  ⟨⟨25783807762, 38654705664⟩, 32, [], 32⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25783807762 38654705664 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 87495 (mod 131072): B = 25803566866 (mod 38654705664), clock 32, endpoint 86206241 + 129140163 z. -/
def route328 : Chain :=
  ⟨⟨25803566866, 38654705664⟩, 32, [], 32⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25803566866 38654705664 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 87775 (mod 131072): B = 25886142226 (mod 38654705664), clock 32, endpoint 259446341 + 387420489 z. -/
def route329 : Chain :=
  ⟨⟨25886142226, 38654705664⟩, 32, [], 32⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25886142226 38654705664 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 87947 (mod 131072): B = 25936867090 (mod 38654705664), clock 32, endpoint 86651579 + 129140163 z. -/
def route330 : Chain :=
  ⟨⟨25936867090, 38654705664⟩, 32, [], 32⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25936867090 38654705664 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 88140 (mod 131072): B = 25993785106 (mod 38654705664), clock 32, endpoint 9649082 + 14348907 z. -/
def route331 : Chain :=
  ⟨⟨25993785106, 38654705664⟩, 32, [], 32⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25993785106 38654705664 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 88173 (mod 131072): B = 26003517202 (mod 38654705664), clock 32, endpoint 86874248 + 129140163 z. -/
def route332 : Chain :=
  ⟨⟨26003517202, 38654705664⟩, 32, [], 32⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26003517202 38654705664 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 88189 (mod 131072): B = 26008235794 (mod 38654705664), clock 32, endpoint 260670035 + 387420489 z. -/
def route333 : Chain :=
  ⟨⟨26008235794, 38654705664⟩, 32, [], 32⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26008235794 38654705664 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 88735 (mod 131072): B = 26169257746 (mod 38654705664), clock 32, endpoint 786851678 + 1162261467 z. -/
def route334 : Chain :=
  ⟨⟨26169257746, 38654705664⟩, 32, [], 32⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26169257746 38654705664 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 88796 (mod 131072): B = 26187247378 (mod 38654705664), clock 32, endpoint 87488066 + 129140163 z. -/
def route335 : Chain :=
  ⟨⟨26187247378, 38654705664⟩, 32, [], 32⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26187247378 38654705664 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 89301 (mod 131072): B = 26336177938 (mod 38654705664), clock 32, endpoint 791870600 + 1162261467 z. -/
def route336 : Chain :=
  ⟨⟨26336177938, 38654705664⟩, 32, [], 32⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26336177938 38654705664 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 89407 (mod 131072): B = 26367438610 (mod 38654705664), clock 32, endpoint 264270179 + 387420489 z. -/
def route337 : Chain :=
  ⟨⟨26367438610, 38654705664⟩, 32, [], 32⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26367438610 38654705664 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 89551 (mod 131072): B = 26409905938 (mod 38654705664), clock 32, endpoint 794087435 + 1162261467 z. -/
def route338 : Chain :=
  ⟨⟨26409905938, 38654705664⟩, 32, [], 32⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26409905938 38654705664 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 89903 (mod 131072): B = 26513714962 (mod 38654705664), clock 32, endpoint 797208743 + 1162261467 z. -/
def route339 : Chain :=
  ⟨⟨26513714962, 38654705664⟩, 32, [], 32⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26513714962 38654705664 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 89981 (mod 131072): B = 26536718098 (mod 38654705664), clock 32, endpoint 88655600 + 129140163 z. -/
def route340 : Chain :=
  ⟨⟨26536718098, 38654705664⟩, 32, [], 32⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26536718098 38654705664 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 90205 (mod 131072): B = 26602778386 (mod 38654705664), clock 32, endpoint 799886684 + 1162261467 z. -/
def route341 : Chain :=
  ⟨⟨26602778386, 38654705664⟩, 32, [], 32⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26602778386 38654705664 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 90305 (mod 131072): B = 26632269586 (mod 38654705664), clock 32, endpoint 800773418 + 1162261467 z. -/
def route342 : Chain :=
  ⟨⟨26632269586, 38654705664⟩, 32, [], 32⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26632269586 38654705664 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 90489 (mod 131072): B = 26686533394 (mod 38654705664), clock 32, endpoint 267468338 + 387420489 z. -/
def route343 : Chain :=
  ⟨⟨26686533394, 38654705664⟩, 32, [], 32⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26686533394 38654705664 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 90780 (mod 131072): B = 26772352786 (mod 38654705664), clock 32, endpoint 29814275 + 43046721 z. -/
def route344 : Chain :=
  ⟨⟨26772352786, 38654705664⟩, 32, [], 32⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26772352786 38654705664 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 90884 (mod 131072): B = 26803023634 (mod 38654705664), clock 32, endpoint 268635872 + 387420489 z. -/
def route345 : Chain :=
  ⟨⟨26803023634, 38654705664⟩, 32, [], 32⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26803023634 38654705664 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 91109 (mod 131072): B = 26869378834 (mod 38654705664), clock 32, endpoint 7271124914 + 10460353203 z. -/
def route346 : Chain :=
  ⟨⟨26869378834, 38654705664⟩, 32, [], 32⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26869378834 38654705664 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 91215 (mod 131072): B = 26900639506 (mod 38654705664), clock 32, endpoint 808842707 + 1162261467 z. -/
def route347 : Chain :=
  ⟨⟨26900639506, 38654705664⟩, 32, [], 32⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26900639506 38654705664 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 91921 (mod 131072): B = 27108847378 (mod 38654705664), clock 32, endpoint 271701020 + 387420489 z. -/
def route348 : Chain :=
  ⟨⟨27108847378, 38654705664⟩, 32, [], 32⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27108847378 38654705664 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 92131 (mod 131072): B = 27170778898 (mod 38654705664), clock 32, endpoint 90773912 + 129140163 z. -/
def route349 : Chain :=
  ⟨⟨27170778898, 38654705664⟩, 32, [], 32⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27170778898 38654705664 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 92523 (mod 131072): B = 27286384402 (mod 38654705664), clock 32, endpoint 2461323611 + 3486784401 z. -/
def route350 : Chain :=
  ⟨⟨27286384402, 38654705664⟩, 32, [], 32⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27286384402 38654705664 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 92548 (mod 131072): B = 27293757202 (mod 38654705664), clock 32, endpoint 820662887 + 1162261467 z. -/
def route351 : Chain :=
  ⟨⟨27293757202, 38654705664⟩, 32, [], 32⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27293757202 38654705664 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 92599 (mod 131072): B = 27308797714 (mod 38654705664), clock 32, endpoint 273705041 + 387420489 z. -/
def route352 : Chain :=
  ⟨⟨27308797714, 38654705664⟩, 32, [], 32⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27308797714 38654705664 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 92863 (mod 131072): B = 27386654482 (mod 38654705664), clock 32, endpoint 274485368 + 387420489 z. -/
def route353 : Chain :=
  ⟨⟨27386654482, 38654705664⟩, 32, [], 32⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27386654482 38654705664 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 92871 (mod 131072): B = 27389013778 (mod 38654705664), clock 32, endpoint 30501002 + 43046721 z. -/
def route354 : Chain :=
  ⟨⟨27389013778, 38654705664⟩, 32, [], 32⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27389013778 38654705664 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 93227 (mod 131072): B = 27494002450 (mod 38654705664), clock 32, endpoint 275561273 + 387420489 z. -/
def route355 : Chain :=
  ⟨⟨27494002450, 38654705664⟩, 32, [], 32⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27494002450 38654705664 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 93259 (mod 131072): B = 27503439634 (mod 38654705664), clock 32, endpoint 826967576 + 1162261467 z. -/
def route356 : Chain :=
  ⟨⟨27503439634, 38654705664⟩, 32, [], 32⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27503439634 38654705664 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 93409 (mod 131072): B = 27547676434 (mod 38654705664), clock 32, endpoint 828297677 + 1162261467 z. -/
def route357 : Chain :=
  ⟨⟨27547676434, 38654705664⟩, 32, [], 32⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27547676434 38654705664 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 93713 (mod 131072): B = 27637329682 (mod 38654705664), clock 32, endpoint 92332595 + 129140163 z. -/
def route358 : Chain :=
  ⟨⟨27637329682, 38654705664⟩, 32, [], 32⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27637329682 38654705664 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 93825 (mod 131072): B = 27670359826 (mod 38654705664), clock 32, endpoint 2495959481 + 3486784401 z. -/
def route359 : Chain :=
  ⟨⟨27670359826, 38654705664⟩, 32, [], 32⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27670359826 38654705664 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 93881 (mod 131072): B = 27686874898 (mod 38654705664), clock 32, endpoint 277494356 + 387420489 z. -/
def route360 : Chain :=
  ⟨⟨27686874898, 38654705664⟩, 32, [], 32⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27686874898 38654705664 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 94069 (mod 131072): B = 27742318354 (mod 38654705664), clock 32, endpoint 278050043 + 387420489 z. -/
def route361 : Chain :=
  ⟨⟨27742318354, 38654705664⟩, 32, [], 32⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27742318354 38654705664 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 94172 (mod 131072): B = 27772694290 (mod 38654705664), clock 32, endpoint 30928277 + 43046721 z. -/
def route362 : Chain :=
  ⟨⟨27772694290, 38654705664⟩, 32, [], 32⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27772694290 38654705664 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 94276 (mod 131072): B = 27803365138 (mod 38654705664), clock 32, endpoint 2507957012 + 3486784401 z. -/
def route363 : Chain :=
  ⟨⟨27803365138, 38654705664⟩, 32, [], 32⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27803365138 38654705664 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 94527 (mod 131072): B = 27877388050 (mod 38654705664), clock 32, endpoint 838211375 + 1162261467 z. -/
def route364 : Chain :=
  ⟨⟨27877388050, 38654705664⟩, 32, [], 32⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27877388050 38654705664 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 94615 (mod 131072): B = 27903340306 (mod 38654705664), clock 32, endpoint 7550925320 + 10460353203 z. -/
def route365 : Chain :=
  ⟨⟨27903340306, 38654705664⟩, 32, [], 32⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27903340306 38654705664 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 95012 (mod 131072): B = 28020420370 (mod 38654705664), clock 32, endpoint 842512043 + 1162261467 z. -/
def route366 : Chain :=
  ⟨⟨28020420370, 38654705664⟩, 32, [], 32⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28020420370 38654705664 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 95239 (mod 131072): B = 28087365394 (mod 38654705664), clock 32, endpoint 281508311 + 387420489 z. -/
def route367 : Chain :=
  ⟨⟨28087365394, 38654705664⟩, 32, [], 32⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28087365394 38654705664 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 95447 (mod 131072): B = 28148707090 (mod 38654705664), clock 32, endpoint 94041038 + 129140163 z. -/
def route368 : Chain :=
  ⟨⟨28148707090, 38654705664⟩, 32, [], 32⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28148707090 38654705664 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 95577 (mod 131072): B = 28187045650 (mod 38654705664), clock 32, endpoint 2542566287 + 3486784401 z. -/
def route369 : Chain :=
  ⟨⟨28187045650, 38654705664⟩, 32, [], 32⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28187045650 38654705664 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 95879 (mod 131072): B = 28276109074 (mod 38654705664), clock 32, endpoint 283400012 + 387420489 z. -/
def route370 : Chain :=
  ⟨⟨28276109074, 38654705664⟩, 32, [], 32⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28276109074 38654705664 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 96255 (mod 131072): B = 28386995986 (mod 38654705664), clock 32, endpoint 2560602476 + 3486784401 z. -/
def route371 : Chain :=
  ⟨⟨28386995986, 38654705664⟩, 32, [], 32⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28386995986 38654705664 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 96427 (mod 131072): B = 28437720850 (mod 38654705664), clock 32, endpoint 95006594 + 129140163 z. -/
def route372 : Chain :=
  ⟨⟨28437720850, 38654705664⟩, 32, [], 32⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28437720850 38654705664 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 96481 (mod 131072): B = 28453646098 (mod 38654705664), clock 32, endpoint 2566614539 + 3486784401 z. -/
def route373 : Chain :=
  ⟨⟨28453646098, 38654705664⟩, 32, [], 32⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28453646098 38654705664 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 96783 (mod 131072): B = 28542709522 (mod 38654705664), clock 32, endpoint 286072040 + 387420489 z. -/
def route374 : Chain :=
  ⟨⟨28542709522, 38654705664⟩, 32, [], 32⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28542709522 38654705664 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 96933 (mod 131072): B = 28586946322 (mod 38654705664), clock 32, endpoint 23207747987 + 31381059609 z. -/
def route375 : Chain :=
  ⟨⟨28586946322, 38654705664⟩, 32, [], 32⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28586946322 38654705664 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 96991 (mod 131072): B = 28604051218 (mod 38654705664), clock 32, endpoint 860060531 + 1162261467 z. -/
def route376 : Chain :=
  ⟨⟨28604051218, 38654705664⟩, 32, [], 32⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28604051218 38654705664 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 97141 (mod 131072): B = 28648288018 (mod 38654705664), clock 32, endpoint 861390632 + 1162261467 z. -/
def route377 : Chain :=
  ⟨⟨28648288018, 38654705664⟩, 32, [], 32⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28648288018 38654705664 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 97340 (mod 131072): B = 28706975506 (mod 38654705664), clock 32, endpoint 31968713 + 43046721 z. -/
def route378 : Chain :=
  ⟨⟨28706975506, 38654705664⟩, 32, [], 32⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28706975506 38654705664 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 97349 (mod 131072): B = 28709629714 (mod 38654705664), clock 32, endpoint 287745014 + 387420489 z. -/
def route379 : Chain :=
  ⟨⟨28709629714, 38654705664⟩, 32, [], 32⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28709629714 38654705664 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 97669 (mod 131072): B = 28804001554 (mod 38654705664), clock 32, endpoint 866072594 + 1162261467 z. -/
def route380 : Chain :=
  ⟨⟨28804001554, 38654705664⟩, 32, [], 32⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28804001554 38654705664 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 97671 (mod 131072): B = 28804591378 (mod 38654705664), clock 32, endpoint 96232259 + 129140163 z. -/
def route381 : Chain :=
  ⟨⟨28804591378, 38654705664⟩, 32, [], 32⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28804591378 38654705664 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 97839 (mod 131072): B = 28854136594 (mod 38654705664), clock 32, endpoint 289193348 + 387420489 z. -/
def route382 : Chain :=
  ⟨⟨28854136594, 38654705664⟩, 32, [], 32⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28854136594 38654705664 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 98385 (mod 131072): B = 29015158546 (mod 38654705664), clock 32, endpoint 872421617 + 1162261467 z. -/
def route383 : Chain :=
  ⟨⟨29015158546, 38654705664⟩, 32, [], 32⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29015158546 38654705664 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 98651 (mod 131072): B = 29093605138 (mod 38654705664), clock 32, endpoint 97197815 + 129140163 z. -/
def route384 : Chain :=
  ⟨⟨29093605138, 38654705664⟩, 32, [], 32⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29093605138 38654705664 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 99143 (mod 131072): B = 29238701842 (mod 38654705664), clock 32, endpoint 97682564 + 129140163 z. -/
def route385 : Chain :=
  ⟨⟨29238701842, 38654705664⟩, 32, [], 32⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29238701842 38654705664 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 99179 (mod 131072): B = 29249318674 (mod 38654705664), clock 32, endpoint 97718033 + 129140163 z. -/
def route386 : Chain :=
  ⟨⟨29249318674, 38654705664⟩, 32, [], 32⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29249318674 38654705664 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 99197 (mod 131072): B = 29254627090 (mod 38654705664), clock 32, endpoint 293207303 + 387420489 z. -/
def route387 : Chain :=
  ⟨⟨29254627090, 38654705664⟩, 32, [], 32⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29254627090 38654705664 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 99385 (mod 131072): B = 29310070546 (mod 38654705664), clock 32, endpoint 293762990 + 387420489 z. -/
def route388 : Chain :=
  ⟨⟨29310070546, 38654705664⟩, 32, [], 32⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29310070546 38654705664 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 99855 (mod 131072): B = 29448679186 (mod 38654705664), clock 32, endpoint 885456623 + 1162261467 z. -/
def route389 : Chain :=
  ⟨⟨29448679186, 38654705664⟩, 32, [], 32⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29448679186 38654705664 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 100028 (mod 131072): B = 29499698962 (mod 38654705664), clock 32, endpoint 98554520 + 129140163 z. -/
def route390 : Chain :=
  ⟨⟨29499698962, 38654705664⟩, 32, [], 32⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29499698962 38654705664 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 100444 (mod 131072): B = 29622382354 (mod 38654705664), clock 32, endpoint 98964389 + 129140163 z. -/
def route391 : Chain :=
  ⟨⟨29622382354, 38654705664⟩, 32, [], 32⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29622382354 38654705664 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 100732 (mod 131072): B = 29707317010 (mod 38654705664), clock 32, endpoint 33082715 + 43046721 z. -/
def route392 : Chain :=
  ⟨⟨29707317010, 38654705664⟩, 32, [], 32⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29707317010 38654705664 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 100932 (mod 131072): B = 29766299410 (mod 38654705664), clock 32, endpoint 99445196 + 129140163 z. -/
def route393 : Chain :=
  ⟨⟨29766299410, 38654705664⟩, 32, [], 32⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29766299410 38654705664 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 101177 (mod 131072): B = 29838552850 (mod 38654705664), clock 32, endpoint 99686585 + 129140163 z. -/
def route394 : Chain :=
  ⟨⟨29838552850, 38654705664⟩, 32, [], 32⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29838552850 38654705664 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 101377 (mod 131072): B = 29897535250 (mod 38654705664), clock 32, endpoint 2696858192 + 3486784401 z. -/
def route395 : Chain :=
  ⟨⟨29897535250, 38654705664⟩, 32, [], 32⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29897535250 38654705664 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 101457 (mod 131072): B = 29921128210 (mod 38654705664), clock 32, endpoint 2698986359 + 3486784401 z. -/
def route396 : Chain :=
  ⟨⟨29921128210, 38654705664⟩, 32, [], 32⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29921128210 38654705664 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 101724 (mod 131072): B = 29999869714 (mod 38654705664), clock 32, endpoint 100225523 + 129140163 z. -/
def route397 : Chain :=
  ⟨⟨29999869714, 38654705664⟩, 32, [], 32⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29999869714 38654705664 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 101805 (mod 131072): B = 30023757586 (mod 38654705664), clock 32, endpoint 33435110 + 43046721 z. -/
def route398 : Chain :=
  ⟨⟨30023757586, 38654705664⟩, 32, [], 32⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30023757586 38654705664 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 102117 (mod 131072): B = 30115770130 (mod 38654705664), clock 32, endpoint 905514572 + 1162261467 z. -/
def route399 : Chain :=
  ⟨⟨30115770130, 38654705664⟩, 32, [], 32⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30115770130 38654705664 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 102140 (mod 131072): B = 30122553106 (mod 38654705664), clock 32, endpoint 100635392 + 129140163 z. -/
def route400 : Chain :=
  ⟨⟨30122553106, 38654705664⟩, 32, [], 32⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30122553106 38654705664 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 102852 (mod 131072): B = 30332530450 (mod 38654705664), clock 32, endpoint 912032075 + 1162261467 z. -/
def route401 : Chain :=
  ⟨⟨30332530450, 38654705664⟩, 32, [], 32⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30332530450 38654705664 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 102911 (mod 131072): B = 30349930258 (mod 38654705664), clock 32, endpoint 101395028 + 129140163 z. -/
def route402 : Chain :=
  ⟨⟨30349930258, 38654705664⟩, 32, [], 32⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30349930258 38654705664 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 102929 (mod 131072): B = 30355238674 (mod 38654705664), clock 32, endpoint 304238288 + 387420489 z. -/
def route403 : Chain :=
  ⟨⟨30355238674, 38654705664⟩, 32, [], 32⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30355238674 38654705664 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 103101 (mod 131072): B = 30405963538 (mod 38654705664), clock 32, endpoint 101582228 + 129140163 z. -/
def route404 : Chain :=
  ⟨⟨30405963538, 38654705664⟩, 32, [], 32⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30405963538 38654705664 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 103581 (mod 131072): B = 30547521298 (mod 38654705664), clock 32, endpoint 306165458 + 387420489 z. -/
def route405 : Chain :=
  ⟨⟨30547521298, 38654705664⟩, 32, [], 32⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30547521298 38654705664 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 103607 (mod 131072): B = 30555189010 (mod 38654705664), clock 32, endpoint 306242309 + 387420489 z. -/
def route406 : Chain :=
  ⟨⟨30555189010, 38654705664⟩, 32, [], 32⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30555189010 38654705664 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 103703 (mod 131072): B = 30583500562 (mod 38654705664), clock 32, endpoint 102175355 + 129140163 z. -/
def route407 : Chain :=
  ⟨⟨30583500562, 38654705664⟩, 32, [], 32⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30583500562 38654705664 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 103989 (mod 131072): B = 30667845394 (mod 38654705664), clock 32, endpoint 922114253 + 1162261467 z. -/
def route408 : Chain :=
  ⟨⟨30667845394, 38654705664⟩, 32, [], 32⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30667845394 38654705664 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 104455 (mod 131072): B = 30805274386 (mod 38654705664), clock 32, endpoint 926246441 + 1162261467 z. -/
def route409 : Chain :=
  ⟨⟨30805274386, 38654705664⟩, 32, [], 32⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30805274386 38654705664 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 104571 (mod 131072): B = 30839484178 (mod 38654705664), clock 32, endpoint 103030562 + 129140163 z. -/
def route410 : Chain :=
  ⟨⟨30839484178, 38654705664⟩, 32, [], 32⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30839484178 38654705664 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 104813 (mod 131072): B = 30910852882 (mod 38654705664), clock 32, endpoint 309806984 + 387420489 z. -/
def route411 : Chain :=
  ⟨⟨30910852882, 38654705664⟩, 32, [], 32⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30910852882 38654705664 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 104831 (mod 131072): B = 30916161298 (mod 38654705664), clock 32, endpoint 929580563 + 1162261467 z. -/
def route412 : Chain :=
  ⟨⟨30916161298, 38654705664⟩, 32, [], 32⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30916161298 38654705664 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 105057 (mod 131072): B = 30982811410 (mod 38654705664), clock 32, endpoint 931584584 + 1162261467 z. -/
def route413 : Chain :=
  ⟨⟨30982811410, 38654705664⟩, 32, [], 32⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30982811410 38654705664 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 105189 (mod 131072): B = 31021739794 (mod 38654705664), clock 32, endpoint 2798265224 + 3486784401 z. -/
def route414 : Chain :=
  ⟨⟨31021739794, 38654705664⟩, 32, [], 32⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31021739794 38654705664 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 105579 (mod 131072): B = 31136755474 (mod 38654705664), clock 32, endpoint 312071114 + 387420489 z. -/
def route415 : Chain :=
  ⟨⟨31136755474, 38654705664⟩, 32, [], 32⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31136755474 38654705664 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 105643 (mod 131072): B = 31155629842 (mod 38654705664), clock 32, endpoint 312260285 + 387420489 z. -/
def route416 : Chain :=
  ⟨⟨31155629842, 38654705664⟩, 32, [], 32⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31155629842 38654705664 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 106333 (mod 131072): B = 31359119122 (mod 38654705664), clock 32, endpoint 314299775 + 387420489 z. -/
def route417 : Chain :=
  ⟨⟨31359119122, 38654705664⟩, 32, [], 32⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31359119122 38654705664 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 106703 (mod 131072): B = 31468236562 (mod 38654705664), clock 32, endpoint 946180244 + 1162261467 z. -/
def route418 : Chain :=
  ⟨⟨31468236562, 38654705664⟩, 32, [], 32⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31468236562 38654705664 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 107621 (mod 131072): B = 31738965778 (mod 38654705664), clock 32, endpoint 954320474 + 1162261467 z. -/
def route419 : Chain :=
  ⟨⟨31738965778, 38654705664⟩, 32, [], 32⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31738965778 38654705664 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 109035 (mod 131072): B = 32155971346 (mod 38654705664), clock 32, endpoint 322286303 + 387420489 z. -/
def route420 : Chain :=
  ⟨⟨32155971346, 38654705664⟩, 32, [], 32⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32155971346 38654705664 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 109908 (mod 131072): B = 32413429522 (mod 38654705664), clock 32, endpoint 324866702 + 387420489 z. -/
def route421 : Chain :=
  ⟨⟨32413429522, 38654705664⟩, 32, [], 32⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32413429522 38654705664 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 110149 (mod 131072): B = 32484503314 (mod 38654705664), clock 32, endpoint 108526349 + 129140163 z. -/
def route422 : Chain :=
  ⟨⟨32484503314, 38654705664⟩, 32, [], 32⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32484503314 38654705664 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 110167 (mod 131072): B = 32489811730 (mod 38654705664), clock 32, endpoint 325632251 + 387420489 z. -/
def route423 : Chain :=
  ⟨⟨32489811730, 38654705664⟩, 32, [], 32⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32489811730 38654705664 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 110375 (mod 131072): B = 32551153426 (mod 38654705664), clock 32, endpoint 108749018 + 129140163 z. -/
def route424 : Chain :=
  ⟨⟨32551153426, 38654705664⟩, 32, [], 32⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32551153426 38654705664 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 110393 (mod 131072): B = 32556461842 (mod 38654705664), clock 32, endpoint 326300258 + 387420489 z. -/
def route425 : Chain :=
  ⟨⟨32556461842, 38654705664⟩, 32, [], 32⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32556461842 38654705664 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 110731 (mod 131072): B = 32656142098 (mod 38654705664), clock 32, endpoint 2945693810 + 3486784401 z. -/
def route426 : Chain :=
  ⟨⟨32656142098, 38654705664⟩, 32, [], 32⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32656142098 38654705664 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 110788 (mod 131072): B = 32672952082 (mod 38654705664), clock 32, endpoint 327467792 + 387420489 z. -/
def route427 : Chain :=
  ⟨⟨32672952082, 38654705664⟩, 32, [], 32⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32672952082 38654705664 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 111127 (mod 131072): B = 32772927250 (mod 38654705664), clock 32, endpoint 985409408 + 1162261467 z. -/
def route428 : Chain :=
  ⟨⟨32772927250, 38654705664⟩, 32, [], 32⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32772927250 38654705664 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 111357 (mod 131072): B = 32840757010 (mod 38654705664), clock 32, endpoint 109716545 + 129140163 z. -/
def route429 : Chain :=
  ⟨⟨32840757010, 38654705664⟩, 32, [], 32⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32840757010 38654705664 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 112465 (mod 131072): B = 33167519506 (mod 38654705664), clock 32, endpoint 332424641 + 387420489 z. -/
def route430 : Chain :=
  ⟨⟨33167519506, 38654705664⟩, 32, [], 32⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33167519506 38654705664 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 112767 (mod 131072): B = 33256582930 (mod 38654705664), clock 32, endpoint 333317288 + 387420489 z. -/
def route431 : Chain :=
  ⟨⟨33256582930, 38654705664⟩, 32, [], 32⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33256582930 38654705664 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 113103 (mod 131072): B = 33355673362 (mod 38654705664), clock 32, endpoint 1002931292 + 1162261467 z. -/
def route432 : Chain :=
  ⟨⟨33355673362, 38654705664⟩, 32, [], 32⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33355673362 38654705664 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 113108 (mod 131072): B = 33357147922 (mod 38654705664), clock 32, endpoint 111441737 + 129140163 z. -/
def route433 : Chain :=
  ⟨⟨33357147922, 38654705664⟩, 32, [], 32⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33357147922 38654705664 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 113797 (mod 131072): B = 33560342290 (mod 38654705664), clock 32, endpoint 336361745 + 387420489 z. -/
def route434 : Chain :=
  ⟨⟨33560342290, 38654705664⟩, 32, [], 32⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33560342290 38654705664 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 113881 (mod 131072): B = 33585114898 (mod 38654705664), clock 32, endpoint 112203344 + 129140163 z. -/
def route435 : Chain :=
  ⟨⟨33585114898, 38654705664⟩, 32, [], 32⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33585114898 38654705664 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 114539 (mod 131072): B = 33779166994 (mod 38654705664), clock 32, endpoint 338554937 + 387420489 z. -/
def route436 : Chain :=
  ⟨⟨33779166994, 38654705664⟩, 32, [], 32⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33779166994 38654705664 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 115029 (mod 131072): B = 33923673874 (mod 38654705664), clock 32, endpoint 340003271 + 387420489 z. -/
def route437 : Chain :=
  ⟨⟨33923673874, 38654705664⟩, 32, [], 32⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33923673874 38654705664 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 115537 (mod 131072): B = 34073489170 (mod 38654705664), clock 32, endpoint 1024514426 + 1162261467 z. -/
def route438 : Chain :=
  ⟨⟨34073489170, 38654705664⟩, 32, [], 32⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34073489170 38654705664 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 116292 (mod 131072): B = 34296147730 (mod 38654705664), clock 32, endpoint 343736426 + 387420489 z. -/
def route439 : Chain :=
  ⟨⟨34296147730, 38654705664⟩, 32, [], 32⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34296147730 38654705664 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 117180 (mod 131072): B = 34558029586 (mod 38654705664), clock 32, endpoint 115453721 + 129140163 z. -/
def route440 : Chain :=
  ⟨⟨34558029586, 38654705664⟩, 32, [], 32⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34558029586 38654705664 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 117613 (mod 131072): B = 34685726482 (mod 38654705664), clock 32, endpoint 115880339 + 129140163 z. -/
def route441 : Chain :=
  ⟨⟨34685726482, 38654705664⟩, 32, [], 32⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34685726482 38654705664 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 117685 (mod 131072): B = 34706960146 (mod 38654705664), clock 32, endpoint 84528481115 + 94143178827 z. -/
def route442 : Chain :=
  ⟨⟨34706960146, 38654705664⟩, 32, [], 32⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34706960146 38654705664 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 118084 (mod 131072): B = 34824630034 (mod 38654705664), clock 32, endpoint 116344397 + 129140163 z. -/
def route443 : Chain :=
  ⟨⟨34824630034, 38654705664⟩, 32, [], 32⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34824630034 38654705664 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 118271 (mod 131072): B = 34879778578 (mod 38654705664), clock 32, endpoint 349585922 + 387420489 z. -/
def route444 : Chain :=
  ⟨⟨34879778578, 38654705664⟩, 32, [], 32⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34879778578 38654705664 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 118497 (mod 131072): B = 34946428690 (mod 38654705664), clock 32, endpoint 350253929 + 387420489 z. -/
def route445 : Chain :=
  ⟨⟨34946428690, 38654705664⟩, 32, [], 32⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34946428690 38654705664 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 118949 (mod 131072): B = 35079728914 (mod 38654705664), clock 32, endpoint 351589943 + 387420489 z. -/
def route446 : Chain :=
  ⟨⟨35079728914, 38654705664⟩, 32, [], 32⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35079728914 38654705664 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 119140 (mod 131072): B = 35136057106 (mod 38654705664), clock 32, endpoint 117384833 + 129140163 z. -/
def route447 : Chain :=
  ⟨⟨35136057106, 38654705664⟩, 32, [], 32⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35136057106 38654705664 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 119383 (mod 131072): B = 35207720722 (mod 38654705664), clock 32, endpoint 1058618261 + 1162261467 z. -/
def route448 : Chain :=
  ⟨⟨35207720722, 38654705664⟩, 32, [], 32⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35207720722 38654705664 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 119741 (mod 131072): B = 35313299218 (mod 38654705664), clock 32, endpoint 353930924 + 387420489 z. -/
def route449 : Chain :=
  ⟨⟨35313299218, 38654705664⟩, 32, [], 32⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35313299218 38654705664 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 119932 (mod 131072): B = 35369627410 (mod 38654705664), clock 32, endpoint 118165160 + 129140163 z. -/
def route450 : Chain :=
  ⟨⟨35369627410, 38654705664⟩, 32, [], 32⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35369627410 38654705664 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 120063 (mod 131072): B = 35408260882 (mod 38654705664), clock 32, endpoint 118294229 + 129140163 z. -/
def route451 : Chain :=
  ⟨⟨35408260882, 38654705664⟩, 32, [], 32⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35408260882 38654705664 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 120079 (mod 131072): B = 35412979474 (mod 38654705664), clock 32, endpoint 3194369804 + 3486784401 z. -/
def route452 : Chain :=
  ⟨⟨35412979474, 38654705664⟩, 32, [], 32⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35412979474 38654705664 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 120119 (mod 131072): B = 35424775954 (mod 38654705664), clock 32, endpoint 355048211 + 387420489 z. -/
def route453 : Chain :=
  ⟨⟨35424775954, 38654705664⟩, 32, [], 32⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35424775954 38654705664 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 121119 (mod 131072): B = 35719687954 (mod 38654705664), clock 32, endpoint 119334665 + 129140163 z. -/
def route454 : Chain :=
  ⟨⟨35719687954, 38654705664⟩, 32, [], 32⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35719687954 38654705664 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 121252 (mod 131072): B = 35758911250 (mod 38654705664), clock 32, endpoint 119465705 + 129140163 z. -/
def route455 : Chain :=
  ⟨⟨35758911250, 38654705664⟩, 32, [], 32⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35758911250 38654705664 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 121820 (mod 131072): B = 35926421266 (mod 38654705664), clock 32, endpoint 120025334 + 129140163 z. -/
def route456 : Chain :=
  ⟨⟨35926421266, 38654705664⟩, 32, [], 32⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35926421266 38654705664 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 121927 (mod 131072): B = 35957976850 (mod 38654705664), clock 32, endpoint 3243530405 + 3486784401 z. -/
def route457 : Chain :=
  ⟨⟨35957976850, 38654705664⟩, 32, [], 32⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35957976850 38654705664 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 122324 (mod 131072): B = 36075056914 (mod 38654705664), clock 32, endpoint 361565714 + 387420489 z. -/
def route458 : Chain :=
  ⟨⟨36075056914, 38654705664⟩, 32, [], 32⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36075056914 38654705664 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 122589 (mod 131072): B = 36153208594 (mod 38654705664), clock 32, endpoint 120782999 + 129140163 z. -/
def route459 : Chain :=
  ⟨⟨36153208594, 38654705664⟩, 32, [], 32⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36153208594 38654705664 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 122756 (mod 131072): B = 36202458898 (mod 38654705664), clock 32, endpoint 1088527835 + 1162261467 z. -/
def route460 : Chain :=
  ⟨⟨36202458898, 38654705664⟩, 32, [], 32⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36202458898 38654705664 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 123083 (mod 131072): B = 36298895122 (mod 38654705664), clock 32, endpoint 363809153 + 387420489 z. -/
def route461 : Chain :=
  ⟨⟨36298895122, 38654705664⟩, 32, [], 32⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36298895122 38654705664 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 123231 (mod 131072): B = 36342542098 (mod 38654705664), clock 32, endpoint 121415537 + 129140163 z. -/
def route462 : Chain :=
  ⟨⟨36342542098, 38654705664⟩, 32, [], 32⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36342542098 38654705664 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 123473 (mod 131072): B = 36413910802 (mod 38654705664), clock 32, endpoint 364961909 + 387420489 z. -/
def route463 : Chain :=
  ⟨⟨36413910802, 38654705664⟩, 32, [], 32⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36413910802 38654705664 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 123485 (mod 131072): B = 36417449746 (mod 38654705664), clock 32, endpoint 364997378 + 387420489 z. -/
def route464 : Chain :=
  ⟨⟨36417449746, 38654705664⟩, 32, [], 32⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36417449746 38654705664 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 123887 (mod 131072): B = 36536004370 (mod 38654705664), clock 32, endpoint 366185603 + 387420489 z. -/
def route465 : Chain :=
  ⟨⟨36536004370, 38654705664⟩, 32, [], 32⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36536004370 38654705664 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 124116 (mod 131072): B = 36603539218 (mod 38654705664), clock 32, endpoint 122287493 + 129140163 z. -/
def route466 : Chain :=
  ⟨⟨36603539218, 38654705664⟩, 32, [], 32⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36603539218 38654705664 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 124132 (mod 131072): B = 36608257810 (mod 38654705664), clock 32, endpoint 3302187932 + 3486784401 z. -/
def route467 : Chain :=
  ⟨⟨36608257810, 38654705664⟩, 32, [], 32⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36608257810 38654705664 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 124556 (mod 131072): B = 36733300498 (mod 38654705664), clock 32, endpoint 13635668 + 14348907 z. -/
def route468 : Chain :=
  ⟨⟨36733300498, 38654705664⟩, 32, [], 32⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36733300498 38654705664 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 124735 (mod 131072): B = 36786089746 (mod 38654705664), clock 32, endpoint 1106076323 + 1162261467 z. -/
def route469 : Chain :=
  ⟨⟨36786089746, 38654705664⟩, 32, [], 32⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36786089746 38654705664 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 125469 (mod 131072): B = 37002555154 (mod 38654705664), clock 32, endpoint 1112584958 + 1162261467 z. -/
def route470 : Chain :=
  ⟨⟨37002555154, 38654705664⟩, 32, [], 32⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37002555154 38654705664 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 125828 (mod 131072): B = 37108428562 (mod 38654705664), clock 32, endpoint 3347305013 + 3486784401 z. -/
def route471 : Chain :=
  ⟨⟨37108428562, 38654705664⟩, 32, [], 32⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37108428562 38654705664 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 126111 (mod 131072): B = 37191888658 (mod 38654705664), clock 32, endpoint 3354833396 + 3486784401 z. -/
def route472 : Chain :=
  ⟨⟨37191888658, 38654705664⟩, 32, [], 32⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37191888658 38654705664 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 126237 (mod 131072): B = 37229047570 (mod 38654705664), clock 32, endpoint 373131695 + 387420489 z. -/
def route473 : Chain :=
  ⟨⟨37229047570, 38654705664⟩, 32, [], 32⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37229047570 38654705664 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 126283 (mod 131072): B = 37242613522 (mod 38654705664), clock 32, endpoint 124422554 + 129140163 z. -/
def route474 : Chain :=
  ⟨⟨37242613522, 38654705664⟩, 32, [], 32⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37242613522 38654705664 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 126459 (mod 131072): B = 37294518034 (mod 38654705664), clock 32, endpoint 41531987 + 43046721 z. -/
def route475 : Chain :=
  ⟨⟨37294518034, 38654705664⟩, 32, [], 32⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37294518034 38654705664 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 127205 (mod 131072): B = 37514522386 (mod 38654705664), clock 32, endpoint 375992894 + 387420489 z. -/
def route476 : Chain :=
  ⟨⟨37514522386, 38654705664⟩, 32, [], 32⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37514522386 38654705664 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 127300 (mod 131072): B = 37542539026 (mod 38654705664), clock 32, endpoint 376273694 + 387420489 z. -/
def route477 : Chain :=
  ⟨⟨37542539026, 38654705664⟩, 32, [], 32⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37542539026 38654705664 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 127807 (mod 131072): B = 37692059410 (mod 38654705664), clock 32, endpoint 3399950477 + 3486784401 z. -/
def route478 : Chain :=
  ⟨⟨37692059410, 38654705664⟩, 32, [], 32⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37692059410 38654705664 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 128036 (mod 131072): B = 37759594258 (mod 38654705664), clock 32, endpoint 126149717 + 129140163 z. -/
def route479 : Chain :=
  ⟨⟨37759594258, 38654705664⟩, 32, [], 32⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37759594258 38654705664 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 128601 (mod 131072): B = 37926219538 (mod 38654705664), clock 32, endpoint 380119169 + 387420489 z. -/
def route480 : Chain :=
  ⟨⟨37926219538, 38654705664⟩, 32, [], 32⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37926219538 38654705664 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 128609 (mod 131072): B = 37928578834 (mod 38654705664), clock 32, endpoint 1140428441 + 1162261467 z. -/
def route481 : Chain :=
  ⟨⟨37928578834, 38654705664⟩, 32, [], 32⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37928578834 38654705664 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 128655 (mod 131072): B = 37942144786 (mod 38654705664), clock 32, endpoint 10267527053 + 10460353203 z. -/
def route482 : Chain :=
  ⟨⟨37942144786, 38654705664⟩, 32, [], 32⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37942144786 38654705664 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 128693 (mod 131072): B = 37953351442 (mod 38654705664), clock 32, endpoint 1141173299 + 1162261467 z. -/
def route483 : Chain :=
  ⟨⟨37953351442, 38654705664⟩, 32, [], 32⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37953351442 38654705664 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 129007 (mod 131072): B = 38045953810 (mod 38654705664), clock 32, endpoint 1143957647 + 1162261467 z. -/
def route484 : Chain :=
  ⟨⟨38045953810, 38654705664⟩, 32, [], 32⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38045953810 38654705664 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 129035 (mod 131072): B = 38054211346 (mod 38654705664), clock 32, endpoint 127133993 + 129140163 z. -/
def route485 : Chain :=
  ⟨⟨38054211346, 38654705664⟩, 32, [], 32⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38054211346 38654705664 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 129279 (mod 131072): B = 38126169874 (mod 38654705664), clock 32, endpoint 382123190 + 387420489 z. -/
def route486 : Chain :=
  ⟨⟨38126169874, 38654705664⟩, 32, [], 32⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38126169874 38654705664 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 129957 (mod 131072): B = 38326120210 (mod 38654705664), clock 32, endpoint 384127211 + 387420489 z. -/
def route487 : Chain :=
  ⟨⟨38326120210, 38654705664⟩, 32, [], 32⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38326120210 38654705664 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 130013 (mod 131072): B = 38342635282 (mod 38654705664), clock 32, endpoint 1152878204 + 1162261467 z. -/
def route488 : Chain :=
  ⟨⟨38342635282, 38654705664⟩, 32, [], 32⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38342635282 38654705664 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 130015 (mod 131072): B = 38343225106 (mod 38654705664), clock 32, endpoint 128099549 + 129140163 z. -/
def route489 : Chain :=
  ⟨⟨38343225106, 38654705664⟩, 32, [], 32⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38343225106 38654705664 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 130053 (mod 131072): B = 38354431762 (mod 38654705664), clock 32, endpoint 128136989 + 129140163 z. -/
def route490 : Chain :=
  ⟨⟨38354431762, 38654705664⟩, 32, [], 32⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38354431762 38654705664 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 130300 (mod 131072): B = 38427275026 (mod 38654705664), clock 32, endpoint 128380349 + 129140163 z. -/
def route491 : Chain :=
  ⟨⟨38427275026, 38654705664⟩, 32, [], 32⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38427275026 38654705664 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 130788 (mod 131072): B = 38571192082 (mod 38654705664), clock 32, endpoint 128861156 + 129140163 z. -/
def route492 : Chain :=
  ⟨⟨38571192082, 38654705664⟩, 32, [], 32⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38571192082 38654705664 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 130807 (mod 131072): B = 38576795410 (mod 38654705664), clock 32, endpoint 128879876 + 129140163 z. -/
def route493 : Chain :=
  ⟨⟨38576795410, 38654705664⟩, 32, [], 32⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38576795410 38654705664 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 130937 (mod 131072): B = 38615133970 (mod 38654705664), clock 32, endpoint 387023879 + 387420489 z. -/
def route494 : Chain :=
  ⟨⟨38615133970, 38654705664⟩, 32, [], 32⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38615133970 38654705664 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 130949 (mod 131072): B = 38618672914 (mod 38654705664), clock 32, endpoint 387059348 + 387420489 z. -/
def route495 : Chain :=
  ⟨⟨38618672914, 38654705664⟩, 32, [], 32⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38618672914 38654705664 :=
  path (face J) hinv route495 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow9Depth17
