import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,14) depth 16: 242 merged classes

Row (2,14) is `B = 1863442 + 9437184 n` (mali's V J map n-70e7a5cbda).
Depth <= 15 merged classes were formalized separately
(UnifiedMergedRow14Depth15 n-37b073323c and earlier batches); these are the
minimal equal-clock merged classes at depth 16, excluding largest
subclasses:
n = 129, 669, 1202, 1447, 1790, 2094, 2358, 2382, 3311, 3357, 3516, 3935, 4084, 4641, 5026, 5078, 5727, 5801, 5802, 6114, 6256, 6295, 6349, 6404, 6433, 6889, 7344, 7593, 8287, 8289, 8299, 8560, 8793, 8891, 8909, 8911, 8925, 8978, 9490, 9533, 9839, 9860, 10153, 10195, 11375, 11755, 11876, 11977, 12001, 12267, 12509, 12553, 13520, 13712, 14297, 14334, 15709, 16042, 16082, 16285, 16311, 16600, 16879, 17266, 17865, 17874, 18377, 18415, 18466, 18526, 18563, 18896, 19199, 19268, 19730, 20155, 20222, 20439, 21014, 21065, 21330, 21523, 21597, 21767, 21839, 22109, 22192, 22383, 22450, 22461, 22507, 23143, 23265, 23678, 24050, 24329, 24339, 25072, 25472, 26094, 26111, 26219, 27106, 27497, 27977, 28061, 28105, 28449, 28530, 28683, 28750, 29231, 29262, 29426, 29853, 29927, 30088, 30848, 31220, 31282, 31416, 31440, 31470, 31837, 32342, 32413, 32586, 32658, 32744, 33615, 34237, 34527, 34692, 35158, 35440, 35794, 35854, 36073, 36393, 36705, 36987, 36996, 37038, 37303, 37328, 37483, 38258, 38571, 38633, 39502, 39503, 40125, 40164, 40191, 40370, 40559, 40579, 40746, 41378, 41970, 42057, 42079, 42968, 43392, 43480, 43504, 43822, 43945, 44014, 44767, 44834, 45170, 45346, 46355, 46633, 46960, 47058, 47302, 47582, 47858, 48146, 48302, 48976, 49135, 49198, 49280, 49584, 49743, 49902, 49968, 50322, 50365, 50620, 50834, 50923, 52736, 53358, 53508, 53592, 53674, 53720, 54322, 54715, 54962, 55207, 55586, 55969, 56423, 56507, 56521, 56809, 57075, 57174, 57668, 57695, 57959, 58030, 58403, 58653, 58743, 59298, 59439, 59561, 59563, 59617, 59795, 59963, 60253, 60562, 60777, 61328, 61742, 61762, 61950, 62313, 62896, 63073, 63585, 63876, 64411, 64942, 65450 (mod 65536).
Arms `B` and `9B-1` meet at equal clock 36, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 242/65536 of row parameter,
pairwise disjoint, disjoint from depth <= 15 classes and from
mali's largest paid row-14 class `n = 5 (mod 16)` (further
depth-16 minimal classes excluded as largest subclasses are listed
in the note). Ternary overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow14Depth16
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 129 (mod 65536): B = 1219260178 (mod 618475290624), clock 36, endpoint 763760 + 387420489 z. -/
def route0 : Chain :=
  ⟨⟨1219260178, 618475290624⟩, 36, [], 36⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1219260178 618475290624 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 669 (mod 65536): B = 6315339538 (mod 618475290624), clock 36, endpoint 35604056 + 3486784401 z. -/
def route1 : Chain :=
  ⟨⟨6315339538, 618475290624⟩, 36, [], 36⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6315339538 618475290624 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 1202 (mod 65536): B = 11345358610 (mod 618475290624), clock 36, endpoint 21320615 + 1162261467 z. -/
def route2 : Chain :=
  ⟨⟨11345358610, 618475290624⟩, 36, [], 36⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11345358610 618475290624 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 1447 (mod 65536): B = 13657468690 (mod 618475290624), clock 36, endpoint 25665617 + 1162261467 z. -/
def route3 : Chain :=
  ⟨⟨13657468690, 618475290624⟩, 36, [], 36⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13657468690 618475290624 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 1790 (mod 65536): B = 16894422802 (mod 618475290624), clock 36, endpoint 95245859 + 3486784401 z. -/
def route4 : Chain :=
  ⟨⟨16894422802, 618475290624⟩, 36, [], 36⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16894422802 618475290624 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 2094 (mod 65536): B = 19763326738 (mod 618475290624), clock 36, endpoint 334259723 + 10460353203 z. -/
def route5 : Chain :=
  ⟨⟨19763326738, 618475290624⟩, 36, [], 36⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19763326738 618475290624 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 2358 (mod 65536): B = 22254743314 (mod 618475290624), clock 36, endpoint 41821931 + 1162261467 z. -/
def route6 : Chain :=
  ⟨⟨22254743314, 618475290624⟩, 36, [], 36⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22254743314 618475290624 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 2382 (mod 65536): B = 22481235730 (mod 618475290624), clock 36, endpoint 126742691 + 3486784401 z. -/
def route7 : Chain :=
  ⟨⟨22481235730, 618475290624⟩, 36, [], 36⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22481235730 618475290624 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 3311 (mod 65536): B = 31248379666 (mod 618475290624), clock 36, endpoint 58723103 + 1162261467 z. -/
def route8 : Chain :=
  ⟨⟨31248379666, 618475290624⟩, 36, [], 36⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31248379666 618475290624 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 3357 (mod 65536): B = 31682490130 (mod 618475290624), clock 36, endpoint 59538899 + 1162261467 z. -/
def route9 : Chain :=
  ⟨⟨31682490130, 618475290624⟩, 36, [], 36⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31682490130 618475290624 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 3516 (mod 65536): B = 33183002386 (mod 618475290624), clock 36, endpoint 561228446 + 10460353203 z. -/
def route10 : Chain :=
  ⟨⟨33183002386, 618475290624⟩, 36, [], 36⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33183002386 618475290624 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 3935 (mod 65536): B = 37137182482 (mod 618475290624), clock 36, endpoint 69789557 + 1162261467 z. -/
def route11 : Chain :=
  ⟨⟨37137182482, 618475290624⟩, 36, [], 36⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37137182482 618475290624 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 4084 (mod 65536): B = 38543322898 (mod 618475290624), clock 36, endpoint 651888245 + 10460353203 z. -/
def route12 : Chain :=
  ⟨⟨38543322898, 618475290624⟩, 36, [], 36⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38543322898 618475290624 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 4641 (mod 65536): B = 43799834386 (mod 618475290624), clock 36, endpoint 246930770 + 3486784401 z. -/
def route13 : Chain :=
  ⟨⟨43799834386, 618475290624⟩, 36, [], 36⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43799834386 618475290624 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 5026 (mod 65536): B = 47433150226 (mod 618475290624), clock 36, endpoint 802243055 + 10460353203 z. -/
def route14 : Chain :=
  ⟨⟨47433150226, 618475290624⟩, 36, [], 36⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47433150226 618475290624 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 5078 (mod 65536): B = 47923883794 (mod 618475290624), clock 36, endpoint 270180965 + 3486784401 z. -/
def route15 : Chain :=
  ⟨⟨47923883794, 618475290624⟩, 36, [], 36⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47923883794 618475290624 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 5727 (mod 65536): B = 54048616210 (mod 618475290624), clock 36, endpoint 33856715 + 387420489 z. -/
def route16 : Chain :=
  ⟨⟨54048616210, 618475290624⟩, 36, [], 36⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54048616210 618475290624 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 5801 (mod 65536): B = 54746967826 (mod 618475290624), clock 36, endpoint 102882512 + 1162261467 z. -/
def route17 : Chain :=
  ⟨⟨54746967826, 618475290624⟩, 36, [], 36⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54746967826 618475290624 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 5802 (mod 65536): B = 54756405010 (mod 618475290624), clock 36, endpoint 308700740 + 3486784401 z. -/
def route18 : Chain :=
  ⟨⟨54756405010, 618475290624⟩, 36, [], 36⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54756405010 618475290624 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 6114 (mod 65536): B = 57700806418 (mod 618475290624), clock 36, endpoint 325300421 + 3486784401 z. -/
def route19 : Chain :=
  ⟨⟨57700806418, 618475290624⟩, 36, [], 36⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57700806418 618475290624 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 6256 (mod 65536): B = 59040886546 (mod 618475290624), clock 36, endpoint 998566211 + 10460353203 z. -/
def route20 : Chain :=
  ⟨⟨59040886546, 618475290624⟩, 36, [], 36⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59040886546 618475290624 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 6295 (mod 65536): B = 59408936722 (mod 618475290624), clock 36, endpoint 334930364 + 3486784401 z. -/
def route21 : Chain :=
  ⟨⟨59408936722, 618475290624⟩, 36, [], 36⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59408936722 618475290624 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 6349 (mod 65536): B = 59918544658 (mod 618475290624), clock 36, endpoint 37533710 + 387420489 z. -/
def route22 : Chain :=
  ⟨⟨59918544658, 618475290624⟩, 36, [], 36⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59918544658 618475290624 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 6404 (mod 65536): B = 60437589778 (mod 618475290624), clock 36, endpoint 1022188835 + 10460353203 z. -/
def route23 : Chain :=
  ⟨⟨60437589778, 618475290624⟩, 36, [], 36⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60437589778 618475290624 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 6433 (mod 65536): B = 60711268114 (mod 618475290624), clock 36, endpoint 342272531 + 3486784401 z. -/
def route24 : Chain :=
  ⟨⟨60711268114, 618475290624⟩, 36, [], 36⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60711268114 618475290624 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 6889 (mod 65536): B = 65014624018 (mod 618475290624), clock 36, endpoint 366533606 + 3486784401 z. -/
def route25 : Chain :=
  ⟨⟨65014624018, 618475290624⟩, 36, [], 36⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65014624018 618475290624 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 7344 (mod 65536): B = 69308542738 (mod 618475290624), clock 36, endpoint 390741473 + 3486784401 z. -/
def route26 : Chain :=
  ⟨⟨69308542738, 618475290624⟩, 36, [], 36⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69308542738 618475290624 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 7593 (mod 65536): B = 71658401554 (mod 618475290624), clock 36, endpoint 44887700 + 387420489 z. -/
def route27 : Chain :=
  ⟨⟨71658401554, 618475290624⟩, 36, [], 36⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71658401554 618475290624 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 8287 (mod 65536): B = 78207807250 (mod 618475290624), clock 36, endpoint 146970983 + 1162261467 z. -/
def route28 : Chain :=
  ⟨⟨78207807250, 618475290624⟩, 36, [], 36⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78207807250 618475290624 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 8289 (mod 65536): B = 78226681618 (mod 618475290624), clock 36, endpoint 147006452 + 1162261467 z. -/
def route29 : Chain :=
  ⟨⟨78226681618, 618475290624⟩, 36, [], 36⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78226681618 618475290624 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 8299 (mod 65536): B = 78321053458 (mod 618475290624), clock 36, endpoint 441551396 + 3486784401 z. -/
def route30 : Chain :=
  ⟨⟨78321053458, 618475290624⟩, 36, [], 36⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78321053458 618475290624 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 8560 (mod 65536): B = 80784158482 (mod 618475290624), clock 36, endpoint 1366313003 + 10460353203 z. -/
def route31 : Chain :=
  ⟨⟨80784158482, 618475290624⟩, 36, [], 36⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80784158482 618475290624 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 8793 (mod 65536): B = 82983022354 (mod 618475290624), clock 36, endpoint 51981581 + 387420489 z. -/
def route32 : Chain :=
  ⟨⟨82983022354, 618475290624⟩, 36, [], 36⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82983022354 618475290624 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 8891 (mod 65536): B = 83907866386 (mod 618475290624), clock 36, endpoint 473048228 + 3486784401 z. -/
def route33 : Chain :=
  ⟨⟨83907866386, 618475290624⟩, 36, [], 36⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83907866386 618475290624 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 8909 (mod 65536): B = 84077735698 (mod 618475290624), clock 36, endpoint 158001968 + 1162261467 z. -/
def route34 : Chain :=
  ⟨⟨84077735698, 618475290624⟩, 36, [], 36⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84077735698 618475290624 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 8911 (mod 65536): B = 84096610066 (mod 618475290624), clock 36, endpoint 158037437 + 1162261467 z. -/
def route35 : Chain :=
  ⟨⟨84096610066, 618475290624⟩, 36, [], 36⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84096610066 618475290624 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 8925 (mod 65536): B = 84228730642 (mod 618475290624), clock 36, endpoint 52761908 + 387420489 z. -/
def route36 : Chain :=
  ⟨⟨84228730642, 618475290624⟩, 36, [], 36⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84228730642 618475290624 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 8978 (mod 65536): B = 84728901394 (mod 618475290624), clock 36, endpoint 159225662 + 1162261467 z. -/
def route37 : Chain :=
  ⟨⟨84728901394, 618475290624⟩, 36, [], 36⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84728901394 618475290624 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 9490 (mod 65536): B = 89560739602 (mod 618475290624), clock 36, endpoint 504917489 + 3486784401 z. -/
def route38 : Chain :=
  ⟨⟨89560739602, 618475290624⟩, 36, [], 36⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89560739602 618475290624 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 9533 (mod 65536): B = 89966538514 (mod 618475290624), clock 36, endpoint 169068422 + 1162261467 z. -/
def route39 : Chain :=
  ⟨⟨89966538514, 618475290624⟩, 36, [], 36⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89966538514 618475290624 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 9839 (mod 65536): B = 92854316818 (mod 618475290624), clock 36, endpoint 174495242 + 1162261467 z. -/
def route40 : Chain :=
  ⟨⟨92854316818, 618475290624⟩, 36, [], 36⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 92854316818 618475290624 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 9860 (mod 65536): B = 93052497682 (mod 618475290624), clock 36, endpoint 1573809023 + 10460353203 z. -/
def route41 : Chain :=
  ⟨⟨93052497682, 618475290624⟩, 36, [], 36⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93052497682 618475290624 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 10153 (mod 65536): B = 95817592594 (mod 618475290624), clock 36, endpoint 180063938 + 1162261467 z. -/
def route42 : Chain :=
  ⟨⟨95817592594, 618475290624⟩, 36, [], 36⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95817592594 618475290624 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 10195 (mod 65536): B = 96213954322 (mod 618475290624), clock 36, endpoint 542426384 + 3486784401 z. -/
def route43 : Chain :=
  ⟨⟨96213954322, 618475290624⟩, 36, [], 36⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96213954322 618475290624 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 11375 (mod 65536): B = 107349831442 (mod 618475290624), clock 36, endpoint 605207234 + 3486784401 z. -/
def route44 : Chain :=
  ⟨⟨107349831442, 618475290624⟩, 36, [], 36⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107349831442 618475290624 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 11755 (mod 65536): B = 110935961362 (mod 618475290624), clock 36, endpoint 208474931 + 1162261467 z. -/
def route45 : Chain :=
  ⟨⟨110935961362, 618475290624⟩, 36, [], 36⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110935961362 618475290624 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 11876 (mod 65536): B = 112077860626 (mod 618475290624), clock 36, endpoint 631862489 + 3486784401 z. -/
def route46 : Chain :=
  ⟨⟨112077860626, 618475290624⟩, 36, [], 36⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112077860626 618475290624 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 11977 (mod 65536): B = 113031016210 (mod 618475290624), clock 36, endpoint 212412035 + 1162261467 z. -/
def route47 : Chain :=
  ⟨⟨113031016210, 618475290624⟩, 36, [], 36⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113031016210 618475290624 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 12001 (mod 65536): B = 113257508626 (mod 618475290624), clock 36, endpoint 638513003 + 3486784401 z. -/
def route48 : Chain :=
  ⟨⟨113257508626, 618475290624⟩, 36, [], 36⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113257508626 618475290624 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 12267 (mod 65536): B = 115767799570 (mod 618475290624), clock 36, endpoint 652665296 + 3486784401 z. -/
def route49 : Chain :=
  ⟨⟨115767799570, 618475290624⟩, 36, [], 36⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115767799570 618475290624 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 12509 (mod 65536): B = 118051598098 (mod 618475290624), clock 36, endpoint 221846897 + 1162261467 z. -/
def route50 : Chain :=
  ⟨⟨118051598098, 618475290624⟩, 36, [], 36⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118051598098 618475290624 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 12553 (mod 65536): B = 118466834194 (mod 618475290624), clock 36, endpoint 222627224 + 1162261467 z. -/
def route51 : Chain :=
  ⟨⟨118466834194, 618475290624⟩, 36, [], 36⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118466834194 618475290624 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 13520 (mod 65536): B = 127592591122 (mod 618475290624), clock 36, endpoint 719330042 + 3486784401 z. -/
def route52 : Chain :=
  ⟨⟨127592591122, 618475290624⟩, 36, [], 36⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127592591122 618475290624 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 13712 (mod 65536): B = 129404530450 (mod 618475290624), clock 36, endpoint 729545231 + 3486784401 z. -/
def route53 : Chain :=
  ⟨⟨129404530450, 618475290624⟩, 36, [], 36⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129404530450 618475290624 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 14297 (mod 65536): B = 134925283090 (mod 618475290624), clock 36, endpoint 84518849 + 387420489 z. -/
def route54 : Chain :=
  ⟨⟨134925283090, 618475290624⟩, 36, [], 36⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 134925283090 618475290624 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 14334 (mod 65536): B = 135274458898 (mod 618475290624), clock 36, endpoint 762638186 + 3486784401 z. -/
def route55 : Chain :=
  ⟨⟨135274458898, 618475290624⟩, 36, [], 36⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135274458898 618475290624 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 15709 (mod 65536): B = 148250586898 (mod 618475290624), clock 36, endpoint 278597945 + 1162261467 z. -/
def route56 : Chain :=
  ⟨⟨148250586898, 618475290624⟩, 36, [], 36⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148250586898 618475290624 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 16042 (mod 65536): B = 151393169170 (mod 618475290624), clock 36, endpoint 284503601 + 1162261467 z. -/
def route57 : Chain :=
  ⟨⟨151393169170, 618475290624⟩, 36, [], 36⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151393169170 618475290624 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 16082 (mod 65536): B = 151770656530 (mod 618475290624), clock 36, endpoint 855638966 + 3486784401 z. -/
def route58 : Chain :=
  ⟨⟨151770656530, 618475290624⟩, 36, [], 36⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151770656530 618475290624 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 16285 (mod 65536): B = 153686404882 (mod 618475290624), clock 36, endpoint 288813134 + 1162261467 z. -/
def route59 : Chain :=
  ⟨⟨153686404882, 618475290624⟩, 36, [], 36⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 153686404882 618475290624 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 16311 (mod 65536): B = 153931771666 (mod 618475290624), clock 36, endpoint 867822707 + 3486784401 z. -/
def route60 : Chain :=
  ⟨⟨153931771666, 618475290624⟩, 36, [], 36⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 153931771666 618475290624 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 16600 (mod 65536): B = 156659117842 (mod 618475290624), clock 36, endpoint 883198694 + 3486784401 z. -/
def route61 : Chain :=
  ⟨⟨156659117842, 618475290624⟩, 36, [], 36⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 156659117842 618475290624 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 16879 (mod 65536): B = 159292092178 (mod 618475290624), clock 36, endpoint 99782516 + 387420489 z. -/
def route62 : Chain :=
  ⟨⟨159292092178, 618475290624⟩, 36, [], 36⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 159292092178 618475290624 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 17266 (mod 65536): B = 162944282386 (mod 618475290624), clock 36, endpoint 918632630 + 3486784401 z. -/
def route63 : Chain :=
  ⟨⟨162944282386, 618475290624⟩, 36, [], 36⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 162944282386 618475290624 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 17865 (mod 65536): B = 168597155602 (mod 618475290624), clock 36, endpoint 950501891 + 3486784401 z. -/
def route64 : Chain :=
  ⟨⟨168597155602, 618475290624⟩, 36, [], 36⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 168597155602 618475290624 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 17874 (mod 65536): B = 168682090258 (mod 618475290624), clock 36, endpoint 950980727 + 3486784401 z. -/
def route65 : Chain :=
  ⟨⟨168682090258, 618475290624⟩, 36, [], 36⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 168682090258 618475290624 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 18377 (mod 65536): B = 173428993810 (mod 618475290624), clock 36, endpoint 2933227181 + 10460353203 z. -/
def route66 : Chain :=
  ⟨⟨173428993810, 618475290624⟩, 36, [], 36⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 173428993810 618475290624 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 18415 (mod 65536): B = 173787606802 (mod 618475290624), clock 36, endpoint 326588051 + 1162261467 z. -/
def route67 : Chain :=
  ⟨⟨173787606802, 618475290624⟩, 36, [], 36⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 173787606802 618475290624 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 18466 (mod 65536): B = 174268903186 (mod 618475290624), clock 36, endpoint 982477559 + 3486784401 z. -/
def route68 : Chain :=
  ⟨⟨174268903186, 618475290624⟩, 36, [], 36⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 174268903186 618475290624 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 18526 (mod 65536): B = 174835134226 (mod 618475290624), clock 36, endpoint 985669805 + 3486784401 z. -/
def route69 : Chain :=
  ⟨⟨174835134226, 618475290624⟩, 36, [], 36⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 174835134226 618475290624 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 18563 (mod 65536): B = 175184310034 (mod 618475290624), clock 36, endpoint 987638357 + 3486784401 z. -/
def route70 : Chain :=
  ⟨⟨175184310034, 618475290624⟩, 36, [], 36⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 175184310034 618475290624 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 18896 (mod 65536): B = 178326892306 (mod 618475290624), clock 36, endpoint 1005355325 + 3486784401 z. -/
def route71 : Chain :=
  ⟨⟨178326892306, 618475290624⟩, 36, [], 36⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 178326892306 618475290624 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 19199 (mod 65536): B = 181186359058 (mod 618475290624), clock 36, endpoint 1021476170 + 3486784401 z. -/
def route72 : Chain :=
  ⟨⟨181186359058, 618475290624⟩, 36, [], 36⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 181186359058 618475290624 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 19268 (mod 65536): B = 181837524754 (mod 618475290624), clock 36, endpoint 3075441758 + 10460353203 z. -/
def route73 : Chain :=
  ⟨⟨181837524754, 618475290624⟩, 36, [], 36⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 181837524754 618475290624 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 19730 (mod 65536): B = 186197503762 (mod 618475290624), clock 36, endpoint 349909184 + 1162261467 z. -/
def route74 : Chain :=
  ⟨⟨186197503762, 618475290624⟩, 36, [], 36⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 186197503762 618475290624 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 20155 (mod 65536): B = 190208306962 (mod 618475290624), clock 36, endpoint 3217017890 + 10460353203 z. -/
def route75 : Chain :=
  ⟨⟨190208306962, 618475290624⟩, 36, [], 36⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 190208306962 618475290624 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 20222 (mod 65536): B = 190840598290 (mod 618475290624), clock 36, endpoint 3227711915 + 10460353203 z. -/
def route76 : Chain :=
  ⟨⟨190840598290, 618475290624⟩, 36, [], 36⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 190840598290 618475290624 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 20439 (mod 65536): B = 192888467218 (mod 618475290624), clock 36, endpoint 1087449263 + 3486784401 z. -/
def route77 : Chain :=
  ⟨⟨192888467218, 618475290624⟩, 36, [], 36⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 192888467218 618475290624 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 21014 (mod 65536): B = 198314848018 (mod 618475290624), clock 36, endpoint 1118041625 + 3486784401 z. -/
def route78 : Chain :=
  ⟨⟨198314848018, 618475290624⟩, 36, [], 36⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 198314848018 618475290624 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 21065 (mod 65536): B = 198796144402 (mod 618475290624), clock 36, endpoint 1120755035 + 3486784401 z. -/
def route79 : Chain :=
  ⟨⟨198796144402, 618475290624⟩, 36, [], 36⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 198796144402 618475290624 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 21330 (mod 65536): B = 201296998162 (mod 618475290624), clock 36, endpoint 378284708 + 1162261467 z. -/
def route80 : Chain :=
  ⟨⟨201296998162, 618475290624⟩, 36, [], 36⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 201296998162 618475290624 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 21523 (mod 65536): B = 203118374674 (mod 618475290624), clock 36, endpoint 3435367547 + 10460353203 z. -/
def route81 : Chain :=
  ⟨⟨203118374674, 618475290624⟩, 36, [], 36⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 203118374674 618475290624 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 21597 (mod 65536): B = 203816726290 (mod 618475290624), clock 36, endpoint 1149059621 + 3486784401 z. -/
def route82 : Chain :=
  ⟨⟨203816726290, 618475290624⟩, 36, [], 36⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 203816726290 618475290624 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 21767 (mod 65536): B = 205421047570 (mod 618475290624), clock 36, endpoint 128678258 + 387420489 z. -/
def route83 : Chain :=
  ⟨⟨205421047570, 618475290624⟩, 36, [], 36⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205421047570 618475290624 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 21839 (mod 65536): B = 206100524818 (mod 618475290624), clock 36, endpoint 387311672 + 1162261467 z. -/
def route84 : Chain :=
  ⟨⟨206100524818, 618475290624⟩, 36, [], 36⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 206100524818 618475290624 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 22109 (mod 65536): B = 208648564498 (mod 618475290624), clock 36, endpoint 3528900371 + 10460353203 z. -/
def route85 : Chain :=
  ⟨⟨208648564498, 618475290624⟩, 36, [], 36⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 208648564498 618475290624 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 22192 (mod 65536): B = 209431850770 (mod 618475290624), clock 36, endpoint 3542148191 + 10460353203 z. -/
def route86 : Chain :=
  ⟨⟨209431850770, 618475290624⟩, 36, [], 36⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 209431850770 618475290624 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 22383 (mod 65536): B = 211234352914 (mod 618475290624), clock 36, endpoint 132319784 + 387420489 z. -/
def route87 : Chain :=
  ⟨⟨211234352914, 618475290624⟩, 36, [], 36⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 211234352914 618475290624 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 22450 (mod 65536): B = 211866644242 (mod 618475290624), clock 36, endpoint 1194442724 + 3486784401 z. -/
def route88 : Chain :=
  ⟨⟨211866644242, 618475290624⟩, 36, [], 36⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 211866644242 618475290624 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 22461 (mod 65536): B = 211970453266 (mod 618475290624), clock 36, endpoint 398342657 + 1162261467 z. -/
def route89 : Chain :=
  ⟨⟨211970453266, 618475290624⟩, 36, [], 36⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 211970453266 618475290624 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 22507 (mod 65536): B = 212404563730 (mod 618475290624), clock 36, endpoint 399158453 + 1162261467 z. -/
def route90 : Chain :=
  ⟨⟨212404563730, 618475290624⟩, 36, [], 36⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 212404563730 618475290624 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 23143 (mod 65536): B = 218406612754 (mod 618475290624), clock 36, endpoint 136812575 + 387420489 z. -/
def route91 : Chain :=
  ⟨⟨218406612754, 618475290624⟩, 36, [], 36⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 218406612754 618475290624 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 23265 (mod 65536): B = 219557949202 (mod 618475290624), clock 36, endpoint 3713412215 + 10460353203 z. -/
def route92 : Chain :=
  ⟨⟨219557949202, 618475290624⟩, 36, [], 36⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 219557949202 618475290624 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 23678 (mod 65536): B = 223455506194 (mod 618475290624), clock 36, endpoint 3779332103 + 10460353203 z. -/
def route93 : Chain :=
  ⟨⟨223455506194, 618475290624⟩, 36, [], 36⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 223455506194 618475290624 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 24050 (mod 65536): B = 226966138642 (mod 618475290624), clock 36, endpoint 1279569296 + 3486784401 z. -/
def route94 : Chain :=
  ⟨⟨226966138642, 618475290624⟩, 36, [], 36⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 226966138642 618475290624 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 24329 (mod 65536): B = 229599112978 (mod 618475290624), clock 36, endpoint 431471081 + 1162261467 z. -/
def route95 : Chain :=
  ⟨⟨229599112978, 618475290624⟩, 36, [], 36⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 229599112978 618475290624 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 24339 (mod 65536): B = 229693484818 (mod 618475290624), clock 36, endpoint 1294945283 + 3486784401 z. -/
def route96 : Chain :=
  ⟨⟨229693484818, 618475290624⟩, 36, [], 36⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 229693484818 618475290624 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 25072 (mod 65536): B = 236610940690 (mod 618475290624), clock 36, endpoint 1333943894 + 3486784401 z. -/
def route97 : Chain :=
  ⟨⟨236610940690, 618475290624⟩, 36, [], 36⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 236610940690 618475290624 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 25472 (mod 65536): B = 240385814290 (mod 618475290624), clock 36, endpoint 1355225537 + 3486784401 z. -/
def route98 : Chain :=
  ⟨⟨240385814290, 618475290624⟩, 36, [], 36⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 240385814290 618475290624 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 26094 (mod 65536): B = 246255742738 (mod 618475290624), clock 36, endpoint 1388318492 + 3486784401 z. -/
def route99 : Chain :=
  ⟨⟨246255742738, 618475290624⟩, 36, [], 36⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 246255742738 618475290624 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 26111 (mod 65536): B = 246416174866 (mod 618475290624), clock 36, endpoint 1389222962 + 3486784401 z. -/
def route100 : Chain :=
  ⟨⟨246416174866, 618475290624⟩, 36, [], 36⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 246416174866 618475290624 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 26219 (mod 65536): B = 247435390738 (mod 618475290624), clock 36, endpoint 1394969006 + 3486784401 z. -/
def route101 : Chain :=
  ⟨⟨247435390738, 618475290624⟩, 36, [], 36⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 247435390738 618475290624 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 27106 (mod 65536): B = 255806172946 (mod 618475290624), clock 36, endpoint 480720350 + 1162261467 z. -/
def route102 : Chain :=
  ⟨⟨255806172946, 618475290624⟩, 36, [], 36⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 255806172946 618475290624 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 27497 (mod 65536): B = 259496111890 (mod 618475290624), clock 36, endpoint 162551540 + 387420489 z. -/
def route103 : Chain :=
  ⟨⟨259496111890, 618475290624⟩, 36, [], 36⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 259496111890 618475290624 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 27977 (mod 65536): B = 264025960210 (mod 618475290624), clock 36, endpoint 1488501827 + 3486784401 z. -/
def route104 : Chain :=
  ⟨⟨264025960210, 618475290624⟩, 36, [], 36⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 264025960210 618475290624 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 28061 (mod 65536): B = 264818683666 (mod 618475290624), clock 36, endpoint 497656991 + 1162261467 z. -/
def route105 : Chain :=
  ⟨⟨264818683666, 618475290624⟩, 36, [], 36⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 264818683666 618475290624 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 28105 (mod 65536): B = 265233919762 (mod 618475290624), clock 36, endpoint 498437318 + 1162261467 z. -/
def route106 : Chain :=
  ⟨⟨265233919762, 618475290624⟩, 36, [], 36⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 265233919762 618475290624 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 28449 (mod 65536): B = 268480311058 (mod 618475290624), clock 36, endpoint 4540842497 + 10460353203 z. -/
def route107 : Chain :=
  ⟨⟨268480311058, 618475290624⟩, 36, [], 36⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 268480311058 618475290624 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 28530 (mod 65536): B = 269244722962 (mod 618475290624), clock 36, endpoint 4553771096 + 10460353203 z. -/
def route108 : Chain :=
  ⟨⟨269244722962, 618475290624⟩, 36, [], 36⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 269244722962 618475290624 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 28683 (mod 65536): B = 270688612114 (mod 618475290624), clock 36, endpoint 508687976 + 1162261467 z. -/
def route109 : Chain :=
  ⟨⟨270688612114, 618475290624⟩, 36, [], 36⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 270688612114 618475290624 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 28750 (mod 65536): B = 271320903442 (mod 618475290624), clock 36, endpoint 509876201 + 1162261467 z. -/
def route110 : Chain :=
  ⟨⟨271320903442, 618475290624⟩, 36, [], 36⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 271320903442 618475290624 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 29231 (mod 65536): B = 275860188946 (mod 618475290624), clock 36, endpoint 172802198 + 387420489 z. -/
def route111 : Chain :=
  ⟨⟨275860188946, 618475290624⟩, 36, [], 36⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 275860188946 618475290624 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 29262 (mod 65536): B = 276152741650 (mod 618475290624), clock 36, endpoint 1556869106 + 3486784401 z. -/
def route112 : Chain :=
  ⟨⟨276152741650, 618475290624⟩, 36, [], 36⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 276152741650 618475290624 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 29426 (mod 65536): B = 277700439826 (mod 618475290624), clock 36, endpoint 1565594579 + 3486784401 z. -/
def route113 : Chain :=
  ⟨⟨277700439826, 618475290624⟩, 36, [], 36⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 277700439826 618475290624 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 29853 (mod 65536): B = 281730117394 (mod 618475290624), clock 36, endpoint 176479193 + 387420489 z. -/
def route114 : Chain :=
  ⟨⟨281730117394, 618475290624⟩, 36, [], 36⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 281730117394 618475290624 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 29927 (mod 65536): B = 282428469010 (mod 618475290624), clock 36, endpoint 530749946 + 1162261467 z. -/
def route115 : Chain :=
  ⟨⟨282428469010, 618475290624⟩, 36, [], 36⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 282428469010 618475290624 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 30088 (mod 65536): B = 283947855634 (mod 618475290624), clock 36, endpoint 1600815698 + 3486784401 z. -/
def route116 : Chain :=
  ⟨⟨283947855634, 618475290624⟩, 36, [], 36⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 283947855634 618475290624 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 30848 (mod 65536): B = 291120115474 (mod 618475290624), clock 36, endpoint 1641250820 + 3486784401 z. -/
def route117 : Chain :=
  ⟨⟨291120115474, 618475290624⟩, 36, [], 36⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 291120115474 618475290624 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 31220 (mod 65536): B = 294630747922 (mod 618475290624), clock 36, endpoint 4983128243 + 10460353203 z. -/
def route118 : Chain :=
  ⟨⟨294630747922, 618475290624⟩, 36, [], 36⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 294630747922 618475290624 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 31282 (mod 65536): B = 295215853330 (mod 618475290624), clock 36, endpoint 554780468 + 1162261467 z. -/
def route119 : Chain :=
  ⟨⟨295215853330, 618475290624⟩, 36, [], 36⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 295215853330 618475290624 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 31416 (mod 65536): B = 296480435986 (mod 618475290624), clock 36, endpoint 557156918 + 1162261467 z. -/
def route120 : Chain :=
  ⟨⟨296480435986, 618475290624⟩, 36, [], 36⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 296480435986 618475290624 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 31440 (mod 65536): B = 296706928402 (mod 618475290624), clock 36, endpoint 1672747652 + 3486784401 z. -/
def route121 : Chain :=
  ⟨⟨296706928402, 618475290624⟩, 36, [], 36⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 296706928402 618475290624 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 31470 (mod 65536): B = 296990043922 (mod 618475290624), clock 36, endpoint 1674343775 + 3486784401 z. -/
def route122 : Chain :=
  ⟨⟨296990043922, 618475290624⟩, 36, [], 36⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 296990043922 618475290624 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 31837 (mod 65536): B = 300453490450 (mod 618475290624), clock 36, endpoint 564623228 + 1162261467 z. -/
def route123 : Chain :=
  ⟨⟨300453490450, 618475290624⟩, 36, [], 36⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 300453490450 618475290624 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 32342 (mod 65536): B = 305219268370 (mod 618475290624), clock 36, endpoint 5162213270 + 10460353203 z. -/
def route124 : Chain :=
  ⟨⟨305219268370, 618475290624⟩, 36, [], 36⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 305219268370 618475290624 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 32413 (mod 65536): B = 305889308434 (mod 618475290624), clock 36, endpoint 574838417 + 1162261467 z. -/
def route125 : Chain :=
  ⟨⟨305889308434, 618475290624⟩, 36, [], 36⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 305889308434 618475290624 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 32586 (mod 65536): B = 307521941266 (mod 618475290624), clock 36, endpoint 192635507 + 387420489 z. -/
def route126 : Chain :=
  ⟨⟨307521941266, 618475290624⟩, 36, [], 36⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 307521941266 618475290624 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 32658 (mod 65536): B = 308201418514 (mod 618475290624), clock 36, endpoint 579183419 + 1162261467 z. -/
def route127 : Chain :=
  ⟨⟨308201418514, 618475290624⟩, 36, [], 36⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 308201418514 618475290624 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 32744 (mod 65536): B = 309013016338 (mod 618475290624), clock 36, endpoint 1742125808 + 3486784401 z. -/
def route128 : Chain :=
  ⟨⟨309013016338, 618475290624⟩, 36, [], 36⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 309013016338 618475290624 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 33615 (mod 65536): B = 317232803602 (mod 618475290624), clock 36, endpoint 596155529 + 1162261467 z. -/
def route129 : Chain :=
  ⟨⟨317232803602, 618475290624⟩, 36, [], 36⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 317232803602 618475290624 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 34237 (mod 65536): B = 323102732050 (mod 618475290624), clock 36, endpoint 607186514 + 1162261467 z. -/
def route130 : Chain :=
  ⟨⟨323102732050, 618475290624⟩, 36, [], 36⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 323102732050 618475290624 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 34527 (mod 65536): B = 325839515410 (mod 618475290624), clock 36, endpoint 1836988733 + 3486784401 z. -/
def route131 : Chain :=
  ⟨⟨325839515410, 618475290624⟩, 36, [], 36⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 325839515410 618475290624 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 34692 (mod 65536): B = 327396650770 (mod 618475290624), clock 36, endpoint 5537302229 + 10460353203 z. -/
def route132 : Chain :=
  ⟨⟨327396650770, 618475290624⟩, 36, [], 36⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 327396650770 618475290624 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 35158 (mod 65536): B = 331794378514 (mod 618475290624), clock 36, endpoint 1870560524 + 3486784401 z. -/
def route133 : Chain :=
  ⟨⟨331794378514, 618475290624⟩, 36, [], 36⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 331794378514 618475290624 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 35440 (mod 65536): B = 334455664402 (mod 618475290624), clock 36, endpoint 16970076740 + 31381059609 z. -/
def route134 : Chain :=
  ⟨⟨334455664402, 618475290624⟩, 36, [], 36⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 334455664402 618475290624 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 35794 (mod 65536): B = 337796427538 (mod 618475290624), clock 36, endpoint 1904398337 + 3486784401 z. -/
def route135 : Chain :=
  ⟨⟨337796427538, 618475290624⟩, 36, [], 36⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 337796427538 618475290624 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 35854 (mod 65536): B = 338362658578 (mod 618475290624), clock 36, endpoint 1907590583 + 3486784401 z. -/
def route136 : Chain :=
  ⟨⟨338362658578, 618475290624⟩, 36, [], 36⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 338362658578 618475290624 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 36073 (mod 65536): B = 340429401874 (mod 618475290624), clock 36, endpoint 213249143 + 387420489 z. -/
def route137 : Chain :=
  ⟨⟨340429401874, 618475290624⟩, 36, [], 36⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 340429401874 618475290624 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 36393 (mod 65536): B = 343449300754 (mod 618475290624), clock 36, endpoint 1936267598 + 3486784401 z. -/
def route138 : Chain :=
  ⟨⟨343449300754, 618475290624⟩, 36, [], 36⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 343449300754 618475290624 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 36705 (mod 65536): B = 346393702162 (mod 618475290624), clock 36, endpoint 1952867279 + 3486784401 z. -/
def route139 : Chain :=
  ⟨⟨346393702162, 618475290624⟩, 36, [], 36⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 346393702162 618475290624 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 36987 (mod 65536): B = 349054988050 (mod 618475290624), clock 36, endpoint 1967870837 + 3486784401 z. -/
def route140 : Chain :=
  ⟨⟨349054988050, 618475290624⟩, 36, [], 36⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 349054988050 618475290624 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 36996 (mod 65536): B = 349139922706 (mod 618475290624), clock 36, endpoint 5905049021 + 10460353203 z. -/
def route141 : Chain :=
  ⟨⟨349139922706, 618475290624⟩, 36, [], 36⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 349139922706 618475290624 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 37038 (mod 65536): B = 349536284434 (mod 618475290624), clock 36, endpoint 1970584247 + 3486784401 z. -/
def route142 : Chain :=
  ⟨⟨349536284434, 618475290624⟩, 36, [], 36⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 349536284434 618475290624 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 37303 (mod 65536): B = 352037138194 (mod 618475290624), clock 36, endpoint 661561112 + 1162261467 z. -/
def route143 : Chain :=
  ⟨⟨352037138194, 618475290624⟩, 36, [], 36⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 352037138194 618475290624 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 37328 (mod 65536): B = 352273067794 (mod 618475290624), clock 36, endpoint 5958040313 + 10460353203 z. -/
def route144 : Chain :=
  ⟨⟨352273067794, 618475290624⟩, 36, [], 36⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 352273067794 618475290624 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 37483 (mod 65536): B = 353735831314 (mod 618475290624), clock 36, endpoint 5982780224 + 10460353203 z. -/
def route145 : Chain :=
  ⟨⟨353735831314, 618475290624⟩, 36, [], 36⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 353735831314 618475290624 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 38258 (mod 65536): B = 361049648914 (mod 618475290624), clock 36, endpoint 678497753 + 1162261467 z. -/
def route146 : Chain :=
  ⟨⟨361049648914, 618475290624⟩, 36, [], 36⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 361049648914 618475290624 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 38571 (mod 65536): B = 364003487506 (mod 618475290624), clock 36, endpoint 2052146144 + 3486784401 z. -/
def route147 : Chain :=
  ⟨⟨364003487506, 618475290624⟩, 36, [], 36⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 364003487506 618475290624 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 38633 (mod 65536): B = 364588592914 (mod 618475290624), clock 36, endpoint 685148267 + 1162261467 z. -/
def route148 : Chain :=
  ⟨⟨364588592914, 618475290624⟩, 36, [], 36⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 364588592914 618475290624 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 39502 (mod 65536): B = 372789505810 (mod 618475290624), clock 36, endpoint 700559723 + 1162261467 z. -/
def route149 : Chain :=
  ⟨⟨372789505810, 618475290624⟩, 36, [], 36⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 372789505810 618475290624 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 39503 (mod 65536): B = 372798942994 (mod 618475290624), clock 36, endpoint 2101732373 + 3486784401 z. -/
def route150 : Chain :=
  ⟨⟨372798942994, 618475290624⟩, 36, [], 36⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 372798942994 618475290624 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 40125 (mod 65536): B = 378668871442 (mod 618475290624), clock 36, endpoint 2134825328 + 3486784401 z. -/
def route151 : Chain :=
  ⟨⟨378668871442, 618475290624⟩, 36, [], 36⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 378668871442 618475290624 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 40164 (mod 65536): B = 379036921618 (mod 618475290624), clock 36, endpoint 2136900287 + 3486784401 z. -/
def route152 : Chain :=
  ⟨⟨379036921618, 618475290624⟩, 36, [], 36⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 379036921618 618475290624 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 40191 (mod 65536): B = 379291725586 (mod 618475290624), clock 36, endpoint 712778933 + 1162261467 z. -/
def route153 : Chain :=
  ⟨⟨379291725586, 618475290624⟩, 36, [], 36⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 379291725586 618475290624 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 40370 (mod 65536): B = 380980981522 (mod 618475290624), clock 36, endpoint 2147860334 + 3486784401 z. -/
def route154 : Chain :=
  ⟨⟨380980981522, 618475290624⟩, 36, [], 36⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 380980981522 618475290624 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 40559 (mod 65536): B = 382764609298 (mod 618475290624), clock 36, endpoint 239768435 + 387420489 z. -/
def route155 : Chain :=
  ⟨⟨382764609298, 618475290624⟩, 36, [], 36⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 382764609298 618475290624 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 40579 (mod 65536): B = 382953352978 (mod 618475290624), clock 36, endpoint 6476939975 + 10460353203 z. -/
def route156 : Chain :=
  ⟨⟨382953352978, 618475290624⟩, 36, [], 36⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 382953352978 618475290624 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 40746 (mod 65536): B = 384529362706 (mod 618475290624), clock 36, endpoint 722621693 + 1162261467 z. -/
def route157 : Chain :=
  ⟨⟨384529362706, 618475290624⟩, 36, [], 36⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 384529362706 618475290624 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 41378 (mod 65536): B = 390493662994 (mod 618475290624), clock 36, endpoint 2201490074 + 3486784401 z. -/
def route158 : Chain :=
  ⟨⟨390493662994, 618475290624⟩, 36, [], 36⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 390493662994 618475290624 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 41970 (mod 65536): B = 396080475922 (mod 618475290624), clock 36, endpoint 2232986906 + 3486784401 z. -/
def route159 : Chain :=
  ⟨⟨396080475922, 618475290624⟩, 36, [], 36⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 396080475922 618475290624 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 42057 (mod 65536): B = 396901510930 (mod 618475290624), clock 36, endpoint 745871888 + 1162261467 z. -/
def route160 : Chain :=
  ⟨⟨396901510930, 618475290624⟩, 36, [], 36⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 396901510930 618475290624 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 42079 (mod 65536): B = 397109128978 (mod 618475290624), clock 36, endpoint 2238786155 + 3486784401 z. -/
def route161 : Chain :=
  ⟨⟨397109128978, 618475290624⟩, 36, [], 36⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 397109128978 618475290624 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 42968 (mod 65536): B = 405498785554 (mod 618475290624), clock 36, endpoint 762028202 + 1162261467 z. -/
def route162 : Chain :=
  ⟨⟨405498785554, 618475290624⟩, 36, [], 36⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 405498785554 618475290624 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 43392 (mod 65536): B = 409500151570 (mod 618475290624), clock 36, endpoint 2308643147 + 3486784401 z. -/
def route163 : Chain :=
  ⟨⟨409500151570, 618475290624⟩, 36, [], 36⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 409500151570 618475290624 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 43480 (mod 65536): B = 410330623762 (mod 618475290624), clock 36, endpoint 2313325109 + 3486784401 z. -/
def route164 : Chain :=
  ⟨⟨410330623762, 618475290624⟩, 36, [], 36⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 410330623762 618475290624 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 43504 (mod 65536): B = 410557116178 (mod 618475290624), clock 36, endpoint 6943806020 + 10460353203 z. -/
def route165 : Chain :=
  ⟨⟨410557116178, 618475290624⟩, 36, [], 36⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 410557116178 618475290624 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 43822 (mod 65536): B = 413558140690 (mod 618475290624), clock 36, endpoint 2331520913 + 3486784401 z. -/
def route166 : Chain :=
  ⟨⟨413558140690, 618475290624⟩, 36, [], 36⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 413558140690 618475290624 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 43945 (mod 65536): B = 414718914322 (mod 618475290624), clock 36, endpoint 2338065020 + 3486784401 z. -/
def route167 : Chain :=
  ⟨⟨414718914322, 618475290624⟩, 36, [], 36⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 414718914322 618475290624 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 44014 (mod 65536): B = 415370080018 (mod 618475290624), clock 36, endpoint 2341736102 + 3486784401 z. -/
def route168 : Chain :=
  ⟨⟨415370080018, 618475290624⟩, 36, [], 36⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 415370080018 618475290624 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 44767 (mod 65536): B = 422476279570 (mod 618475290624), clock 36, endpoint 793932932 + 1162261467 z. -/
def route169 : Chain :=
  ⟨⟨422476279570, 618475290624⟩, 36, [], 36⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 422476279570 618475290624 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 44834 (mod 65536): B = 423108570898 (mod 618475290624), clock 36, endpoint 795121157 + 1162261467 z. -/
def route170 : Chain :=
  ⟨⟨423108570898, 618475290624⟩, 36, [], 36⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 423108570898 618475290624 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 45170 (mod 65536): B = 426279464722 (mod 618475290624), clock 36, endpoint 21629160452 + 31381059609 z. -/
def route171 : Chain :=
  ⟨⟨426279464722, 618475290624⟩, 36, [], 36⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 426279464722 618475290624 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 45346 (mod 65536): B = 427940409106 (mod 618475290624), clock 36, endpoint 2412603974 + 3486784401 z. -/
def route172 : Chain :=
  ⟨⟨427940409106, 618475290624⟩, 36, [], 36⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 427940409106 618475290624 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 46355 (mod 65536): B = 437462527762 (mod 618475290624), clock 36, endpoint 7398860753 + 10460353203 z. -/
def route173 : Chain :=
  ⟨⟨437462527762, 618475290624⟩, 36, [], 36⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 437462527762 618475290624 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 46633 (mod 65536): B = 440086064914 (mod 618475290624), clock 36, endpoint 827025887 + 1162261467 z. -/
def route174 : Chain :=
  ⟨⟨440086064914, 618475290624⟩, 36, [], 36⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 440086064914 618475290624 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 46960 (mod 65536): B = 443172024082 (mod 618475290624), clock 36, endpoint 7495426208 + 10460353203 z. -/
def route175 : Chain :=
  ⟨⟨443172024082, 618475290624⟩, 36, [], 36⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 443172024082 618475290624 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 47058 (mod 65536): B = 444096868114 (mod 618475290624), clock 36, endpoint 7511068217 + 10460353203 z. -/
def route176 : Chain :=
  ⟨⟨444096868114, 618475290624⟩, 36, [], 36⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 444096868114 618475290624 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 47302 (mod 65536): B = 446399541010 (mod 618475290624), clock 36, endpoint 2516671208 + 3486784401 z. -/
def route177 : Chain :=
  ⟨⟨446399541010, 618475290624⟩, 36, [], 36⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 446399541010 618475290624 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 47582 (mod 65536): B = 449041952530 (mod 618475290624), clock 36, endpoint 7594705073 + 10460353203 z. -/
def route178 : Chain :=
  ⟨⟨449041952530, 618475290624⟩, 36, [], 36⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 449041952530 618475290624 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 47858 (mod 65536): B = 451646615314 (mod 618475290624), clock 36, endpoint 7638758075 + 10460353203 z. -/
def route179 : Chain :=
  ⟨⟨451646615314, 618475290624⟩, 36, [], 36⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 451646615314 618475290624 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 48146 (mod 65536): B = 454364524306 (mod 618475290624), clock 36, endpoint 2561575475 + 3486784401 z. -/
def route180 : Chain :=
  ⟨⟨454364524306, 618475290624⟩, 36, [], 36⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 454364524306 618475290624 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 48302 (mod 65536): B = 455836725010 (mod 618475290624), clock 36, endpoint 7709625947 + 10460353203 z. -/
def route181 : Chain :=
  ⟨⟨455836725010, 618475290624⟩, 36, [], 36⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 455836725010 618475290624 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 48976 (mod 65536): B = 462197387026 (mod 618475290624), clock 36, endpoint 2605734884 + 3486784401 z. -/
def route182 : Chain :=
  ⟨⟨462197387026, 618475290624⟩, 36, [], 36⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 462197387026 618475290624 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 49135 (mod 65536): B = 463697899282 (mod 618475290624), clock 36, endpoint 290466038 + 387420489 z. -/
def route183 : Chain :=
  ⟨⟨463697899282, 618475290624⟩, 36, [], 36⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 463697899282 618475290624 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 49198 (mod 65536): B = 464292441874 (mod 618475290624), clock 36, endpoint 2617546196 + 3486784401 z. -/
def route184 : Chain :=
  ⟨⟨464292441874, 618475290624⟩, 36, [], 36⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 464292441874 618475290624 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 49280 (mod 65536): B = 465066290962 (mod 618475290624), clock 36, endpoint 7865726798 + 10460353203 z. -/
def route185 : Chain :=
  ⟨⟨465066290962, 618475290624⟩, 36, [], 36⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 465066290962 618475290624 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 49584 (mod 65536): B = 467935194898 (mod 618475290624), clock 36, endpoint 23742746831 + 31381059609 z. -/
def route186 : Chain :=
  ⟨⟨467935194898, 618475290624⟩, 36, [], 36⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 467935194898 618475290624 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 49743 (mod 65536): B = 469435707154 (mod 618475290624), clock 36, endpoint 882180812 + 1162261467 z. -/
def route187 : Chain :=
  ⟨⟨469435707154, 618475290624⟩, 36, [], 36⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 469435707154 618475290624 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 49902 (mod 65536): B = 470936219410 (mod 618475290624), clock 36, endpoint 7965005663 + 10460353203 z. -/
def route188 : Chain :=
  ⟨⟨470936219410, 618475290624⟩, 36, [], 36⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 470936219410 618475290624 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 49968 (mod 65536): B = 471559073554 (mod 618475290624), clock 36, endpoint 2658513359 + 3486784401 z. -/
def route189 : Chain :=
  ⟨⟨471559073554, 618475290624⟩, 36, [], 36⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 471559073554 618475290624 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 50322 (mod 65536): B = 474899836690 (mod 618475290624), clock 36, endpoint 2677347614 + 3486784401 z. -/
def route190 : Chain :=
  ⟨⟨474899836690, 618475290624⟩, 36, [], 36⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 474899836690 618475290624 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 50365 (mod 65536): B = 475305635602 (mod 618475290624), clock 36, endpoint 893211797 + 1162261467 z. -/
def route191 : Chain :=
  ⟨⟨475305635602, 618475290624⟩, 36, [], 36⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 475305635602 618475290624 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 50620 (mod 65536): B = 477712117522 (mod 618475290624), clock 36, endpoint 2693202437 + 3486784401 z. -/
def route192 : Chain :=
  ⟨⟨477712117522, 618475290624⟩, 36, [], 36⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 477712117522 618475290624 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 50834 (mod 65536): B = 479731674898 (mod 618475290624), clock 36, endpoint 8113764350 + 10460353203 z. -/
def route193 : Chain :=
  ⟨⟨479731674898, 618475290624⟩, 36, [], 36⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 479731674898 618475290624 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 50923 (mod 65536): B = 480571584274 (mod 618475290624), clock 36, endpoint 2709323282 + 3486784401 z. -/
def route194 : Chain :=
  ⟨⟨480571584274, 618475290624⟩, 36, [], 36⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 480571584274 618475290624 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 52736 (mod 65536): B = 497681198866 (mod 618475290624), clock 36, endpoint 8417346986 + 10460353203 z. -/
def route195 : Chain :=
  ⟨⟨497681198866, 618475290624⟩, 36, [], 36⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 497681198866 618475290624 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 53358 (mod 65536): B = 503551127314 (mod 618475290624), clock 36, endpoint 8516625851 + 10460353203 z. -/
def route196 : Chain :=
  ⟨⟨503551127314, 618475290624⟩, 36, [], 36⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 503551127314 618475290624 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 53508 (mod 65536): B = 504966704914 (mod 618475290624), clock 36, endpoint 2846855900 + 3486784401 z. -/
def route197 : Chain :=
  ⟨⟨504966704914, 618475290624⟩, 36, [], 36⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 504966704914 618475290624 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 53592 (mod 65536): B = 505759428370 (mod 618475290624), clock 36, endpoint 2851325045 + 3486784401 z. -/
def route198 : Chain :=
  ⟨⟨505759428370, 618475290624⟩, 36, [], 36⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 505759428370 618475290624 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 53674 (mod 65536): B = 506533277458 (mod 618475290624), clock 36, endpoint 951895928 + 1162261467 z. -/
def route199 : Chain :=
  ⟨⟨506533277458, 618475290624⟩, 36, [], 36⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 506533277458 618475290624 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 53720 (mod 65536): B = 506967387922 (mod 618475290624), clock 36, endpoint 952711724 + 1162261467 z. -/
def route200 : Chain :=
  ⟨⟨506967387922, 618475290624⟩, 36, [], 36⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 506967387922 618475290624 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 54322 (mod 65536): B = 512648572690 (mod 618475290624), clock 36, endpoint 2890164044 + 3486784401 z. -/
def route201 : Chain :=
  ⟨⟨512648572690, 618475290624⟩, 36, [], 36⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 512648572690 618475290624 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 54715 (mod 65536): B = 516357386002 (mod 618475290624), clock 36, endpoint 2911073258 + 3486784401 z. -/
def route202 : Chain :=
  ⟨⟨516357386002, 618475290624⟩, 36, [], 36⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 516357386002 618475290624 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 54962 (mod 65536): B = 518688370450 (mod 618475290624), clock 36, endpoint 974738225 + 1162261467 z. -/
def route203 : Chain :=
  ⟨⟨518688370450, 618475290624⟩, 36, [], 36⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 518688370450 618475290624 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 55207 (mod 65536): B = 521000480530 (mod 618475290624), clock 36, endpoint 979083227 + 1162261467 z. -/
def route204 : Chain :=
  ⟨⟨521000480530, 618475290624⟩, 36, [], 36⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 521000480530 618475290624 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 55586 (mod 65536): B = 524577173266 (mod 618475290624), clock 36, endpoint 985804679 + 1162261467 z. -/
def route205 : Chain :=
  ⟨⟨524577173266, 618475290624⟩, 36, [], 36⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 524577173266 618475290624 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 55969 (mod 65536): B = 528191614738 (mod 618475290624), clock 36, endpoint 2977791209 + 3486784401 z. -/
def route206 : Chain :=
  ⟨⟨528191614738, 618475290624⟩, 36, [], 36⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 528191614738 618475290624 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 56423 (mod 65536): B = 532476096274 (mod 618475290624), clock 36, endpoint 333549542 + 387420489 z. -/
def route207 : Chain :=
  ⟨⟨532476096274, 618475290624⟩, 36, [], 36⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 532476096274 618475290624 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 56507 (mod 65536): B = 533268819730 (mod 618475290624), clock 36, endpoint 3006415019 + 3486784401 z. -/
def route208 : Chain :=
  ⟨⟨533268819730, 618475290624⟩, 36, [], 36⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 533268819730 618475290624 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 56521 (mod 65536): B = 533400940306 (mod 618475290624), clock 36, endpoint 3007159877 + 3486784401 z. -/
def route209 : Chain :=
  ⟨⟨533400940306, 618475290624⟩, 36, [], 36⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 533400940306 618475290624 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 56809 (mod 65536): B = 536118849298 (mod 618475290624), clock 36, endpoint 9067447982 + 10460353203 z. -/
def route210 : Chain :=
  ⟨⟨536118849298, 618475290624⟩, 36, [], 36⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 536118849298 618475290624 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 57075 (mod 65536): B = 538629140242 (mod 618475290624), clock 36, endpoint 1012211651 + 1162261467 z. -/
def route211 : Chain :=
  ⟨⟨538629140242, 618475290624⟩, 36, [], 36⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 538629140242 618475290624 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 57174 (mod 65536): B = 539563421458 (mod 618475290624), clock 36, endpoint 9125706476 + 10460353203 z. -/
def route212 : Chain :=
  ⟨⟨539563421458, 618475290624⟩, 36, [], 36⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 539563421458 618475290624 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 57668 (mod 65536): B = 544225390354 (mod 618475290624), clock 36, endpoint 9204554963 + 10460353203 z. -/
def route213 : Chain :=
  ⟨⟨544225390354, 618475290624⟩, 36, [], 36⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 544225390354 618475290624 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 57695 (mod 65536): B = 544480194322 (mod 618475290624), clock 36, endpoint 1023207167 + 1162261467 z. -/
def route214 : Chain :=
  ⟨⟨544480194322, 618475290624⟩, 36, [], 36⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 544480194322 618475290624 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 57959 (mod 65536): B = 546971610898 (mod 618475290624), clock 36, endpoint 1027889129 + 1162261467 z. -/
def route215 : Chain :=
  ⟨⟨546971610898, 618475290624⟩, 36, [], 36⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 546971610898 618475290624 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 58030 (mod 65536): B = 547641650962 (mod 618475290624), clock 36, endpoint 1029148292 + 1162261467 z. -/
def route216 : Chain :=
  ⟨⟨547641650962, 618475290624⟩, 36, [], 36⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 547641650962 618475290624 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 58403 (mod 65536): B = 551161720594 (mod 618475290624), clock 36, endpoint 3107290007 + 3486784401 z. -/
def route217 : Chain :=
  ⟨⟨551161720594, 618475290624⟩, 36, [], 36⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 551161720594 618475290624 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 58653 (mod 65536): B = 553521016594 (mod 618475290624), clock 36, endpoint 3120591035 + 3486784401 z. -/
def route218 : Chain :=
  ⟨⟨553521016594, 618475290624⟩, 36, [], 36⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 553521016594 618475290624 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 58743 (mod 65536): B = 554370363154 (mod 618475290624), clock 36, endpoint 3125379404 + 3486784401 z. -/
def route219 : Chain :=
  ⟨⟨554370363154, 618475290624⟩, 36, [], 36⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 554370363154 618475290624 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 59298 (mod 65536): B = 559608000274 (mod 618475290624), clock 36, endpoint 3154907684 + 3486784401 z. -/
def route220 : Chain :=
  ⟨⟨559608000274, 618475290624⟩, 36, [], 36⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 559608000274 618475290624 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 59439 (mod 65536): B = 560938643218 (mod 618475290624), clock 36, endpoint 351378830 + 387420489 z. -/
def route221 : Chain :=
  ⟨⟨560938643218, 618475290624⟩, 36, [], 36⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 560938643218 618475290624 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 59561 (mod 65536): B = 562089979666 (mod 618475290624), clock 36, endpoint 1056300122 + 1162261467 z. -/
def route222 : Chain :=
  ⟨⟨562089979666, 618475290624⟩, 36, [], 36⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 562089979666 618475290624 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 59563 (mod 65536): B = 562108854034 (mod 618475290624), clock 36, endpoint 1056335591 + 1162261467 z. -/
def route223 : Chain :=
  ⟨⟨562108854034, 618475290624⟩, 36, [], 36⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 562108854034 618475290624 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 59617 (mod 65536): B = 562618461970 (mod 618475290624), clock 36, endpoint 3171879794 + 3486784401 z. -/
def route224 : Chain :=
  ⟨⟨562618461970, 618475290624⟩, 36, [], 36⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 562618461970 618475290624 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 59795 (mod 65536): B = 564298280722 (mod 618475290624), clock 36, endpoint 3181350125 + 3486784401 z. -/
def route225 : Chain :=
  ⟨⟨564298280722, 618475290624⟩, 36, [], 36⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 564298280722 618475290624 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 59963 (mod 65536): B = 565883727634 (mod 618475290624), clock 36, endpoint 1063429472 + 1162261467 z. -/
def route226 : Chain :=
  ⟨⟨565883727634, 618475290624⟩, 36, [], 36⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 565883727634 618475290624 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 60253 (mod 65536): B = 568620510994 (mod 618475290624), clock 36, endpoint 3205717607 + 3486784401 z. -/
def route227 : Chain :=
  ⟨⟨568620510994, 618475290624⟩, 36, [], 36⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 568620510994 618475290624 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 60562 (mod 65536): B = 571536600850 (mod 618475290624), clock 36, endpoint 1074052559 + 1162261467 z. -/
def route228 : Chain :=
  ⟨⟨571536600850, 618475290624⟩, 36, [], 36⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 571536600850 618475290624 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 60777 (mod 65536): B = 573565595410 (mod 618475290624), clock 36, endpoint 359288507 + 387420489 z. -/
def route229 : Chain :=
  ⟨⟨573565595410, 618475290624⟩, 36, [], 36⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 573565595410 618475290624 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 61328 (mod 65536): B = 578765483794 (mod 618475290624), clock 36, endpoint 3262912022 + 3486784401 z. -/
def route230 : Chain :=
  ⟨⟨578765483794, 618475290624⟩, 36, [], 36⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 578765483794 618475290624 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 61742 (mod 65536): B = 582672477970 (mod 618475290624), clock 36, endpoint 3284938523 + 3486784401 z. -/
def route231 : Chain :=
  ⟨⟨582672477970, 618475290624⟩, 36, [], 36⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 582672477970 618475290624 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 61762 (mod 65536): B = 582861221650 (mod 618475290624), clock 36, endpoint 1095334202 + 1162261467 z. -/
def route232 : Chain :=
  ⟨⟨582861221650, 618475290624⟩, 36, [], 36⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 582861221650 618475290624 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 61950 (mod 65536): B = 584635412242 (mod 618475290624), clock 36, endpoint 3296004977 + 3486784401 z. -/
def route233 : Chain :=
  ⟨⟨584635412242, 618475290624⟩, 36, [], 36⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 584635412242 618475290624 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 62313 (mod 65536): B = 588061110034 (mod 618475290624), clock 36, endpoint 1105106024 + 1162261467 z. -/
def route234 : Chain :=
  ⟨⟨588061110034, 618475290624⟩, 36, [], 36⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 588061110034 618475290624 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 62896 (mod 65536): B = 593562988306 (mod 618475290624), clock 36, endpoint 10039008188 + 10460353203 z. -/
def route235 : Chain :=
  ⟨⟨593562988306, 618475290624⟩, 36, [], 36⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 593562988306 618475290624 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 63073 (mod 65536): B = 595233369874 (mod 618475290624), clock 36, endpoint 1118584397 + 1162261467 z. -/
def route236 : Chain :=
  ⟨⟨595233369874, 618475290624⟩, 36, [], 36⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 595233369874 618475290624 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 63585 (mod 65536): B = 600065208082 (mod 618475290624), clock 36, endpoint 3382993694 + 3486784401 z. -/
def route237 : Chain :=
  ⟨⟨600065208082, 618475290624⟩, 36, [], 36⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 600065208082 618475290624 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 63876 (mod 65536): B = 602811428626 (mod 618475290624), clock 36, endpoint 30586284794 + 31381059609 z. -/
def route238 : Chain :=
  ⟨⟨602811428626, 618475290624⟩, 36, [], 36⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 602811428626 618475290624 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 64411 (mod 65536): B = 607860322066 (mod 618475290624), clock 36, endpoint 3426940286 + 3486784401 z. -/
def route239 : Chain :=
  ⟨⟨607860322066, 618475290624⟩, 36, [], 36⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 607860322066 618475290624 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 64942 (mod 65536): B = 612871466770 (mod 618475290624), clock 36, endpoint 31096725005 + 31381059609 z. -/
def route240 : Chain :=
  ⟨⟨612871466770, 618475290624⟩, 36, [], 36⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 612871466770 618475290624 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 65450 (mod 65536): B = 617665556242 (mod 618475290624), clock 36, endpoint 1160739785 + 1162261467 z. -/
def route241 : Chain :=
  ⟨⟨617665556242, 618475290624⟩, 36, [], 36⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 617665556242 618475290624 :=
  path (face J) hinv route241 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow14Depth16
