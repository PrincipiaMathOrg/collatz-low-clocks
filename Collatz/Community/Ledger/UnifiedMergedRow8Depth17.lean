import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,8) depth 17: 426 merged classes

Row (2,8) is `B = 20242 + 147456 n` (mali's V J map n-70e7a5cbda).
Depth <= 16 merged classes were formalized separately
(UnifiedMergedRow8Depth16 and earlier batches); these are the
minimal equal-clock merged classes at depth 17, excluding largest
subclasses:
n = 314, 605, 709, 715, 1211, 1445, 1815, 1994, 2010, 2235, 3203, 3314, 3773, 3867, 3882, 4615, 5526, 5818, 5958, 6461, 6877, 7165, 7365, 7563, 7678, 7726, 8035, 8157, 8306, 8573, 8587, 9285, 9710, 9783, 10098, 10162, 10558, 11767, 12362, 12567, 12850, 12999, 13102, 13490, 13630, 13827, 14139, 14362, 14470, 14519, 14662, 16270, 16341, 17221, 17562, 17738, 17987, 18787, 18802, 18958, 19203, 19541, 19662, 19943, 20314, 20535, 20798, 21106, 21691, 21787, 22519, 22725, 23613, 24010, 24291, 24517, 25458, 25573, 25799, 26365, 26778, 27685, 27927, 28023, 28253, 28570, 28757, 28822, 29067, 29189, 30078, 30549, 30565, 30691, 30989, 31671, 32186, 32261, 32266, 32434, 32554, 33458, 33733, 33798, 34147, 34423, 34469, 34706, 35034, 35242, 35739, 35882, 35939, 36110, 36615, 36666, 36733, 36926, 37067, 37221, 37370, 37434, 37447, 37470, 37879, 39218, 39555, 39671, 39678, 40750, 41271, 41826, 41997, 42109, 42158, 42725, 43269, 43685, 43867, 44030, 44082, 44250, 44654, 45003, 45059, 45106, 45477, 45703, 45950, 46618, 46794, 47085, 47310, 47491, 47594, 47642, 47934, 48075, 48381, 48389, 48597, 49621, 50170, 50563, 50586, 51326, 51546, 52062, 52118, 52167, 52462, 52565, 52570, 52581, 53127, 54295, 54342, 54373, 54597, 54826, 54923, 55134, 55742, 55850, 56635, 56637, 56925, 57274, 57411, 57598, 57774, 59613, 60253, 61019, 61383, 61610, 61902, 62231, 62302, 62598, 63026, 63166, 63589, 63643, 64110, 64266, 64567, 64974, 65098, 65514, 66142, 66197, 66395, 66474, 66706, 67226, 67326, 67390, 67483, 67493, 67498, 67973, 68187, 68299, 68451, 68611, 68877, 69082, 69134, 69205, 69422, 70490, 70725, 70787, 70970, 71095, 71165, 71574, 71678, 71965, 72074, 72142, 72183, 72195, 72702, 72750, 74299, 75242, 75749, 75982, 76941, 77230, 77315, 77498, 78882, 79197, 79538, 79627, 79818, 80026, 80221, 81802, 82005, 84133, 84151, 84210, 84462, 84547, 84914, 85418, 85511, 85851, 85899, 85981, 86981, 87223, 87366, 87619, 87623, 87877, 88282, 88637, 88731, 88814, 89034, 89315, 89438, 89469, 89861, 89885, 90251, 90503, 90629, 90845, 91110, 91186, 91275, 91694, 91869, 92094, 92466, 92475, 92718, 93047, 93165, 93626, 94405, 94407, 95998, 96330, 96397, 96445, 96933, 96955, 97159, 97354, 98231, 98629, 98650, 98930, 99607, 99613, 100323, 100486, 101134, 101303, 101930, 102382, 102663, 103179, 103227, 103395, 103623, 103914, 104026, 104055, 104189, 105051, 105415, 105827, 106173, 106298, 106310, 106394, 107034, 107127, 107306, 107749, 107926, 108146, 108373, 108581, 108826, 108894, 108942, 109013, 109230, 109239, 109515, 109559, 109789, 110298, 110474, 110731, 110805, 112003, 112110, 112470, 112519, 112562, 113162, 113405, 113578, 113866, 113933, 113989, 114311, 114858, 114874, 115274, 115526, 115578, 115610, 115735, 115995, 116358, 116462, 116837, 117486, 117589, 118670, 118778, 119015, 119742, 120701, 120766, 121530, 121725, 122310, 122403, 123301, 123527, 124018, 124094, 124261, 124933, 125411, 125645, 125755, 126301, 126667, 126846, 127015, 127431, 127930, 127994, 128055, 128285, 128389, 129143, 129155, 129478, 129795, 129918, 130053, 130314 (mod 131072).
Arms `B` and `9B-1` meet at equal clock 31, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 426/131072 of row parameter,
pairwise disjoint, disjoint from depth <= 16 classes and from vadymshvydun's landed
largest row-8 class `n = 0 (mod 4)` (further depth-17
minimal classes excluded as largest subclasses are listed in the note). Ternary overlap not computed, no
net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow8Depth17
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 314 (mod 131072): B = 46321426 (mod 19327352832), clock 31, endpoint 928523 + 387420489 z. -/
def route0 : Chain :=
  ⟨⟨46321426, 19327352832⟩, 31, [], 31⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46321426 19327352832 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 605 (mod 131072): B = 89231122 (mod 19327352832), clock 31, endpoint 198740 + 43046721 z. -/
def route1 : Chain :=
  ⟨⟨89231122, 19327352832⟩, 31, [], 31⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89231122 19327352832 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 709 (mod 131072): B = 104566546 (mod 19327352832), clock 31, endpoint 18864515 + 3486784401 z. -/
def route2 : Chain :=
  ⟨⟨104566546, 19327352832⟩, 31, [], 31⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104566546 19327352832 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 715 (mod 131072): B = 105451282 (mod 19327352832), clock 31, endpoint 6341375 + 1162261467 z. -/
def route3 : Chain :=
  ⟨⟨105451282, 19327352832⟩, 31, [], 31⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105451282 19327352832 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 1211 (mod 131072): B = 178589458 (mod 19327352832), clock 31, endpoint 32218742 + 3486784401 z. -/
def route4 : Chain :=
  ⟨⟨178589458, 19327352832⟩, 31, [], 31⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 178589458 19327352832 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1445 (mod 131072): B = 213094162 (mod 19327352832), clock 31, endpoint 12814544 + 1162261467 z. -/
def route5 : Chain :=
  ⟨⟨213094162, 19327352832⟩, 31, [], 31⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 213094162 19327352832 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1815 (mod 131072): B = 267652882 (mod 19327352832), clock 31, endpoint 5365154 + 387420489 z. -/
def route6 : Chain :=
  ⟨⟨267652882, 19327352832⟩, 31, [], 31⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 267652882 19327352832 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1994 (mod 131072): B = 294047506 (mod 19327352832), clock 31, endpoint 1964747 + 129140163 z. -/
def route7 : Chain :=
  ⟨⟨294047506, 19327352832⟩, 31, [], 31⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 294047506 19327352832 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 2010 (mod 131072): B = 296406802 (mod 19327352832), clock 31, endpoint 53473790 + 3486784401 z. -/
def route8 : Chain :=
  ⟨⟨296406802, 19327352832⟩, 31, [], 31⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 296406802 19327352832 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 2235 (mod 131072): B = 329584402 (mod 19327352832), clock 31, endpoint 178377734 + 10460353203 z. -/
def route9 : Chain :=
  ⟨⟨329584402, 19327352832⟩, 31, [], 31⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 329584402 19327352832 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 3203 (mod 131072): B = 472321810 (mod 19327352832), clock 31, endpoint 28403345 + 1162261467 z. -/
def route10 : Chain :=
  ⟨⟨472321810, 19327352832⟩, 31, [], 31⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 472321810 19327352832 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 3314 (mod 131072): B = 488689426 (mod 19327352832), clock 31, endpoint 3265292 + 129140163 z. -/
def route11 : Chain :=
  ⟨⟨488689426, 19327352832⟩, 31, [], 31⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 488689426 19327352832 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 3773 (mod 131072): B = 556371730 (mod 19327352832), clock 31, endpoint 1239176 + 43046721 z. -/
def route12 : Chain :=
  ⟨⟨556371730, 19327352832⟩, 31, [], 31⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 556371730 19327352832 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 3867 (mod 131072): B = 570232594 (mod 19327352832), clock 31, endpoint 308621387 + 10460353203 z. -/
def route13 : Chain :=
  ⟨⟨570232594, 19327352832⟩, 31, [], 31⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 570232594 19327352832 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 3882 (mod 131072): B = 572444434 (mod 19327352832), clock 31, endpoint 3824921 + 129140163 z. -/
def route14 : Chain :=
  ⟨⟨572444434, 19327352832⟩, 31, [], 31⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 572444434 19327352832 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 4615 (mod 131072): B = 680529682 (mod 19327352832), clock 31, endpoint 4547117 + 129140163 z. -/
def route15 : Chain :=
  ⟨⟨680529682, 19327352832⟩, 31, [], 31⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 680529682 19327352832 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 5526 (mod 131072): B = 814862098 (mod 19327352832), clock 31, endpoint 1814897 + 43046721 z. -/
def route16 : Chain :=
  ⟨⟨814862098, 19327352832⟩, 31, [], 31⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 814862098 19327352832 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 5818 (mod 131072): B = 857919250 (mod 19327352832), clock 31, endpoint 17197157 + 387420489 z. -/
def route17 : Chain :=
  ⟨⟨857919250, 19327352832⟩, 31, [], 31⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 857919250 19327352832 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 5958 (mod 131072): B = 878563090 (mod 19327352832), clock 31, endpoint 652259 + 14348907 z. -/
def route18 : Chain :=
  ⟨⟨878563090, 19327352832⟩, 31, [], 31⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 878563090 19327352832 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 6461 (mod 131072): B = 952733458 (mod 19327352832), clock 31, endpoint 6365909 + 129140163 z. -/
def route19 : Chain :=
  ⟨⟨952733458, 19327352832⟩, 31, [], 31⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 952733458 19327352832 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 6877 (mod 131072): B = 1014075154 (mod 19327352832), clock 31, endpoint 6775778 + 129140163 z. -/
def route20 : Chain :=
  ⟨⟨1014075154, 19327352832⟩, 31, [], 31⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1014075154 19327352832 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 7165 (mod 131072): B = 1056542482 (mod 19327352832), clock 31, endpoint 2353178 + 43046721 z. -/
def route21 : Chain :=
  ⟨⟨1056542482, 19327352832⟩, 31, [], 31⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1056542482 19327352832 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 7365 (mod 131072): B = 1086033682 (mod 19327352832), clock 31, endpoint 7256585 + 129140163 z. -/
def route22 : Chain :=
  ⟨⟨1086033682, 19327352832⟩, 31, [], 31⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1086033682 19327352832 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 7563 (mod 131072): B = 1115229970 (mod 19327352832), clock 31, endpoint 67064996 + 1162261467 z. -/
def route23 : Chain :=
  ⟨⟨1115229970, 19327352832⟩, 31, [], 31⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1115229970 19327352832 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 7678 (mod 131072): B = 1132187410 (mod 19327352832), clock 31, endpoint 2521658 + 43046721 z. -/
def route24 : Chain :=
  ⟨⟨1132187410, 19327352832⟩, 31, [], 31⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1132187410 19327352832 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 7726 (mod 131072): B = 1139265298 (mod 19327352832), clock 31, endpoint 7612265 + 129140163 z. -/
def route25 : Chain :=
  ⟨⟨1139265298, 19327352832⟩, 31, [], 31⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1139265298 19327352832 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 8035 (mod 131072): B = 1184829202 (mod 19327352832), clock 31, endpoint 23750129 + 387420489 z. -/
def route26 : Chain :=
  ⟨⟨1184829202, 19327352832⟩, 31, [], 31⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1184829202 19327352832 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 8157 (mod 131072): B = 1202818834 (mod 19327352832), clock 31, endpoint 8036912 + 129140163 z. -/
def route27 : Chain :=
  ⟨⟨1202818834, 19327352832⟩, 31, [], 31⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1202818834 19327352832 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 8306 (mod 131072): B = 1224789778 (mod 19327352832), clock 31, endpoint 24551147 + 387420489 z. -/
def route28 : Chain :=
  ⟨⟨1224789778, 19327352832⟩, 31, [], 31⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1224789778 19327352832 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 8573 (mod 131072): B = 1264160530 (mod 19327352832), clock 31, endpoint 8446781 + 129140163 z. -/
def route29 : Chain :=
  ⟨⟨1264160530, 19327352832⟩, 31, [], 31⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1264160530 19327352832 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 8587 (mod 131072): B = 1266224914 (mod 19327352832), clock 31, endpoint 228435491 + 3486784401 z. -/
def route30 : Chain :=
  ⟨⟨1266224914, 19327352832⟩, 31, [], 31⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1266224914 19327352832 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 9285 (mod 131072): B = 1369149202 (mod 19327352832), clock 31, endpoint 82334576 + 1162261467 z. -/
def route31 : Chain :=
  ⟨⟨1369149202, 19327352832⟩, 31, [], 31⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1369149202 19327352832 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 9710 (mod 131072): B = 1431818002 (mod 19327352832), clock 31, endpoint 3189008 + 43046721 z. -/
def route32 : Chain :=
  ⟨⟨1431818002, 19327352832⟩, 31, [], 31⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1431818002 19327352832 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 9783 (mod 131072): B = 1442582290 (mod 19327352832), clock 31, endpoint 86750516 + 1162261467 z. -/
def route33 : Chain :=
  ⟨⟨1442582290, 19327352832⟩, 31, [], 31⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1442582290 19327352832 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 10098 (mod 131072): B = 1489030930 (mod 19327352832), clock 31, endpoint 9949304 + 129140163 z. -/
def route34 : Chain :=
  ⟨⟨1489030930, 19327352832⟩, 31, [], 31⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1489030930 19327352832 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 10162 (mod 131072): B = 1498468114 (mod 19327352832), clock 31, endpoint 3337454 + 43046721 z. -/
def route35 : Chain :=
  ⟨⟨1498468114, 19327352832⟩, 31, [], 31⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1498468114 19327352832 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 10558 (mod 131072): B = 1556860690 (mod 19327352832), clock 31, endpoint 10402526 + 129140163 z. -/
def route36 : Chain :=
  ⟨⟨1556860690, 19327352832⟩, 31, [], 31⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1556860690 19327352832 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 11767 (mod 131072): B = 1735134994 (mod 19327352832), clock 31, endpoint 34781114 + 387420489 z. -/
def route37 : Chain :=
  ⟨⟨1735134994, 19327352832⟩, 31, [], 31⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1735134994 19327352832 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 12362 (mod 131072): B = 1822871314 (mod 19327352832), clock 31, endpoint 12179936 + 129140163 z. -/
def route38 : Chain :=
  ⟨⟨1822871314, 19327352832⟩, 31, [], 31⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1822871314 19327352832 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 12567 (mod 131072): B = 1853099794 (mod 19327352832), clock 31, endpoint 12381914 + 129140163 z. -/
def route39 : Chain :=
  ⟨⟨1853099794, 19327352832⟩, 31, [], 31⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1853099794 19327352832 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 12850 (mod 131072): B = 1894829842 (mod 19327352832), clock 31, endpoint 12660743 + 129140163 z. -/
def route40 : Chain :=
  ⟨⟨1894829842, 19327352832⟩, 31, [], 31⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1894829842 19327352832 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 12999 (mod 131072): B = 1916800786 (mod 19327352832), clock 31, endpoint 38422640 + 387420489 z. -/
def route41 : Chain :=
  ⟨⟨1916800786, 19327352832⟩, 31, [], 31⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1916800786 19327352832 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 13102 (mod 131072): B = 1931988754 (mod 19327352832), clock 31, endpoint 4303010 + 43046721 z. -/
def route42 : Chain :=
  ⟨⟨1931988754, 19327352832⟩, 31, [], 31⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1931988754 19327352832 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 13490 (mod 131072): B = 1989201682 (mod 19327352832), clock 31, endpoint 119621792 + 1162261467 z. -/
def route43 : Chain :=
  ⟨⟨1989201682, 19327352832⟩, 31, [], 31⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1989201682 19327352832 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 13630 (mod 131072): B = 2009845522 (mod 19327352832), clock 31, endpoint 1492139 + 14348907 z. -/
def route44 : Chain :=
  ⟨⟨2009845522, 19327352832⟩, 31, [], 31⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2009845522 19327352832 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 13827 (mod 131072): B = 2038894354 (mod 19327352832), clock 31, endpoint 367830254 + 3486784401 z. -/
def route45 : Chain :=
  ⟨⟨2038894354, 19327352832⟩, 31, [], 31⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2038894354 19327352832 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 14139 (mod 131072): B = 2084900626 (mod 19327352832), clock 31, endpoint 125376698 + 1162261467 z. -/
def route46 : Chain :=
  ⟨⟨2084900626, 19327352832⟩, 31, [], 31⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2084900626 19327352832 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 14362 (mod 131072): B = 2117783314 (mod 19327352832), clock 31, endpoint 42451373 + 387420489 z. -/
def route47 : Chain :=
  ⟨⟨2117783314, 19327352832⟩, 31, [], 31⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2117783314 19327352832 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 14470 (mod 131072): B = 2133708562 (mod 19327352832), clock 31, endpoint 4752290 + 43046721 z. -/
def route48 : Chain :=
  ⟨⟨2133708562, 19327352832⟩, 31, [], 31⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2133708562 19327352832 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 14519 (mod 131072): B = 2140933906 (mod 19327352832), clock 31, endpoint 42915431 + 387420489 z. -/
def route49 : Chain :=
  ⟨⟨2140933906, 19327352832⟩, 31, [], 31⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2140933906 19327352832 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 14662 (mod 131072): B = 2162020114 (mod 19327352832), clock 31, endpoint 1605116 + 14348907 z. -/
def route50 : Chain :=
  ⟨⟨2162020114, 19327352832⟩, 31, [], 31⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2162020114 19327352832 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 16270 (mod 131072): B = 2399129362 (mod 19327352832), clock 31, endpoint 5343446 + 43046721 z. -/
def route51 : Chain :=
  ⟨⟨2399129362, 19327352832⟩, 31, [], 31⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2399129362 19327352832 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 16341 (mod 131072): B = 2409598738 (mod 19327352832), clock 31, endpoint 48300869 + 387420489 z. -/
def route52 : Chain :=
  ⟨⟨2409598738, 19327352832⟩, 31, [], 31⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2409598738 19327352832 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 17221 (mod 131072): B = 2539360018 (mod 19327352832), clock 31, endpoint 50901959 + 387420489 z. -/
def route53 : Chain :=
  ⟨⟨2539360018, 19327352832⟩, 31, [], 31⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2539360018 19327352832 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 17562 (mod 131072): B = 2589642514 (mod 19327352832), clock 31, endpoint 17303294 + 129140163 z. -/
def route54 : Chain :=
  ⟨⟨2589642514, 19327352832⟩, 31, [], 31⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2589642514 19327352832 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 17738 (mod 131072): B = 2615594770 (mod 19327352832), clock 31, endpoint 5825567 + 43046721 z. -/
def route55 : Chain :=
  ⟨⟨2615594770, 19327352832⟩, 31, [], 31⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2615594770 19327352832 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 17987 (mod 131072): B = 2652311314 (mod 19327352832), clock 31, endpoint 53166089 + 387420489 z. -/
def route56 : Chain :=
  ⟨⟨2652311314, 19327352832⟩, 31, [], 31⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2652311314 19327352832 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 18787 (mod 131072): B = 2770276114 (mod 19327352832), clock 31, endpoint 18510239 + 129140163 z. -/
def route57 : Chain :=
  ⟨⟨2770276114, 19327352832⟩, 31, [], 31⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2770276114 19327352832 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 18802 (mod 131072): B = 2772487954 (mod 19327352832), clock 31, endpoint 55575053 + 387420489 z. -/
def route58 : Chain :=
  ⟨⟨2772487954, 19327352832⟩, 31, [], 31⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2772487954 19327352832 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 18958 (mod 131072): B = 2795491090 (mod 19327352832), clock 31, endpoint 18678719 + 129140163 z. -/
def route59 : Chain :=
  ⟨⟨2795491090, 19327352832⟩, 31, [], 31⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2795491090 19327352832 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 19203 (mod 131072): B = 2831617810 (mod 19327352832), clock 31, endpoint 170280965 + 1162261467 z. -/
def route60 : Chain :=
  ⟨⟨2831617810, 19327352832⟩, 31, [], 31⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2831617810 19327352832 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 19541 (mod 131072): B = 2881457938 (mod 19327352832), clock 31, endpoint 19253126 + 129140163 z. -/
def route61 : Chain :=
  ⟨⟨2881457938, 19327352832⟩, 31, [], 31⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2881457938 19327352832 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 19662 (mod 131072): B = 2899300114 (mod 19327352832), clock 31, endpoint 6457448 + 43046721 z. -/
def route62 : Chain :=
  ⟨⟨2899300114, 19327352832⟩, 31, [], 31⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2899300114 19327352832 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 19943 (mod 131072): B = 2940735250 (mod 19327352832), clock 31, endpoint 6549734 + 43046721 z. -/
def route63 : Chain :=
  ⟨⟨2940735250, 19327352832⟩, 31, [], 31⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2940735250 19327352832 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 20314 (mod 131072): B = 2995441426 (mod 19327352832), clock 31, endpoint 20014733 + 129140163 z. -/
def route64 : Chain :=
  ⟨⟨2995441426, 19327352832⟩, 31, [], 31⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2995441426 19327352832 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 20535 (mod 131072): B = 3028029202 (mod 19327352832), clock 31, endpoint 182092277 + 1162261467 z. -/
def route65 : Chain :=
  ⟨⟨3028029202, 19327352832⟩, 31, [], 31⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3028029202 19327352832 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 20798 (mod 131072): B = 3066810130 (mod 19327352832), clock 31, endpoint 6830534 + 43046721 z. -/
def route66 : Chain :=
  ⟨⟨3066810130, 19327352832⟩, 31, [], 31⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3066810130 19327352832 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 21106 (mod 131072): B = 3112226578 (mod 19327352832), clock 31, endpoint 20795060 + 129140163 z. -/
def route67 : Chain :=
  ⟨⟨3112226578, 19327352832⟩, 31, [], 31⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3112226578 19327352832 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 21691 (mod 131072): B = 3198488338 (mod 19327352832), clock 31, endpoint 192342935 + 1162261467 z. -/
def route68 : Chain :=
  ⟨⟨3198488338, 19327352832⟩, 31, [], 31⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3198488338 19327352832 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 21787 (mod 131072): B = 3212644114 (mod 19327352832), clock 31, endpoint 1738747802 + 10460353203 z. -/
def route69 : Chain :=
  ⟨⟨3212644114, 19327352832⟩, 31, [], 31⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3212644114 19327352832 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 22519 (mod 131072): B = 3320581906 (mod 19327352832), clock 31, endpoint 22187234 + 129140163 z. -/
def route70 : Chain :=
  ⟨⟨3320581906, 19327352832⟩, 31, [], 31⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3320581906 19327352832 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 22725 (mod 131072): B = 3350957842 (mod 19327352832), clock 31, endpoint 67170593 + 387420489 z. -/
def route71 : Chain :=
  ⟨⟨3350957842, 19327352832⟩, 31, [], 31⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3350957842 19327352832 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 23613 (mod 131072): B = 3481898770 (mod 19327352832), clock 31, endpoint 23265110 + 129140163 z. -/
def route72 : Chain :=
  ⟨⟨3481898770, 19327352832⟩, 31, [], 31⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3481898770 19327352832 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 24010 (mod 131072): B = 3540438802 (mod 19327352832), clock 31, endpoint 23656259 + 129140163 z. -/
def route73 : Chain :=
  ⟨⟨3540438802, 19327352832⟩, 31, [], 31⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3540438802 19327352832 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 24291 (mod 131072): B = 3581873938 (mod 19327352832), clock 31, endpoint 23933117 + 129140163 z. -/
def route74 : Chain :=
  ⟨⟨3581873938, 19327352832⟩, 31, [], 31⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3581873938 19327352832 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 24517 (mod 131072): B = 3615198994 (mod 19327352832), clock 31, endpoint 24155786 + 129140163 z. -/
def route75 : Chain :=
  ⟨⟨3615198994, 19327352832⟩, 31, [], 31⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3615198994 19327352832 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 25458 (mod 131072): B = 3753955090 (mod 19327352832), clock 31, endpoint 75248750 + 387420489 z. -/
def route76 : Chain :=
  ⟨⟨3753955090, 19327352832⟩, 31, [], 31⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3753955090 19327352832 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 25573 (mod 131072): B = 3770912530 (mod 19327352832), clock 31, endpoint 25196222 + 129140163 z. -/
def route77 : Chain :=
  ⟨⟨3770912530, 19327352832⟩, 31, [], 31⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3770912530 19327352832 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 25799 (mod 131072): B = 3804237586 (mod 19327352832), clock 31, endpoint 25418891 + 129140163 z. -/
def route78 : Chain :=
  ⟨⟨3804237586, 19327352832⟩, 31, [], 31⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3804237586 19327352832 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 26365 (mod 131072): B = 3887697682 (mod 19327352832), clock 31, endpoint 25976549 + 129140163 z. -/
def route79 : Chain :=
  ⟨⟨3887697682, 19327352832⟩, 31, [], 31⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3887697682 19327352832 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 26778 (mod 131072): B = 3948597010 (mod 19327352832), clock 31, endpoint 79150385 + 387420489 z. -/
def route80 : Chain :=
  ⟨⟨3948597010, 19327352832⟩, 31, [], 31⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3948597010 19327352832 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 27685 (mod 131072): B = 4082339602 (mod 19327352832), clock 31, endpoint 27277094 + 129140163 z. -/
def route81 : Chain :=
  ⟨⟨4082339602, 19327352832⟩, 31, [], 31⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4082339602 19327352832 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 27927 (mod 131072): B = 4118023954 (mod 19327352832), clock 31, endpoint 82546580 + 387420489 z. -/
def route82 : Chain :=
  ⟨⟨4118023954, 19327352832⟩, 31, [], 31⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4118023954 19327352832 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 28023 (mod 131072): B = 4132179730 (mod 19327352832), clock 31, endpoint 27610112 + 129140163 z. -/
def route83 : Chain :=
  ⟨⟨4132179730, 19327352832⟩, 31, [], 31⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4132179730 19327352832 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 28253 (mod 131072): B = 4166094610 (mod 19327352832), clock 31, endpoint 27836723 + 129140163 z. -/
def route84 : Chain :=
  ⟨⟨4166094610, 19327352832⟩, 31, [], 31⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4166094610 19327352832 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 28570 (mod 131072): B = 4212838162 (mod 19327352832), clock 31, endpoint 28149050 + 129140163 z. -/
def route85 : Chain :=
  ⟨⟨4212838162, 19327352832⟩, 31, [], 31⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4212838162 19327352832 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 28757 (mod 131072): B = 4240412434 (mod 19327352832), clock 31, endpoint 84999881 + 387420489 z. -/
def route86 : Chain :=
  ⟨⟨4240412434, 19327352832⟩, 31, [], 31⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4240412434 19327352832 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 28822 (mod 131072): B = 4249997074 (mod 19327352832), clock 31, endpoint 9465779 + 43046721 z. -/
def route87 : Chain :=
  ⟨⟨4249997074, 19327352832⟩, 31, [], 31⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4249997074 19327352832 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 29067 (mod 131072): B = 4286123794 (mod 19327352832), clock 31, endpoint 257748518 + 1162261467 z. -/
def route88 : Chain :=
  ⟨⟨4286123794, 19327352832⟩, 31, [], 31⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4286123794 19327352832 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 29189 (mod 131072): B = 4304113426 (mod 19327352832), clock 31, endpoint 258830336 + 1162261467 z. -/
def route89 : Chain :=
  ⟨⟨4304113426, 19327352832⟩, 31, [], 31⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4304113426 19327352832 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 30078 (mod 131072): B = 4435201810 (mod 19327352832), clock 31, endpoint 29634824 + 129140163 z. -/
def route90 : Chain :=
  ⟨⟨4435201810, 19327352832⟩, 31, [], 31⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4435201810 19327352832 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 30549 (mod 131072): B = 4504653586 (mod 19327352832), clock 31, endpoint 30098882 + 129140163 z. -/
def route91 : Chain :=
  ⟨⟨4504653586, 19327352832⟩, 31, [], 31⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4504653586 19327352832 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 30565 (mod 131072): B = 4507012882 (mod 19327352832), clock 31, endpoint 813095435 + 3486784401 z. -/
def route92 : Chain :=
  ⟨⟨4507012882, 19327352832⟩, 31, [], 31⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4507012882 19327352832 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 30691 (mod 131072): B = 4525592338 (mod 19327352832), clock 31, endpoint 90716366 + 387420489 z. -/
def route93 : Chain :=
  ⟨⟨4525592338, 19327352832⟩, 31, [], 31⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4525592338 19327352832 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 30989 (mod 131072): B = 4569534226 (mod 19327352832), clock 31, endpoint 3392489 + 14348907 z. -/
def route94 : Chain :=
  ⟨⟨4569534226, 19327352832⟩, 31, [], 31⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4569534226 19327352832 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 31671 (mod 131072): B = 4670099218 (mod 19327352832), clock 31, endpoint 93613034 + 387420489 z. -/
def route95 : Chain :=
  ⟨⟨4670099218, 19327352832⟩, 31, [], 31⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4670099218 19327352832 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 32186 (mod 131072): B = 4746039058 (mod 19327352832), clock 31, endpoint 285405788 + 1162261467 z. -/
def route96 : Chain :=
  ⟨⟨4746039058, 19327352832⟩, 31, [], 31⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4746039058 19327352832 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 32261 (mod 131072): B = 4757098258 (mod 19327352832), clock 31, endpoint 858212516 + 3486784401 z. -/
def route97 : Chain :=
  ⟨⟨4757098258, 19327352832⟩, 31, [], 31⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4757098258 19327352832 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 32266 (mod 131072): B = 4757835538 (mod 19327352832), clock 31, endpoint 31790576 + 129140163 z. -/
def route98 : Chain :=
  ⟨⟨4757835538, 19327352832⟩, 31, [], 31⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4757835538 19327352832 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 32434 (mod 131072): B = 4782608146 (mod 19327352832), clock 31, endpoint 95868299 + 387420489 z. -/
def route99 : Chain :=
  ⟨⟨4782608146, 19327352832⟩, 31, [], 31⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4782608146 19327352832 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 32554 (mod 131072): B = 4800302866 (mod 19327352832), clock 31, endpoint 10691444 + 43046721 z. -/
def route100 : Chain :=
  ⟨⟨4800302866, 19327352832⟩, 31, [], 31⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4800302866 19327352832 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 33458 (mod 131072): B = 4933603090 (mod 19327352832), clock 31, endpoint 10988336 + 43046721 z. -/
def route101 : Chain :=
  ⟨⟨4933603090, 19327352832⟩, 31, [], 31⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4933603090 19327352832 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 33733 (mod 131072): B = 4974153490 (mod 19327352832), clock 31, endpoint 99707861 + 387420489 z. -/
def route102 : Chain :=
  ⟨⟨4974153490, 19327352832⟩, 31, [], 31⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4974153490 19327352832 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 33798 (mod 131072): B = 4983738130 (mod 19327352832), clock 31, endpoint 11099999 + 43046721 z. -/
def route103 : Chain :=
  ⟨⟨4983738130, 19327352832⟩, 31, [], 31⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4983738130 19327352832 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 34147 (mod 131072): B = 5035200274 (mod 19327352832), clock 31, endpoint 100931555 + 387420489 z. -/
def route104 : Chain :=
  ⟨⟨5035200274, 19327352832⟩, 31, [], 31⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5035200274 19327352832 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 34423 (mod 131072): B = 5075898130 (mod 19327352832), clock 31, endpoint 101747351 + 387420489 z. -/
def route105 : Chain :=
  ⟨⟨5075898130, 19327352832⟩, 31, [], 31⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5075898130 19327352832 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 34469 (mod 131072): B = 5082681106 (mod 19327352832), clock 31, endpoint 33961106 + 129140163 z. -/
def route106 : Chain :=
  ⟨⟨5082681106, 19327352832⟩, 31, [], 31⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5082681106 19327352832 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 34706 (mod 131072): B = 5117628178 (mod 19327352832), clock 31, endpoint 11398205 + 43046721 z. -/
def route107 : Chain :=
  ⟨⟨5117628178, 19327352832⟩, 31, [], 31⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5117628178 19327352832 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 35034 (mod 131072): B = 5165993746 (mod 19327352832), clock 31, endpoint 103553336 + 387420489 z. -/
def route108 : Chain :=
  ⟨⟨5165993746, 19327352832⟩, 31, [], 31⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5165993746 19327352832 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 35242 (mod 131072): B = 5196664594 (mod 19327352832), clock 31, endpoint 34722713 + 129140163 z. -/
def route109 : Chain :=
  ⟨⟨5196664594, 19327352832⟩, 31, [], 31⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5196664594 19327352832 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 35739 (mod 131072): B = 5269950226 (mod 19327352832), clock 31, endpoint 2852203367 + 10460353203 z. -/
def route110 : Chain :=
  ⟨⟨5269950226, 19327352832⟩, 31, [], 31⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5269950226 19327352832 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 35882 (mod 131072): B = 5291036434 (mod 19327352832), clock 31, endpoint 318179522 + 1162261467 z. -/
def route111 : Chain :=
  ⟨⟨5291036434, 19327352832⟩, 31, [], 31⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5291036434 19327352832 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 35939 (mod 131072): B = 5299441426 (mod 19327352832), clock 31, endpoint 35409440 + 129140163 z. -/
def route112 : Chain :=
  ⟨⟨5299441426, 19327352832⟩, 31, [], 31⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5299441426 19327352832 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 36110 (mod 131072): B = 5324656402 (mod 19327352832), clock 31, endpoint 35577920 + 129140163 z. -/
def route113 : Chain :=
  ⟨⟨5324656402, 19327352832⟩, 31, [], 31⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5324656402 19327352832 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 36615 (mod 131072): B = 5399121682 (mod 19327352832), clock 31, endpoint 2922113576 + 10460353203 z. -/
def route114 : Chain :=
  ⟨⟨5399121682, 19327352832⟩, 31, [], 31⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5399121682 19327352832 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 36666 (mod 131072): B = 5406641938 (mod 19327352832), clock 31, endpoint 108377174 + 387420489 z. -/
def route115 : Chain :=
  ⟨⟨5406641938, 19327352832⟩, 31, [], 31⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5406641938 19327352832 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 36733 (mod 131072): B = 5416521490 (mod 19327352832), clock 31, endpoint 36191738 + 129140163 z. -/
def route116 : Chain :=
  ⟨⟨5416521490, 19327352832⟩, 31, [], 31⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5416521490 19327352832 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 36926 (mod 131072): B = 5444980498 (mod 19327352832), clock 31, endpoint 4042433 + 14348907 z. -/
def route117 : Chain :=
  ⟨⟨5444980498, 19327352832⟩, 31, [], 31⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5444980498 19327352832 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 37067 (mod 131072): B = 5465771794 (mod 19327352832), clock 31, endpoint 2958185954 + 10460353203 z. -/
def route118 : Chain :=
  ⟨⟨5465771794, 19327352832⟩, 31, [], 31⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5465771794 19327352832 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 37221 (mod 131072): B = 5488480018 (mod 19327352832), clock 31, endpoint 36672545 + 129140163 z. -/
def route119 : Chain :=
  ⟨⟨5488480018, 19327352832⟩, 31, [], 31⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5488480018 19327352832 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 37370 (mod 131072): B = 5510450962 (mod 19327352832), clock 31, endpoint 110458046 + 387420489 z. -/
def route120 : Chain :=
  ⟨⟨5510450962, 19327352832⟩, 31, [], 31⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5510450962 19327352832 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 37434 (mod 131072): B = 5519888146 (mod 19327352832), clock 31, endpoint 331941647 + 1162261467 z. -/
def route121 : Chain :=
  ⟨⟨5519888146, 19327352832⟩, 31, [], 31⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5519888146 19327352832 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 37447 (mod 131072): B = 5521805074 (mod 19327352832), clock 31, endpoint 36895214 + 129140163 z. -/
def route122 : Chain :=
  ⟨⟨5521805074, 19327352832⟩, 31, [], 31⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5521805074 19327352832 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 37470 (mod 131072): B = 5525196562 (mod 19327352832), clock 31, endpoint 36917876 + 129140163 z. -/
def route123 : Chain :=
  ⟨⟨5525196562, 19327352832⟩, 31, [], 31⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5525196562 19327352832 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 37879 (mod 131072): B = 5585506066 (mod 19327352832), clock 31, endpoint 111962540 + 387420489 z. -/
def route124 : Chain :=
  ⟨⟨5585506066, 19327352832⟩, 31, [], 31⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5585506066 19327352832 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 39218 (mod 131072): B = 5782949650 (mod 19327352832), clock 31, endpoint 115920335 + 387420489 z. -/
def route125 : Chain :=
  ⟨⟨5782949650, 19327352832⟩, 31, [], 31⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5782949650 19327352832 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 39555 (mod 131072): B = 5832642322 (mod 19327352832), clock 31, endpoint 3156743684 + 10460353203 z. -/
def route126 : Chain :=
  ⟨⟨5832642322, 19327352832⟩, 31, [], 31⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5832642322 19327352832 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 39671 (mod 131072): B = 5849747218 (mod 19327352832), clock 31, endpoint 39086435 + 129140163 z. -/
def route127 : Chain :=
  ⟨⟨5849747218, 19327352832⟩, 31, [], 31⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5849747218 19327352832 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 39678 (mod 131072): B = 5850779410 (mod 19327352832), clock 31, endpoint 13031111 + 43046721 z. -/
def route128 : Chain :=
  ⟨⟨5850779410, 19327352832⟩, 31, [], 31⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5850779410 19327352832 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 40750 (mod 131072): B = 6008852242 (mod 19327352832), clock 31, endpoint 40149533 + 129140163 z. -/
def route129 : Chain :=
  ⟨⟨6008852242, 19327352832⟩, 31, [], 31⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6008852242 19327352832 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 41271 (mod 131072): B = 6085676818 (mod 19327352832), clock 31, endpoint 121988558 + 387420489 z. -/
def route130 : Chain :=
  ⟨⟨6085676818, 19327352832⟩, 31, [], 31⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6085676818 19327352832 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 41826 (mod 131072): B = 6167514898 (mod 19327352832), clock 31, endpoint 13736558 + 43046721 z. -/
def route131 : Chain :=
  ⟨⟨6167514898, 19327352832⟩, 31, [], 31⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6167514898 19327352832 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 41997 (mod 131072): B = 6192729874 (mod 19327352832), clock 31, endpoint 13792718 + 43046721 z. -/
def route132 : Chain :=
  ⟨⟨6192729874, 19327352832⟩, 31, [], 31⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6192729874 19327352832 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 42109 (mod 131072): B = 6209244946 (mod 19327352832), clock 31, endpoint 13829501 + 43046721 z. -/
def route133 : Chain :=
  ⟨⟨6209244946, 19327352832⟩, 31, [], 31⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6209244946 19327352832 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 42158 (mod 131072): B = 6216470290 (mod 19327352832), clock 31, endpoint 1121493053 + 3486784401 z. -/
def route134 : Chain :=
  ⟨⟨6216470290, 19327352832⟩, 31, [], 31⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6216470290 19327352832 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 42725 (mod 131072): B = 6300077842 (mod 19327352832), clock 31, endpoint 42095423 + 129140163 z. -/
def route135 : Chain :=
  ⟨⟨6300077842, 19327352832⟩, 31, [], 31⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6300077842 19327352832 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 43269 (mod 131072): B = 6380293906 (mod 19327352832), clock 31, endpoint 127894214 + 387420489 z. -/
def route136 : Chain :=
  ⟨⟨6380293906, 19327352832⟩, 31, [], 31⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6380293906 19327352832 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 43685 (mod 131072): B = 6441635602 (mod 19327352832), clock 31, endpoint 129123821 + 387420489 z. -/
def route137 : Chain :=
  ⟨⟨6441635602, 19327352832⟩, 31, [], 31⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6441635602 19327352832 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 43867 (mod 131072): B = 6468472594 (mod 19327352832), clock 31, endpoint 1166955950 + 3486784401 z. -/
def route138 : Chain :=
  ⟨⟨6468472594, 19327352832⟩, 31, [], 31⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6468472594 19327352832 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 44030 (mod 131072): B = 6492507922 (mod 19327352832), clock 31, endpoint 43381190 + 129140163 z. -/
def route139 : Chain :=
  ⟨⟨6492507922, 19327352832⟩, 31, [], 31⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6492507922 19327352832 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 44082 (mod 131072): B = 6500175634 (mod 19327352832), clock 31, endpoint 130297268 + 387420489 z. -/
def route140 : Chain :=
  ⟨⟨6500175634, 19327352832⟩, 31, [], 31⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6500175634 19327352832 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 44250 (mod 131072): B = 6524948242 (mod 19327352832), clock 31, endpoint 392381516 + 1162261467 z. -/
def route141 : Chain :=
  ⟨⟨6524948242, 19327352832⟩, 31, [], 31⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6524948242 19327352832 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 44654 (mod 131072): B = 6584520466 (mod 19327352832), clock 31, endpoint 14665331 + 43046721 z. -/
def route142 : Chain :=
  ⟨⟨6584520466, 19327352832⟩, 31, [], 31⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6584520466 19327352832 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 45003 (mod 131072): B = 6635982610 (mod 19327352832), clock 31, endpoint 133019543 + 387420489 z. -/
def route143 : Chain :=
  ⟨⟨6635982610, 19327352832⟩, 31, [], 31⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6635982610 19327352832 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 45059 (mod 131072): B = 6644240146 (mod 19327352832), clock 31, endpoint 399555200 + 1162261467 z. -/
def route144 : Chain :=
  ⟨⟨6644240146, 19327352832⟩, 31, [], 31⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6644240146 19327352832 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 45106 (mod 131072): B = 6651170578 (mod 19327352832), clock 31, endpoint 14813777 + 43046721 z. -/
def route145 : Chain :=
  ⟨⟨6651170578, 19327352832⟩, 31, [], 31⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6651170578 19327352832 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 45477 (mod 131072): B = 6705876754 (mod 19327352832), clock 31, endpoint 44806862 + 129140163 z. -/
def route146 : Chain :=
  ⟨⟨6705876754, 19327352832⟩, 31, [], 31⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6705876754 19327352832 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 45703 (mod 131072): B = 6739201810 (mod 19327352832), clock 31, endpoint 45029531 + 129140163 z. -/
def route147 : Chain :=
  ⟨⟨6739201810, 19327352832⟩, 31, [], 31⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6739201810 19327352832 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 45950 (mod 131072): B = 6775623442 (mod 19327352832), clock 31, endpoint 45272891 + 129140163 z. -/
def route148 : Chain :=
  ⟨⟨6775623442, 19327352832⟩, 31, [], 31⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6775623442 19327352832 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 46618 (mod 131072): B = 6874124050 (mod 19327352832), clock 31, endpoint 137793134 + 387420489 z. -/
def route149 : Chain :=
  ⟨⟨6874124050, 19327352832⟩, 31, [], 31⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6874124050 19327352832 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 46794 (mod 131072): B = 6900076306 (mod 19327352832), clock 31, endpoint 1244820170 + 3486784401 z. -/
def route150 : Chain :=
  ⟨⟨6900076306, 19327352832⟩, 31, [], 31⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6900076306 19327352832 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 47085 (mod 131072): B = 6942986002 (mod 19327352832), clock 31, endpoint 15463721 + 43046721 z. -/
def route151 : Chain :=
  ⟨⟨6942986002, 19327352832⟩, 31, [], 31⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6942986002 19327352832 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 47310 (mod 131072): B = 6976163602 (mod 19327352832), clock 31, endpoint 46612847 + 129140163 z. -/
def route152 : Chain :=
  ⟨⟨6976163602, 19327352832⟩, 31, [], 31⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6976163602 19327352832 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 47491 (mod 131072): B = 7002853138 (mod 19327352832), clock 31, endpoint 140373533 + 387420489 z. -/
def route153 : Chain :=
  ⟨⟨7002853138, 19327352832⟩, 31, [], 31⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7002853138 19327352832 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 47594 (mod 131072): B = 7018041106 (mod 19327352832), clock 31, endpoint 15630887 + 43046721 z. -/
def route154 : Chain :=
  ⟨⟨7018041106, 19327352832⟩, 31, [], 31⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7018041106 19327352832 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 47642 (mod 131072): B = 7025118994 (mod 19327352832), clock 31, endpoint 422459570 + 1162261467 z. -/
def route155 : Chain :=
  ⟨⟨7025118994, 19327352832⟩, 31, [], 31⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7025118994 19327352832 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 47934 (mod 131072): B = 7068176146 (mod 19327352832), clock 31, endpoint 15742550 + 43046721 z. -/
def route156 : Chain :=
  ⟨⟨7068176146, 19327352832⟩, 31, [], 31⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7068176146 19327352832 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 48075 (mod 131072): B = 7088967442 (mod 19327352832), clock 31, endpoint 426299132 + 1162261467 z. -/
def route157 : Chain :=
  ⟨⟨7088967442, 19327352832⟩, 31, [], 31⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7088967442 19327352832 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 48381 (mod 131072): B = 7134088978 (mod 19327352832), clock 31, endpoint 47668061 + 129140163 z. -/
def route158 : Chain :=
  ⟨⟨7134088978, 19327352832⟩, 31, [], 31⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7134088978 19327352832 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 48389 (mod 131072): B = 7135268626 (mod 19327352832), clock 31, endpoint 429083480 + 1162261467 z. -/
def route159 : Chain :=
  ⟨⟨7135268626, 19327352832⟩, 31, [], 31⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7135268626 19327352832 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 48597 (mod 131072): B = 7165939474 (mod 19327352832), clock 31, endpoint 143642630 + 387420489 z. -/
def route160 : Chain :=
  ⟨⟨7165939474, 19327352832⟩, 31, [], 31⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7165939474 19327352832 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 49621 (mod 131072): B = 7316934418 (mod 19327352832), clock 31, endpoint 440008058 + 1162261467 z. -/
def route161 : Chain :=
  ⟨⟨7316934418, 19327352832⟩, 31, [], 31⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7316934418 19327352832 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 50170 (mod 131072): B = 7397887762 (mod 19327352832), clock 31, endpoint 49430693 + 129140163 z. -/
def route162 : Chain :=
  ⟨⟨7397887762, 19327352832⟩, 31, [], 31⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7397887762 19327352832 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 50563 (mod 131072): B = 7455837970 (mod 19327352832), clock 31, endpoint 448361102 + 1162261467 z. -/
def route163 : Chain :=
  ⟨⟨7455837970, 19327352832⟩, 31, [], 31⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7455837970 19327352832 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 50586 (mod 131072): B = 7459229458 (mod 19327352832), clock 31, endpoint 49840562 + 129140163 z. -/
def route164 : Chain :=
  ⟨⟨7459229458, 19327352832⟩, 31, [], 31⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7459229458 19327352832 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 51326 (mod 131072): B = 7568346898 (mod 19327352832), clock 31, endpoint 16856552 + 43046721 z. -/
def route165 : Chain :=
  ⟨⟨7568346898, 19327352832⟩, 31, [], 31⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7568346898 19327352832 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 51546 (mod 131072): B = 7600787218 (mod 19327352832), clock 31, endpoint 152359238 + 387420489 z. -/
def route166 : Chain :=
  ⟨⟨7600787218, 19327352832⟩, 31, [], 31⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7600787218 19327352832 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 52062 (mod 131072): B = 7676874514 (mod 19327352832), clock 31, endpoint 51294809 + 129140163 z. -/
def route167 : Chain :=
  ⟨⟨7676874514, 19327352832⟩, 31, [], 31⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7676874514 19327352832 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 52118 (mod 131072): B = 7685132050 (mod 19327352832), clock 31, endpoint 17116661 + 43046721 z. -/
def route168 : Chain :=
  ⟨⟨7685132050, 19327352832⟩, 31, [], 31⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7685132050 19327352832 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 52167 (mod 131072): B = 7692357394 (mod 19327352832), clock 31, endpoint 154194779 + 387420489 z. -/
def route169 : Chain :=
  ⟨⟨7692357394, 19327352832⟩, 31, [], 31⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7692357394 19327352832 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 52462 (mod 131072): B = 7735856914 (mod 19327352832), clock 31, endpoint 17229638 + 43046721 z. -/
def route170 : Chain :=
  ⟨⟨7735856914, 19327352832⟩, 31, [], 31⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7735856914 19327352832 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 52565 (mod 131072): B = 7751044882 (mod 19327352832), clock 31, endpoint 51790394 + 129140163 z. -/
def route171 : Chain :=
  ⟨⟨7751044882, 19327352832⟩, 31, [], 31⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7751044882 19327352832 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 52570 (mod 131072): B = 7751782162 (mod 19327352832), clock 31, endpoint 17265107 + 43046721 z. -/
def route172 : Chain :=
  ⟨⟨7751782162, 19327352832⟩, 31, [], 31⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7751782162 19327352832 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 52581 (mod 131072): B = 7753404178 (mod 19327352832), clock 31, endpoint 155418473 + 387420489 z. -/
def route173 : Chain :=
  ⟨⟨7753404178, 19327352832⟩, 31, [], 31⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7753404178 19327352832 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 53127 (mod 131072): B = 7833915154 (mod 19327352832), clock 31, endpoint 471096992 + 1162261467 z. -/
def route174 : Chain :=
  ⟨⟨7833915154, 19327352832⟩, 31, [], 31⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7833915154 19327352832 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 54295 (mod 131072): B = 8006143762 (mod 19327352832), clock 31, endpoint 481454057 + 1162261467 z. -/
def route175 : Chain :=
  ⟨⟨8006143762, 19327352832⟩, 31, [], 31⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8006143762 19327352832 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 54342 (mod 131072): B = 8013074194 (mod 19327352832), clock 31, endpoint 1983008 + 4782969 z. -/
def route176 : Chain :=
  ⟨⟨8013074194, 19327352832⟩, 31, [], 31⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8013074194 19327352832 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 54373 (mod 131072): B = 8017645330 (mod 19327352832), clock 31, endpoint 53571746 + 129140163 z. -/
def route177 : Chain :=
  ⟨⟨8017645330, 19327352832⟩, 31, [], 31⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8017645330 19327352832 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 54597 (mod 131072): B = 8050675474 (mod 19327352832), clock 31, endpoint 484131998 + 1162261467 z. -/
def route178 : Chain :=
  ⟨⟨8050675474, 19327352832⟩, 31, [], 31⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8050675474 19327352832 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 54826 (mod 131072): B = 8084442898 (mod 19327352832), clock 31, endpoint 162054209 + 387420489 z. -/
def route179 : Chain :=
  ⟨⟨8084442898, 19327352832⟩, 31, [], 31⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8084442898 19327352832 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 54923 (mod 131072): B = 8098746130 (mod 19327352832), clock 31, endpoint 487022753 + 1162261467 z. -/
def route180 : Chain :=
  ⟨⟨8098746130, 19327352832⟩, 31, [], 31⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8098746130 19327352832 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 55134 (mod 131072): B = 8129859346 (mod 19327352832), clock 31, endpoint 6035726 + 14348907 z. -/
def route181 : Chain :=
  ⟨⟨8129859346, 19327352832⟩, 31, [], 31⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8129859346 19327352832 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 55742 (mod 131072): B = 8219512594 (mod 19327352832), clock 31, endpoint 18306857 + 43046721 z. -/
def route182 : Chain :=
  ⟨⟨8219512594, 19327352832⟩, 31, [], 31⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8219512594 19327352832 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 55850 (mod 131072): B = 8235437842 (mod 19327352832), clock 31, endpoint 18342326 + 43046721 z. -/
def route183 : Chain :=
  ⟨⟨8235437842, 19327352832⟩, 31, [], 31⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8235437842 19327352832 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 56635 (mod 131072): B = 8351190802 (mod 19327352832), clock 31, endpoint 1506610973 + 3486784401 z. -/
def route184 : Chain :=
  ⟨⟨8351190802, 19327352832⟩, 31, [], 31⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8351190802 19327352832 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 56637 (mod 131072): B = 8351485714 (mod 19327352832), clock 31, endpoint 55802378 + 129140163 z. -/
def route185 : Chain :=
  ⟨⟨8351485714, 19327352832⟩, 31, [], 31⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8351485714 19327352832 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 56925 (mod 131072): B = 8393953042 (mod 19327352832), clock 31, endpoint 18695378 + 43046721 z. -/
def route186 : Chain :=
  ⟨⟨8393953042, 19327352832⟩, 31, [], 31⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8393953042 19327352832 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 57274 (mod 131072): B = 8445415186 (mod 19327352832), clock 31, endpoint 169289966 + 387420489 z. -/
def route187 : Chain :=
  ⟨⟨8445415186, 19327352832⟩, 31, [], 31⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8445415186 19327352832 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 57411 (mod 131072): B = 8465616658 (mod 19327352832), clock 31, endpoint 509084723 + 1162261467 z. -/
def route188 : Chain :=
  ⟨⟨8465616658, 19327352832⟩, 31, [], 31⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8465616658 19327352832 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 57598 (mod 131072): B = 8493190930 (mod 19327352832), clock 31, endpoint 56749214 + 129140163 z. -/
def route189 : Chain :=
  ⟨⟨8493190930, 19327352832⟩, 31, [], 31⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8493190930 19327352832 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 57774 (mod 131072): B = 8519143186 (mod 19327352832), clock 31, endpoint 18974207 + 43046721 z. -/
def route190 : Chain :=
  ⟨⟨8519143186, 19327352832⟩, 31, [], 31⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8519143186 19327352832 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 59613 (mod 131072): B = 8790314770 (mod 19327352832), clock 31, endpoint 58734515 + 129140163 z. -/
def route191 : Chain :=
  ⟨⟨8790314770, 19327352832⟩, 31, [], 31⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8790314770 19327352832 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 60253 (mod 131072): B = 8884686610 (mod 19327352832), clock 31, endpoint 534285740 + 1162261467 z. -/
def route192 : Chain :=
  ⟨⟨8884686610, 19327352832⟩, 31, [], 31⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8884686610 19327352832 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 61019 (mod 131072): B = 8997637906 (mod 19327352832), clock 31, endpoint 1623234377 + 3486784401 z. -/
def route193 : Chain :=
  ⟨⟨8997637906, 19327352832⟩, 31, [], 31⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8997637906 19327352832 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 61383 (mod 131072): B = 9051311890 (mod 19327352832), clock 31, endpoint 544305845 + 1162261467 z. -/
def route194 : Chain :=
  ⟨⟨9051311890, 19327352832⟩, 31, [], 31⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9051311890 19327352832 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 61610 (mod 131072): B = 9084784402 (mod 19327352832), clock 31, endpoint 182106245 + 387420489 z. -/
def route195 : Chain :=
  ⟨⟨9084784402, 19327352832⟩, 31, [], 31⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9084784402 19327352832 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 61902 (mod 131072): B = 9127841554 (mod 19327352832), clock 31, endpoint 60989780 + 129140163 z. -/
def route196 : Chain :=
  ⟨⟨9127841554, 19327352832⟩, 31, [], 31⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9127841554 19327352832 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 62231 (mod 131072): B = 9176354578 (mod 19327352832), clock 31, endpoint 183941786 + 387420489 z. -/
def route197 : Chain :=
  ⟨⟨9176354578, 19327352832⟩, 31, [], 31⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9176354578 19327352832 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 62302 (mod 131072): B = 9186823954 (mod 19327352832), clock 31, endpoint 20461295 + 43046721 z. -/
def route198 : Chain :=
  ⟨⟨9186823954, 19327352832⟩, 31, [], 31⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9186823954 19327352832 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 62598 (mod 131072): B = 9230470930 (mod 19327352832), clock 31, endpoint 6852836 + 14348907 z. -/
def route199 : Chain :=
  ⟨⟨9230470930, 19327352832⟩, 31, [], 31⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9230470930 19327352832 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 63026 (mod 131072): B = 9293582098 (mod 19327352832), clock 31, endpoint 62097212 + 129140163 z. -/
def route200 : Chain :=
  ⟨⟨9293582098, 19327352832⟩, 31, [], 31⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9293582098 19327352832 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 63166 (mod 131072): B = 9314225938 (mod 19327352832), clock 31, endpoint 6915017 + 14348907 z. -/
def route201 : Chain :=
  ⟨⟨9314225938, 19327352832⟩, 31, [], 31⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9314225938 19327352832 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 63589 (mod 131072): B = 9376599826 (mod 19327352832), clock 31, endpoint 187955741 + 387420489 z. -/
def route202 : Chain :=
  ⟨⟨9376599826, 19327352832⟩, 31, [], 31⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9376599826 19327352832 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 63643 (mod 131072): B = 9384562450 (mod 19327352832), clock 31, endpoint 411408274277 + 847288609443 z. -/
def route203 : Chain :=
  ⟨⟨9384562450, 19327352832⟩, 31, [], 31⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9384562450 19327352832 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 64110 (mod 131072): B = 9453424402 (mod 19327352832), clock 31, endpoint 21055079 + 43046721 z. -/
def route204 : Chain :=
  ⟨⟨9453424402, 19327352832⟩, 31, [], 31⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9453424402 19327352832 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 64266 (mod 131072): B = 9476427538 (mod 19327352832), clock 31, endpoint 5128833755 + 10460353203 z. -/
def route205 : Chain :=
  ⟨⟨9476427538, 19327352832⟩, 31, [], 31⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9476427538 19327352832 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 64567 (mod 131072): B = 9520811794 (mod 19327352832), clock 31, endpoint 1717618466 + 3486784401 z. -/
def route206 : Chain :=
  ⟨⟨9520811794, 19327352832⟩, 31, [], 31⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9520811794 19327352832 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 64974 (mod 131072): B = 9580826386 (mod 19327352832), clock 31, endpoint 7112945 + 14348907 z. -/
def route207 : Chain :=
  ⟨⟨9580826386, 19327352832⟩, 31, [], 31⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9580826386 19327352832 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 65098 (mod 131072): B = 9599110930 (mod 19327352832), clock 31, endpoint 64138673 + 129140163 z. -/
def route208 : Chain :=
  ⟨⟨9599110930, 19327352832⟩, 31, [], 31⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9599110930 19327352832 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 65514 (mod 131072): B = 9660452626 (mod 19327352832), clock 31, endpoint 64548542 + 129140163 z. -/
def route209 : Chain :=
  ⟨⟨9660452626, 19327352832⟩, 31, [], 31⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9660452626 19327352832 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 66142 (mod 131072): B = 9753054994 (mod 19327352832), clock 31, endpoint 21722429 + 43046721 z. -/
def route210 : Chain :=
  ⟨⟨9753054994, 19327352832⟩, 31, [], 31⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9753054994 19327352832 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 66197 (mod 131072): B = 9761165074 (mod 19327352832), clock 31, endpoint 21740492 + 43046721 z. -/
def route211 : Chain :=
  ⟨⟨9761165074, 19327352832⟩, 31, [], 31⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9761165074 19327352832 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 66395 (mod 131072): B = 9790361362 (mod 19327352832), clock 31, endpoint 5298741056 + 10460353203 z. -/
def route212 : Chain :=
  ⟨⟨9790361362, 19327352832⟩, 31, [], 31⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9790361362 19327352832 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 66474 (mod 131072): B = 9802010386 (mod 19327352832), clock 31, endpoint 196483178 + 387420489 z. -/
def route213 : Chain :=
  ⟨⟨9802010386, 19327352832⟩, 31, [], 31⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9802010386 19327352832 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 66706 (mod 131072): B = 9836220178 (mod 19327352832), clock 31, endpoint 21907658 + 43046721 z. -/
def route214 : Chain :=
  ⟨⟨9836220178, 19327352832⟩, 31, [], 31⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9836220178 19327352832 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 67226 (mod 131072): B = 9912897298 (mod 19327352832), clock 31, endpoint 198705926 + 387420489 z. -/
def route215 : Chain :=
  ⟨⟨9912897298, 19327352832⟩, 31, [], 31⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9912897298 19327352832 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 67326 (mod 131072): B = 9927642898 (mod 19327352832), clock 31, endpoint 66333836 + 129140163 z. -/
def route216 : Chain :=
  ⟨⟨9927642898, 19327352832⟩, 31, [], 31⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9927642898 19327352832 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 67390 (mod 131072): B = 9937080082 (mod 19327352832), clock 31, endpoint 22132298 + 43046721 z. -/
def route217 : Chain :=
  ⟨⟨9937080082, 19327352832⟩, 31, [], 31⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9937080082 19327352832 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 67483 (mod 131072): B = 9950793490 (mod 19327352832), clock 31, endpoint 5385570158 + 10460353203 z. -/
def route218 : Chain :=
  ⟨⟨9950793490, 19327352832⟩, 31, [], 31⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9950793490 19327352832 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 67493 (mod 131072): B = 9952268050 (mod 19327352832), clock 31, endpoint 66498374 + 129140163 z. -/
def route219 : Chain :=
  ⟨⟨9952268050, 19327352832⟩, 31, [], 31⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9952268050 19327352832 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 67498 (mod 131072): B = 9953005330 (mod 19327352832), clock 31, endpoint 22167767 + 43046721 z. -/
def route220 : Chain :=
  ⟨⟨9953005330, 19327352832⟩, 31, [], 31⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9953005330 19327352832 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 67973 (mod 131072): B = 10023046930 (mod 19327352832), clock 31, endpoint 200913896 + 387420489 z. -/
def route221 : Chain :=
  ⟨⟨10023046930, 19327352832⟩, 31, [], 31⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10023046930 19327352832 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 68187 (mod 131072): B = 10054602514 (mod 19327352832), clock 31, endpoint 1813917899 + 3486784401 z. -/
def route222 : Chain :=
  ⟨⟨10054602514, 19327352832⟩, 31, [], 31⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10054602514 19327352832 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 68299 (mod 131072): B = 10071117586 (mod 19327352832), clock 31, endpoint 1816897331 + 3486784401 z. -/
def route223 : Chain :=
  ⟨⟨10071117586, 19327352832⟩, 31, [], 31⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10071117586 19327352832 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 68451 (mod 131072): B = 10093530898 (mod 19327352832), clock 31, endpoint 202326761 + 387420489 z. -/
def route224 : Chain :=
  ⟨⟨10093530898, 19327352832⟩, 31, [], 31⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10093530898 19327352832 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 68611 (mod 131072): B = 10117123858 (mod 19327352832), clock 31, endpoint 608399057 + 1162261467 z. -/
def route225 : Chain :=
  ⟨⟨10117123858, 19327352832⟩, 31, [], 31⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10117123858 19327352832 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 68877 (mod 131072): B = 10156347154 (mod 19327352832), clock 31, endpoint 7540220 + 14348907 z. -/
def route226 : Chain :=
  ⟨⟨10156347154, 19327352832⟩, 31, [], 31⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10156347154 19327352832 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 69082 (mod 131072): B = 10186575634 (mod 19327352832), clock 31, endpoint 22687985 + 43046721 z. -/
def route227 : Chain :=
  ⟨⟨10186575634, 19327352832⟩, 31, [], 31⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10186575634 19327352832 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 69134 (mod 131072): B = 10194243346 (mod 19327352832), clock 31, endpoint 68115188 + 129140163 z. -/
def route228 : Chain :=
  ⟨⟨10194243346, 19327352832⟩, 31, [], 31⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10194243346 19327352832 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 69205 (mod 131072): B = 10204712722 (mod 19327352832), clock 31, endpoint 204555422 + 387420489 z. -/
def route229 : Chain :=
  ⟨⟨10204712722, 19327352832⟩, 31, [], 31⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10204712722 19327352832 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 69422 (mod 131072): B = 10236710674 (mod 19327352832), clock 31, endpoint 22799648 + 43046721 z. -/
def route230 : Chain :=
  ⟨⟨10236710674, 19327352832⟩, 31, [], 31⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10236710674 19327352832 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 70490 (mod 131072): B = 10394193682 (mod 19327352832), clock 31, endpoint 69451202 + 129140163 z. -/
def route231 : Chain :=
  ⟨⟨10394193682, 19327352832⟩, 31, [], 31⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10394193682 19327352832 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 70725 (mod 131072): B = 10428845842 (mod 19327352832), clock 31, endpoint 209048213 + 387420489 z. -/
def route232 : Chain :=
  ⟨⟨10428845842, 19327352832⟩, 31, [], 31⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10428845842 19327352832 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 70787 (mod 131072): B = 10437988114 (mod 19327352832), clock 31, endpoint 1883083241 + 3486784401 z. -/
def route233 : Chain :=
  ⟨⟨10437988114, 19327352832⟩, 31, [], 31⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10437988114 19327352832 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 70970 (mod 131072): B = 10464972562 (mod 19327352832), clock 31, endpoint 209772380 + 387420489 z. -/
def route234 : Chain :=
  ⟨⟨10464972562, 19327352832⟩, 31, [], 31⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10464972562 19327352832 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 71095 (mod 131072): B = 10483404562 (mod 19327352832), clock 31, endpoint 630425558 + 1162261467 z. -/
def route235 : Chain :=
  ⟨⟨10483404562, 19327352832⟩, 31, [], 31⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10483404562 19327352832 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 71165 (mod 131072): B = 10493726482 (mod 19327352832), clock 31, endpoint 1893138824 + 3486784401 z. -/
def route236 : Chain :=
  ⟨⟨10493726482, 19327352832⟩, 31, [], 31⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10493726482 19327352832 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 71574 (mod 131072): B = 10554035986 (mod 19327352832), clock 31, endpoint 23506409 + 43046721 z. -/
def route237 : Chain :=
  ⟨⟨10554035986, 19327352832⟩, 31, [], 31⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10554035986 19327352832 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 71678 (mod 131072): B = 10569371410 (mod 19327352832), clock 31, endpoint 211865078 + 387420489 z. -/
def route238 : Chain :=
  ⟨⟨10569371410, 19327352832⟩, 31, [], 31⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10569371410 19327352832 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 71965 (mod 131072): B = 10611691282 (mod 19327352832), clock 31, endpoint 23634821 + 43046721 z. -/
def route239 : Chain :=
  ⟨⟨10611691282, 19327352832⟩, 31, [], 31⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10611691282 19327352832 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 72074 (mod 131072): B = 10627763986 (mod 19327352832), clock 31, endpoint 71011856 + 129140163 z. -/
def route240 : Chain :=
  ⟨⟨10627763986, 19327352832⟩, 31, [], 31⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10627763986 19327352832 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 72142 (mod 131072): B = 10637790994 (mod 19327352832), clock 31, endpoint 23692952 + 43046721 z. -/
def route241 : Chain :=
  ⟨⟨10637790994, 19327352832⟩, 31, [], 31⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10637790994 19327352832 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 72183 (mod 131072): B = 10643836690 (mod 19327352832), clock 31, endpoint 213357746 + 387420489 z. -/
def route242 : Chain :=
  ⟨⟨10643836690, 19327352832⟩, 31, [], 31⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10643836690 19327352832 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 72195 (mod 131072): B = 10645606162 (mod 19327352832), clock 31, endpoint 213393215 + 387420489 z. -/
def route243 : Chain :=
  ⟨⟨10645606162, 19327352832⟩, 31, [], 31⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10645606162 19327352832 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 72702 (mod 131072): B = 10720366354 (mod 19327352832), clock 31, endpoint 23876867 + 43046721 z. -/
def route244 : Chain :=
  ⟨⟨10720366354, 19327352832⟩, 31, [], 31⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10720366354 19327352832 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 72750 (mod 131072): B = 10727444242 (mod 19327352832), clock 31, endpoint 645101030 + 1162261467 z. -/
def route245 : Chain :=
  ⟨⟨10727444242, 19327352832⟩, 31, [], 31⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10727444242 19327352832 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 74299 (mod 131072): B = 10955853586 (mod 19327352832), clock 31, endpoint 658836551 + 1162261467 z. -/
def route246 : Chain :=
  ⟨⟨10955853586, 19327352832⟩, 31, [], 31⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10955853586 19327352832 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 75242 (mod 131072): B = 11094904594 (mod 19327352832), clock 31, endpoint 74133164 + 129140163 z. -/
def route247 : Chain :=
  ⟨⟨11094904594, 19327352832⟩, 31, [], 31⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11094904594 19327352832 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 75749 (mod 131072): B = 11169664786 (mod 19327352832), clock 31, endpoint 74632691 + 129140163 z. -/
def route248 : Chain :=
  ⟨⟨11169664786, 19327352832⟩, 31, [], 31⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11169664786 19327352832 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 75982 (mod 131072): B = 11204022034 (mod 19327352832), clock 31, endpoint 24954086 + 43046721 z. -/
def route249 : Chain :=
  ⟨⟨11204022034, 19327352832⟩, 31, [], 31⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11204022034 19327352832 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 76941 (mod 131072): B = 11345432338 (mod 19327352832), clock 31, endpoint 25269041 + 43046721 z. -/
def route250 : Chain :=
  ⟨⟨11345432338, 19327352832⟩, 31, [], 31⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11345432338 19327352832 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 77230 (mod 131072): B = 11388047122 (mod 19327352832), clock 31, endpoint 25363955 + 43046721 z. -/
def route251 : Chain :=
  ⟨⟨11388047122, 19327352832⟩, 31, [], 31⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11388047122 19327352832 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 77315 (mod 131072): B = 11400580882 (mod 19327352832), clock 31, endpoint 685580483 + 1162261467 z. -/
def route252 : Chain :=
  ⟨⟨11400580882, 19327352832⟩, 31, [], 31⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11400580882 19327352832 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 77498 (mod 131072): B = 11427565330 (mod 19327352832), clock 31, endpoint 687203210 + 1162261467 z. -/
def route253 : Chain :=
  ⟨⟨11427565330, 19327352832⟩, 31, [], 31⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11427565330 19327352832 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 78882 (mod 131072): B = 11631644434 (mod 19327352832), clock 31, endpoint 8635502 + 14348907 z. -/
def route254 : Chain :=
  ⟨⟨11631644434, 19327352832⟩, 31, [], 31⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11631644434 19327352832 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 79197 (mod 131072): B = 11678093074 (mod 19327352832), clock 31, endpoint 234089615 + 387420489 z. -/
def route255 : Chain :=
  ⟨⟨11678093074, 19327352832⟩, 31, [], 31⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11678093074 19327352832 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 79538 (mod 131072): B = 11728375570 (mod 19327352832), clock 31, endpoint 78365846 + 129140163 z. -/
def route256 : Chain :=
  ⟨⟨11728375570, 19327352832⟩, 31, [], 31⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11728375570 19327352832 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 79627 (mod 131072): B = 11741499154 (mod 19327352832), clock 31, endpoint 706081799 + 1162261467 z. -/
def route257 : Chain :=
  ⟨⟨11741499154, 19327352832⟩, 31, [], 31⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11741499154 19327352832 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 79818 (mod 131072): B = 11769663250 (mod 19327352832), clock 31, endpoint 235925156 + 387420489 z. -/
def route258 : Chain :=
  ⟨⟨11769663250, 19327352832⟩, 31, [], 31⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11769663250 19327352832 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 80026 (mod 131072): B = 11800334098 (mod 19327352832), clock 31, endpoint 78846653 + 129140163 z. -/
def route259 : Chain :=
  ⟨⟨11800334098, 19327352832⟩, 31, [], 31⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11800334098 19327352832 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 80221 (mod 131072): B = 11829088018 (mod 19327352832), clock 31, endpoint 26346260 + 43046721 z. -/
def route260 : Chain :=
  ⟨⟨11829088018, 19327352832⟩, 31, [], 31⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11829088018 19327352832 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 81802 (mod 131072): B = 12062215954 (mod 19327352832), clock 31, endpoint 80596478 + 129140163 z. -/
def route261 : Chain :=
  ⟨⟨12062215954, 19327352832⟩, 31, [], 31⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12062215954 19327352832 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 82005 (mod 131072): B = 12092149522 (mod 19327352832), clock 31, endpoint 80796485 + 129140163 z. -/
def route262 : Chain :=
  ⟨⟨12092149522, 19327352832⟩, 31, [], 31⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12092149522 19327352832 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 84133 (mod 131072): B = 12405935890 (mod 19327352832), clock 31, endpoint 248679362 + 387420489 z. -/
def route263 : Chain :=
  ⟨⟨12405935890, 19327352832⟩, 31, [], 31⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12405935890 19327352832 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 84151 (mod 131072): B = 12408590098 (mod 19327352832), clock 31, endpoint 746197697 + 1162261467 z. -/
def route264 : Chain :=
  ⟨⟨12408590098, 19327352832⟩, 31, [], 31⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12408590098 19327352832 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 84210 (mod 131072): B = 12417290002 (mod 19327352832), clock 31, endpoint 82968986 + 129140163 z. -/
def route265 : Chain :=
  ⟨⟨12417290002, 19327352832⟩, 31, [], 31⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12417290002 19327352832 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 84462 (mod 131072): B = 12454448914 (mod 19327352832), clock 31, endpoint 27739091 + 43046721 z. -/
def route266 : Chain :=
  ⟨⟨12454448914, 19327352832⟩, 31, [], 31⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12454448914 19327352832 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 84547 (mod 131072): B = 12466982674 (mod 19327352832), clock 31, endpoint 249903056 + 387420489 z. -/
def route267 : Chain :=
  ⟨⟨12466982674, 19327352832⟩, 31, [], 31⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12466982674 19327352832 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 84914 (mod 131072): B = 12521099026 (mod 19327352832), clock 31, endpoint 27887537 + 43046721 z. -/
def route268 : Chain :=
  ⟨⟨12521099026, 19327352832⟩, 31, [], 31⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12521099026 19327352832 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 85418 (mod 131072): B = 12595416850 (mod 19327352832), clock 31, endpoint 84159182 + 129140163 z. -/
def route269 : Chain :=
  ⟨⟨12595416850, 19327352832⟩, 31, [], 31⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12595416850 19327352832 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 85511 (mod 131072): B = 12609130258 (mod 19327352832), clock 31, endpoint 84250811 + 129140163 z. -/
def route270 : Chain :=
  ⟨⟨12609130258, 19327352832⟩, 31, [], 31⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12609130258 19327352832 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 85851 (mod 131072): B = 12659265298 (mod 19327352832), clock 31, endpoint 761272193 + 1162261467 z. -/
def route271 : Chain :=
  ⟨⟨12659265298, 19327352832⟩, 31, [], 31⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12659265298 19327352832 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 85899 (mod 131072): B = 12666343186 (mod 19327352832), clock 31, endpoint 2285093477 + 3486784401 z. -/
def route272 : Chain :=
  ⟨⟨12666343186, 19327352832⟩, 31, [], 31⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12666343186 19327352832 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 85981 (mod 131072): B = 12678434578 (mod 19327352832), clock 31, endpoint 254141651 + 387420489 z. -/
def route273 : Chain :=
  ⟨⟨12678434578, 19327352832⟩, 31, [], 31⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12678434578 19327352832 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 86981 (mod 131072): B = 12825890578 (mod 19327352832), clock 31, endpoint 85699145 + 129140163 z. -/
def route274 : Chain :=
  ⟨⟨12825890578, 19327352832⟩, 31, [], 31⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12825890578 19327352832 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 87223 (mod 131072): B = 12861574930 (mod 19327352832), clock 31, endpoint 2320314599 + 3486784401 z. -/
def route275 : Chain :=
  ⟨⟨12861574930, 19327352832⟩, 31, [], 31⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12861574930 19327352832 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 87366 (mod 131072): B = 12882661138 (mod 19327352832), clock 31, endpoint 9564275 + 14348907 z. -/
def route276 : Chain :=
  ⟨⟨12882661138, 19327352832⟩, 31, [], 31⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12882661138 19327352832 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 87619 (mod 131072): B = 12919967506 (mod 19327352832), clock 31, endpoint 776949671 + 1162261467 z. -/
def route277 : Chain :=
  ⟨⟨12919967506, 19327352832⟩, 31, [], 31⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12919967506 19327352832 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 87623 (mod 131072): B = 12920557330 (mod 19327352832), clock 31, endpoint 86331683 + 129140163 z. -/
def route278 : Chain :=
  ⟨⟨12920557330, 19327352832⟩, 31, [], 31⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12920557330 19327352832 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 87877 (mod 131072): B = 12958011154 (mod 19327352832), clock 31, endpoint 259745816 + 387420489 z. -/
def route279 : Chain :=
  ⟨⟨12958011154, 19327352832⟩, 31, [], 31⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12958011154 19327352832 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 88282 (mod 131072): B = 13017730834 (mod 19327352832), clock 31, endpoint 86980970 + 129140163 z. -/
def route280 : Chain :=
  ⟨⟨13017730834, 19327352832⟩, 31, [], 31⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13017730834 19327352832 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 88637 (mod 131072): B = 13070077714 (mod 19327352832), clock 31, endpoint 7073789717 + 10460353203 z. -/
def route281 : Chain :=
  ⟨⟨13070077714, 19327352832⟩, 31, [], 31⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13070077714 19327352832 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 88731 (mod 131072): B = 13083938578 (mod 19327352832), clock 31, endpoint 7081291478 + 10460353203 z. -/
def route282 : Chain :=
  ⟨⟨13083938578, 19327352832⟩, 31, [], 31⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13083938578 19327352832 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 88814 (mod 131072): B = 13096177426 (mod 19327352832), clock 31, endpoint 87505130 + 129140163 z. -/
def route283 : Chain :=
  ⟨⟨13096177426, 19327352832⟩, 31, [], 31⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13096177426 19327352832 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 89034 (mod 131072): B = 13128617746 (mod 19327352832), clock 31, endpoint 789496976 + 1162261467 z. -/
def route284 : Chain :=
  ⟨⟨13128617746, 19327352832⟩, 31, [], 31⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13128617746 19327352832 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 89315 (mod 131072): B = 13170052882 (mod 19327352832), clock 31, endpoint 7127898284 + 10460353203 z. -/
def route285 : Chain :=
  ⟨⟨13170052882, 19327352832⟩, 31, [], 31⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13170052882 19327352832 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 89438 (mod 131072): B = 13188189970 (mod 19327352832), clock 31, endpoint 29373311 + 43046721 z. -/
def route286 : Chain :=
  ⟨⟨13188189970, 19327352832⟩, 31, [], 31⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13188189970 19327352832 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 89469 (mod 131072): B = 13192761106 (mod 19327352832), clock 31, endpoint 88150475 + 129140163 z. -/
def route287 : Chain :=
  ⟨⟨13192761106, 19327352832⟩, 31, [], 31⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13192761106 19327352832 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 89861 (mod 131072): B = 13250563858 (mod 19327352832), clock 31, endpoint 796830272 + 1162261467 z. -/
def route288 : Chain :=
  ⟨⟨13250563858, 19327352832⟩, 31, [], 31⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13250563858 19327352832 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 89885 (mod 131072): B = 13254102802 (mod 19327352832), clock 31, endpoint 88560344 + 129140163 z. -/
def route289 : Chain :=
  ⟨⟨13254102802, 19327352832⟩, 31, [], 31⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13254102802 19327352832 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 90251 (mod 131072): B = 13308071698 (mod 19327352832), clock 31, endpoint 2400865616 + 3486784401 z. -/
def route290 : Chain :=
  ⟨⟨13308071698, 19327352832⟩, 31, [], 31⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13308071698 19327352832 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 90503 (mod 131072): B = 13345230610 (mod 19327352832), clock 31, endpoint 2407569338 + 3486784401 z. -/
def route291 : Chain :=
  ⟨⟨13345230610, 19327352832⟩, 31, [], 31⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13345230610 19327352832 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 90629 (mod 131072): B = 13363810066 (mod 19327352832), clock 31, endpoint 267880133 + 387420489 z. -/
def route292 : Chain :=
  ⟨⟨13363810066, 19327352832⟩, 31, [], 31⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13363810066 19327352832 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 90845 (mod 131072): B = 13395660562 (mod 19327352832), clock 31, endpoint 268518584 + 387420489 z. -/
def route293 : Chain :=
  ⟨⟨13395660562, 19327352832⟩, 31, [], 31⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13395660562 19327352832 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 91110 (mod 131072): B = 13434736402 (mod 19327352832), clock 31, endpoint 9974144 + 14348907 z. -/
def route294 : Chain :=
  ⟨⟨13434736402, 19327352832⟩, 31, [], 31⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13434736402 19327352832 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 91186 (mod 131072): B = 13445943058 (mod 19327352832), clock 31, endpoint 89842169 + 129140163 z. -/
def route295 : Chain :=
  ⟨⟨13445943058, 19327352832⟩, 31, [], 31⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13445943058 19327352832 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 91275 (mod 131072): B = 13459066642 (mod 19327352832), clock 31, endpoint 7284318356 + 10460353203 z. -/
def route296 : Chain :=
  ⟨⟨13459066642, 19327352832⟩, 31, [], 31⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13459066642 19327352832 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 91694 (mod 131072): B = 13520850706 (mod 19327352832), clock 31, endpoint 271028045 + 387420489 z. -/
def route297 : Chain :=
  ⟨⟨13520850706, 19327352832⟩, 31, [], 31⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13520850706 19327352832 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 91869 (mod 131072): B = 13546655506 (mod 19327352832), clock 31, endpoint 30171701 + 43046721 z. -/
def route298 : Chain :=
  ⟨⟨13546655506, 19327352832⟩, 31, [], 31⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13546655506 19327352832 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 92094 (mod 131072): B = 13579833106 (mod 19327352832), clock 31, endpoint 90736787 + 129140163 z. -/
def route299 : Chain :=
  ⟨⟨13579833106, 19327352832⟩, 31, [], 31⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13579833106 19327352832 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 92466 (mod 131072): B = 13634686738 (mod 19327352832), clock 31, endpoint 91103303 + 129140163 z. -/
def route300 : Chain :=
  ⟨⟨13634686738, 19327352832⟩, 31, [], 31⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13634686738 19327352832 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 92475 (mod 131072): B = 13636013842 (mod 19327352832), clock 31, endpoint 2460028583 + 3486784401 z. -/
def route301 : Chain :=
  ⟨⟨13636013842, 19327352832⟩, 31, [], 31⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13636013842 19327352832 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 92718 (mod 131072): B = 13671845650 (mod 19327352832), clock 31, endpoint 30450530 + 43046721 z. -/
def route302 : Chain :=
  ⟨⟨13671845650, 19327352832⟩, 31, [], 31⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13671845650 19327352832 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 93047 (mod 131072): B = 13720358674 (mod 19327352832), clock 31, endpoint 7425734879 + 10460353203 z. -/
def route303 : Chain :=
  ⟨⟨13720358674, 19327352832⟩, 31, [], 31⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13720358674 19327352832 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 93165 (mod 131072): B = 13737758482 (mod 19327352832), clock 31, endpoint 91792001 + 129140163 z. -/
def route304 : Chain :=
  ⟨⟨13737758482, 19327352832⟩, 31, [], 31⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13737758482 19327352832 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 93626 (mod 131072): B = 13805735698 (mod 19327352832), clock 31, endpoint 276738617 + 387420489 z. -/
def route305 : Chain :=
  ⟨⟨13805735698, 19327352832⟩, 31, [], 31⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13805735698 19327352832 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 94405 (mod 131072): B = 13920603922 (mod 19327352832), clock 31, endpoint 837123518 + 1162261467 z. -/
def route306 : Chain :=
  ⟨⟨13920603922, 19327352832⟩, 31, [], 31⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13920603922 19327352832 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 94407 (mod 131072): B = 13920898834 (mod 19327352832), clock 31, endpoint 93015695 + 129140163 z. -/
def route307 : Chain :=
  ⟨⟨13920898834, 19327352832⟩, 31, [], 31⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13920898834 19327352832 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 95998 (mod 131072): B = 14155501330 (mod 19327352832), clock 31, endpoint 31527749 + 43046721 z. -/
def route308 : Chain :=
  ⟨⟨14155501330, 19327352832⟩, 31, [], 31⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14155501330 19327352832 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 96330 (mod 131072): B = 14204456722 (mod 19327352832), clock 31, endpoint 284731058 + 387420489 z. -/
def route309 : Chain :=
  ⟨⟨14204456722, 19327352832⟩, 31, [], 31⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14204456722 19327352832 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 96397 (mod 131072): B = 14214336274 (mod 19327352832), clock 31, endpoint 31658789 + 43046721 z. -/
def route310 : Chain :=
  ⟨⟨14214336274, 19327352832⟩, 31, [], 31⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14214336274 19327352832 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 96445 (mod 131072): B = 14221414162 (mod 19327352832), clock 31, endpoint 95023658 + 129140163 z. -/
def route311 : Chain :=
  ⟨⟨14221414162, 19327352832⟩, 31, [], 31⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14221414162 19327352832 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 96933 (mod 131072): B = 14293372690 (mod 19327352832), clock 31, endpoint 95504465 + 129140163 z. -/
def route312 : Chain :=
  ⟨⟨14293372690, 19327352832⟩, 31, [], 31⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14293372690 19327352832 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 96955 (mod 131072): B = 14296616722 (mod 19327352832), clock 31, endpoint 859735262 + 1162261467 z. -/
def route313 : Chain :=
  ⟨⟨14296616722, 19327352832⟩, 31, [], 31⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14296616722 19327352832 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 97159 (mod 131072): B = 14326697746 (mod 19327352832), clock 31, endpoint 95727134 + 129140163 z. -/
def route314 : Chain :=
  ⟨⟨14326697746, 19327352832⟩, 31, [], 31⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14326697746 19327352832 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 97354 (mod 131072): B = 14355451666 (mod 19327352832), clock 31, endpoint 31973087 + 43046721 z. -/
def route315 : Chain :=
  ⟨⟨14355451666, 19327352832⟩, 31, [], 31⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14355451666 19327352832 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 98231 (mod 131072): B = 14484770578 (mod 19327352832), clock 31, endpoint 290350001 + 387420489 z. -/
def route316 : Chain :=
  ⟨⟨14484770578, 19327352832⟩, 31, [], 31⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14484770578 19327352832 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 98629 (mod 131072): B = 14543458066 (mod 19327352832), clock 31, endpoint 97175468 + 129140163 z. -/
def route317 : Chain :=
  ⟨⟨14543458066, 19327352832⟩, 31, [], 31⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14543458066 19327352832 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 98650 (mod 131072): B = 14546554642 (mod 19327352832), clock 31, endpoint 97196159 + 129140163 z. -/
def route318 : Chain :=
  ⟨⟨14546554642, 19327352832⟩, 31, [], 31⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14546554642 19327352832 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 98930 (mod 131072): B = 14587842322 (mod 19327352832), clock 31, endpoint 292416095 + 387420489 z. -/
def route319 : Chain :=
  ⟨⟨14587842322, 19327352832⟩, 31, [], 31⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14587842322 19327352832 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 99607 (mod 131072): B = 14687670034 (mod 19327352832), clock 31, endpoint 883251479 + 1162261467 z. -/
def route320 : Chain :=
  ⟨⟨14687670034, 19327352832⟩, 31, [], 31⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14687670034 19327352832 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 99613 (mod 131072): B = 14688554770 (mod 19327352832), clock 31, endpoint 98144966 + 129140163 z. -/
def route321 : Chain :=
  ⟨⟨14688554770, 19327352832⟩, 31, [], 31⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14688554770 19327352832 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 100323 (mod 131072): B = 14793248530 (mod 19327352832), clock 31, endpoint 889600502 + 1162261467 z. -/
def route322 : Chain :=
  ⟨⟨14793248530, 19327352832⟩, 31, [], 31⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14793248530 19327352832 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 100486 (mod 131072): B = 14817283858 (mod 19327352832), clock 31, endpoint 11000567 + 14348907 z. -/
def route323 : Chain :=
  ⟨⟨14817283858, 19327352832⟩, 31, [], 31⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14817283858 19327352832 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 101134 (mod 131072): B = 14912835346 (mod 19327352832), clock 31, endpoint 8071127327 + 10460353203 z. -/
def route324 : Chain :=
  ⟨⟨14912835346, 19327352832⟩, 31, [], 31⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14912835346 19327352832 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 101303 (mod 131072): B = 14937755410 (mod 19327352832), clock 31, endpoint 898290506 + 1162261467 z. -/
def route325 : Chain :=
  ⟨⟨14937755410, 19327352832⟩, 31, [], 31⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14937755410 19327352832 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 101930 (mod 131072): B = 15030210322 (mod 19327352832), clock 31, endpoint 100427816 + 129140163 z. -/
def route326 : Chain :=
  ⟨⟨15030210322, 19327352832⟩, 31, [], 31⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15030210322 19327352832 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 102382 (mod 131072): B = 15096860434 (mod 19327352832), clock 31, endpoint 100873154 + 129140163 z. -/
def route327 : Chain :=
  ⟨⟨15096860434, 19327352832⟩, 31, [], 31⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15096860434 19327352832 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 102663 (mod 131072): B = 15138295570 (mod 19327352832), clock 31, endpoint 101150012 + 129140163 z. -/
def route328 : Chain :=
  ⟨⟨15138295570, 19327352832⟩, 31, [], 31⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15138295570 19327352832 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 103179 (mod 131072): B = 15214382866 (mod 19327352832), clock 31, endpoint 914925656 + 1162261467 z. -/
def route329 : Chain :=
  ⟨⟨15214382866, 19327352832⟩, 31, [], 31⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15214382866 19327352832 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 103227 (mod 131072): B = 15221460754 (mod 19327352832), clock 31, endpoint 2746053866 + 3486784401 z. -/
def route330 : Chain :=
  ⟨⟨15221460754, 19327352832⟩, 31, [], 31⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15221460754 19327352832 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 103395 (mod 131072): B = 15246233362 (mod 19327352832), clock 31, endpoint 2750523014 + 3486784401 z. -/
def route331 : Chain :=
  ⟨⟨15246233362, 19327352832⟩, 31, [], 31⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15246233362 19327352832 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 103623 (mod 131072): B = 15279853330 (mod 19327352832), clock 31, endpoint 306287588 + 387420489 z. -/
def route332 : Chain :=
  ⟨⟨15279853330, 19327352832⟩, 31, [], 31⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15279853330 19327352832 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 103914 (mod 131072): B = 15322763026 (mod 19327352832), clock 31, endpoint 34127525 + 43046721 z. -/
def route333 : Chain :=
  ⟨⟨15322763026, 19327352832⟩, 31, [], 31⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15322763026 19327352832 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 104026 (mod 131072): B = 15339278098 (mod 19327352832), clock 31, endpoint 34164308 + 43046721 z. -/
def route334 : Chain :=
  ⟨⟨15339278098, 19327352832⟩, 31, [], 31⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15339278098 19327352832 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 104055 (mod 131072): B = 15343554322 (mod 19327352832), clock 31, endpoint 922693457 + 1162261467 z. -/
def route335 : Chain :=
  ⟨⟨15343554322, 19327352832⟩, 31, [], 31⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15343554322 19327352832 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 104189 (mod 131072): B = 15363313426 (mod 19327352832), clock 31, endpoint 307960562 + 387420489 z. -/
def route336 : Chain :=
  ⟨⟨15363313426, 19327352832⟩, 31, [], 31⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15363313426 19327352832 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 105051 (mod 131072): B = 15490420498 (mod 19327352832), clock 31, endpoint 8383728035 + 10460353203 z. -/
def route337 : Chain :=
  ⟨⟨15490420498, 19327352832⟩, 31, [], 31⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15490420498 19327352832 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 105415 (mod 131072): B = 15544094482 (mod 19327352832), clock 31, endpoint 103861451 + 129140163 z. -/
def route338 : Chain :=
  ⟨⟨15544094482, 19327352832⟩, 31, [], 31⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15544094482 19327352832 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 105827 (mod 131072): B = 15604846354 (mod 19327352832), clock 31, endpoint 938406404 + 1162261467 z. -/
def route339 : Chain :=
  ⟨⟨15604846354, 19327352832⟩, 31, [], 31⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15604846354 19327352832 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 106173 (mod 131072): B = 15655866130 (mod 19327352832), clock 31, endpoint 104608280 + 129140163 z. -/
def route340 : Chain :=
  ⟨⟨15655866130, 19327352832⟩, 31, [], 31⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15655866130 19327352832 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 106298 (mod 131072): B = 15674298130 (mod 19327352832), clock 31, endpoint 942582926 + 1162261467 z. -/
def route341 : Chain :=
  ⟨⟨15674298130, 19327352832⟩, 31, [], 31⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15674298130 19327352832 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 106310 (mod 131072): B = 15676067602 (mod 19327352832), clock 31, endpoint 34914422 + 43046721 z. -/
def route342 : Chain :=
  ⟨⟨15676067602, 19327352832⟩, 31, [], 31⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15676067602 19327352832 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 106394 (mod 131072): B = 15688453906 (mod 19327352832), clock 31, endpoint 314478065 + 387420489 z. -/
def route343 : Chain :=
  ⟨⟨15688453906, 19327352832⟩, 31, [], 31⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15688453906 19327352832 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 107034 (mod 131072): B = 15782825746 (mod 19327352832), clock 31, endpoint 316369766 + 387420489 z. -/
def route344 : Chain :=
  ⟨⟨15782825746, 19327352832⟩, 31, [], 31⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15782825746 19327352832 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 107127 (mod 131072): B = 15796539154 (mod 19327352832), clock 31, endpoint 2849801879 + 3486784401 z. -/
def route345 : Chain :=
  ⟨⟨15796539154, 19327352832⟩, 31, [], 31⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15796539154 19327352832 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 107306 (mod 131072): B = 15822933778 (mod 19327352832), clock 31, endpoint 35241527 + 43046721 z. -/
def route346 : Chain :=
  ⟨⟨15822933778, 19327352832⟩, 31, [], 31⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15822933778 19327352832 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 107749 (mod 131072): B = 15888256786 (mod 19327352832), clock 31, endpoint 8599045070 + 10460353203 z. -/
def route347 : Chain :=
  ⟨⟨15888256786, 19327352832⟩, 31, [], 31⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15888256786 19327352832 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 107926 (mod 131072): B = 15914356498 (mod 19327352832), clock 31, endpoint 106335443 + 129140163 z. -/
def route348 : Chain :=
  ⟨⟨15914356498, 19327352832⟩, 31, [], 31⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15914356498 19327352832 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 108146 (mod 131072): B = 15946796818 (mod 19327352832), clock 31, endpoint 958969793 + 1162261467 z. -/
def route349 : Chain :=
  ⟨⟨15946796818, 19327352832⟩, 31, [], 31⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15946796818 19327352832 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 108373 (mod 131072): B = 15980269330 (mod 19327352832), clock 31, endpoint 320327561 + 387420489 z. -/
def route350 : Chain :=
  ⟨⟨15980269330, 19327352832⟩, 31, [], 31⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15980269330 19327352832 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 108581 (mod 131072): B = 16010940178 (mod 19327352832), clock 31, endpoint 106980788 + 129140163 z. -/
def route351 : Chain :=
  ⟨⟨16010940178, 19327352832⟩, 31, [], 31⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16010940178 19327352832 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 108826 (mod 131072): B = 16047066898 (mod 19327352832), clock 31, endpoint 107222177 + 129140163 z. -/
def route352 : Chain :=
  ⟨⟨16047066898, 19327352832⟩, 31, [], 31⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16047066898 19327352832 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 108894 (mod 131072): B = 16057093906 (mod 19327352832), clock 31, endpoint 35763059 + 43046721 z. -/
def route353 : Chain :=
  ⟨⟨16057093906, 19327352832⟩, 31, [], 31⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16057093906 19327352832 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 108942 (mod 131072): B = 16064171794 (mod 19327352832), clock 31, endpoint 107336468 + 129140163 z. -/
def route354 : Chain :=
  ⟨⟨16064171794, 19327352832⟩, 31, [], 31⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16064171794 19327352832 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 109013 (mod 131072): B = 16074641170 (mod 19327352832), clock 31, endpoint 322219262 + 387420489 z. -/
def route355 : Chain :=
  ⟨⟨16074641170, 19327352832⟩, 31, [], 31⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16074641170 19327352832 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 109230 (mod 131072): B = 16106639122 (mod 19327352832), clock 31, endpoint 35873408 + 43046721 z. -/
def route356 : Chain :=
  ⟨⟨16106639122, 19327352832⟩, 31, [], 31⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16106639122 19327352832 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 109239 (mod 131072): B = 16107966226 (mod 19327352832), clock 31, endpoint 322887269 + 387420489 z. -/
def route357 : Chain :=
  ⟨⟨16107966226, 19327352832⟩, 31, [], 31⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16107966226 19327352832 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 109515 (mod 131072): B = 16148664082 (mod 19327352832), clock 31, endpoint 323703065 + 387420489 z. -/
def route358 : Chain :=
  ⟨⟨16148664082, 19327352832⟩, 31, [], 31⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16148664082 19327352832 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 109559 (mod 131072): B = 16155152146 (mod 19327352832), clock 31, endpoint 971499359 + 1162261467 z. -/
def route359 : Chain :=
  ⟨⟨16155152146, 19327352832⟩, 31, [], 31⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16155152146 19327352832 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 109789 (mod 131072): B = 16189067026 (mod 19327352832), clock 31, endpoint 108170984 + 129140163 z. -/
def route360 : Chain :=
  ⟨⟨16189067026, 19327352832⟩, 31, [], 31⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16189067026 19327352832 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 110298 (mod 131072): B = 16264122130 (mod 19327352832), clock 31, endpoint 108672482 + 129140163 z. -/
def route361 : Chain :=
  ⟨⟨16264122130, 19327352832⟩, 31, [], 31⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16264122130 19327352832 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 110474 (mod 131072): B = 16290074386 (mod 19327352832), clock 31, endpoint 36281963 + 43046721 z. -/
def route362 : Chain :=
  ⟨⟨16290074386, 19327352832⟩, 31, [], 31⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16290074386 19327352832 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 110731 (mod 131072): B = 16327970578 (mod 19327352832), clock 31, endpoint 981891893 + 1162261467 z. -/
def route363 : Chain :=
  ⟨⟨16327970578, 19327352832⟩, 31, [], 31⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16327970578 19327352832 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 110805 (mod 131072): B = 16338882322 (mod 19327352832), clock 31, endpoint 109172009 + 129140163 z. -/
def route364 : Chain :=
  ⟨⟨16338882322, 19327352832⟩, 31, [], 31⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16338882322 19327352832 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 112003 (mod 131072): B = 16515534610 (mod 19327352832), clock 31, endpoint 331057055 + 387420489 z. -/
def route365 : Chain :=
  ⟨⟨16515534610, 19327352832⟩, 31, [], 31⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16515534610 19327352832 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 112110 (mod 131072): B = 16531312402 (mod 19327352832), clock 31, endpoint 110457776 + 129140163 z. -/
def route366 : Chain :=
  ⟨⟨16531312402, 19327352832⟩, 31, [], 31⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16531312402 19327352832 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 112470 (mod 131072): B = 16584396562 (mod 19327352832), clock 31, endpoint 12312497 + 14348907 z. -/
def route367 : Chain :=
  ⟨⟨16584396562, 19327352832⟩, 31, [], 31⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16584396562 19327352832 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 112519 (mod 131072): B = 16591621906 (mod 19327352832), clock 31, endpoint 332582240 + 387420489 z. -/
def route368 : Chain :=
  ⟨⟨16591621906, 19327352832⟩, 31, [], 31⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16591621906 19327352832 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 112562 (mod 131072): B = 16597962514 (mod 19327352832), clock 31, endpoint 110903114 + 129140163 z. -/
def route369 : Chain :=
  ⟨⟨16597962514, 19327352832⟩, 31, [], 31⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16597962514 19327352832 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 113162 (mod 131072): B = 16686436114 (mod 19327352832), clock 31, endpoint 111494270 + 129140163 z. -/
def route370 : Chain :=
  ⟨⟨16686436114, 19327352832⟩, 31, [], 31⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16686436114 19327352832 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 113405 (mod 131072): B = 16722267922 (mod 19327352832), clock 31, endpoint 1005603194 + 1162261467 z. -/
def route371 : Chain :=
  ⟨⟨16722267922, 19327352832⟩, 31, [], 31⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16722267922 19327352832 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 113578 (mod 131072): B = 16747777810 (mod 19327352832), clock 31, endpoint 111904139 + 129140163 z. -/
def route372 : Chain :=
  ⟨⟨16747777810, 19327352832⟩, 31, [], 31⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16747777810 19327352832 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 113866 (mod 131072): B = 16790245138 (mod 19327352832), clock 31, endpoint 37395965 + 43046721 z. -/
def route373 : Chain :=
  ⟨⟨16790245138, 19327352832⟩, 31, [], 31⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16790245138 19327352832 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 113933 (mod 131072): B = 16800124690 (mod 19327352832), clock 31, endpoint 37417970 + 43046721 z. -/
def route374 : Chain :=
  ⟨⟨16800124690, 19327352832⟩, 31, [], 31⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16800124690 19327352832 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 113989 (mod 131072): B = 16808382226 (mod 19327352832), clock 31, endpoint 336927242 + 387420489 z. -/
def route375 : Chain :=
  ⟨⟨16808382226, 19327352832⟩, 31, [], 31⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16808382226 19327352832 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 114311 (mod 131072): B = 16855863058 (mod 19327352832), clock 31, endpoint 112626335 + 129140163 z. -/
def route376 : Chain :=
  ⟨⟨16855863058, 19327352832⟩, 31, [], 31⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16855863058 19327352832 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 114858 (mod 131072): B = 16936521490 (mod 19327352832), clock 31, endpoint 113165273 + 129140163 z. -/
def route377 : Chain :=
  ⟨⟨16936521490, 19327352832⟩, 31, [], 31⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16936521490 19327352832 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 114874 (mod 131072): B = 16938880786 (mod 19327352832), clock 31, endpoint 3055887992 + 3486784401 z. -/
def route378 : Chain :=
  ⟨⟨16938880786, 19327352832⟩, 31, [], 31⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16938880786 19327352832 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 115274 (mod 131072): B = 16997863186 (mod 19327352832), clock 31, endpoint 113575142 + 129140163 z. -/
def route379 : Chain :=
  ⟨⟨16997863186, 19327352832⟩, 31, [], 31⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16997863186 19327352832 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 115526 (mod 131072): B = 17035022098 (mod 19327352832), clock 31, endpoint 4215683 + 4782969 z. -/
def route380 : Chain :=
  ⟨⟨17035022098, 19327352832⟩, 31, [], 31⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17035022098 19327352832 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 115578 (mod 131072): B = 17042689810 (mod 19327352832), clock 31, endpoint 341623982 + 387420489 z. -/
def route381 : Chain :=
  ⟨⟨17042689810, 19327352832⟩, 31, [], 31⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17042689810 19327352832 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 115610 (mod 131072): B = 17047408402 (mod 19327352832), clock 31, endpoint 1025155703 + 1162261467 z. -/
def route382 : Chain :=
  ⟨⟨17047408402, 19327352832⟩, 31, [], 31⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17047408402 19327352832 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 115735 (mod 131072): B = 17065840402 (mod 19327352832), clock 31, endpoint 342088040 + 387420489 z. -/
def route383 : Chain :=
  ⟨⟨17065840402, 19327352832⟩, 31, [], 31⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17065840402 19327352832 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 115995 (mod 131072): B = 17104178962 (mod 19327352832), clock 31, endpoint 3085708889 + 3486784401 z. -/
def route384 : Chain :=
  ⟨⟨17104178962, 19327352832⟩, 31, [], 31⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17104178962 19327352832 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 116358 (mod 131072): B = 17157705490 (mod 19327352832), clock 31, endpoint 38214389 + 43046721 z. -/
def route385 : Chain :=
  ⟨⟨17157705490, 19327352832⟩, 31, [], 31⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17157705490 19327352832 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 116462 (mod 131072): B = 17173040914 (mod 19327352832), clock 31, endpoint 344236898 + 387420489 z. -/
def route386 : Chain :=
  ⟨⟨17173040914, 19327352832⟩, 31, [], 31⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17173040914 19327352832 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 116837 (mod 131072): B = 17228336914 (mod 19327352832), clock 31, endpoint 115115105 + 129140163 z. -/
def route387 : Chain :=
  ⟨⟨17228336914, 19327352832⟩, 31, [], 31⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17228336914 19327352832 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 117486 (mod 131072): B = 17324035858 (mod 19327352832), clock 31, endpoint 38584847 + 43046721 z. -/
def route388 : Chain :=
  ⟨⟨17324035858, 19327352832⟩, 31, [], 31⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17324035858 19327352832 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 117589 (mod 131072): B = 17339223826 (mod 19327352832), clock 31, endpoint 1042704191 + 1162261467 z. -/
def route389 : Chain :=
  ⟨⟨17339223826, 19327352832⟩, 31, [], 31⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17339223826 19327352832 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 118670 (mod 131072): B = 17498623762 (mod 19327352832), clock 31, endpoint 116921090 + 129140163 z. -/
def route390 : Chain :=
  ⟨⟨17498623762, 19327352832⟩, 31, [], 31⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17498623762 19327352832 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 118778 (mod 131072): B = 17514549010 (mod 19327352832), clock 31, endpoint 117027497 + 129140163 z. -/
def route391 : Chain :=
  ⟨⟨17514549010, 19327352832⟩, 31, [], 31⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17514549010 19327352832 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 119015 (mod 131072): B = 17549496082 (mod 19327352832), clock 31, endpoint 39087002 + 43046721 z. -/
def route392 : Chain :=
  ⟨⟨17549496082, 19327352832⟩, 31, [], 31⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17549496082 19327352832 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 119742 (mod 131072): B = 17656696594 (mod 19327352832), clock 31, endpoint 353931869 + 387420489 z. -/
def route393 : Chain :=
  ⟨⟨17656696594, 19327352832⟩, 31, [], 31⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17656696594 19327352832 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 120701 (mod 131072): B = 17798106898 (mod 19327352832), clock 31, endpoint 356766464 + 387420489 z. -/
def route394 : Chain :=
  ⟨⟨17798106898, 19327352832⟩, 31, [], 31⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17798106898 19327352832 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 120766 (mod 131072): B = 17807691538 (mod 19327352832), clock 31, endpoint 39662066 + 43046721 z. -/
def route395 : Chain :=
  ⟨⟨17807691538, 19327352832⟩, 31, [], 31⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17807691538 19327352832 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 121530 (mod 131072): B = 17920347922 (mod 19327352832), clock 31, endpoint 119738936 + 129140163 z. -/
def route396 : Chain :=
  ⟨⟨17920347922, 19327352832⟩, 31, [], 31⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17920347922 19327352832 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 121725 (mod 131072): B = 17949101842 (mod 19327352832), clock 31, endpoint 39977021 + 43046721 z. -/
def route397 : Chain :=
  ⟨⟨17949101842, 19327352832⟩, 31, [], 31⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17949101842 19327352832 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 122310 (mod 131072): B = 18035363602 (mod 19327352832), clock 31, endpoint 13389716 + 14348907 z. -/
def route398 : Chain :=
  ⟨⟨18035363602, 19327352832⟩, 31, [], 31⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18035363602 19327352832 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 122403 (mod 131072): B = 18049077010 (mod 19327352832), clock 31, endpoint 40199690 + 43046721 z. -/
def route399 : Chain :=
  ⟨⟨18049077010, 19327352832⟩, 31, [], 31⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18049077010 19327352832 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 123301 (mod 131072): B = 18181492498 (mod 19327352832), clock 31, endpoint 364451501 + 387420489 z. -/
def route400 : Chain :=
  ⟨⟨18181492498, 19327352832⟩, 31, [], 31⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18181492498 19327352832 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 123527 (mod 131072): B = 18214817554 (mod 19327352832), clock 31, endpoint 365119508 + 387420489 z. -/
def route401 : Chain :=
  ⟨⟨18214817554, 19327352832⟩, 31, [], 31⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18214817554 19327352832 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 124018 (mod 131072): B = 18287218450 (mod 19327352832), clock 31, endpoint 122190266 + 129140163 z. -/
def route402 : Chain :=
  ⟨⟨18287218450, 19327352832⟩, 31, [], 31⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18287218450 19327352832 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 124094 (mod 131072): B = 18298425106 (mod 19327352832), clock 31, endpoint 1100386316 + 1162261467 z. -/
def route403 : Chain :=
  ⟨⟨18298425106, 19327352832⟩, 31, [], 31⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18298425106 19327352832 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 124261 (mod 131072): B = 18323050258 (mod 19327352832), clock 31, endpoint 1101867158 + 1162261467 z. -/
def route404 : Chain :=
  ⟨⟨18323050258, 19327352832⟩, 31, [], 31⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18323050258 19327352832 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 124933 (mod 131072): B = 18422140690 (mod 19327352832), clock 31, endpoint 369275339 + 387420489 z. -/
def route405 : Chain :=
  ⟨⟨18422140690, 19327352832⟩, 31, [], 31⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18422140690 19327352832 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 125411 (mod 131072): B = 18492624658 (mod 19327352832), clock 31, endpoint 370688204 + 387420489 z. -/
def route406 : Chain :=
  ⟨⟨18492624658, 19327352832⟩, 31, [], 31⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18492624658 19327352832 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 125645 (mod 131072): B = 18527129362 (mod 19327352832), clock 31, endpoint 13754810 + 14348907 z. -/
def route407 : Chain :=
  ⟨⟨18527129362, 19327352832⟩, 31, [], 31⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18527129362 19327352832 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 125755 (mod 131072): B = 18543349522 (mod 19327352832), clock 31, endpoint 10036034804 + 10460353203 z. -/
def route408 : Chain :=
  ⟨⟨18543349522, 19327352832⟩, 31, [], 31⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18543349522 19327352832 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 126301 (mod 131072): B = 18623860498 (mod 19327352832), clock 31, endpoint 124439618 + 129140163 z. -/
def route409 : Chain :=
  ⟨⟨18623860498, 19327352832⟩, 31, [], 31⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18623860498 19327352832 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 126667 (mod 131072): B = 18677829394 (mod 19327352832), clock 31, endpoint 374400668 + 387420489 z. -/
def route410 : Chain :=
  ⟨⟨18677829394, 19327352832⟩, 31, [], 31⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18677829394 19327352832 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 126846 (mod 131072): B = 18704224018 (mod 19327352832), clock 31, endpoint 124976585 + 129140163 z. -/
def route411 : Chain :=
  ⟨⟨18704224018, 19327352832⟩, 31, [], 31⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18704224018 19327352832 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 127015 (mod 131072): B = 18729144082 (mod 19327352832), clock 31, endpoint 125143094 + 129140163 z. -/
def route412 : Chain :=
  ⟨⟨18729144082, 19327352832⟩, 31, [], 31⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18729144082 19327352832 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 127431 (mod 131072): B = 18790485778 (mod 19327352832), clock 31, endpoint 125552963 + 129140163 z. -/
def route413 : Chain :=
  ⟨⟨18790485778, 19327352832⟩, 31, [], 31⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18790485778 19327352832 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 127930 (mod 131072): B = 18864066322 (mod 19327352832), clock 31, endpoint 378133823 + 387420489 z. -/
def route414 : Chain :=
  ⟨⟨18864066322, 19327352832⟩, 31, [], 31⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18864066322 19327352832 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 127994 (mod 131072): B = 18873503506 (mod 19327352832), clock 31, endpoint 378322994 + 387420489 z. -/
def route415 : Chain :=
  ⟨⟨18873503506, 19327352832⟩, 31, [], 31⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18873503506 19327352832 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 128055 (mod 131072): B = 18882498322 (mod 19327352832), clock 31, endpoint 1135509887 + 1162261467 z. -/
def route416 : Chain :=
  ⟨⟨18882498322, 19327352832⟩, 31, [], 31⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18882498322 19327352832 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 128285 (mod 131072): B = 18916413202 (mod 19327352832), clock 31, endpoint 42131459 + 43046721 z. -/
def route417 : Chain :=
  ⟨⟨18916413202, 19327352832⟩, 31, [], 31⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18916413202 19327352832 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 128389 (mod 131072): B = 18931748626 (mod 19327352832), clock 31, endpoint 379490528 + 387420489 z. -/
def route418 : Chain :=
  ⟨⟨18931748626, 19327352832⟩, 31, [], 31⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18931748626 19327352832 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 129143 (mod 131072): B = 19042930450 (mod 19327352832), clock 31, endpoint 381719189 + 387420489 z. -/
def route419 : Chain :=
  ⟨⟨19042930450, 19327352832⟩, 31, [], 31⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19042930450 19327352832 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 129155 (mod 131072): B = 19044699922 (mod 19327352832), clock 31, endpoint 381754658 + 387420489 z. -/
def route420 : Chain :=
  ⟨⟨19044699922, 19327352832⟩, 31, [], 31⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19044699922 19327352832 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 129478 (mod 131072): B = 19092328210 (mod 19327352832), clock 31, endpoint 42523265 + 43046721 z. -/
def route421 : Chain :=
  ⟨⟨19092328210, 19327352832⟩, 31, [], 31⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19092328210 19327352832 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 129795 (mod 131072): B = 19139071762 (mod 19327352832), clock 31, endpoint 3452817233 + 3486784401 z. -/
def route422 : Chain :=
  ⟨⟨19139071762, 19327352832⟩, 31, [], 31⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19139071762 19327352832 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 129918 (mod 131072): B = 19157208850 (mod 19327352832), clock 31, endpoint 384009923 + 387420489 z. -/
def route423 : Chain :=
  ⟨⟨19157208850, 19327352832⟩, 31, [], 31⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19157208850 19327352832 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 130053 (mod 131072): B = 19177115410 (mod 19327352832), clock 31, endpoint 1153226855 + 1162261467 z. -/
def route424 : Chain :=
  ⟨⟨19177115410, 19327352832⟩, 31, [], 31⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19177115410 19327352832 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 130314 (mod 131072): B = 19215601426 (mod 19327352832), clock 31, endpoint 128393471 + 129140163 z. -/
def route425 : Chain :=
  ⟨⟨19215601426, 19327352832⟩, 31, [], 31⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19215601426 19327352832 :=
  path (face J) hinv route425 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow8Depth17
