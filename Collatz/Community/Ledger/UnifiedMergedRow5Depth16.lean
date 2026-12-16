import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,5) depth 16: 316 merged classes

Row (2,5) is `B = 11026 + 18432 n` (mali's V J map n-70e7a5cbda).
Depth <= 15 merged classes were formalized separately
(UnifiedMergedRow5, UnifiedMergedRow5Deep, UnifiedMergedRow5Depth13,
UnifiedMergedRow5Depth14, UnifiedMergedRow5Depth15); these are the
minimal equal-clock merged classes at depth 16, excluding largest
subclasses:
n = 144, 225, 408, 425, 1480, 1769, 2103, 2177, 2249, 2344, 2436, 3233, 3305, 3409, 3860, 3972, 4044, 4364, 4389, 4465, 4489, 4945, 5064, 5212, 5496, 5858, 5908, 5909, 6590, 6983, 6984, 7021, 7521, 7608, 7646, 7985, 8172, 8492, 8611, 8764, 8964, 9057, 9124, 9284, 9361, 10039, 10100, 10408, 10420, 11149, 11816, 11905, 11998, 12017, 12056, 12468, 12564, 12641, 12780, 12808, 13073, 13945, 14561, 14588, 14736, 14793, 14938, 15020, 15096, 15605, 15637, 15734, 15750, 15921, 16060, 16992, 17596, 17782, 17880, 17900, 18179, 18632, 19124, 19291, 19393, 19710, 19960, 20334, 20366, 20441, 20611, 20876, 20977, 21180, 21264, 21580, 21641, 21736, 21745, 22052, 22081, 22177, 22516, 22521, 22800, 22872, 23100, 23311, 23533, 23934, 23941, 23950, 24156, 24257, 24400, 24438, 24631, 25359, 25396, 25796, 25964, 25982, 26028, 26209, 26248, 26500, 26720, 26857, 27129, 27169, 27302, 27436, 27537, 27560, 27668, 27830, 28360, 28497, 28924, 29545, 29592, 29941, 30093, 30174, 30348, 30393, 30487, 30513, 31185, 31988, 32015, 32040, 32092, 32380, 32588, 32638, 32681, 32750, 33005, 33380, 33497, 33784, 33813, 34296, 34857, 34956, 35137, 35268, 35350, 35372, 35407, 35428, 35848, 35937, 36596, 36728, 37432, 37449, 37508, 37544, 37613, 37745, 37951, 38029, 38081, 38480, 38505, 38593, 38800, 38985, 39876, 40145, 40408, 40712, 40881, 40950, 41005, 41182, 41361, 41873, 42222, 42520, 42590, 42927, 43088, 43369, 43481, 43537, 43724, 44589, 44705, 44728, 44896, 45009, 45108, 45121, 45328, 45476, 45566, 45708, 45745, 46264, 46396, 46684, 46830, 47348, 47742, 47881, 48149, 48208, 48365, 48527, 48582, 48644, 48695, 48866, 49273, 49716, 49785, 49848, 49964, 50060, 50110, 50174, 50628, 51288, 51700, 51768, 51944, 52144, 52166, 52220, 52222, 52621, 52717, 52824, 53011, 53108, 53180, 53433, 53545, 53991, 54149, 54312, 54536, 54980, 55048, 55585, 56121, 56124, 56272, 56336, 56348, 56408, 56492, 56611, 57014, 57121, 57124, 57188, 57271, 57480, 57582, 57592, 57705, 57744, 58028, 58184, 58854, 59232, 59257, 59345, 59534, 59628, 59797, 60081, 60468, 60681, 60705, 61425, 61481, 61889, 61934, 61948, 62285, 62537, 62688, 62739, 63052, 63177, 63342, 63416, 64472, 64588, 64591, 65480 (mod 65536).
Arms `B` and `9B-1` meet at equal clock 27, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 316/65536 of row parameter,
pairwise disjoint, disjoint from depth <= 15 classes and from mali's
largest paid row-5 class `n = 29 (mod 32)` (further depth-16
minimal classes excluded as largest subclasses are listed in the note). Ternary overlap not computed, no
net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow5Depth16
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 144 (mod 65536): B = 2665234 (mod 1207959552), clock 27, endpoint 94979 + 43046721 z. -/
def route0 : Chain :=
  ⟨⟨2665234, 1207959552⟩, 27, [], 27⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2665234 1207959552 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 225 (mod 65536): B = 4158226 (mod 1207959552), clock 27, endpoint 444548 + 129140163 z. -/
def route1 : Chain :=
  ⟨⟨4158226, 1207959552⟩, 27, [], 27⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4158226 1207959552 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 408 (mod 65536): B = 7531282 (mod 1207959552), clock 27, endpoint 89462 + 14348907 z. -/
def route2 : Chain :=
  ⟨⟨7531282, 1207959552⟩, 27, [], 27⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7531282 1207959552 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 425 (mod 65536): B = 7844626 (mod 1207959552), clock 27, endpoint 279551 + 43046721 z. -/
def route3 : Chain :=
  ⟨⟨7844626, 1207959552⟩, 27, [], 27⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7844626 1207959552 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 1480 (mod 65536): B = 27290386 (mod 1207959552), clock 27, endpoint 324173 + 14348907 z. -/
def route4 : Chain :=
  ⟨⟨27290386, 1207959552⟩, 27, [], 27⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27290386 1207959552 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1769 (mod 65536): B = 32617234 (mod 1207959552), clock 27, endpoint 3487034 + 129140163 z. -/
def route5 : Chain :=
  ⟨⟨32617234, 1207959552⟩, 27, [], 27⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32617234 1207959552 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 2103 (mod 65536): B = 38773522 (mod 1207959552), clock 27, endpoint 460577 + 14348907 z. -/
def route6 : Chain :=
  ⟨⟨38773522, 1207959552⟩, 27, [], 27⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38773522 1207959552 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 2177 (mod 65536): B = 40137490 (mod 1207959552), clock 27, endpoint 1430336 + 43046721 z. -/
def route7 : Chain :=
  ⟨⟨40137490, 1207959552⟩, 27, [], 27⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40137490 1207959552 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 2249 (mod 65536): B = 41464594 (mod 1207959552), clock 27, endpoint 13298654 + 387420489 z. -/
def route8 : Chain :=
  ⟨⟨41464594, 1207959552⟩, 27, [], 27⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41464594 1207959552 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 2344 (mod 65536): B = 43215634 (mod 1207959552), clock 27, endpoint 13860254 + 387420489 z. -/
def route9 : Chain :=
  ⟨⟨43215634, 1207959552⟩, 27, [], 27⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43215634 1207959552 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 2436 (mod 65536): B = 44911378 (mod 1207959552), clock 27, endpoint 4801376 + 129140163 z. -/
def route10 : Chain :=
  ⟨⟨44911378, 1207959552⟩, 27, [], 27⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44911378 1207959552 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 3233 (mod 65536): B = 59601682 (mod 1207959552), clock 27, endpoint 707987 + 14348907 z. -/
def route11 : Chain :=
  ⟨⟨59601682, 1207959552⟩, 27, [], 27⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59601682 1207959552 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 3305 (mod 65536): B = 60928786 (mod 1207959552), clock 27, endpoint 19541270 + 387420489 z. -/
def route12 : Chain :=
  ⟨⟨60928786, 1207959552⟩, 27, [], 27⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60928786 1207959552 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 3409 (mod 65536): B = 62845714 (mod 1207959552), clock 27, endpoint 6718691 + 129140163 z. -/
def route13 : Chain :=
  ⟨⟨62845714, 1207959552⟩, 27, [], 27⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62845714 1207959552 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 3860 (mod 65536): B = 71158546 (mod 1207959552), clock 27, endpoint 281756 + 4782969 z. -/
def route14 : Chain :=
  ⟨⟨71158546, 1207959552⟩, 27, [], 27⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71158546 1207959552 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 3972 (mod 65536): B = 73222930 (mod 1207959552), clock 27, endpoint 869789 + 14348907 z. -/
def route15 : Chain :=
  ⟨⟨73222930, 1207959552⟩, 27, [], 27⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73222930 1207959552 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 4044 (mod 65536): B = 74550034 (mod 1207959552), clock 27, endpoint 23909924 + 387420489 z. -/
def route16 : Chain :=
  ⟨⟨74550034, 1207959552⟩, 27, [], 27⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74550034 1207959552 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 4364 (mod 65536): B = 80448274 (mod 1207959552), clock 27, endpoint 318539 + 4782969 z. -/
def route17 : Chain :=
  ⟨⟨80448274, 1207959552⟩, 27, [], 27⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80448274 1207959552 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 4389 (mod 65536): B = 80909074 (mod 1207959552), clock 27, endpoint 8649803 + 129140163 z. -/
def route18 : Chain :=
  ⟨⟨80909074, 1207959552⟩, 27, [], 27⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80909074 1207959552 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 4465 (mod 65536): B = 82309906 (mod 1207959552), clock 27, endpoint 8799563 + 129140163 z. -/
def route19 : Chain :=
  ⟨⟨82309906, 1207959552⟩, 27, [], 27⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82309906 1207959552 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 4489 (mod 65536): B = 82752274 (mod 1207959552), clock 27, endpoint 8846855 + 129140163 z. -/
def route20 : Chain :=
  ⟨⟨82752274, 1207959552⟩, 27, [], 27⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82752274 1207959552 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 4945 (mod 65536): B = 91157266 (mod 1207959552), clock 27, endpoint 29236241 + 387420489 z. -/
def route21 : Chain :=
  ⟨⟨91157266, 1207959552⟩, 27, [], 27⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91157266 1207959552 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 5064 (mod 65536): B = 93350674 (mod 1207959552), clock 27, endpoint 3326636 + 43046721 z. -/
def route22 : Chain :=
  ⟨⟨93350674, 1207959552⟩, 27, [], 27⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93350674 1207959552 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 5212 (mod 65536): B = 96078610 (mod 1207959552), clock 27, endpoint 1141283 + 14348907 z. -/
def route23 : Chain :=
  ⟨⟨96078610, 1207959552⟩, 27, [], 27⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96078610 1207959552 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 5496 (mod 65536): B = 101313298 (mod 1207959552), clock 27, endpoint 1203464 + 14348907 z. -/
def route24 : Chain :=
  ⟨⟨101313298, 1207959552⟩, 27, [], 27⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101313298 1207959552 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 5858 (mod 65536): B = 107985682 (mod 1207959552), clock 27, endpoint 3848168 + 43046721 z. -/
def route25 : Chain :=
  ⟨⟨107985682, 1207959552⟩, 27, [], 27⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107985682 1207959552 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 5908 (mod 65536): B = 108907282 (mod 1207959552), clock 27, endpoint 1293671 + 14348907 z. -/
def route26 : Chain :=
  ⟨⟨108907282, 1207959552⟩, 27, [], 27⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108907282 1207959552 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 5909 (mod 65536): B = 108925714 (mod 1207959552), clock 27, endpoint 3881666 + 43046721 z. -/
def route27 : Chain :=
  ⟨⟨108925714, 1207959552⟩, 27, [], 27⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108925714 1207959552 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 6590 (mod 65536): B = 121477906 (mod 1207959552), clock 27, endpoint 480998 + 4782969 z. -/
def route28 : Chain :=
  ⟨⟨121477906, 1207959552⟩, 27, [], 27⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121477906 1207959552 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 6983 (mod 65536): B = 128721682 (mod 1207959552), clock 27, endpoint 4587113 + 43046721 z. -/
def route29 : Chain :=
  ⟨⟨128721682, 1207959552⟩, 27, [], 27⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128721682 1207959552 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 6984 (mod 65536): B = 128740114 (mod 1207959552), clock 27, endpoint 4587770 + 43046721 z. -/
def route30 : Chain :=
  ⟨⟨128740114, 1207959552⟩, 27, [], 27⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128740114 1207959552 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 7021 (mod 65536): B = 129422098 (mod 1207959552), clock 27, endpoint 512453 + 4782969 z. -/
def route31 : Chain :=
  ⟨⟨129422098, 1207959552⟩, 27, [], 27⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129422098 1207959552 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 7521 (mod 65536): B = 138638098 (mod 1207959552), clock 27, endpoint 14821481 + 129140163 z. -/
def route32 : Chain :=
  ⟨⟨138638098, 1207959552⟩, 27, [], 27⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138638098 1207959552 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 7608 (mod 65536): B = 140241682 (mod 1207959552), clock 27, endpoint 4997639 + 43046721 z. -/
def route33 : Chain :=
  ⟨⟨140241682, 1207959552⟩, 27, [], 27⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140241682 1207959552 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 7646 (mod 65536): B = 140942098 (mod 1207959552), clock 27, endpoint 1674200 + 14348907 z. -/
def route34 : Chain :=
  ⟨⟨140942098, 1207959552⟩, 27, [], 27⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140942098 1207959552 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 7985 (mod 65536): B = 147190546 (mod 1207959552), clock 27, endpoint 1748423 + 14348907 z. -/
def route35 : Chain :=
  ⟨⟨147190546, 1207959552⟩, 27, [], 27⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147190546 1207959552 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 8172 (mod 65536): B = 150637330 (mod 1207959552), clock 27, endpoint 5368097 + 43046721 z. -/
def route36 : Chain :=
  ⟨⟨150637330, 1207959552⟩, 27, [], 27⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150637330 1207959552 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 8492 (mod 65536): B = 156535570 (mod 1207959552), clock 27, endpoint 1859429 + 14348907 z. -/
def route37 : Chain :=
  ⟨⟨156535570, 1207959552⟩, 27, [], 27⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 156535570 1207959552 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 8611 (mod 65536): B = 158728978 (mod 1207959552), clock 27, endpoint 1885484 + 14348907 z. -/
def route38 : Chain :=
  ⟨⟨158728978, 1207959552⟩, 27, [], 27⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 158728978 1207959552 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 8764 (mod 65536): B = 161549074 (mod 1207959552), clock 27, endpoint 17270840 + 129140163 z. -/
def route39 : Chain :=
  ⟨⟨161549074, 1207959552⟩, 27, [], 27⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 161549074 1207959552 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 8964 (mod 65536): B = 165235474 (mod 1207959552), clock 27, endpoint 52994837 + 387420489 z. -/
def route40 : Chain :=
  ⟨⟨165235474, 1207959552⟩, 27, [], 27⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 165235474 1207959552 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 9057 (mod 65536): B = 166949650 (mod 1207959552), clock 27, endpoint 1983134 + 14348907 z. -/
def route41 : Chain :=
  ⟨⟨166949650, 1207959552⟩, 27, [], 27⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 166949650 1207959552 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 9124 (mod 65536): B = 168184594 (mod 1207959552), clock 27, endpoint 1997804 + 14348907 z. -/
def route42 : Chain :=
  ⟨⟨168184594, 1207959552⟩, 27, [], 27⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 168184594 1207959552 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 9284 (mod 65536): B = 171133714 (mod 1207959552), clock 27, endpoint 677612 + 4782969 z. -/
def route43 : Chain :=
  ⟨⟨171133714, 1207959552⟩, 27, [], 27⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 171133714 1207959552 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 9361 (mod 65536): B = 172552978 (mod 1207959552), clock 27, endpoint 6149081 + 43046721 z. -/
def route44 : Chain :=
  ⟨⟨172552978, 1207959552⟩, 27, [], 27⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 172552978 1207959552 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 10039 (mod 65536): B = 185049874 (mod 1207959552), clock 27, endpoint 6594419 + 43046721 z. -/
def route45 : Chain :=
  ⟨⟨185049874, 1207959552⟩, 27, [], 27⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 185049874 1207959552 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 10100 (mod 65536): B = 186174226 (mod 1207959552), clock 27, endpoint 6634487 + 43046721 z. -/
def route46 : Chain :=
  ⟨⟨186174226, 1207959552⟩, 27, [], 27⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 186174226 1207959552 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 10408 (mod 65536): B = 191851282 (mod 1207959552), clock 27, endpoint 20510378 + 129140163 z. -/
def route47 : Chain :=
  ⟨⟨191851282, 1207959552⟩, 27, [], 27⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 191851282 1207959552 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 10420 (mod 65536): B = 192072466 (mod 1207959552), clock 27, endpoint 760520 + 4782969 z. -/
def route48 : Chain :=
  ⟨⟨192072466, 1207959552⟩, 27, [], 27⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 192072466 1207959552 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 11149 (mod 65536): B = 205509394 (mod 1207959552), clock 27, endpoint 2441171 + 14348907 z. -/
def route49 : Chain :=
  ⟨⟨205509394, 1207959552⟩, 27, [], 27⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205509394 1207959552 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 11816 (mod 65536): B = 217803538 (mod 1207959552), clock 27, endpoint 23284874 + 129140163 z. -/
def route50 : Chain :=
  ⟨⟨217803538, 1207959552⟩, 27, [], 27⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 217803538 1207959552 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 11905 (mod 65536): B = 219443986 (mod 1207959552), clock 27, endpoint 7820084 + 43046721 z. -/
def route51 : Chain :=
  ⟨⟨219443986, 1207959552⟩, 27, [], 27⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 219443986 1207959552 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 11998 (mod 65536): B = 221158162 (mod 1207959552), clock 27, endpoint 2627057 + 14348907 z. -/
def route52 : Chain :=
  ⟨⟨221158162, 1207959552⟩, 27, [], 27⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 221158162 1207959552 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 12017 (mod 65536): B = 221508370 (mod 1207959552), clock 27, endpoint 7893650 + 43046721 z. -/
def route53 : Chain :=
  ⟨⟨221508370, 1207959552⟩, 27, [], 27⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 221508370 1207959552 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 12056 (mod 65536): B = 222227218 (mod 1207959552), clock 27, endpoint 2639756 + 14348907 z. -/
def route54 : Chain :=
  ⟨⟨222227218, 1207959552⟩, 27, [], 27⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 222227218 1207959552 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 12468 (mod 65536): B = 229821202 (mod 1207959552), clock 27, endpoint 2729963 + 14348907 z. -/
def route55 : Chain :=
  ⟨⟨229821202, 1207959552⟩, 27, [], 27⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 229821202 1207959552 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 12564 (mod 65536): B = 231590674 (mod 1207959552), clock 27, endpoint 916994 + 4782969 z. -/
def route56 : Chain :=
  ⟨⟨231590674, 1207959552⟩, 27, [], 27⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 231590674 1207959552 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 12641 (mod 65536): B = 233009938 (mod 1207959552), clock 27, endpoint 8303519 + 43046721 z. -/
def route57 : Chain :=
  ⟨⟨233009938, 1207959552⟩, 27, [], 27⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 233009938 1207959552 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 12780 (mod 65536): B = 235571986 (mod 1207959552), clock 27, endpoint 25184459 + 129140163 z. -/
def route58 : Chain :=
  ⟨⟨235571986, 1207959552⟩, 27, [], 27⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 235571986 1207959552 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 12808 (mod 65536): B = 236088082 (mod 1207959552), clock 27, endpoint 8413211 + 43046721 z. -/
def route59 : Chain :=
  ⟨⟨236088082, 1207959552⟩, 27, [], 27⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 236088082 1207959552 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 13073 (mod 65536): B = 240972562 (mod 1207959552), clock 27, endpoint 2862425 + 14348907 z. -/
def route60 : Chain :=
  ⟨⟨240972562, 1207959552⟩, 27, [], 27⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 240972562 1207959552 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 13945 (mod 65536): B = 257045266 (mod 1207959552), clock 27, endpoint 27480116 + 129140163 z. -/
def route61 : Chain :=
  ⟨⟨257045266, 1207959552⟩, 27, [], 27⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 257045266 1207959552 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 14561 (mod 65536): B = 268399378 (mod 1207959552), clock 27, endpoint 9564653 + 43046721 z. -/
def route62 : Chain :=
  ⟨⟨268399378, 1207959552⟩, 27, [], 27⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 268399378 1207959552 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 14588 (mod 65536): B = 268897042 (mod 1207959552), clock 27, endpoint 28747163 + 129140163 z. -/
def route63 : Chain :=
  ⟨⟨268897042, 1207959552⟩, 27, [], 27⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 268897042 1207959552 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 14736 (mod 65536): B = 271624978 (mod 1207959552), clock 27, endpoint 9679601 + 43046721 z. -/
def route64 : Chain :=
  ⟨⟨271624978, 1207959552⟩, 27, [], 27⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 271624978 1207959552 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 14793 (mod 65536): B = 272675602 (mod 1207959552), clock 27, endpoint 29151119 + 129140163 z. -/
def route65 : Chain :=
  ⟨⟨272675602, 1207959552⟩, 27, [], 27⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 272675602 1207959552 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 14938 (mod 65536): B = 275348242 (mod 1207959552), clock 27, endpoint 3270761 + 14348907 z. -/
def route66 : Chain :=
  ⟨⟨275348242, 1207959552⟩, 27, [], 27⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 275348242 1207959552 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 15020 (mod 65536): B = 276859666 (mod 1207959552), clock 27, endpoint 9866144 + 43046721 z. -/
def route67 : Chain :=
  ⟨⟨276859666, 1207959552⟩, 27, [], 27⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 276859666 1207959552 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 15096 (mod 65536): B = 278260498 (mod 1207959552), clock 27, endpoint 29748188 + 129140163 z. -/
def route68 : Chain :=
  ⟨⟨278260498, 1207959552⟩, 27, [], 27⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 278260498 1207959552 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 15605 (mod 65536): B = 287642386 (mod 1207959552), clock 27, endpoint 30751184 + 129140163 z. -/
def route69 : Chain :=
  ⟨⟨287642386, 1207959552⟩, 27, [], 27⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 287642386 1207959552 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 15637 (mod 65536): B = 288232210 (mod 1207959552), clock 27, endpoint 10271414 + 43046721 z. -/
def route70 : Chain :=
  ⟨⟨288232210, 1207959552⟩, 27, [], 27⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 288232210 1207959552 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 15734 (mod 65536): B = 290020114 (mod 1207959552), clock 27, endpoint 1148348 + 4782969 z. -/
def route71 : Chain :=
  ⟨⟨290020114, 1207959552⟩, 27, [], 27⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 290020114 1207959552 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 15750 (mod 65536): B = 290315026 (mod 1207959552), clock 27, endpoint 10345637 + 43046721 z. -/
def route72 : Chain :=
  ⟨⟨290315026, 1207959552⟩, 27, [], 27⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 290315026 1207959552 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 15921 (mod 65536): B = 293466898 (mod 1207959552), clock 27, endpoint 10457957 + 43046721 z. -/
def route73 : Chain :=
  ⟨⟨293466898, 1207959552⟩, 27, [], 27⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 293466898 1207959552 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 16060 (mod 65536): B = 296028946 (mod 1207959552), clock 27, endpoint 31647773 + 129140163 z. -/
def route74 : Chain :=
  ⟨⟨296028946, 1207959552⟩, 27, [], 27⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 296028946 1207959552 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 16992 (mod 65536): B = 313207570 (mod 1207959552), clock 27, endpoint 11161433 + 43046721 z. -/
def route75 : Chain :=
  ⟨⟨313207570, 1207959552⟩, 27, [], 27⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 313207570 1207959552 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 17596 (mod 65536): B = 324340498 (mod 1207959552), clock 27, endpoint 3852722 + 14348907 z. -/
def route76 : Chain :=
  ⟨⟨324340498, 1207959552⟩, 27, [], 27⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 324340498 1207959552 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 17782 (mod 65536): B = 327768850 (mod 1207959552), clock 27, endpoint 3893447 + 14348907 z. -/
def route77 : Chain :=
  ⟨⟨327768850, 1207959552⟩, 27, [], 27⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 327768850 1207959552 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 17880 (mod 65536): B = 329575186 (mod 1207959552), clock 27, endpoint 3914903 + 14348907 z. -/
def route78 : Chain :=
  ⟨⟨329575186, 1207959552⟩, 27, [], 27⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 329575186 1207959552 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 17900 (mod 65536): B = 329943826 (mod 1207959552), clock 27, endpoint 11757845 + 43046721 z. -/
def route79 : Chain :=
  ⟨⟨329943826, 1207959552⟩, 27, [], 27⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 329943826 1207959552 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 18179 (mod 65536): B = 335086354 (mod 1207959552), clock 27, endpoint 11941103 + 43046721 z. -/
def route80 : Chain :=
  ⟨⟨335086354, 1207959552⟩, 27, [], 27⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 335086354 1207959552 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 18632 (mod 65536): B = 343436050 (mod 1207959552), clock 27, endpoint 12238652 + 43046721 z. -/
def route81 : Chain :=
  ⟨⟨343436050, 1207959552⟩, 27, [], 27⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 343436050 1207959552 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 19124 (mod 65536): B = 352504594 (mod 1207959552), clock 27, endpoint 1395758 + 4782969 z. -/
def route82 : Chain :=
  ⟨⟨352504594, 1207959552⟩, 27, [], 27⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 352504594 1207959552 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 19291 (mod 65536): B = 355582738 (mod 1207959552), clock 27, endpoint 4223837 + 14348907 z. -/
def route83 : Chain :=
  ⟨⟨355582738, 1207959552⟩, 27, [], 27⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 355582738 1207959552 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 19393 (mod 65536): B = 357462802 (mod 1207959552), clock 27, endpoint 38215523 + 129140163 z. -/
def route84 : Chain :=
  ⟨⟨357462802, 1207959552⟩, 27, [], 27⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 357462802 1207959552 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 19710 (mod 65536): B = 363305746 (mod 1207959552), clock 27, endpoint 1438526 + 4782969 z. -/
def route85 : Chain :=
  ⟨⟨363305746, 1207959552⟩, 27, [], 27⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 363305746 1207959552 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 19960 (mod 65536): B = 367913746 (mod 1207959552), clock 27, endpoint 39332810 + 129140163 z. -/
def route86 : Chain :=
  ⟨⟨367913746, 1207959552⟩, 27, [], 27⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 367913746 1207959552 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 20334 (mod 65536): B = 374807314 (mod 1207959552), clock 27, endpoint 13356596 + 43046721 z. -/
def route87 : Chain :=
  ⟨⟨374807314, 1207959552⟩, 27, [], 27⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 374807314 1207959552 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 20366 (mod 65536): B = 375397138 (mod 1207959552), clock 27, endpoint 4459205 + 14348907 z. -/
def route88 : Chain :=
  ⟨⟨375397138, 1207959552⟩, 27, [], 27⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 375397138 1207959552 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 20441 (mod 65536): B = 376779538 (mod 1207959552), clock 27, endpoint 13426877 + 43046721 z. -/
def route89 : Chain :=
  ⟨⟨376779538, 1207959552⟩, 27, [], 27⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 376779538 1207959552 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 20611 (mod 65536): B = 379912978 (mod 1207959552), clock 27, endpoint 13538540 + 43046721 z. -/
def route90 : Chain :=
  ⟨⟨379912978, 1207959552⟩, 27, [], 27⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 379912978 1207959552 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 20876 (mod 65536): B = 384797458 (mod 1207959552), clock 27, endpoint 4570868 + 14348907 z. -/
def route91 : Chain :=
  ⟨⟨384797458, 1207959552⟩, 27, [], 27⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 384797458 1207959552 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 20977 (mod 65536): B = 386659090 (mod 1207959552), clock 27, endpoint 41336831 + 129140163 z. -/
def route92 : Chain :=
  ⟨⟨386659090, 1207959552⟩, 27, [], 27⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 386659090 1207959552 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 21180 (mod 65536): B = 390400786 (mod 1207959552), clock 27, endpoint 13912283 + 43046721 z. -/
def route93 : Chain :=
  ⟨⟨390400786, 1207959552⟩, 27, [], 27⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 390400786 1207959552 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 21264 (mod 65536): B = 391949074 (mod 1207959552), clock 27, endpoint 41902373 + 129140163 z. -/
def route94 : Chain :=
  ⟨⟨391949074, 1207959552⟩, 27, [], 27⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 391949074 1207959552 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 21580 (mod 65536): B = 397773586 (mod 1207959552), clock 27, endpoint 14175020 + 43046721 z. -/
def route95 : Chain :=
  ⟨⟨397773586, 1207959552⟩, 27, [], 27⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 397773586 1207959552 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 21641 (mod 65536): B = 398897938 (mod 1207959552), clock 27, endpoint 42645257 + 129140163 z. -/
def route96 : Chain :=
  ⟨⟨398897938, 1207959552⟩, 27, [], 27⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 398897938 1207959552 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 21736 (mod 65536): B = 400648978 (mod 1207959552), clock 27, endpoint 42832457 + 129140163 z. -/
def route97 : Chain :=
  ⟨⟨400648978, 1207959552⟩, 27, [], 27⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 400648978 1207959552 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 21745 (mod 65536): B = 400814866 (mod 1207959552), clock 27, endpoint 14283398 + 43046721 z. -/
def route98 : Chain :=
  ⟨⟨400814866, 1207959552⟩, 27, [], 27⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 400814866 1207959552 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 22052 (mod 65536): B = 406473490 (mod 1207959552), clock 27, endpoint 391096289 + 1162261467 z. -/
def route99 : Chain :=
  ⟨⟨406473490, 1207959552⟩, 27, [], 27⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 406473490 1207959552 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 22081 (mod 65536): B = 407008018 (mod 1207959552), clock 27, endpoint 14504096 + 43046721 z. -/
def route100 : Chain :=
  ⟨⟨407008018, 1207959552⟩, 27, [], 27⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 407008018 1207959552 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 22177 (mod 65536): B = 408777490 (mod 1207959552), clock 27, endpoint 4855718 + 14348907 z. -/
def route101 : Chain :=
  ⟨⟨408777490, 1207959552⟩, 27, [], 27⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 408777490 1207959552 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 22516 (mod 65536): B = 415025938 (mod 1207959552), clock 27, endpoint 4929941 + 14348907 z. -/
def route102 : Chain :=
  ⟨⟨415025938, 1207959552⟩, 27, [], 27⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 415025938 1207959552 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 22521 (mod 65536): B = 415118098 (mod 1207959552), clock 27, endpoint 44379317 + 129140163 z. -/
def route103 : Chain :=
  ⟨⟨415118098, 1207959552⟩, 27, [], 27⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 415118098 1207959552 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 22800 (mod 65536): B = 420260626 (mod 1207959552), clock 27, endpoint 4992122 + 14348907 z. -/
def route104 : Chain :=
  ⟨⟨420260626, 1207959552⟩, 27, [], 27⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 420260626 1207959552 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 22872 (mod 65536): B = 421587730 (mod 1207959552), clock 27, endpoint 135212915 + 387420489 z. -/
def route105 : Chain :=
  ⟨⟨421587730, 1207959552⟩, 27, [], 27⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 421587730 1207959552 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 23100 (mod 65536): B = 425790226 (mod 1207959552), clock 27, endpoint 15173417 + 43046721 z. -/
def route106 : Chain :=
  ⟨⟨425790226, 1207959552⟩, 27, [], 27⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 425790226 1207959552 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 23311 (mod 65536): B = 429679378 (mod 1207959552), clock 27, endpoint 1701335 + 4782969 z. -/
def route107 : Chain :=
  ⟨⟨429679378, 1207959552⟩, 27, [], 27⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 429679378 1207959552 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 23533 (mod 65536): B = 433771282 (mod 1207959552), clock 27, endpoint 5152610 + 14348907 z. -/
def route108 : Chain :=
  ⟨⟨433771282, 1207959552⟩, 27, [], 27⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 433771282 1207959552 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 23934 (mod 65536): B = 441162514 (mod 1207959552), clock 27, endpoint 1746803 + 4782969 z. -/
def route109 : Chain :=
  ⟨⟨441162514, 1207959552⟩, 27, [], 27⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 441162514 1207959552 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 23941 (mod 65536): B = 441291538 (mod 1207959552), clock 27, endpoint 47177459 + 129140163 z. -/
def route110 : Chain :=
  ⟨⟨441291538, 1207959552⟩, 27, [], 27⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 441291538 1207959552 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 23950 (mod 65536): B = 441457426 (mod 1207959552), clock 27, endpoint 15731732 + 43046721 z. -/
def route111 : Chain :=
  ⟨⟨441457426, 1207959552⟩, 27, [], 27⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 441457426 1207959552 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 24156 (mod 65536): B = 445254418 (mod 1207959552), clock 27, endpoint 5289014 + 14348907 z. -/
def route112 : Chain :=
  ⟨⟨445254418, 1207959552⟩, 27, [], 27⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 445254418 1207959552 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 24257 (mod 65536): B = 447116050 (mod 1207959552), clock 27, endpoint 47800145 + 129140163 z. -/
def route113 : Chain :=
  ⟨⟨447116050, 1207959552⟩, 27, [], 27⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 447116050 1207959552 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 24400 (mod 65536): B = 449751826 (mod 1207959552), clock 27, endpoint 16027310 + 43046721 z. -/
def route114 : Chain :=
  ⟨⟨449751826, 1207959552⟩, 27, [], 27⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 449751826 1207959552 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 24438 (mod 65536): B = 450452242 (mod 1207959552), clock 27, endpoint 1783586 + 4782969 z. -/
def route115 : Chain :=
  ⟨⟨450452242, 1207959552⟩, 27, [], 27⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 450452242 1207959552 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 24631 (mod 65536): B = 454009618 (mod 1207959552), clock 27, endpoint 16179041 + 43046721 z. -/
def route116 : Chain :=
  ⟨⟨454009618, 1207959552⟩, 27, [], 27⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 454009618 1207959552 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 25359 (mod 65536): B = 467428114 (mod 1207959552), clock 27, endpoint 5552408 + 14348907 z. -/
def route117 : Chain :=
  ⟨⟨467428114, 1207959552⟩, 27, [], 27⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 467428114 1207959552 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 25396 (mod 65536): B = 468110098 (mod 1207959552), clock 27, endpoint 50044574 + 129140163 z. -/
def route118 : Chain :=
  ⟨⟨468110098, 1207959552⟩, 27, [], 27⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 468110098 1207959552 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 25796 (mod 65536): B = 475482898 (mod 1207959552), clock 27, endpoint 5648087 + 14348907 z. -/
def route119 : Chain :=
  ⟨⟨475482898, 1207959552⟩, 27, [], 27⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 475482898 1207959552 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 25964 (mod 65536): B = 478579474 (mod 1207959552), clock 27, endpoint 5684870 + 14348907 z. -/
def route120 : Chain :=
  ⟨⟨478579474, 1207959552⟩, 27, [], 27⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 478579474 1207959552 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 25982 (mod 65536): B = 478911250 (mod 1207959552), clock 27, endpoint 5688812 + 14348907 z. -/
def route121 : Chain :=
  ⟨⟨478911250, 1207959552⟩, 27, [], 27⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 478911250 1207959552 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 26028 (mod 65536): B = 479759122 (mod 1207959552), clock 27, endpoint 5698883 + 14348907 z. -/
def route122 : Chain :=
  ⟨⟨479759122, 1207959552⟩, 27, [], 27⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 479759122 1207959552 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 26209 (mod 65536): B = 483095314 (mod 1207959552), clock 27, endpoint 17215535 + 43046721 z. -/
def route123 : Chain :=
  ⟨⟨483095314, 1207959552⟩, 27, [], 27⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 483095314 1207959552 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 26248 (mod 65536): B = 483814162 (mod 1207959552), clock 27, endpoint 5747051 + 14348907 z. -/
def route124 : Chain :=
  ⟨⟨483814162, 1207959552⟩, 27, [], 27⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 483814162 1207959552 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 26500 (mod 65536): B = 488459026 (mod 1207959552), clock 27, endpoint 17406677 + 43046721 z. -/
def route125 : Chain :=
  ⟨⟨488459026, 1207959552⟩, 27, [], 27⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 488459026 1207959552 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 26720 (mod 65536): B = 492514066 (mod 1207959552), clock 27, endpoint 17551181 + 43046721 z. -/
def route126 : Chain :=
  ⟨⟨492514066, 1207959552⟩, 27, [], 27⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 492514066 1207959552 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 26857 (mod 65536): B = 495039250 (mod 1207959552), clock 27, endpoint 52923503 + 129140163 z. -/
def route127 : Chain :=
  ⟨⟨495039250, 1207959552⟩, 27, [], 27⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 495039250 1207959552 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 27129 (mod 65536): B = 500052754 (mod 1207959552), clock 27, endpoint 160378454 + 387420489 z. -/
def route128 : Chain :=
  ⟨⟨500052754, 1207959552⟩, 27, [], 27⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 500052754 1207959552 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 27169 (mod 65536): B = 500790034 (mod 1207959552), clock 27, endpoint 160614920 + 387420489 z. -/
def route129 : Chain :=
  ⟨⟨500790034, 1207959552⟩, 27, [], 27⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 500790034 1207959552 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 27302 (mod 65536): B = 503241490 (mod 1207959552), clock 27, endpoint 17933462 + 43046721 z. -/
def route130 : Chain :=
  ⟨⟨503241490, 1207959552⟩, 27, [], 27⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 503241490 1207959552 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 27436 (mod 65536): B = 505711378 (mod 1207959552), clock 27, endpoint 6007160 + 14348907 z. -/
def route131 : Chain :=
  ⟨⟨505711378, 1207959552⟩, 27, [], 27⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 505711378 1207959552 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 27537 (mod 65536): B = 507573010 (mod 1207959552), clock 27, endpoint 54263459 + 129140163 z. -/
def route132 : Chain :=
  ⟨⟨507573010, 1207959552⟩, 27, [], 27⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 507573010 1207959552 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 27560 (mod 65536): B = 507996946 (mod 1207959552), clock 27, endpoint 54308780 + 129140163 z. -/
def route133 : Chain :=
  ⟨⟨507996946, 1207959552⟩, 27, [], 27⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 507996946 1207959552 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 27668 (mod 65536): B = 509987602 (mod 1207959552), clock 27, endpoint 6057956 + 14348907 z. -/
def route134 : Chain :=
  ⟨⟨509987602, 1207959552⟩, 27, [], 27⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 509987602 1207959552 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 27830 (mod 65536): B = 512973586 (mod 1207959552), clock 27, endpoint 6093425 + 14348907 z. -/
def route135 : Chain :=
  ⟨⟨512973586, 1207959552⟩, 27, [], 27⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 512973586 1207959552 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 28360 (mod 65536): B = 522742546 (mod 1207959552), clock 27, endpoint 18628400 + 43046721 z. -/
def route136 : Chain :=
  ⟨⟨522742546, 1207959552⟩, 27, [], 27⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 522742546 1207959552 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 28497 (mod 65536): B = 525267730 (mod 1207959552), clock 27, endpoint 56155160 + 129140163 z. -/
def route137 : Chain :=
  ⟨⟨525267730, 1207959552⟩, 27, [], 27⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 525267730 1207959552 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 28924 (mod 65536): B = 533138194 (mod 1207959552), clock 27, endpoint 18998858 + 43046721 z. -/
def route138 : Chain :=
  ⟨⟨533138194, 1207959552⟩, 27, [], 27⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 533138194 1207959552 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 29545 (mod 65536): B = 544584466 (mod 1207959552), clock 27, endpoint 19406756 + 43046721 z. -/
def route139 : Chain :=
  ⟨⟨544584466, 1207959552⟩, 27, [], 27⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 544584466 1207959552 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 29592 (mod 65536): B = 545450770 (mod 1207959552), clock 27, endpoint 6479210 + 14348907 z. -/
def route140 : Chain :=
  ⟨⟨545450770, 1207959552⟩, 27, [], 27⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 545450770 1207959552 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 29941 (mod 65536): B = 551883538 (mod 1207959552), clock 27, endpoint 19666865 + 43046721 z. -/
def route141 : Chain :=
  ⟨⟨551883538, 1207959552⟩, 27, [], 27⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 551883538 1207959552 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 30093 (mod 65536): B = 554685202 (mod 1207959552), clock 27, endpoint 6588902 + 14348907 z. -/
def route142 : Chain :=
  ⟨⟨554685202, 1207959552⟩, 27, [], 27⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 554685202 1207959552 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 30174 (mod 65536): B = 556178194 (mod 1207959552), clock 27, endpoint 19819910 + 43046721 z. -/
def route143 : Chain :=
  ⟨⟨556178194, 1207959552⟩, 27, [], 27⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 556178194 1207959552 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 30348 (mod 65536): B = 559385362 (mod 1207959552), clock 27, endpoint 19934201 + 43046721 z. -/
def route144 : Chain :=
  ⟨⟨559385362, 1207959552⟩, 27, [], 27⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 559385362 1207959552 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 30393 (mod 65536): B = 560214802 (mod 1207959552), clock 27, endpoint 19963757 + 43046721 z. -/
def route145 : Chain :=
  ⟨⟨560214802, 1207959552⟩, 27, [], 27⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 560214802 1207959552 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 30487 (mod 65536): B = 561947410 (mod 1207959552), clock 27, endpoint 6675167 + 14348907 z. -/
def route146 : Chain :=
  ⟨⟨561947410, 1207959552⟩, 27, [], 27⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 561947410 1207959552 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 30513 (mod 65536): B = 562426642 (mod 1207959552), clock 27, endpoint 20042579 + 43046721 z. -/
def route147 : Chain :=
  ⟨⟨562426642, 1207959552⟩, 27, [], 27⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 562426642 1207959552 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 31185 (mod 65536): B = 574812946 (mod 1207959552), clock 27, endpoint 20483975 + 43046721 z. -/
def route148 : Chain :=
  ⟨⟨574812946, 1207959552⟩, 27, [], 27⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 574812946 1207959552 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 31988 (mod 65536): B = 589613842 (mod 1207959552), clock 27, endpoint 21011420 + 43046721 z. -/
def route149 : Chain :=
  ⟨⟨589613842, 1207959552⟩, 27, [], 27⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 589613842 1207959552 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 32015 (mod 65536): B = 590111506 (mod 1207959552), clock 27, endpoint 2336573 + 4782969 z. -/
def route150 : Chain :=
  ⟨⟨590111506, 1207959552⟩, 27, [], 27⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 590111506 1207959552 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 32040 (mod 65536): B = 590572306 (mod 1207959552), clock 27, endpoint 63136721 + 129140163 z. -/
def route151 : Chain :=
  ⟨⟨590572306, 1207959552⟩, 27, [], 27⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 590572306 1207959552 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 32092 (mod 65536): B = 591530770 (mod 1207959552), clock 27, endpoint 21079730 + 43046721 z. -/
def route152 : Chain :=
  ⟨⟨591530770, 1207959552⟩, 27, [], 27⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 591530770 1207959552 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 32380 (mod 65536): B = 596839186 (mod 1207959552), clock 27, endpoint 63806699 + 129140163 z. -/
def route153 : Chain :=
  ⟨⟨596839186, 1207959552⟩, 27, [], 27⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 596839186 1207959552 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 32588 (mod 65536): B = 600673042 (mod 1207959552), clock 27, endpoint 7135175 + 14348907 z. -/
def route154 : Chain :=
  ⟨⟨600673042, 1207959552⟩, 27, [], 27⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 600673042 1207959552 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 32638 (mod 65536): B = 601594642 (mod 1207959552), clock 27, endpoint 2382041 + 4782969 z. -/
def route155 : Chain :=
  ⟨⟨601594642, 1207959552⟩, 27, [], 27⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 601594642 1207959552 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 32681 (mod 65536): B = 602387218 (mod 1207959552), clock 27, endpoint 64399826 + 129140163 z. -/
def route156 : Chain :=
  ⟨⟨602387218, 1207959552⟩, 27, [], 27⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 602387218 1207959552 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 32750 (mod 65536): B = 603659026 (mod 1207959552), clock 27, endpoint 7170644 + 14348907 z. -/
def route157 : Chain :=
  ⟨⟨603659026, 1207959552⟩, 27, [], 27⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 603659026 1207959552 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 33005 (mod 65536): B = 608359186 (mod 1207959552), clock 27, endpoint 21679427 + 43046721 z. -/
def route158 : Chain :=
  ⟨⟨608359186, 1207959552⟩, 27, [], 27⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 608359186 1207959552 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 33380 (mod 65536): B = 615271186 (mod 1207959552), clock 27, endpoint 2436194 + 4782969 z. -/
def route159 : Chain :=
  ⟨⟨615271186, 1207959552⟩, 27, [], 27⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 615271186 1207959552 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 33497 (mod 65536): B = 617427730 (mod 1207959552), clock 27, endpoint 66007772 + 129140163 z. -/
def route160 : Chain :=
  ⟨⟨617427730, 1207959552⟩, 27, [], 27⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 617427730 1207959552 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 33784 (mod 65536): B = 622717714 (mod 1207959552), clock 27, endpoint 199719938 + 387420489 z. -/
def route161 : Chain :=
  ⟨⟨622717714, 1207959552⟩, 27, [], 27⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 622717714 1207959552 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 33813 (mod 65536): B = 623252242 (mod 1207959552), clock 27, endpoint 66630458 + 129140163 z. -/
def route162 : Chain :=
  ⟨⟨623252242, 1207959552⟩, 27, [], 27⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 623252242 1207959552 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 34296 (mod 65536): B = 632154898 (mod 1207959552), clock 27, endpoint 22527407 + 43046721 z. -/
def route163 : Chain :=
  ⟨⟨632154898, 1207959552⟩, 27, [], 27⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 632154898 1207959552 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 34857 (mod 65536): B = 642495250 (mod 1207959552), clock 27, endpoint 206063048 + 387420489 z. -/
def route164 : Chain :=
  ⟨⟨642495250, 1207959552⟩, 27, [], 27⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 642495250 1207959552 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 34956 (mod 65536): B = 644320018 (mod 1207959552), clock 27, endpoint 2551214 + 4782969 z. -/
def route165 : Chain :=
  ⟨⟨644320018, 1207959552⟩, 27, [], 27⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 644320018 1207959552 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 35137 (mod 65536): B = 647656210 (mod 1207959552), clock 27, endpoint 69239429 + 129140163 z. -/
def route166 : Chain :=
  ⟨⟨647656210, 1207959552⟩, 27, [], 27⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 647656210 1207959552 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 35268 (mod 65536): B = 650070802 (mod 1207959552), clock 27, endpoint 23165858 + 43046721 z. -/
def route167 : Chain :=
  ⟨⟨650070802, 1207959552⟩, 27, [], 27⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 650070802 1207959552 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 35350 (mod 65536): B = 651582226 (mod 1207959552), clock 27, endpoint 2579969 + 4782969 z. -/
def route168 : Chain :=
  ⟨⟨651582226, 1207959552⟩, 27, [], 27⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 651582226 1207959552 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 35372 (mod 65536): B = 651987730 (mod 1207959552), clock 27, endpoint 23234168 + 43046721 z. -/
def route169 : Chain :=
  ⟨⟨651987730, 1207959552⟩, 27, [], 27⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 651987730 1207959552 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 35407 (mod 65536): B = 652632850 (mod 1207959552), clock 27, endpoint 7752386 + 14348907 z. -/
def route170 : Chain :=
  ⟨⟨652632850, 1207959552⟩, 27, [], 27⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 652632850 1207959552 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 35428 (mod 65536): B = 653019922 (mod 1207959552), clock 27, endpoint 7756985 + 14348907 z. -/
def route171 : Chain :=
  ⟨⟨653019922, 1207959552⟩, 27, [], 27⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 653019922 1207959552 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 35848 (mod 65536): B = 660761362 (mod 1207959552), clock 27, endpoint 70640471 + 129140163 z. -/
def route172 : Chain :=
  ⟨⟨660761362, 1207959552⟩, 27, [], 27⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 660761362 1207959552 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 35937 (mod 65536): B = 662401810 (mod 1207959552), clock 27, endpoint 23605283 + 43046721 z. -/
def route173 : Chain :=
  ⟨⟨662401810, 1207959552⟩, 27, [], 27⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 662401810 1207959552 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 36596 (mod 65536): B = 674548498 (mod 1207959552), clock 27, endpoint 2670905 + 4782969 z. -/
def route174 : Chain :=
  ⟨⟨674548498, 1207959552⟩, 27, [], 27⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 674548498 1207959552 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 36728 (mod 65536): B = 676981522 (mod 1207959552), clock 27, endpoint 24124844 + 43046721 z. -/
def route175 : Chain :=
  ⟨⟨676981522, 1207959552⟩, 27, [], 27⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 676981522 1207959552 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 37432 (mod 65536): B = 689957650 (mod 1207959552), clock 27, endpoint 73761779 + 129140163 z. -/
def route176 : Chain :=
  ⟨⟨689957650, 1207959552⟩, 27, [], 27⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 689957650 1207959552 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 37449 (mod 65536): B = 690270994 (mod 1207959552), clock 27, endpoint 73795277 + 129140163 z. -/
def route177 : Chain :=
  ⟨⟨690270994, 1207959552⟩, 27, [], 27⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 690270994 1207959552 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 37508 (mod 65536): B = 691358482 (mod 1207959552), clock 27, endpoint 8212394 + 14348907 z. -/
def route178 : Chain :=
  ⟨⟨691358482, 1207959552⟩, 27, [], 27⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 691358482 1207959552 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 37544 (mod 65536): B = 692022034 (mod 1207959552), clock 27, endpoint 73982477 + 129140163 z. -/
def route179 : Chain :=
  ⟨⟨692022034, 1207959552⟩, 27, [], 27⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 692022034 1207959552 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 37613 (mod 65536): B = 693293842 (mod 1207959552), clock 27, endpoint 2745128 + 4782969 z. -/
def route180 : Chain :=
  ⟨⟨693293842, 1207959552⟩, 27, [], 27⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 693293842 1207959552 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 37745 (mod 65536): B = 695726866 (mod 1207959552), clock 27, endpoint 24792851 + 43046721 z. -/
def route181 : Chain :=
  ⟨⟨695726866, 1207959552⟩, 27, [], 27⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 695726866 1207959552 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 37951 (mod 65536): B = 699523858 (mod 1207959552), clock 27, endpoint 8309387 + 14348907 z. -/
def route182 : Chain :=
  ⟨⟨699523858, 1207959552⟩, 27, [], 27⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 699523858 1207959552 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 38029 (mod 65536): B = 700961554 (mod 1207959552), clock 27, endpoint 24979394 + 43046721 z. -/
def route183 : Chain :=
  ⟨⟨700961554, 1207959552⟩, 27, [], 27⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 700961554 1207959552 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 38081 (mod 65536): B = 701920018 (mod 1207959552), clock 27, endpoint 225121943 + 387420489 z. -/
def route184 : Chain :=
  ⟨⟨701920018, 1207959552⟩, 27, [], 27⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 701920018 1207959552 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 38480 (mod 65536): B = 709274386 (mod 1207959552), clock 27, endpoint 25275629 + 43046721 z. -/
def route185 : Chain :=
  ⟨⟨709274386, 1207959552⟩, 27, [], 27⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 709274386 1207959552 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 38505 (mod 65536): B = 709735186 (mod 1207959552), clock 27, endpoint 75876149 + 129140163 z. -/
def route186 : Chain :=
  ⟨⟨709735186, 1207959552⟩, 27, [], 27⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 709735186 1207959552 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 38593 (mod 65536): B = 711357202 (mod 1207959552), clock 27, endpoint 25349852 + 43046721 z. -/
def route187 : Chain :=
  ⟨⟨711357202, 1207959552⟩, 27, [], 27⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 711357202 1207959552 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 38800 (mod 65536): B = 715172626 (mod 1207959552), clock 27, endpoint 8495273 + 14348907 z. -/
def route188 : Chain :=
  ⟨⟨715172626, 1207959552⟩, 27, [], 27⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 715172626 1207959552 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 38985 (mod 65536): B = 718582546 (mod 1207959552), clock 27, endpoint 230465999 + 387420489 z. -/
def route189 : Chain :=
  ⟨⟨718582546, 1207959552⟩, 27, [], 27⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 718582546 1207959552 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 39876 (mod 65536): B = 735005458 (mod 1207959552), clock 27, endpoint 2910287 + 4782969 z. -/
def route190 : Chain :=
  ⟨⟨735005458, 1207959552⟩, 27, [], 27⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 735005458 1207959552 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 40145 (mod 65536): B = 739963666 (mod 1207959552), clock 27, endpoint 79107806 + 129140163 z. -/
def route191 : Chain :=
  ⟨⟨739963666, 1207959552⟩, 27, [], 27⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 739963666 1207959552 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 40408 (mod 65536): B = 744811282 (mod 1207959552), clock 27, endpoint 26542019 + 43046721 z. -/
def route192 : Chain :=
  ⟨⟨744811282, 1207959552⟩, 27, [], 27⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 744811282 1207959552 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 40712 (mod 65536): B = 750414610 (mod 1207959552), clock 27, endpoint 80225093 + 129140163 z. -/
def route193 : Chain :=
  ⟨⟨750414610, 1207959552⟩, 27, [], 27⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 750414610 1207959552 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 40881 (mod 65536): B = 753529618 (mod 1207959552), clock 27, endpoint 80558111 + 129140163 z. -/
def route194 : Chain :=
  ⟨⟨753529618, 1207959552⟩, 27, [], 27⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 753529618 1207959552 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 40950 (mod 65536): B = 754801426 (mod 1207959552), clock 27, endpoint 8966009 + 14348907 z. -/
def route195 : Chain :=
  ⟨⟨754801426, 1207959552⟩, 27, [], 27⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 754801426 1207959552 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 41005 (mod 65536): B = 755815186 (mod 1207959552), clock 27, endpoint 8978051 + 14348907 z. -/
def route196 : Chain :=
  ⟨⟨755815186, 1207959552⟩, 27, [], 27⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 755815186 1207959552 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 41182 (mod 65536): B = 759077650 (mod 1207959552), clock 27, endpoint 9016805 + 14348907 z. -/
def route197 : Chain :=
  ⟨⟨759077650, 1207959552⟩, 27, [], 27⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 759077650 1207959552 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 41361 (mod 65536): B = 762376978 (mod 1207959552), clock 27, endpoint 244511885 + 387420489 z. -/
def route198 : Chain :=
  ⟨⟨762376978, 1207959552⟩, 27, [], 27⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 762376978 1207959552 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 41873 (mod 65536): B = 771814162 (mod 1207959552), clock 27, endpoint 27504290 + 43046721 z. -/
def route199 : Chain :=
  ⟨⟨771814162, 1207959552⟩, 27, [], 27⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 771814162 1207959552 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 42222 (mod 65536): B = 778246930 (mod 1207959552), clock 27, endpoint 27733529 + 43046721 z. -/
def route200 : Chain :=
  ⟨⟨778246930, 1207959552⟩, 27, [], 27⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 778246930 1207959552 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 42520 (mod 65536): B = 783739666 (mod 1207959552), clock 27, endpoint 754090175 + 1162261467 z. -/
def route201 : Chain :=
  ⟨⟨783739666, 1207959552⟩, 27, [], 27⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 783739666 1207959552 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 42590 (mod 65536): B = 785029906 (mod 1207959552), clock 27, endpoint 9325082 + 14348907 z. -/
def route202 : Chain :=
  ⟨⟨785029906, 1207959552⟩, 27, [], 27⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 785029906 1207959552 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 42927 (mod 65536): B = 791241490 (mod 1207959552), clock 27, endpoint 3132956 + 4782969 z. -/
def route203 : Chain :=
  ⟨⟨791241490, 1207959552⟩, 27, [], 27⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 791241490 1207959552 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 43088 (mod 65536): B = 794209042 (mod 1207959552), clock 27, endpoint 84907055 + 129140163 z. -/
def route204 : Chain :=
  ⟨⟨794209042, 1207959552⟩, 27, [], 27⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 794209042 1207959552 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 43369 (mod 65536): B = 799388434 (mod 1207959552), clock 27, endpoint 85460771 + 129140163 z. -/
def route205 : Chain :=
  ⟨⟨799388434, 1207959552⟩, 27, [], 27⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 799388434 1207959552 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 43481 (mod 65536): B = 801452818 (mod 1207959552), clock 27, endpoint 85681469 + 129140163 z. -/
def route206 : Chain :=
  ⟨⟨801452818, 1207959552⟩, 27, [], 27⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 801452818 1207959552 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 43537 (mod 65536): B = 802485010 (mod 1207959552), clock 27, endpoint 772126364 + 1162261467 z. -/
def route207 : Chain :=
  ⟨⟨802485010, 1207959552⟩, 27, [], 27⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 802485010 1207959552 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 43724 (mod 65536): B = 805931794 (mod 1207959552), clock 27, endpoint 3191123 + 4782969 z. -/
def route208 : Chain :=
  ⟨⟨805931794, 1207959552⟩, 27, [], 27⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 805931794 1207959552 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 44589 (mod 65536): B = 821875474 (mod 1207959552), clock 27, endpoint 29288270 + 43046721 z. -/
def route209 : Chain :=
  ⟨⟨821875474, 1207959552⟩, 27, [], 27⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 821875474 1207959552 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 44705 (mod 65536): B = 824013586 (mod 1207959552), clock 27, endpoint 29364464 + 43046721 z. -/
def route210 : Chain :=
  ⟨⟨824013586, 1207959552⟩, 27, [], 27⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 824013586 1207959552 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 44728 (mod 65536): B = 824437522 (mod 1207959552), clock 27, endpoint 88138712 + 129140163 z. -/
def route211 : Chain :=
  ⟨⟨824437522, 1207959552⟩, 27, [], 27⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 824437522 1207959552 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 44896 (mod 65536): B = 827534098 (mod 1207959552), clock 27, endpoint 88469759 + 129140163 z. -/
def route212 : Chain :=
  ⟨⟨827534098, 1207959552⟩, 27, [], 27⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 827534098 1207959552 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 45009 (mod 65536): B = 829616914 (mod 1207959552), clock 27, endpoint 88692428 + 129140163 z. -/
def route213 : Chain :=
  ⟨⟨829616914, 1207959552⟩, 27, [], 27⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 829616914 1207959552 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 45108 (mod 65536): B = 831441682 (mod 1207959552), clock 27, endpoint 29629172 + 43046721 z. -/
def route214 : Chain :=
  ⟨⟨831441682, 1207959552⟩, 27, [], 27⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 831441682 1207959552 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 45121 (mod 65536): B = 831681298 (mod 1207959552), clock 27, endpoint 88913126 + 129140163 z. -/
def route215 : Chain :=
  ⟨⟨831681298, 1207959552⟩, 27, [], 27⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 831681298 1207959552 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 45328 (mod 65536): B = 835496722 (mod 1207959552), clock 27, endpoint 29773676 + 43046721 z. -/
def route216 : Chain :=
  ⟨⟨835496722, 1207959552⟩, 27, [], 27⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 835496722 1207959552 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 45476 (mod 65536): B = 838224658 (mod 1207959552), clock 27, endpoint 9956963 + 14348907 z. -/
def route217 : Chain :=
  ⟨⟨838224658, 1207959552⟩, 27, [], 27⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 838224658 1207959552 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 45566 (mod 65536): B = 839883538 (mod 1207959552), clock 27, endpoint 29930006 + 43046721 z. -/
def route218 : Chain :=
  ⟨⟨839883538, 1207959552⟩, 27, [], 27⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 839883538 1207959552 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 45708 (mod 65536): B = 842500882 (mod 1207959552), clock 27, endpoint 10007759 + 14348907 z. -/
def route219 : Chain :=
  ⟨⟨842500882, 1207959552⟩, 27, [], 27⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 842500882 1207959552 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 45745 (mod 65536): B = 843182866 (mod 1207959552), clock 27, endpoint 90142733 + 129140163 z. -/
def route220 : Chain :=
  ⟨⟨843182866, 1207959552⟩, 27, [], 27⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 843182866 1207959552 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 46264 (mod 65536): B = 852749074 (mod 1207959552), clock 27, endpoint 10129493 + 14348907 z. -/
def route221 : Chain :=
  ⟨⟨852749074, 1207959552⟩, 27, [], 27⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 852749074 1207959552 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 46396 (mod 65536): B = 855182098 (mod 1207959552), clock 27, endpoint 30475181 + 43046721 z. -/
def route222 : Chain :=
  ⟨⟨855182098, 1207959552⟩, 27, [], 27⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 855182098 1207959552 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 46684 (mod 65536): B = 860490514 (mod 1207959552), clock 27, endpoint 30664352 + 43046721 z. -/
def route223 : Chain :=
  ⟨⟨860490514, 1207959552⟩, 27, [], 27⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 860490514 1207959552 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 46830 (mod 65536): B = 863181586 (mod 1207959552), clock 27, endpoint 3417806 + 4782969 z. -/
def route224 : Chain :=
  ⟨⟨863181586, 1207959552⟩, 27, [], 27⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 863181586 1207959552 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 47348 (mod 65536): B = 872729362 (mod 1207959552), clock 27, endpoint 10366832 + 14348907 z. -/
def route225 : Chain :=
  ⟨⟨872729362, 1207959552⟩, 27, [], 27⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 872729362 1207959552 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 47742 (mod 65536): B = 879991570 (mod 1207959552), clock 27, endpoint 10453097 + 14348907 z. -/
def route226 : Chain :=
  ⟨⟨879991570, 1207959552⟩, 27, [], 27⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 879991570 1207959552 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 47881 (mod 65536): B = 882553618 (mod 1207959552), clock 27, endpoint 283055303 + 387420489 z. -/
def route227 : Chain :=
  ⟨⟨882553618, 1207959552⟩, 27, [], 27⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 882553618 1207959552 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 48149 (mod 65536): B = 887493394 (mod 1207959552), clock 27, endpoint 31626623 + 43046721 z. -/
def route228 : Chain :=
  ⟨⟨887493394, 1207959552⟩, 27, [], 27⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 887493394 1207959552 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 48208 (mod 65536): B = 888580882 (mod 1207959552), clock 27, endpoint 31665377 + 43046721 z. -/
def route229 : Chain :=
  ⟨⟨888580882, 1207959552⟩, 27, [], 27⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 888580882 1207959552 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 48365 (mod 65536): B = 891474706 (mod 1207959552), clock 27, endpoint 10589501 + 14348907 z. -/
def route230 : Chain :=
  ⟨⟨891474706, 1207959552⟩, 27, [], 27⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 891474706 1207959552 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 48527 (mod 65536): B = 894460690 (mod 1207959552), clock 27, endpoint 10624970 + 14348907 z. -/
def route231 : Chain :=
  ⟨⟨894460690, 1207959552⟩, 27, [], 27⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 894460690 1207959552 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 48582 (mod 65536): B = 895474450 (mod 1207959552), clock 27, endpoint 10637012 + 14348907 z. -/
def route232 : Chain :=
  ⟨⟨895474450, 1207959552⟩, 27, [], 27⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 895474450 1207959552 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 48644 (mod 65536): B = 896617234 (mod 1207959552), clock 27, endpoint 3550196 + 4782969 z. -/
def route233 : Chain :=
  ⟨⟨896617234, 1207959552⟩, 27, [], 27⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 896617234 1207959552 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 48695 (mod 65536): B = 897557266 (mod 1207959552), clock 27, endpoint 10661753 + 14348907 z. -/
def route234 : Chain :=
  ⟨⟨897557266, 1207959552⟩, 27, [], 27⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 897557266 1207959552 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 48866 (mod 65536): B = 900709138 (mod 1207959552), clock 27, endpoint 10699193 + 14348907 z. -/
def route235 : Chain :=
  ⟨⟨900709138, 1207959552⟩, 27, [], 27⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 900709138 1207959552 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 49273 (mod 65536): B = 908210962 (mod 1207959552), clock 27, endpoint 97094735 + 129140163 z. -/
def route236 : Chain :=
  ⟨⟨908210962, 1207959552⟩, 27, [], 27⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 908210962 1207959552 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 49716 (mod 65536): B = 916376338 (mod 1207959552), clock 27, endpoint 3628433 + 4782969 z. -/
def route237 : Chain :=
  ⟨⟨916376338, 1207959552⟩, 27, [], 27⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 916376338 1207959552 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 49785 (mod 65536): B = 917648146 (mod 1207959552), clock 27, endpoint 294310928 + 387420489 z. -/
def route238 : Chain :=
  ⟨⟨917648146, 1207959552⟩, 27, [], 27⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 917648146 1207959552 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 49848 (mod 65536): B = 918809362 (mod 1207959552), clock 27, endpoint 32742596 + 43046721 z. -/
def route239 : Chain :=
  ⟨⟨918809362, 1207959552⟩, 27, [], 27⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 918809362 1207959552 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 49964 (mod 65536): B = 920947474 (mod 1207959552), clock 27, endpoint 32818790 + 43046721 z. -/
def route240 : Chain :=
  ⟨⟨920947474, 1207959552⟩, 27, [], 27⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 920947474 1207959552 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 50060 (mod 65536): B = 922716946 (mod 1207959552), clock 27, endpoint 10960616 + 14348907 z. -/
def route241 : Chain :=
  ⟨⟨922716946, 1207959552⟩, 27, [], 27⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 922716946 1207959552 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 50110 (mod 65536): B = 923638546 (mod 1207959552), clock 27, endpoint 3657188 + 4782969 z. -/
def route242 : Chain :=
  ⟨⟨923638546, 1207959552⟩, 27, [], 27⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 923638546 1207959552 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 50174 (mod 65536): B = 924818194 (mod 1207959552), clock 27, endpoint 3661859 + 4782969 z. -/
def route243 : Chain :=
  ⟨⟨924818194, 1207959552⟩, 27, [], 27⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 924818194 1207959552 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 50628 (mod 65536): B = 933186322 (mod 1207959552), clock 27, endpoint 11084978 + 14348907 z. -/
def route244 : Chain :=
  ⟨⟨933186322, 1207959552⟩, 27, [], 27⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 933186322 1207959552 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 51288 (mod 65536): B = 945351442 (mod 1207959552), clock 27, endpoint 101065340 + 129140163 z. -/
def route245 : Chain :=
  ⟨⟨945351442, 1207959552⟩, 27, [], 27⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 945351442 1207959552 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 51700 (mod 65536): B = 952945426 (mod 1207959552), clock 27, endpoint 11319689 + 14348907 z. -/
def route246 : Chain :=
  ⟨⟨952945426, 1207959552⟩, 27, [], 27⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 952945426 1207959552 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 51768 (mod 65536): B = 954198802 (mod 1207959552), clock 27, endpoint 34003730 + 43046721 z. -/
def route247 : Chain :=
  ⟨⟨954198802, 1207959552⟩, 27, [], 27⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 954198802 1207959552 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 51944 (mod 65536): B = 957442834 (mod 1207959552), clock 27, endpoint 102358001 + 129140163 z. -/
def route248 : Chain :=
  ⟨⟨957442834, 1207959552⟩, 27, [], 27⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 957442834 1207959552 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 52144 (mod 65536): B = 961129234 (mod 1207959552), clock 27, endpoint 3805634 + 4782969 z. -/
def route249 : Chain :=
  ⟨⟨961129234, 1207959552⟩, 27, [], 27⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 961129234 1207959552 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 52166 (mod 65536): B = 961534738 (mod 1207959552), clock 27, endpoint 34265153 + 43046721 z. -/
def route250 : Chain :=
  ⟨⟨961534738, 1207959552⟩, 27, [], 27⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 961534738 1207959552 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 52220 (mod 65536): B = 962530066 (mod 1207959552), clock 27, endpoint 34300622 + 43046721 z. -/
def route251 : Chain :=
  ⟨⟨962530066, 1207959552⟩, 27, [], 27⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 962530066 1207959552 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 52222 (mod 65536): B = 962566930 (mod 1207959552), clock 27, endpoint 11433980 + 14348907 z. -/
def route252 : Chain :=
  ⟨⟨962566930, 1207959552⟩, 27, [], 27⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 962566930 1207959552 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 52621 (mod 65536): B = 969921298 (mod 1207959552), clock 27, endpoint 34564016 + 43046721 z. -/
def route253 : Chain :=
  ⟨⟨969921298, 1207959552⟩, 27, [], 27⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 969921298 1207959552 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 52717 (mod 65536): B = 971690770 (mod 1207959552), clock 27, endpoint 11542358 + 14348907 z. -/
def route254 : Chain :=
  ⟨⟨971690770, 1207959552⟩, 27, [], 27⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 971690770 1207959552 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 52824 (mod 65536): B = 973662994 (mod 1207959552), clock 27, endpoint 11565785 + 14348907 z. -/
def route255 : Chain :=
  ⟨⟨973662994, 1207959552⟩, 27, [], 27⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 973662994 1207959552 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 53011 (mod 65536): B = 977109778 (mod 1207959552), clock 27, endpoint 34820183 + 43046721 z. -/
def route256 : Chain :=
  ⟨⟨977109778, 1207959552⟩, 27, [], 27⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 977109778 1207959552 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 53108 (mod 65536): B = 978897682 (mod 1207959552), clock 27, endpoint 11627966 + 14348907 z. -/
def route257 : Chain :=
  ⟨⟨978897682, 1207959552⟩, 27, [], 27⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 978897682 1207959552 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 53180 (mod 65536): B = 980224786 (mod 1207959552), clock 27, endpoint 314380703 + 387420489 z. -/
def route258 : Chain :=
  ⟨⟨980224786, 1207959552⟩, 27, [], 27⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 980224786 1207959552 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 53433 (mod 65536): B = 984888082 (mod 1207959552), clock 27, endpoint 105292109 + 129140163 z. -/
def route259 : Chain :=
  ⟨⟨984888082, 1207959552⟩, 27, [], 27⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 984888082 1207959552 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 53545 (mod 65536): B = 986952466 (mod 1207959552), clock 27, endpoint 949615265 + 1162261467 z. -/
def route260 : Chain :=
  ⟨⟨986952466, 1207959552⟩, 27, [], 27⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 986952466 1207959552 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 53991 (mod 65536): B = 995173138 (mod 1207959552), clock 27, endpoint 35463887 + 43046721 z. -/
def route261 : Chain :=
  ⟨⟨995173138, 1207959552⟩, 27, [], 27⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 995173138 1207959552 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 54149 (mod 65536): B = 998085394 (mod 1207959552), clock 27, endpoint 106703003 + 129140163 z. -/
def route262 : Chain :=
  ⟨⟨998085394, 1207959552⟩, 27, [], 27⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 998085394 1207959552 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 54312 (mod 65536): B = 1001089810 (mod 1207959552), clock 27, endpoint 35674733 + 43046721 z. -/
def route263 : Chain :=
  ⟨⟨1001089810, 1207959552⟩, 27, [], 27⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1001089810 1207959552 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 54536 (mod 65536): B = 1005218578 (mod 1207959552), clock 27, endpoint 322396787 + 387420489 z. -/
def route264 : Chain :=
  ⟨⟨1005218578, 1207959552⟩, 27, [], 27⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1005218578 1207959552 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 54980 (mod 65536): B = 1013402386 (mod 1207959552), clock 27, endpoint 12037835 + 14348907 z. -/
def route265 : Chain :=
  ⟨⟨1013402386, 1207959552⟩, 27, [], 27⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1013402386 1207959552 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 55048 (mod 65536): B = 1014655762 (mod 1207959552), clock 27, endpoint 36158168 + 43046721 z. -/
def route266 : Chain :=
  ⟨⟨1014655762, 1207959552⟩, 27, [], 27⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1014655762 1207959552 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 55585 (mod 65536): B = 1024553746 (mod 1207959552), clock 27, endpoint 109532675 + 129140163 z. -/
def route267 : Chain :=
  ⟨⟨1024553746, 1207959552⟩, 27, [], 27⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1024553746 1207959552 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 56121 (mod 65536): B = 1034433298 (mod 1207959552), clock 27, endpoint 36862958 + 43046721 z. -/
def route268 : Chain :=
  ⟨⟨1034433298, 1207959552⟩, 27, [], 27⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1034433298 1207959552 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 56124 (mod 65536): B = 1034488594 (mod 1207959552), clock 27, endpoint 36864929 + 43046721 z. -/
def route269 : Chain :=
  ⟨⟨1034488594, 1207959552⟩, 27, [], 27⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1034488594 1207959552 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 56272 (mod 65536): B = 1037216530 (mod 1207959552), clock 27, endpoint 12320714 + 14348907 z. -/
def route270 : Chain :=
  ⟨⟨1037216530, 1207959552⟩, 27, [], 27⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1037216530 1207959552 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 56336 (mod 65536): B = 1038396178 (mod 1207959552), clock 27, endpoint 12334727 + 14348907 z. -/
def route271 : Chain :=
  ⟨⟨1038396178, 1207959552⟩, 27, [], 27⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1038396178 1207959552 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 56348 (mod 65536): B = 1038617362 (mod 1207959552), clock 27, endpoint 37012061 + 43046721 z. -/
def route272 : Chain :=
  ⟨⟨1038617362, 1207959552⟩, 27, [], 27⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1038617362 1207959552 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 56408 (mod 65536): B = 1039723282 (mod 1207959552), clock 27, endpoint 37051472 + 43046721 z. -/
def route273 : Chain :=
  ⟨⟨1039723282, 1207959552⟩, 27, [], 27⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1039723282 1207959552 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 56492 (mod 65536): B = 1041271570 (mod 1207959552), clock 27, endpoint 111319940 + 129140163 z. -/
def route274 : Chain :=
  ⟨⟨1041271570, 1207959552⟩, 27, [], 27⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1041271570 1207959552 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 56611 (mod 65536): B = 1043464978 (mod 1207959552), clock 27, endpoint 12394937 + 14348907 z. -/
def route275 : Chain :=
  ⟨⟨1043464978, 1207959552⟩, 27, [], 27⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1043464978 1207959552 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 57014 (mod 65536): B = 1050893074 (mod 1207959552), clock 27, endpoint 12483173 + 14348907 z. -/
def route276 : Chain :=
  ⟨⟨1050893074, 1207959552⟩, 27, [], 27⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1050893074 1207959552 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 57121 (mod 65536): B = 1052865298 (mod 1207959552), clock 27, endpoint 12506600 + 14348907 z. -/
def route277 : Chain :=
  ⟨⟨1052865298, 1207959552⟩, 27, [], 27⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1052865298 1207959552 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 57124 (mod 65536): B = 1052920594 (mod 1207959552), clock 27, endpoint 12507257 + 14348907 z. -/
def route278 : Chain :=
  ⟨⟨1052920594, 1207959552⟩, 27, [], 27⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1052920594 1207959552 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 57188 (mod 65536): B = 1054100242 (mod 1207959552), clock 27, endpoint 12521270 + 14348907 z. -/
def route279 : Chain :=
  ⟨⟨1054100242, 1207959552⟩, 27, [], 27⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1054100242 1207959552 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 57271 (mod 65536): B = 1055630098 (mod 1207959552), clock 27, endpoint 37618325 + 43046721 z. -/
def route280 : Chain :=
  ⟨⟨1055630098, 1207959552⟩, 27, [], 27⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1055630098 1207959552 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 57480 (mod 65536): B = 1059482386 (mod 1207959552), clock 27, endpoint 37755605 + 43046721 z. -/
def route281 : Chain :=
  ⟨⟨1059482386, 1207959552⟩, 27, [], 27⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1059482386 1207959552 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 57582 (mod 65536): B = 1061362450 (mod 1207959552), clock 27, endpoint 12607535 + 14348907 z. -/
def route282 : Chain :=
  ⟨⟨1061362450, 1207959552⟩, 27, [], 27⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1061362450 1207959552 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 57592 (mod 65536): B = 1061546770 (mod 1207959552), clock 27, endpoint 37829171 + 43046721 z. -/
def route283 : Chain :=
  ⟨⟨1061546770, 1207959552⟩, 27, [], 27⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1061546770 1207959552 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 57705 (mod 65536): B = 1063629586 (mod 1207959552), clock 27, endpoint 37903394 + 43046721 z. -/
def route284 : Chain :=
  ⟨⟨1063629586, 1207959552⟩, 27, [], 27⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1063629586 1207959552 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 57744 (mod 65536): B = 1064348434 (mod 1207959552), clock 27, endpoint 12643004 + 14348907 z. -/
def route285 : Chain :=
  ⟨⟨1064348434, 1207959552⟩, 27, [], 27⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1064348434 1207959552 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 58028 (mod 65536): B = 1069583122 (mod 1207959552), clock 27, endpoint 12705185 + 14348907 z. -/
def route286 : Chain :=
  ⟨⟨1069583122, 1207959552⟩, 27, [], 27⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1069583122 1207959552 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 58184 (mod 65536): B = 1072458514 (mod 1207959552), clock 27, endpoint 114654062 + 129140163 z. -/
def route287 : Chain :=
  ⟨⟨1072458514, 1207959552⟩, 27, [], 27⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1072458514 1207959552 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 58854 (mod 65536): B = 1084807954 (mod 1207959552), clock 27, endpoint 38658104 + 43046721 z. -/
def route288 : Chain :=
  ⟨⟨1084807954, 1207959552⟩, 27, [], 27⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1084807954 1207959552 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 59232 (mod 65536): B = 1091775250 (mod 1207959552), clock 27, endpoint 38906390 + 43046721 z. -/
def route289 : Chain :=
  ⟨⟨1091775250, 1207959552⟩, 27, [], 27⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1091775250 1207959552 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 59257 (mod 65536): B = 1092236050 (mod 1207959552), clock 27, endpoint 116768432 + 129140163 z. -/
def route290 : Chain :=
  ⟨⟨1092236050, 1207959552⟩, 27, [], 27⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1092236050 1207959552 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 59345 (mod 65536): B = 1093858066 (mod 1207959552), clock 27, endpoint 38980613 + 43046721 z. -/
def route291 : Chain :=
  ⟨⟨1093858066, 1207959552⟩, 27, [], 27⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1093858066 1207959552 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 59534 (mod 65536): B = 1097341714 (mod 1207959552), clock 27, endpoint 39104756 + 43046721 z. -/
def route292 : Chain :=
  ⟨⟨1097341714, 1207959552⟩, 27, [], 27⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1097341714 1207959552 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 59628 (mod 65536): B = 1099074322 (mod 1207959552), clock 27, endpoint 39166499 + 43046721 z. -/
def route293 : Chain :=
  ⟨⟨1099074322, 1207959552⟩, 27, [], 27⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1099074322 1207959552 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 59797 (mod 65536): B = 1102189330 (mod 1207959552), clock 27, endpoint 39277505 + 43046721 z. -/
def route294 : Chain :=
  ⟨⟨1102189330, 1207959552⟩, 27, [], 27⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1102189330 1207959552 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 60081 (mod 65536): B = 1107424018 (mod 1207959552), clock 27, endpoint 39464048 + 43046721 z. -/
def route295 : Chain :=
  ⟨⟨1107424018, 1207959552⟩, 27, [], 27⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1107424018 1207959552 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 60468 (mod 65536): B = 1114557202 (mod 1207959552), clock 27, endpoint 13239416 + 14348907 z. -/
def route296 : Chain :=
  ⟨⟨1114557202, 1207959552⟩, 27, [], 27⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1114557202 1207959552 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 60681 (mod 65536): B = 1118483218 (mod 1207959552), clock 27, endpoint 358723367 + 387420489 z. -/
def route297 : Chain :=
  ⟨⟨1118483218, 1207959552⟩, 27, [], 27⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1118483218 1207959552 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 60705 (mod 65536): B = 1118925586 (mod 1207959552), clock 27, endpoint 39873917 + 43046721 z. -/
def route298 : Chain :=
  ⟨⟨1118925586, 1207959552⟩, 27, [], 27⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1118925586 1207959552 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 61425 (mod 65536): B = 1132196626 (mod 1207959552), clock 27, endpoint 121040525 + 129140163 z. -/
def route299 : Chain :=
  ⟨⟨1132196626, 1207959552⟩, 27, [], 27⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1132196626 1207959552 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 61481 (mod 65536): B = 1133228818 (mod 1207959552), clock 27, endpoint 121150874 + 129140163 z. -/
def route300 : Chain :=
  ⟨⟨1133228818, 1207959552⟩, 27, [], 27⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1133228818 1207959552 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 61889 (mod 65536): B = 1140749074 (mod 1207959552), clock 27, endpoint 40651616 + 43046721 z. -/
def route301 : Chain :=
  ⟨⟨1140749074, 1207959552⟩, 27, [], 27⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1140749074 1207959552 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 61934 (mod 65536): B = 1141578514 (mod 1207959552), clock 27, endpoint 13560392 + 14348907 z. -/
def route302 : Chain :=
  ⟨⟨1141578514, 1207959552⟩, 27, [], 27⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1141578514 1207959552 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 61948 (mod 65536): B = 1141836562 (mod 1207959552), clock 27, endpoint 40690370 + 43046721 z. -/
def route303 : Chain :=
  ⟨⟨1141836562, 1207959552⟩, 27, [], 27⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1141836562 1207959552 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 62285 (mod 65536): B = 1148048146 (mod 1207959552), clock 27, endpoint 40911725 + 43046721 z. -/
def route304 : Chain :=
  ⟨⟨1148048146, 1207959552⟩, 27, [], 27⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1148048146 1207959552 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 62537 (mod 65536): B = 1152693010 (mod 1207959552), clock 27, endpoint 123231746 + 129140163 z. -/
def route305 : Chain :=
  ⟨⟨1152693010, 1207959552⟩, 27, [], 27⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1152693010 1207959552 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 62688 (mod 65536): B = 1155476242 (mod 1207959552), clock 27, endpoint 123529295 + 129140163 z. -/
def route306 : Chain :=
  ⟨⟨1155476242, 1207959552⟩, 27, [], 27⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1155476242 1207959552 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 62739 (mod 65536): B = 1156416274 (mod 1207959552), clock 27, endpoint 41209931 + 43046721 z. -/
def route307 : Chain :=
  ⟨⟨1156416274, 1207959552⟩, 27, [], 27⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1156416274 1207959552 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 63052 (mod 65536): B = 1162185490 (mod 1207959552), clock 27, endpoint 124246568 + 129140163 z. -/
def route308 : Chain :=
  ⟨⟨1162185490, 1207959552⟩, 27, [], 27⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1162185490 1207959552 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 63177 (mod 65536): B = 1164489490 (mod 1207959552), clock 27, endpoint 124492880 + 129140163 z. -/
def route309 : Chain :=
  ⟨⟨1164489490, 1207959552⟩, 27, [], 27⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1164489490 1207959552 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 63342 (mod 65536): B = 1167530770 (mod 1207959552), clock 27, endpoint 13868669 + 14348907 z. -/
def route310 : Chain :=
  ⟨⟨1167530770, 1207959552⟩, 27, [], 27⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1167530770 1207959552 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 63416 (mod 65536): B = 1168894738 (mod 1207959552), clock 27, endpoint 41654612 + 43046721 z. -/
def route311 : Chain :=
  ⟨⟨1168894738, 1207959552⟩, 27, [], 27⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1168894738 1207959552 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 64472 (mod 65536): B = 1188358930 (mod 1207959552), clock 27, endpoint 14116079 + 14348907 z. -/
def route312 : Chain :=
  ⟨⟨1188358930, 1207959552⟩, 27, [], 27⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1188358930 1207959552 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 64588 (mod 65536): B = 1190497042 (mod 1207959552), clock 27, endpoint 14141477 + 14348907 z. -/
def route313 : Chain :=
  ⟨⟨1190497042, 1207959552⟩, 27, [], 27⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1190497042 1207959552 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 64591 (mod 65536): B = 1190552338 (mod 1207959552), clock 27, endpoint 14142134 + 14348907 z. -/
def route314 : Chain :=
  ⟨⟨1190552338, 1207959552⟩, 27, [], 27⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1190552338 1207959552 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 65480 (mod 65536): B = 1206938386 (mod 1207959552), clock 27, endpoint 129030995 + 129140163 z. -/
def route315 : Chain :=
  ⟨⟨1206938386, 1207959552⟩, 27, [], 27⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1206938386 1207959552 :=
  path (face J) hinv route315 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow5Depth16
