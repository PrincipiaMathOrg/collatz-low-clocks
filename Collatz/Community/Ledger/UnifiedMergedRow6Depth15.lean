import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,6) depth 15: 297 merged classes

Row (2,6) is `B = 1810 + 36864 n` (mali's V J map n-70e7a5cbda).
Depth <= 14 merged classes were formalized separately; these are the
minimal equal-clock merged classes at depth 15, none of them a subclass
of mali's largest paid row-6 class `n = 106 (mod 128)`:
n = 286, 341, 494, 736, 764, 948, 1125, 1145, 1161, 1264, 1716, 1789, 1874, 1926, 1942, 2119, 2320, 2369, 2557, 2628, 2688, 2741, 2756, 2840, 2873, 2897, 2982, 3137, 3167, 3368, 3415, 3508, 3561, 3576, 3957, 3960, 4213, 4235, 4413, 4461, 4468, 4527, 4701, 4780, 4854, 5003, 5206, 5345, 5600, 5726, 5768, 5852, 5865, 6073, 6108, 6360, 6494, 6629, 6673, 6756, 6765, 6786, 6856, 6927, 7147, 7336, 7366, 7576, 7832, 7967, 8134, 8146, 8286, 8313, 8341, 8496, 8680, 8735, 8878, 9013, 9161, 9202, 9253, 9428, 9451, 9833, 9926, 9984, 9994, 10021, 10248, 10417, 10455, 10546, 10629, 10710, 10814, 10945, 11153, 11407, 11414, 11463, 11537, 11586, 11732, 11790, 11903, 11960, 12073, 12318, 12354, 12428, 12477, 12604, 12632, 12680, 12708, 12765, 12946, 12948, 13196, 13204, 13345, 13600, 13615, 13642, 13673, 13768, 13839, 13937, 13958, 14024, 14410, 14433, 14462, 14562, 14583, 14694, 14913, 15026, 15140, 15153, 15230, 15382, 15408, 15409, 15431, 15664, 15723, 15733, 15959, 16007, 16053, 16202, 16257, 16418, 16496, 16654, 16779, 16868, 16873, 17022, 17162, 17458, 17825, 17982, 18123, 18343, 18583, 18871, 19111, 19279, 19351, 19352, 19446, 19537, 19672, 19848, 20068, 20181, 20209, 20229, 20257, 20292, 20347, 20398, 20412, 20511, 20518, 20523, 20581, 20668, 20880, 20922, 21007, 21255, 21345, 21557, 21601, 21648, 21742, 21790, 21855, 22308, 22603, 22620, 22678, 22830, 22980, 22986, 23156, 23340, 23423, 23430, 23440, 23559, 23650, 23800, 23806, 23941, 24108, 24130, 24286, 24365, 24460, 24469, 24517, 24626, 24724, 25035, 25044, 25148, 25161, 25176, 25474, 25529, 25900, 25926, 25942, 26335, 26710, 26853, 26919, 26929, 27127, 27249, 27268, 27425, 27450, 27472, 27560, 27850, 28088, 28201, 28245, 28270, 28328, 28670, 28767, 29065, 29286, 29426, 29581, 29600, 29742, 29911, 29932, 29954, 29964, 29998, 30068, 30194, 30224, 30536, 30562, 30818, 30887, 31377, 31481, 31488, 31565, 31650, 31708, 31864, 31981, 31989, 32176, 32188, 32203, 32231, 32338, 32386, 32442, 32644, 32684, 32725, 32753 (mod 32768).
Arms `B` and `9B-1` meet at equal clock 27, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 297/32768 of row parameter,
pairwise disjoint, disjoint from depth <= 14 classes and from the
largest paid class. Ternary overlap not computed, no net coverage
claimed. Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow6Depth15
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 286 (mod 32768): B = 10544914 (mod 1207959552), clock 27, endpoint 375779 + 43046721 z. -/
def route0 : Chain :=
  ⟨⟨10544914, 1207959552⟩, 27, [], 27⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10544914 1207959552 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 341 (mod 32768): B = 12572434 (mod 1207959552), clock 27, endpoint 448031 + 43046721 z. -/
def route1 : Chain :=
  ⟨⟨12572434, 1207959552⟩, 27, [], 27⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12572434 1207959552 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 494 (mod 32768): B = 18212626 (mod 1207959552), clock 27, endpoint 1947071 + 129140163 z. -/
def route2 : Chain :=
  ⟨⟨18212626, 1207959552⟩, 27, [], 27⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18212626 1207959552 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 736 (mod 32768): B = 27133714 (mod 1207959552), clock 27, endpoint 966935 + 43046721 z. -/
def route3 : Chain :=
  ⟨⟨27133714, 1207959552⟩, 27, [], 27⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27133714 1207959552 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 764 (mod 32768): B = 28165906 (mod 1207959552), clock 27, endpoint 1003718 + 43046721 z. -/
def route4 : Chain :=
  ⟨⟨28165906, 1207959552⟩, 27, [], 27⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28165906 1207959552 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 948 (mod 32768): B = 34948882 (mod 1207959552), clock 27, endpoint 3736307 + 129140163 z. -/
def route5 : Chain :=
  ⟨⟨34948882, 1207959552⟩, 27, [], 27⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34948882 1207959552 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1125 (mod 32768): B = 41473810 (mod 1207959552), clock 27, endpoint 4433870 + 129140163 z. -/
def route6 : Chain :=
  ⟨⟨41473810, 1207959552⟩, 27, [], 27⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41473810 1207959552 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1145 (mod 32768): B = 42211090 (mod 1207959552), clock 27, endpoint 4512692 + 129140163 z. -/
def route7 : Chain :=
  ⟨⟨42211090, 1207959552⟩, 27, [], 27⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42211090 1207959552 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1161 (mod 32768): B = 42800914 (mod 1207959552), clock 27, endpoint 1525250 + 43046721 z. -/
def route8 : Chain :=
  ⟨⟨42800914, 1207959552⟩, 27, [], 27⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42800914 1207959552 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1264 (mod 32768): B = 46597906 (mod 1207959552), clock 27, endpoint 553520 + 14348907 z. -/
def route9 : Chain :=
  ⟨⟨46597906, 1207959552⟩, 27, [], 27⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46597906 1207959552 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 1716 (mod 32768): B = 63260434 (mod 1207959552), clock 27, endpoint 751448 + 14348907 z. -/
def route10 : Chain :=
  ⟨⟨63260434, 1207959552⟩, 27, [], 27⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63260434 1207959552 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 1789 (mod 32768): B = 65951506 (mod 1207959552), clock 27, endpoint 21152171 + 387420489 z. -/
def route11 : Chain :=
  ⟨⟨65951506, 1207959552⟩, 27, [], 27⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65951506 1207959552 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 1874 (mod 32768): B = 69084946 (mod 1207959552), clock 27, endpoint 22157138 + 387420489 z. -/
def route12 : Chain :=
  ⟨⟨69084946, 1207959552⟩, 27, [], 27⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69084946 1207959552 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 1926 (mod 32768): B = 71001874 (mod 1207959552), clock 27, endpoint 2530217 + 43046721 z. -/
def route13 : Chain :=
  ⟨⟨71001874, 1207959552⟩, 27, [], 27⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71001874 1207959552 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 1942 (mod 32768): B = 71591698 (mod 1207959552), clock 27, endpoint 850412 + 14348907 z. -/
def route14 : Chain :=
  ⟨⟨71591698, 1207959552⟩, 27, [], 27⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71591698 1207959552 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 2119 (mod 32768): B = 78116626 (mod 1207959552), clock 27, endpoint 25053806 + 387420489 z. -/
def route15 : Chain :=
  ⟨⟨78116626, 1207959552⟩, 27, [], 27⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78116626 1207959552 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 2320 (mod 32768): B = 85526290 (mod 1207959552), clock 27, endpoint 3047807 + 43046721 z. -/
def route16 : Chain :=
  ⟨⟨85526290, 1207959552⟩, 27, [], 27⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85526290 1207959552 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 2369 (mod 32768): B = 87332626 (mod 1207959552), clock 27, endpoint 9336530 + 129140163 z. -/
def route17 : Chain :=
  ⟨⟨87332626, 1207959552⟩, 27, [], 27⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87332626 1207959552 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 2557 (mod 32768): B = 94263058 (mod 1207959552), clock 27, endpoint 90697016 + 1162261467 z. -/
def route18 : Chain :=
  ⟨⟨94263058, 1207959552⟩, 27, [], 27⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94263058 1207959552 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 2628 (mod 32768): B = 96880402 (mod 1207959552), clock 27, endpoint 31071782 + 387420489 z. -/
def route19 : Chain :=
  ⟨⟨96880402, 1207959552⟩, 27, [], 27⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96880402 1207959552 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 2688 (mod 32768): B = 99092242 (mod 1207959552), clock 27, endpoint 3531242 + 43046721 z. -/
def route20 : Chain :=
  ⟨⟨99092242, 1207959552⟩, 27, [], 27⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99092242 1207959552 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 2741 (mod 32768): B = 101046034 (mod 1207959552), clock 27, endpoint 32407796 + 387420489 z. -/
def route21 : Chain :=
  ⟨⟨101046034, 1207959552⟩, 27, [], 27⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101046034 1207959552 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 2756 (mod 32768): B = 101598994 (mod 1207959552), clock 27, endpoint 10861715 + 129140163 z. -/
def route22 : Chain :=
  ⟨⟨101598994, 1207959552⟩, 27, [], 27⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101598994 1207959552 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 2840 (mod 32768): B = 104695570 (mod 1207959552), clock 27, endpoint 100734860 + 1162261467 z. -/
def route23 : Chain :=
  ⟨⟨104695570, 1207959552⟩, 27, [], 27⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104695570 1207959552 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 2873 (mod 32768): B = 105912082 (mod 1207959552), clock 27, endpoint 33968450 + 387420489 z. -/
def route24 : Chain :=
  ⟨⟨105912082, 1207959552⟩, 27, [], 27⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105912082 1207959552 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 2897 (mod 32768): B = 106796818 (mod 1207959552), clock 27, endpoint 11417402 + 129140163 z. -/
def route25 : Chain :=
  ⟨⟨106796818, 1207959552⟩, 27, [], 27⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106796818 1207959552 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 2982 (mod 32768): B = 109930258 (mod 1207959552), clock 27, endpoint 105771521 + 1162261467 z. -/
def route26 : Chain :=
  ⟨⟨109930258, 1207959552⟩, 27, [], 27⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109930258 1207959552 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 3137 (mod 32768): B = 115644178 (mod 1207959552), clock 27, endpoint 37089758 + 387420489 z. -/
def route27 : Chain :=
  ⟨⟨115644178, 1207959552⟩, 27, [], 27⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115644178 1207959552 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 3167 (mod 32768): B = 116750098 (mod 1207959552), clock 27, endpoint 4160495 + 43046721 z. -/
def route28 : Chain :=
  ⟨⟨116750098, 1207959552⟩, 27, [], 27⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116750098 1207959552 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 3368 (mod 32768): B = 124159762 (mod 1207959552), clock 27, endpoint 13273634 + 129140163 z. -/
def route29 : Chain :=
  ⟨⟨124159762, 1207959552⟩, 27, [], 27⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 124159762 1207959552 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 3415 (mod 32768): B = 125892370 (mod 1207959552), clock 27, endpoint 13458863 + 129140163 z. -/
def route30 : Chain :=
  ⟨⟨125892370, 1207959552⟩, 27, [], 27⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125892370 1207959552 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 3508 (mod 32768): B = 129320722 (mod 1207959552), clock 27, endpoint 4608461 + 43046721 z. -/
def route31 : Chain :=
  ⟨⟨129320722, 1207959552⟩, 27, [], 27⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129320722 1207959552 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 3561 (mod 32768): B = 131274514 (mod 1207959552), clock 27, endpoint 42102767 + 387420489 z. -/
def route32 : Chain :=
  ⟨⟨131274514, 1207959552⟩, 27, [], 27⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131274514 1207959552 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 3576 (mod 32768): B = 131827474 (mod 1207959552), clock 27, endpoint 14093372 + 129140163 z. -/
def route33 : Chain :=
  ⟨⟨131827474, 1207959552⟩, 27, [], 27⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131827474 1207959552 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 3957 (mod 32768): B = 145872658 (mod 1207959552), clock 27, endpoint 46784729 + 387420489 z. -/
def route34 : Chain :=
  ⟨⟨145872658, 1207959552⟩, 27, [], 27⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145872658 1207959552 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 3960 (mod 32768): B = 145983250 (mod 1207959552), clock 27, endpoint 5202245 + 43046721 z. -/
def route35 : Chain :=
  ⟨⟨145983250, 1207959552⟩, 27, [], 27⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145983250 1207959552 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 4213 (mod 32768): B = 155309842 (mod 1207959552), clock 27, endpoint 5534606 + 43046721 z. -/
def route36 : Chain :=
  ⟨⟨155309842, 1207959552⟩, 27, [], 27⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 155309842 1207959552 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 4235 (mod 32768): B = 156120850 (mod 1207959552), clock 27, endpoint 16690520 + 129140163 z. -/
def route37 : Chain :=
  ⟨⟨156120850, 1207959552⟩, 27, [], 27⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 156120850 1207959552 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 4413 (mod 32768): B = 162682642 (mod 1207959552), clock 27, endpoint 52176077 + 387420489 z. -/
def route38 : Chain :=
  ⟨⟨162682642, 1207959552⟩, 27, [], 27⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 162682642 1207959552 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 4461 (mod 32768): B = 164452114 (mod 1207959552), clock 27, endpoint 17581196 + 129140163 z. -/
def route39 : Chain :=
  ⟨⟨164452114, 1207959552⟩, 27, [], 27⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 164452114 1207959552 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 4468 (mod 32768): B = 164710162 (mod 1207959552), clock 27, endpoint 5869595 + 43046721 z. -/
def route40 : Chain :=
  ⟨⟨164710162, 1207959552⟩, 27, [], 27⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 164710162 1207959552 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 4527 (mod 32768): B = 166885138 (mod 1207959552), clock 27, endpoint 17841305 + 129140163 z. -/
def route41 : Chain :=
  ⟨⟨166885138, 1207959552⟩, 27, [], 27⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 166885138 1207959552 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 4701 (mod 32768): B = 173299474 (mod 1207959552), clock 27, endpoint 55581140 + 387420489 z. -/
def route42 : Chain :=
  ⟨⟨173299474, 1207959552⟩, 27, [], 27⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 173299474 1207959552 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 4780 (mod 32768): B = 176211730 (mod 1207959552), clock 27, endpoint 6279464 + 43046721 z. -/
def route43 : Chain :=
  ⟨⟨176211730, 1207959552⟩, 27, [], 27⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 176211730 1207959552 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 4854 (mod 32768): B = 178939666 (mod 1207959552), clock 27, endpoint 2125559 + 14348907 z. -/
def route44 : Chain :=
  ⟨⟨178939666, 1207959552⟩, 27, [], 27⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 178939666 1207959552 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 5003 (mod 32768): B = 184432402 (mod 1207959552), clock 27, endpoint 59151728 + 387420489 z. -/
def route45 : Chain :=
  ⟨⟨184432402, 1207959552⟩, 27, [], 27⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 184432402 1207959552 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 5206 (mod 32768): B = 191915794 (mod 1207959552), clock 27, endpoint 6839093 + 43046721 z. -/
def route46 : Chain :=
  ⟨⟨191915794, 1207959552⟩, 27, [], 27⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 191915794 1207959552 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 5345 (mod 32768): B = 197039890 (mod 1207959552), clock 27, endpoint 7021694 + 43046721 z. -/
def route47 : Chain :=
  ⟨⟨197039890, 1207959552⟩, 27, [], 27⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 197039890 1207959552 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 5600 (mod 32768): B = 206440210 (mod 1207959552), clock 27, endpoint 7356683 + 43046721 z. -/
def route48 : Chain :=
  ⟨⟨206440210, 1207959552⟩, 27, [], 27⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 206440210 1207959552 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 5726 (mod 32768): B = 211085074 (mod 1207959552), clock 27, endpoint 22566620 + 129140163 z. -/
def route49 : Chain :=
  ⟨⟨211085074, 1207959552⟩, 27, [], 27⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 211085074 1207959552 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 5768 (mod 32768): B = 212633362 (mod 1207959552), clock 27, endpoint 7577381 + 43046721 z. -/
def route50 : Chain :=
  ⟨⟨212633362, 1207959552⟩, 27, [], 27⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 212633362 1207959552 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 5852 (mod 32768): B = 215729938 (mod 1207959552), clock 27, endpoint 69189572 + 387420489 z. -/
def route51 : Chain :=
  ⟨⟨215729938, 1207959552⟩, 27, [], 27⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 215729938 1207959552 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 5865 (mod 32768): B = 216209170 (mod 1207959552), clock 27, endpoint 208029809 + 1162261467 z. -/
def route52 : Chain :=
  ⟨⟨216209170, 1207959552⟩, 27, [], 27⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 216209170 1207959552 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 6073 (mod 32768): B = 223876882 (mod 1207959552), clock 27, endpoint 23934161 + 129140163 z. -/
def route53 : Chain :=
  ⟨⟨223876882, 1207959552⟩, 27, [], 27⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 223876882 1207959552 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 6108 (mod 32768): B = 225167122 (mod 1207959552), clock 27, endpoint 8024033 + 43046721 z. -/
def route54 : Chain :=
  ⟨⟨225167122, 1207959552⟩, 27, [], 27⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 225167122 1207959552 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 6360 (mod 32768): B = 234456850 (mod 1207959552), clock 27, endpoint 75195722 + 387420489 z. -/
def route55 : Chain :=
  ⟨⟨234456850, 1207959552⟩, 27, [], 27⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 234456850 1207959552 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 6494 (mod 32768): B = 239396626 (mod 1207959552), clock 27, endpoint 2843705 + 14348907 z. -/
def route56 : Chain :=
  ⟨⟨239396626, 1207959552⟩, 27, [], 27⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 239396626 1207959552 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 6629 (mod 32768): B = 244373266 (mod 1207959552), clock 27, endpoint 26125382 + 129140163 z. -/
def route57 : Chain :=
  ⟨⟨244373266, 1207959552⟩, 27, [], 27⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 244373266 1207959552 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 6673 (mod 32768): B = 245995282 (mod 1207959552), clock 27, endpoint 8766263 + 43046721 z. -/
def route58 : Chain :=
  ⟨⟨245995282, 1207959552⟩, 27, [], 27⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 245995282 1207959552 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 6756 (mod 32768): B = 249054994 (mod 1207959552), clock 27, endpoint 79877684 + 387420489 z. -/
def route59 : Chain :=
  ⟨⟨249054994, 1207959552⟩, 27, [], 27⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 249054994 1207959552 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 6765 (mod 32768): B = 249386770 (mod 1207959552), clock 27, endpoint 79984091 + 387420489 z. -/
def route60 : Chain :=
  ⟨⟨249386770, 1207959552⟩, 27, [], 27⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 249386770 1207959552 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 6786 (mod 32768): B = 250160914 (mod 1207959552), clock 27, endpoint 8914709 + 43046721 z. -/
def route61 : Chain :=
  ⟨⟨250160914, 1207959552⟩, 27, [], 27⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250160914 1207959552 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 6856 (mod 32768): B = 252741394 (mod 1207959552), clock 27, endpoint 27020000 + 129140163 z. -/
def route62 : Chain :=
  ⟨⟨252741394, 1207959552⟩, 27, [], 27⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 252741394 1207959552 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 6927 (mod 32768): B = 255358738 (mod 1207959552), clock 27, endpoint 9099938 + 43046721 z. -/
def route63 : Chain :=
  ⟨⟨255358738, 1207959552⟩, 27, [], 27⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 255358738 1207959552 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 7147 (mod 32768): B = 263468818 (mod 1207959552), clock 27, endpoint 28166843 + 129140163 z. -/
def route64 : Chain :=
  ⟨⟨263468818, 1207959552⟩, 27, [], 27⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 263468818 1207959552 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 7336 (mod 32768): B = 270436114 (mod 1207959552), clock 27, endpoint 28911701 + 129140163 z. -/
def route65 : Chain :=
  ⟨⟨270436114, 1207959552⟩, 27, [], 27⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 270436114 1207959552 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 7366 (mod 32768): B = 271542034 (mod 1207959552), clock 27, endpoint 29029934 + 129140163 z. -/
def route66 : Chain :=
  ⟨⟨271542034, 1207959552⟩, 27, [], 27⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 271542034 1207959552 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 7576 (mod 32768): B = 279283474 (mod 1207959552), clock 27, endpoint 89572655 + 387420489 z. -/
def route67 : Chain :=
  ⟨⟨279283474, 1207959552⟩, 27, [], 27⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 279283474 1207959552 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 7832 (mod 32768): B = 288720658 (mod 1207959552), clock 27, endpoint 10288820 + 43046721 z. -/
def route68 : Chain :=
  ⟨⟨288720658, 1207959552⟩, 27, [], 27⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 288720658 1207959552 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 7967 (mod 32768): B = 293697298 (mod 1207959552), clock 27, endpoint 31398500 + 129140163 z. -/
def route69 : Chain :=
  ⟨⟨293697298, 1207959552⟩, 27, [], 27⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 293697298 1207959552 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 8134 (mod 32768): B = 299853586 (mod 1207959552), clock 27, endpoint 3561851 + 14348907 z. -/
def route70 : Chain :=
  ⟨⟨299853586, 1207959552⟩, 27, [], 27⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 299853586 1207959552 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 8146 (mod 32768): B = 300295954 (mod 1207959552), clock 27, endpoint 32103947 + 129140163 z. -/
def route71 : Chain :=
  ⟨⟨300295954, 1207959552⟩, 27, [], 27⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 300295954 1207959552 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 8286 (mod 32768): B = 305456914 (mod 1207959552), clock 27, endpoint 10885232 + 43046721 z. -/
def route72 : Chain :=
  ⟨⟨305456914, 1207959552⟩, 27, [], 27⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 305456914 1207959552 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 8313 (mod 32768): B = 306452242 (mod 1207959552), clock 27, endpoint 10920701 + 43046721 z. -/
def route73 : Chain :=
  ⟨⟨306452242, 1207959552⟩, 27, [], 27⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 306452242 1207959552 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 8341 (mod 32768): B = 307484434 (mod 1207959552), clock 27, endpoint 10957484 + 43046721 z. -/
def route74 : Chain :=
  ⟨⟨307484434, 1207959552⟩, 27, [], 27⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 307484434 1207959552 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 8496 (mod 32768): B = 313198354 (mod 1207959552), clock 27, endpoint 33483314 + 129140163 z. -/
def route75 : Chain :=
  ⟨⟨313198354, 1207959552⟩, 27, [], 27⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 313198354 1207959552 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 8680 (mod 32768): B = 319981330 (mod 1207959552), clock 27, endpoint 11402822 + 43046721 z. -/
def route76 : Chain :=
  ⟨⟨319981330, 1207959552⟩, 27, [], 27⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 319981330 1207959552 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 8735 (mod 32768): B = 322008850 (mod 1207959552), clock 27, endpoint 103275668 + 387420489 z. -/
def route77 : Chain :=
  ⟨⟨322008850, 1207959552⟩, 27, [], 27⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 322008850 1207959552 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 8878 (mod 32768): B = 327280402 (mod 1207959552), clock 27, endpoint 11662931 + 43046721 z. -/
def route78 : Chain :=
  ⟨⟨327280402, 1207959552⟩, 27, [], 27⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 327280402 1207959552 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 9013 (mod 32768): B = 332257042 (mod 1207959552), clock 27, endpoint 35520833 + 129140163 z. -/
def route79 : Chain :=
  ⟨⟨332257042, 1207959552⟩, 27, [], 27⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 332257042 1207959552 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 9161 (mod 32768): B = 337712914 (mod 1207959552), clock 27, endpoint 12034703 + 43046721 z. -/
def route80 : Chain :=
  ⟨⟨337712914, 1207959552⟩, 27, [], 27⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 337712914 1207959552 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 9202 (mod 32768): B = 339224338 (mod 1207959552), clock 27, endpoint 36265691 + 129140163 z. -/
def route81 : Chain :=
  ⟨⟨339224338, 1207959552⟩, 27, [], 27⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 339224338 1207959552 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 9253 (mod 32768): B = 341104402 (mod 1207959552), clock 27, endpoint 109400051 + 387420489 z. -/
def route82 : Chain :=
  ⟨⟨341104402, 1207959552⟩, 27, [], 27⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 341104402 1207959552 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 9428 (mod 32768): B = 347555602 (mod 1207959552), clock 27, endpoint 37156367 + 129140163 z. -/
def route83 : Chain :=
  ⟨⟨347555602, 1207959552⟩, 27, [], 27⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 347555602 1207959552 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 9451 (mod 32768): B = 348403474 (mod 1207959552), clock 27, endpoint 111741032 + 387420489 z. -/
def route84 : Chain :=
  ⟨⟨348403474, 1207959552⟩, 27, [], 27⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 348403474 1207959552 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 9833 (mod 32768): B = 362485522 (mod 1207959552), clock 27, endpoint 38752490 + 129140163 z. -/
def route85 : Chain :=
  ⟨⟨362485522, 1207959552⟩, 27, [], 27⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 362485522 1207959552 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 9926 (mod 32768): B = 365913874 (mod 1207959552), clock 27, endpoint 13039670 + 43046721 z. -/
def route86 : Chain :=
  ⟨⟨365913874, 1207959552⟩, 27, [], 27⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 365913874 1207959552 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 9984 (mod 32768): B = 368051986 (mod 1207959552), clock 27, endpoint 13115864 + 43046721 z. -/
def route87 : Chain :=
  ⟨⟨368051986, 1207959552⟩, 27, [], 27⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 368051986 1207959552 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 9994 (mod 32768): B = 368420626 (mod 1207959552), clock 27, endpoint 39386999 + 129140163 z. -/
def route88 : Chain :=
  ⟨⟨368420626, 1207959552⟩, 27, [], 27⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 368420626 1207959552 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 10021 (mod 32768): B = 369415954 (mod 1207959552), clock 27, endpoint 355440656 + 1162261467 z. -/
def route89 : Chain :=
  ⟨⟨369415954, 1207959552⟩, 27, [], 27⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 369415954 1207959552 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 10248 (mod 32768): B = 377784082 (mod 1207959552), clock 27, endpoint 40388024 + 129140163 z. -/
def route90 : Chain :=
  ⟨⟨377784082, 1207959552⟩, 27, [], 27⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 377784082 1207959552 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 10417 (mod 32768): B = 384014098 (mod 1207959552), clock 27, endpoint 369486542 + 1162261467 z. -/
def route91 : Chain :=
  ⟨⟨384014098, 1207959552⟩, 27, [], 27⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 384014098 1207959552 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 10455 (mod 32768): B = 385414930 (mod 1207959552), clock 27, endpoint 41203820 + 129140163 z. -/
def route92 : Chain :=
  ⟨⟨385414930, 1207959552⟩, 27, [], 27⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 385414930 1207959552 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 10546 (mod 32768): B = 388769554 (mod 1207959552), clock 27, endpoint 13854152 + 43046721 z. -/
def route93 : Chain :=
  ⟨⟨388769554, 1207959552⟩, 27, [], 27⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 388769554 1207959552 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 10629 (mod 32768): B = 391829266 (mod 1207959552), clock 27, endpoint 125668685 + 387420489 z. -/
def route94 : Chain :=
  ⟨⟨391829266, 1207959552⟩, 27, [], 27⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 391829266 1207959552 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 10710 (mod 32768): B = 394815250 (mod 1207959552), clock 27, endpoint 4689866 + 14348907 z. -/
def route95 : Chain :=
  ⟨⟨394815250, 1207959552⟩, 27, [], 27⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 394815250 1207959552 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 10814 (mod 32768): B = 398649106 (mod 1207959552), clock 27, endpoint 42618656 + 129140163 z. -/
def route96 : Chain :=
  ⟨⟨398649106, 1207959552⟩, 27, [], 27⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 398649106 1207959552 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 10945 (mod 32768): B = 403478290 (mod 1207959552), clock 27, endpoint 43134932 + 129140163 z. -/
def route97 : Chain :=
  ⟨⟨403478290, 1207959552⟩, 27, [], 27⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 403478290 1207959552 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 11153 (mod 32768): B = 411146002 (mod 1207959552), clock 27, endpoint 43954670 + 129140163 z. -/
def route98 : Chain :=
  ⟨⟨411146002, 1207959552⟩, 27, [], 27⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 411146002 1207959552 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 11407 (mod 32768): B = 420509458 (mod 1207959552), clock 27, endpoint 44955695 + 129140163 z. -/
def route99 : Chain :=
  ⟨⟨420509458, 1207959552⟩, 27, [], 27⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 420509458 1207959552 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 11414 (mod 32768): B = 420767506 (mod 1207959552), clock 27, endpoint 4998143 + 14348907 z. -/
def route100 : Chain :=
  ⟨⟨420767506, 1207959552⟩, 27, [], 27⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 420767506 1207959552 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 11463 (mod 32768): B = 422573842 (mod 1207959552), clock 27, endpoint 406587539 + 1162261467 z. -/
def route101 : Chain :=
  ⟨⟨422573842, 1207959552⟩, 27, [], 27⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 422573842 1207959552 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 11537 (mod 32768): B = 425301778 (mod 1207959552), clock 27, endpoint 15156011 + 43046721 z. -/
def route102 : Chain :=
  ⟨⟨425301778, 1207959552⟩, 27, [], 27⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 425301778 1207959552 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 11586 (mod 32768): B = 427108114 (mod 1207959552), clock 27, endpoint 45661142 + 129140163 z. -/
def route103 : Chain :=
  ⟨⟨427108114, 1207959552⟩, 27, [], 27⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 427108114 1207959552 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 11732 (mod 32768): B = 432490258 (mod 1207959552), clock 27, endpoint 138709604 + 387420489 z. -/
def route104 : Chain :=
  ⟨⟨432490258, 1207959552⟩, 27, [], 27⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 432490258 1207959552 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 11790 (mod 32768): B = 434628370 (mod 1207959552), clock 27, endpoint 15488372 + 43046721 z. -/
def route105 : Chain :=
  ⟨⟨434628370, 1207959552⟩, 27, [], 27⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 434628370 1207959552 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 11903 (mod 32768): B = 438794002 (mod 1207959552), clock 27, endpoint 15636818 + 43046721 z. -/
def route106 : Chain :=
  ⟨⟨438794002, 1207959552⟩, 27, [], 27⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 438794002 1207959552 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 11960 (mod 32768): B = 440895250 (mod 1207959552), clock 27, endpoint 15711698 + 43046721 z. -/
def route107 : Chain :=
  ⟨⟨440895250, 1207959552⟩, 27, [], 27⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 440895250 1207959552 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 12073 (mod 32768): B = 445060882 (mod 1207959552), clock 27, endpoint 15860144 + 43046721 z. -/
def route108 : Chain :=
  ⟨⟨445060882, 1207959552⟩, 27, [], 27⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 445060882 1207959552 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 12318 (mod 32768): B = 454092562 (mod 1207959552), clock 27, endpoint 5393999 + 14348907 z. -/
def route109 : Chain :=
  ⟨⟨454092562, 1207959552⟩, 27, [], 27⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 454092562 1207959552 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 12354 (mod 32768): B = 455419666 (mod 1207959552), clock 27, endpoint 146063594 + 387420489 z. -/
def route110 : Chain :=
  ⟨⟨455419666, 1207959552⟩, 27, [], 27⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 455419666 1207959552 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 12428 (mod 32768): B = 458147602 (mod 1207959552), clock 27, endpoint 48979505 + 129140163 z. -/
def route111 : Chain :=
  ⟨⟨458147602, 1207959552⟩, 27, [], 27⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 458147602 1207959552 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 12477 (mod 32768): B = 459953938 (mod 1207959552), clock 27, endpoint 147517838 + 387420489 z. -/
def route112 : Chain :=
  ⟨⟨459953938, 1207959552⟩, 27, [], 27⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 459953938 1207959552 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 12604 (mod 32768): B = 464635666 (mod 1207959552), clock 27, endpoint 49673126 + 129140163 z. -/
def route113 : Chain :=
  ⟨⟨464635666, 1207959552⟩, 27, [], 27⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 464635666 1207959552 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 12632 (mod 32768): B = 465667858 (mod 1207959552), clock 27, endpoint 49783475 + 129140163 z. -/
def route114 : Chain :=
  ⟨⟨465667858, 1207959552⟩, 27, [], 27⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 465667858 1207959552 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 12680 (mod 32768): B = 467437330 (mod 1207959552), clock 27, endpoint 49972646 + 129140163 z. -/
def route115 : Chain :=
  ⟨⟨467437330, 1207959552⟩, 27, [], 27⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 467437330 1207959552 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 12708 (mod 32768): B = 468469522 (mod 1207959552), clock 27, endpoint 50082995 + 129140163 z. -/
def route116 : Chain :=
  ⟨⟨468469522, 1207959552⟩, 27, [], 27⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 468469522 1207959552 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 12765 (mod 32768): B = 470570770 (mod 1207959552), clock 27, endpoint 150922901 + 387420489 z. -/
def route117 : Chain :=
  ⟨⟨470570770, 1207959552⟩, 27, [], 27⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 470570770 1207959552 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 12946 (mod 32768): B = 477243154 (mod 1207959552), clock 27, endpoint 51020963 + 129140163 z. -/
def route118 : Chain :=
  ⟨⟨477243154, 1207959552⟩, 27, [], 27⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 477243154 1207959552 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 12948 (mod 32768): B = 477316882 (mod 1207959552), clock 27, endpoint 153086537 + 387420489 z. -/
def route119 : Chain :=
  ⟨⟨477316882, 1207959552⟩, 27, [], 27⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 477316882 1207959552 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 13196 (mod 32768): B = 486459154 (mod 1207959552), clock 27, endpoint 5778470 + 14348907 z. -/
def route120 : Chain :=
  ⟨⟨486459154, 1207959552⟩, 27, [], 27⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 486459154 1207959552 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 13204 (mod 32768): B = 486754066 (mod 1207959552), clock 27, endpoint 17345918 + 43046721 z. -/
def route121 : Chain :=
  ⟨⟨486754066, 1207959552⟩, 27, [], 27⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 486754066 1207959552 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 13345 (mod 32768): B = 491951890 (mod 1207959552), clock 27, endpoint 17531147 + 43046721 z. -/
def route122 : Chain :=
  ⟨⟨491951890, 1207959552⟩, 27, [], 27⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 491951890 1207959552 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 13600 (mod 32768): B = 501352210 (mod 1207959552), clock 27, endpoint 17866136 + 43046721 z. -/
def route123 : Chain :=
  ⟨⟨501352210, 1207959552⟩, 27, [], 27⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 501352210 1207959552 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 13615 (mod 32768): B = 501905170 (mod 1207959552), clock 27, endpoint 53657522 + 129140163 z. -/
def route124 : Chain :=
  ⟨⟨501905170, 1207959552⟩, 27, [], 27⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 501905170 1207959552 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 13642 (mod 32768): B = 502900498 (mod 1207959552), clock 27, endpoint 53763932 + 129140163 z. -/
def route125 : Chain :=
  ⟨⟨502900498, 1207959552⟩, 27, [], 27⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 502900498 1207959552 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 13673 (mod 32768): B = 504043282 (mod 1207959552), clock 27, endpoint 161658308 + 387420489 z. -/
def route126 : Chain :=
  ⟨⟨504043282, 1207959552⟩, 27, [], 27⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 504043282 1207959552 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 13768 (mod 32768): B = 507545362 (mod 1207959552), clock 27, endpoint 162781508 + 387420489 z. -/
def route127 : Chain :=
  ⟨⟨507545362, 1207959552⟩, 27, [], 27⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 507545362 1207959552 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 13839 (mod 32768): B = 510162706 (mod 1207959552), clock 27, endpoint 54540317 + 129140163 z. -/
def route128 : Chain :=
  ⟨⟨510162706, 1207959552⟩, 27, [], 27⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 510162706 1207959552 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 13937 (mod 32768): B = 513775378 (mod 1207959552), clock 27, endpoint 164779616 + 387420489 z. -/
def route129 : Chain :=
  ⟨⟨513775378, 1207959552⟩, 27, [], 27⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 513775378 1207959552 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 13958 (mod 32768): B = 514549522 (mod 1207959552), clock 27, endpoint 6112145 + 14348907 z. -/
def route130 : Chain :=
  ⟨⟨514549522, 1207959552⟩, 27, [], 27⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 514549522 1207959552 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 14024 (mod 32768): B = 516982546 (mod 1207959552), clock 27, endpoint 18423137 + 43046721 z. -/
def route131 : Chain :=
  ⟨⟨516982546, 1207959552⟩, 27, [], 27⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 516982546 1207959552 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 14410 (mod 32768): B = 531212050 (mod 1207959552), clock 27, endpoint 6310073 + 14348907 z. -/
def route132 : Chain :=
  ⟨⟨531212050, 1207959552⟩, 27, [], 27⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 531212050 1207959552 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 14433 (mod 32768): B = 532059922 (mod 1207959552), clock 27, endpoint 56881298 + 129140163 z. -/
def route133 : Chain :=
  ⟨⟨532059922, 1207959552⟩, 27, [], 27⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 532059922 1207959552 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 14462 (mod 32768): B = 533128978 (mod 1207959552), clock 27, endpoint 56995589 + 129140163 z. -/
def route134 : Chain :=
  ⟨⟨533128978, 1207959552⟩, 27, [], 27⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 533128978 1207959552 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 14562 (mod 32768): B = 536815378 (mod 1207959552), clock 27, endpoint 19129898 + 43046721 z. -/
def route135 : Chain :=
  ⟨⟨536815378, 1207959552⟩, 27, [], 27⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 536815378 1207959552 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 14583 (mod 32768): B = 537589522 (mod 1207959552), clock 27, endpoint 57472454 + 129140163 z. -/
def route136 : Chain :=
  ⟨⟨537589522, 1207959552⟩, 27, [], 27⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 537589522 1207959552 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 14694 (mod 32768): B = 541681426 (mod 1207959552), clock 27, endpoint 6434435 + 14348907 z. -/
def route137 : Chain :=
  ⟨⟨541681426, 1207959552⟩, 27, [], 27⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 541681426 1207959552 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 14913 (mod 32768): B = 549754642 (mod 1207959552), clock 27, endpoint 58772999 + 129140163 z. -/
def route138 : Chain :=
  ⟨⟨549754642, 1207959552⟩, 27, [], 27⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 549754642 1207959552 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 15026 (mod 32768): B = 553920274 (mod 1207959552), clock 27, endpoint 59218337 + 129140163 z. -/
def route139 : Chain :=
  ⟨⟨553920274, 1207959552⟩, 27, [], 27⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 553920274 1207959552 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 15140 (mod 32768): B = 558122770 (mod 1207959552), clock 27, endpoint 59667617 + 129140163 z. -/
def route140 : Chain :=
  ⟨⟨558122770, 1207959552⟩, 27, [], 27⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 558122770 1207959552 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 15153 (mod 32768): B = 558602002 (mod 1207959552), clock 27, endpoint 179156549 + 387420489 z. -/
def route141 : Chain :=
  ⟨⟨558602002, 1207959552⟩, 27, [], 27⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 558602002 1207959552 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 15230 (mod 32768): B = 561440530 (mod 1207959552), clock 27, endpoint 6669146 + 14348907 z. -/
def route142 : Chain :=
  ⟨⟨561440530, 1207959552⟩, 27, [], 27⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 561440530 1207959552 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 15382 (mod 32768): B = 567043858 (mod 1207959552), clock 27, endpoint 20207117 + 43046721 z. -/
def route143 : Chain :=
  ⟨⟨567043858, 1207959552⟩, 27, [], 27⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 567043858 1207959552 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 15408 (mod 32768): B = 568002322 (mod 1207959552), clock 27, endpoint 182171450 + 387420489 z. -/
def route144 : Chain :=
  ⟨⟨568002322, 1207959552⟩, 27, [], 27⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 568002322 1207959552 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 15409 (mod 32768): B = 568039186 (mod 1207959552), clock 27, endpoint 20242586 + 43046721 z. -/
def route145 : Chain :=
  ⟨⟨568039186, 1207959552⟩, 27, [], 27⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 568039186 1207959552 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 15431 (mod 32768): B = 568850194 (mod 1207959552), clock 27, endpoint 60814460 + 129140163 z. -/
def route146 : Chain :=
  ⟨⟨568850194, 1207959552⟩, 27, [], 27⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 568850194 1207959552 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 15664 (mod 32768): B = 577439506 (mod 1207959552), clock 27, endpoint 20577575 + 43046721 z. -/
def route147 : Chain :=
  ⟨⟨577439506, 1207959552⟩, 27, [], 27⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 577439506 1207959552 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 15723 (mod 32768): B = 579614482 (mod 1207959552), clock 27, endpoint 61965245 + 129140163 z. -/
def route148 : Chain :=
  ⟨⟨579614482, 1207959552⟩, 27, [], 27⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 579614482 1207959552 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 15733 (mod 32768): B = 579983122 (mod 1207959552), clock 27, endpoint 62004656 + 129140163 z. -/
def route149 : Chain :=
  ⟨⟨579983122, 1207959552⟩, 27, [], 27⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 579983122 1207959552 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 15959 (mod 32768): B = 588314386 (mod 1207959552), clock 27, endpoint 62895332 + 129140163 z. -/
def route150 : Chain :=
  ⟨⟨588314386, 1207959552⟩, 27, [], 27⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 588314386 1207959552 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 16007 (mod 32768): B = 590083858 (mod 1207959552), clock 27, endpoint 189253505 + 387420489 z. -/
def route151 : Chain :=
  ⟨⟨590083858, 1207959552⟩, 27, [], 27⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 590083858 1207959552 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 16053 (mod 32768): B = 591779602 (mod 1207959552), clock 27, endpoint 63265790 + 129140163 z. -/
def route152 : Chain :=
  ⟨⟨591779602, 1207959552⟩, 27, [], 27⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 591779602 1207959552 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 16202 (mod 32768): B = 597272338 (mod 1207959552), clock 27, endpoint 21284336 + 43046721 z. -/
def route153 : Chain :=
  ⟨⟨597272338, 1207959552⟩, 27, [], 27⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 597272338 1207959552 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 16257 (mod 32768): B = 599299858 (mod 1207959552), clock 27, endpoint 21356588 + 43046721 z. -/
def route154 : Chain :=
  ⟨⟨599299858, 1207959552⟩, 27, [], 27⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 599299858 1207959552 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 16418 (mod 32768): B = 605234962 (mod 1207959552), clock 27, endpoint 7189364 + 14348907 z. -/
def route155 : Chain :=
  ⟨⟨605234962, 1207959552⟩, 27, [], 27⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 605234962 1207959552 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 16496 (mod 32768): B = 608110354 (mod 1207959552), clock 27, endpoint 585105059 + 1162261467 z. -/
def route156 : Chain :=
  ⟨⟨608110354, 1207959552⟩, 27, [], 27⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 608110354 1207959552 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 16654 (mod 32768): B = 613934866 (mod 1207959552), clock 27, endpoint 21878120 + 43046721 z. -/
def route157 : Chain :=
  ⟨⟨613934866, 1207959552⟩, 27, [], 27⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 613934866 1207959552 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 16779 (mod 32768): B = 618542866 (mod 1207959552), clock 27, endpoint 66126989 + 129140163 z. -/
def route158 : Chain :=
  ⟨⟨618542866, 1207959552⟩, 27, [], 27⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 618542866 1207959552 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 16868 (mod 32768): B = 621823762 (mod 1207959552), clock 27, endpoint 199433225 + 387420489 z. -/
def route159 : Chain :=
  ⟨⟨621823762, 1207959552⟩, 27, [], 27⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 621823762 1207959552 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 16873 (mod 32768): B = 622008082 (mod 1207959552), clock 27, endpoint 66497447 + 129140163 z. -/
def route160 : Chain :=
  ⟨⟨622008082, 1207959552⟩, 27, [], 27⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 622008082 1207959552 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 17022 (mod 32768): B = 627500818 (mod 1207959552), clock 27, endpoint 22361555 + 43046721 z. -/
def route161 : Chain :=
  ⟨⟨627500818, 1207959552⟩, 27, [], 27⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 627500818 1207959552 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 17162 (mod 32768): B = 632661778 (mod 1207959552), clock 27, endpoint 22545470 + 43046721 z. -/
def route162 : Chain :=
  ⟨⟨632661778, 1207959552⟩, 27, [], 27⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 632661778 1207959552 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 17458 (mod 32768): B = 643573522 (mod 1207959552), clock 27, endpoint 68802959 + 129140163 z. -/
def route163 : Chain :=
  ⟨⟨643573522, 1207959552⟩, 27, [], 27⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 643573522 1207959552 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 17825 (mod 32768): B = 657102610 (mod 1207959552), clock 27, endpoint 70249322 + 129140163 z. -/
def route164 : Chain :=
  ⟨⟨657102610, 1207959552⟩, 27, [], 27⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 657102610 1207959552 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 17982 (mod 32768): B = 662890258 (mod 1207959552), clock 27, endpoint 23622689 + 43046721 z. -/
def route165 : Chain :=
  ⟨⟨662890258, 1207959552⟩, 27, [], 27⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 662890258 1207959552 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 18123 (mod 32768): B = 668088082 (mod 1207959552), clock 27, endpoint 23807918 + 43046721 z. -/
def route166 : Chain :=
  ⟨⟨668088082, 1207959552⟩, 27, [], 27⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 668088082 1207959552 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 18343 (mod 32768): B = 676198162 (mod 1207959552), clock 27, endpoint 72290783 + 129140163 z. -/
def route167 : Chain :=
  ⟨⟨676198162, 1207959552⟩, 27, [], 27⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 676198162 1207959552 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 18583 (mod 32768): B = 685045522 (mod 1207959552), clock 27, endpoint 219709901 + 387420489 z. -/
def route168 : Chain :=
  ⟨⟨685045522, 1207959552⟩, 27, [], 27⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 685045522 1207959552 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 18871 (mod 32768): B = 695662354 (mod 1207959552), clock 27, endpoint 74371655 + 129140163 z. -/
def route169 : Chain :=
  ⟨⟨695662354, 1207959552⟩, 27, [], 27⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 695662354 1207959552 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 19111 (mod 32768): B = 704509714 (mod 1207959552), clock 27, endpoint 225952517 + 387420489 z. -/
def route170 : Chain :=
  ⟨⟨704509714, 1207959552⟩, 27, [], 27⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 704509714 1207959552 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 19279 (mod 32768): B = 710702866 (mod 1207959552), clock 27, endpoint 75979601 + 129140163 z. -/
def route171 : Chain :=
  ⟨⟨710702866, 1207959552⟩, 27, [], 27⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 710702866 1207959552 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 19351 (mod 32768): B = 713357074 (mod 1207959552), clock 27, endpoint 686370206 + 1162261467 z. -/
def route172 : Chain :=
  ⟨⟨713357074, 1207959552⟩, 27, [], 27⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 713357074 1207959552 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 19352 (mod 32768): B = 713393938 (mod 1207959552), clock 27, endpoint 76267298 + 129140163 z. -/
def route173 : Chain :=
  ⟨⟨713393938, 1207959552⟩, 27, [], 27⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 713393938 1207959552 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 19446 (mod 32768): B = 716859154 (mod 1207959552), clock 27, endpoint 8515307 + 14348907 z. -/
def route174 : Chain :=
  ⟨⟨716859154, 1207959552⟩, 27, [], 27⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 716859154 1207959552 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 19537 (mod 32768): B = 720213778 (mod 1207959552), clock 27, endpoint 25665464 + 43046721 z. -/
def route175 : Chain :=
  ⟨⟨720213778, 1207959552⟩, 27, [], 27⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 720213778 1207959552 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 19672 (mod 32768): B = 725190418 (mod 1207959552), clock 27, endpoint 77528432 + 129140163 z. -/
def route176 : Chain :=
  ⟨⟨725190418, 1207959552⟩, 27, [], 27⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 725190418 1207959552 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 19848 (mod 32768): B = 731678482 (mod 1207959552), clock 27, endpoint 26074019 + 43046721 z. -/
def route177 : Chain :=
  ⟨⟨731678482, 1207959552⟩, 27, [], 27⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 731678482 1207959552 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 20068 (mod 32768): B = 739788562 (mod 1207959552), clock 27, endpoint 79089086 + 129140163 z. -/
def route178 : Chain :=
  ⟨⟨739788562, 1207959552⟩, 27, [], 27⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 739788562 1207959552 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 20181 (mod 32768): B = 743954194 (mod 1207959552), clock 27, endpoint 79534424 + 129140163 z. -/
def route179 : Chain :=
  ⟨⟨743954194, 1207959552⟩, 27, [], 27⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 743954194 1207959552 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 20209 (mod 32768): B = 744986386 (mod 1207959552), clock 27, endpoint 79644773 + 129140163 z. -/
def route180 : Chain :=
  ⟨⟨744986386, 1207959552⟩, 27, [], 27⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 744986386 1207959552 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 20229 (mod 32768): B = 745723666 (mod 1207959552), clock 27, endpoint 239170781 + 387420489 z. -/
def route181 : Chain :=
  ⟨⟨745723666, 1207959552⟩, 27, [], 27⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 745723666 1207959552 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 20257 (mod 32768): B = 746755858 (mod 1207959552), clock 27, endpoint 79833944 + 129140163 z. -/
def route182 : Chain :=
  ⟨⟨746755858, 1207959552⟩, 27, [], 27⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 746755858 1207959552 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 20292 (mod 32768): B = 748046098 (mod 1207959552), clock 27, endpoint 239915639 + 387420489 z. -/
def route183 : Chain :=
  ⟨⟨748046098, 1207959552⟩, 27, [], 27⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 748046098 1207959552 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 20347 (mod 32768): B = 750073618 (mod 1207959552), clock 27, endpoint 8909849 + 14348907 z. -/
def route184 : Chain :=
  ⟨⟨750073618, 1207959552⟩, 27, [], 27⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 750073618 1207959552 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 20398 (mod 32768): B = 751953682 (mod 1207959552), clock 27, endpoint 80389631 + 129140163 z. -/
def route185 : Chain :=
  ⟨⟨751953682, 1207959552⟩, 27, [], 27⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 751953682 1207959552 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 20412 (mod 32768): B = 752469778 (mod 1207959552), clock 27, endpoint 241334417 + 387420489 z. -/
def route186 : Chain :=
  ⟨⟨752469778, 1207959552⟩, 27, [], 27⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 752469778 1207959552 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 20511 (mod 32768): B = 756119314 (mod 1207959552), clock 27, endpoint 80834969 + 129140163 z. -/
def route187 : Chain :=
  ⟨⟨756119314, 1207959552⟩, 27, [], 27⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 756119314 1207959552 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 20518 (mod 32768): B = 756377362 (mod 1207959552), clock 27, endpoint 8984729 + 14348907 z. -/
def route188 : Chain :=
  ⟨⟨756377362, 1207959552⟩, 27, [], 27⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 756377362 1207959552 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 20523 (mod 32768): B = 756561682 (mod 1207959552), clock 27, endpoint 80882261 + 129140163 z. -/
def route189 : Chain :=
  ⟨⟨756561682, 1207959552⟩, 27, [], 27⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 756561682 1207959552 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 20581 (mod 32768): B = 758699794 (mod 1207959552), clock 27, endpoint 243332525 + 387420489 z. -/
def route190 : Chain :=
  ⟨⟨758699794, 1207959552⟩, 27, [], 27⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 758699794 1207959552 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 20668 (mod 32768): B = 761906962 (mod 1207959552), clock 27, endpoint 27151238 + 43046721 z. -/
def route191 : Chain :=
  ⟨⟨761906962, 1207959552⟩, 27, [], 27⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 761906962 1207959552 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 20880 (mod 32768): B = 769722130 (mod 1207959552), clock 27, endpoint 82289216 + 129140163 z. -/
def route192 : Chain :=
  ⟨⟨769722130, 1207959552⟩, 27, [], 27⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 769722130 1207959552 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 20922 (mod 32768): B = 771270418 (mod 1207959552), clock 27, endpoint 27484913 + 43046721 z. -/
def route193 : Chain :=
  ⟨⟨771270418, 1207959552⟩, 27, [], 27⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 771270418 1207959552 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 21007 (mod 32768): B = 774403858 (mod 1207959552), clock 27, endpoint 27596576 + 43046721 z. -/
def route194 : Chain :=
  ⟨⟨774403858, 1207959552⟩, 27, [], 27⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 774403858 1207959552 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 21255 (mod 32768): B = 783546130 (mod 1207959552), clock 27, endpoint 83767106 + 129140163 z. -/
def route195 : Chain :=
  ⟨⟨783546130, 1207959552⟩, 27, [], 27⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 783546130 1207959552 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 21345 (mod 32768): B = 786863890 (mod 1207959552), clock 27, endpoint 252365402 + 387420489 z. -/
def route196 : Chain :=
  ⟨⟨786863890, 1207959552⟩, 27, [], 27⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 786863890 1207959552 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 21557 (mod 32768): B = 794679058 (mod 1207959552), clock 27, endpoint 84957302 + 129140163 z. -/
def route197 : Chain :=
  ⟨⟨794679058, 1207959552⟩, 27, [], 27⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 794679058 1207959552 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 21601 (mod 32768): B = 796301074 (mod 1207959552), clock 27, endpoint 28376903 + 43046721 z. -/
def route198 : Chain :=
  ⟨⟨796301074, 1207959552⟩, 27, [], 27⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 796301074 1207959552 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 21648 (mod 32768): B = 798033682 (mod 1207959552), clock 27, endpoint 9479549 + 14348907 z. -/
def route199 : Chain :=
  ⟨⟨798033682, 1207959552⟩, 27, [], 27⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 798033682 1207959552 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 21742 (mod 32768): B = 801498898 (mod 1207959552), clock 27, endpoint 28562132 + 43046721 z. -/
def route200 : Chain :=
  ⟨⟨801498898, 1207959552⟩, 27, [], 27⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 801498898 1207959552 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 21790 (mod 32768): B = 803268370 (mod 1207959552), clock 27, endpoint 9541730 + 14348907 z. -/
def route201 : Chain :=
  ⟨⟨803268370, 1207959552⟩, 27, [], 27⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 803268370 1207959552 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 21855 (mod 32768): B = 805664530 (mod 1207959552), clock 27, endpoint 28710578 + 43046721 z. -/
def route202 : Chain :=
  ⟨⟨805664530, 1207959552⟩, 27, [], 27⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 805664530 1207959552 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 22308 (mod 32768): B = 822363922 (mod 1207959552), clock 27, endpoint 29305676 + 43046721 z. -/
def route203 : Chain :=
  ⟨⟨822363922, 1207959552⟩, 27, [], 27⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 822363922 1207959552 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 22603 (mod 32768): B = 833238802 (mod 1207959552), clock 27, endpoint 89079635 + 129140163 z. -/
def route204 : Chain :=
  ⟨⟨833238802, 1207959552⟩, 27, [], 27⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 833238802 1207959552 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 22620 (mod 32768): B = 833865490 (mod 1207959552), clock 27, endpoint 29715545 + 43046721 z. -/
def route205 : Chain :=
  ⟨⟨833865490, 1207959552⟩, 27, [], 27⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 833865490 1207959552 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 22678 (mod 32768): B = 836003602 (mod 1207959552), clock 27, endpoint 29791739 + 43046721 z. -/
def route206 : Chain :=
  ⟨⟨836003602, 1207959552⟩, 27, [], 27⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 836003602 1207959552 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 22830 (mod 32768): B = 841606930 (mod 1207959552), clock 27, endpoint 89974253 + 129140163 z. -/
def route207 : Chain :=
  ⟨⟨841606930, 1207959552⟩, 27, [], 27⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 841606930 1207959552 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 22980 (mod 32768): B = 847136530 (mod 1207959552), clock 27, endpoint 90565409 + 129140163 z. -/
def route208 : Chain :=
  ⟨⟨847136530, 1207959552⟩, 27, [], 27⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 847136530 1207959552 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 22986 (mod 32768): B = 847357714 (mod 1207959552), clock 27, endpoint 30196352 + 43046721 z. -/
def route209 : Chain :=
  ⟨⟨847357714, 1207959552⟩, 27, [], 27⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 847357714 1207959552 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 23156 (mod 32768): B = 853624594 (mod 1207959552), clock 27, endpoint 30419678 + 43046721 z. -/
def route210 : Chain :=
  ⟨⟨853624594, 1207959552⟩, 27, [], 27⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 853624594 1207959552 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 23340 (mod 32768): B = 860407570 (mod 1207959552), clock 27, endpoint 91984187 + 129140163 z. -/
def route211 : Chain :=
  ⟨⟨860407570, 1207959552⟩, 27, [], 27⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 860407570 1207959552 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 23423 (mod 32768): B = 863467282 (mod 1207959552), clock 27, endpoint 92311292 + 129140163 z. -/
def route212 : Chain :=
  ⟨⟨863467282, 1207959552⟩, 27, [], 27⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 863467282 1207959552 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 23430 (mod 32768): B = 863725330 (mod 1207959552), clock 27, endpoint 10259876 + 14348907 z. -/
def route213 : Chain :=
  ⟨⟨863725330, 1207959552⟩, 27, [], 27⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 863725330 1207959552 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 23440 (mod 32768): B = 864093970 (mod 1207959552), clock 27, endpoint 30792764 + 43046721 z. -/
def route214 : Chain :=
  ⟨⟨864093970, 1207959552⟩, 27, [], 27⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 864093970 1207959552 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 23559 (mod 32768): B = 868480786 (mod 1207959552), clock 27, endpoint 278541821 + 387420489 z. -/
def route215 : Chain :=
  ⟨⟨868480786, 1207959552⟩, 27, [], 27⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 868480786 1207959552 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 23650 (mod 32768): B = 871835410 (mod 1207959552), clock 27, endpoint 93205910 + 129140163 z. -/
def route216 : Chain :=
  ⟨⟨871835410, 1207959552⟩, 27, [], 27⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 871835410 1207959552 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 23800 (mod 32768): B = 877365010 (mod 1207959552), clock 27, endpoint 93797066 + 129140163 z. -/
def route217 : Chain :=
  ⟨⟨877365010, 1207959552⟩, 27, [], 27⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 877365010 1207959552 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 23806 (mod 32768): B = 877586194 (mod 1207959552), clock 27, endpoint 31273571 + 43046721 z. -/
def route218 : Chain :=
  ⟨⟨877586194, 1207959552⟩, 27, [], 27⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 877586194 1207959552 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 23941 (mod 32768): B = 882562834 (mod 1207959552), clock 27, endpoint 94352753 + 129140163 z. -/
def route219 : Chain :=
  ⟨⟨882562834, 1207959552⟩, 27, [], 27⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 882562834 1207959552 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 24108 (mod 32768): B = 888719122 (mod 1207959552), clock 27, endpoint 10556768 + 14348907 z. -/
def route220 : Chain :=
  ⟨⟨888719122, 1207959552⟩, 27, [], 27⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 888719122 1207959552 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 24130 (mod 32768): B = 889530130 (mod 1207959552), clock 27, endpoint 95097611 + 129140163 z. -/
def route221 : Chain :=
  ⟨⟨889530130, 1207959552⟩, 27, [], 27⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 889530130 1207959552 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 24286 (mod 32768): B = 895280914 (mod 1207959552), clock 27, endpoint 287137244 + 387420489 z. -/
def route222 : Chain :=
  ⟨⟨895280914, 1207959552⟩, 27, [], 27⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 895280914 1207959552 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 24365 (mod 32768): B = 898193170 (mod 1207959552), clock 27, endpoint 96023756 + 129140163 z. -/
def route223 : Chain :=
  ⟨⟨898193170, 1207959552⟩, 27, [], 27⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 898193170 1207959552 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 24460 (mod 32768): B = 901695250 (mod 1207959552), clock 27, endpoint 32132720 + 43046721 z. -/
def route224 : Chain :=
  ⟨⟨901695250, 1207959552⟩, 27, [], 27⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 901695250 1207959552 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 24469 (mod 32768): B = 902027026 (mod 1207959552), clock 27, endpoint 96433625 + 129140163 z. -/
def route225 : Chain :=
  ⟨⟨902027026, 1207959552⟩, 27, [], 27⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 902027026 1207959552 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 24517 (mod 32768): B = 903796498 (mod 1207959552), clock 27, endpoint 289868384 + 387420489 z. -/
def route226 : Chain :=
  ⟨⟨903796498, 1207959552⟩, 27, [], 27⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 903796498 1207959552 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 24626 (mod 32768): B = 907814674 (mod 1207959552), clock 27, endpoint 32350790 + 43046721 z. -/
def route227 : Chain :=
  ⟨⟨907814674, 1207959552⟩, 27, [], 27⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 907814674 1207959552 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 24724 (mod 32768): B = 911427346 (mod 1207959552), clock 27, endpoint 97438592 + 129140163 z. -/
def route228 : Chain :=
  ⟨⟨911427346, 1207959552⟩, 27, [], 27⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 911427346 1207959552 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 25035 (mod 32768): B = 922892050 (mod 1207959552), clock 27, endpoint 98664257 + 129140163 z. -/
def route229 : Chain :=
  ⟨⟨922892050, 1207959552⟩, 27, [], 27⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 922892050 1207959552 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 25044 (mod 32768): B = 923223826 (mod 1207959552), clock 27, endpoint 98699726 + 129140163 z. -/
def route230 : Chain :=
  ⟨⟨923223826, 1207959552⟩, 27, [], 27⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 923223826 1207959552 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 25148 (mod 32768): B = 927057682 (mod 1207959552), clock 27, endpoint 99109595 + 129140163 z. -/
def route231 : Chain :=
  ⟨⟨927057682, 1207959552⟩, 27, [], 27⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 927057682 1207959552 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 25161 (mod 32768): B = 927536914 (mod 1207959552), clock 27, endpoint 2677342349 + 3486784401 z. -/
def route232 : Chain :=
  ⟨⟨927536914, 1207959552⟩, 27, [], 27⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 927536914 1207959552 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 25176 (mod 32768): B = 928089874 (mod 1207959552), clock 27, endpoint 99219944 + 129140163 z. -/
def route233 : Chain :=
  ⟨⟨928089874, 1207959552⟩, 27, [], 27⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 928089874 1207959552 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 25474 (mod 32768): B = 939075346 (mod 1207959552), clock 27, endpoint 33464792 + 43046721 z. -/
def route234 : Chain :=
  ⟨⟨939075346, 1207959552⟩, 27, [], 27⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 939075346 1207959552 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 25529 (mod 32768): B = 941102866 (mod 1207959552), clock 27, endpoint 301833398 + 387420489 z. -/
def route235 : Chain :=
  ⟨⟨941102866, 1207959552⟩, 27, [], 27⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 941102866 1207959552 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 25900 (mod 32768): B = 954779410 (mod 1207959552), clock 27, endpoint 34024421 + 43046721 z. -/
def route236 : Chain :=
  ⟨⟨954779410, 1207959552⟩, 27, [], 27⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 954779410 1207959552 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 25926 (mod 32768): B = 955737874 (mod 1207959552), clock 27, endpoint 306527186 + 387420489 z. -/
def route237 : Chain :=
  ⟨⟨955737874, 1207959552⟩, 27, [], 27⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 955737874 1207959552 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 25942 (mod 32768): B = 956327698 (mod 1207959552), clock 27, endpoint 102238787 + 129140163 z. -/
def route238 : Chain :=
  ⟨⟨956327698, 1207959552⟩, 27, [], 27⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 956327698 1207959552 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 26335 (mod 32768): B = 970815250 (mod 1207959552), clock 27, endpoint 103787615 + 129140163 z. -/
def route239 : Chain :=
  ⟨⟨970815250, 1207959552⟩, 27, [], 27⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 970815250 1207959552 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 26710 (mod 32768): B = 984639250 (mod 1207959552), clock 27, endpoint 11696168 + 14348907 z. -/
def route240 : Chain :=
  ⟨⟨984639250, 1207959552⟩, 27, [], 27⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 984639250 1207959552 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 26853 (mod 32768): B = 989910802 (mod 1207959552), clock 27, endpoint 105829076 + 129140163 z. -/
def route241 : Chain :=
  ⟨⟨989910802, 1207959552⟩, 27, [], 27⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 989910802 1207959552 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 26919 (mod 32768): B = 992343826 (mod 1207959552), clock 27, endpoint 106089185 + 129140163 z. -/
def route242 : Chain :=
  ⟨⟨992343826, 1207959552⟩, 27, [], 27⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 992343826 1207959552 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 26929 (mod 32768): B = 992712466 (mod 1207959552), clock 27, endpoint 106128596 + 129140163 z. -/
def route243 : Chain :=
  ⟨⟨992712466, 1207959552⟩, 27, [], 27⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 992712466 1207959552 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 27127 (mod 32768): B = 1000011538 (mod 1207959552), clock 27, endpoint 106908923 + 129140163 z. -/
def route244 : Chain :=
  ⟨⟨1000011538, 1207959552⟩, 27, [], 27⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1000011538 1207959552 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 27249 (mod 32768): B = 1004508946 (mod 1207959552), clock 27, endpoint 107389730 + 129140163 z. -/
def route245 : Chain :=
  ⟨⟨1004508946, 1207959552⟩, 27, [], 27⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1004508946 1207959552 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 27268 (mod 32768): B = 1005209362 (mod 1207959552), clock 27, endpoint 107464610 + 129140163 z. -/
def route246 : Chain :=
  ⟨⟨1005209362, 1207959552⟩, 27, [], 27⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1005209362 1207959552 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 27425 (mod 32768): B = 1010997010 (mod 1207959552), clock 27, endpoint 36027785 + 43046721 z. -/
def route247 : Chain :=
  ⟨⟨1010997010, 1207959552⟩, 27, [], 27⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1010997010 1207959552 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 27450 (mod 32768): B = 1011918610 (mod 1207959552), clock 27, endpoint 108181880 + 129140163 z. -/
def route248 : Chain :=
  ⟨⟨1011918610, 1207959552⟩, 27, [], 27⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1011918610 1207959552 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 27472 (mod 32768): B = 1012729618 (mod 1207959552), clock 27, endpoint 12029843 + 14348907 z. -/
def route249 : Chain :=
  ⟨⟨1012729618, 1207959552⟩, 27, [], 27⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1012729618 1207959552 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 27560 (mod 32768): B = 1015973650 (mod 1207959552), clock 27, endpoint 108615395 + 129140163 z. -/
def route250 : Chain :=
  ⟨⟨1015973650, 1207959552⟩, 27, [], 27⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1015973650 1207959552 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 27850 (mod 32768): B = 1026664210 (mod 1207959552), clock 27, endpoint 36586100 + 43046721 z. -/
def route251 : Chain :=
  ⟨⟨1026664210, 1207959552⟩, 27, [], 27⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1026664210 1207959552 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 28088 (mod 32768): B = 1035437842 (mod 1207959552), clock 27, endpoint 110696267 + 129140163 z. -/
def route252 : Chain :=
  ⟨⟨1035437842, 1207959552⟩, 27, [], 27⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1035437842 1207959552 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 28201 (mod 32768): B = 1039603474 (mod 1207959552), clock 27, endpoint 111141605 + 129140163 z. -/
def route253 : Chain :=
  ⟨⟨1039603474, 1207959552⟩, 27, [], 27⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1039603474 1207959552 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 28245 (mod 32768): B = 1041225490 (mod 1207959552), clock 27, endpoint 37105004 + 43046721 z. -/
def route254 : Chain :=
  ⟨⟨1041225490, 1207959552⟩, 27, [], 27⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1041225490 1207959552 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 28270 (mod 32768): B = 1042147090 (mod 1207959552), clock 27, endpoint 111413537 + 129140163 z. -/
def route255 : Chain :=
  ⟨⟨1042147090, 1207959552⟩, 27, [], 27⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1042147090 1207959552 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 28328 (mod 32768): B = 1044285202 (mod 1207959552), clock 27, endpoint 334926353 + 387420489 z. -/
def route256 : Chain :=
  ⟨⟨1044285202, 1207959552⟩, 27, [], 27⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1044285202 1207959552 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 28670 (mod 32768): B = 1056892690 (mod 1207959552), clock 27, endpoint 37663319 + 43046721 z. -/
def route257 : Chain :=
  ⟨⟨1056892690, 1207959552⟩, 27, [], 27⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1056892690 1207959552 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 28767 (mod 32768): B = 1060468498 (mod 1207959552), clock 27, endpoint 113372237 + 129140163 z. -/
def route258 : Chain :=
  ⟨⟨1060468498, 1207959552⟩, 27, [], 27⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1060468498 1207959552 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 29065 (mod 32768): B = 1071453970 (mod 1207959552), clock 27, endpoint 38182223 + 43046721 z. -/
def route259 : Chain :=
  ⟨⟨1071453970, 1207959552⟩, 27, [], 27⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1071453970 1207959552 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 29286 (mod 32768): B = 1079600914 (mod 1207959552), clock 27, endpoint 12824183 + 14348907 z. -/
def route260 : Chain :=
  ⟨⟨1079600914, 1207959552⟩, 27, [], 27⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1079600914 1207959552 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 29426 (mod 32768): B = 1084761874 (mod 1207959552), clock 27, endpoint 115969385 + 129140163 z. -/
def route261 : Chain :=
  ⟨⟨1084761874, 1207959552⟩, 27, [], 27⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1084761874 1207959552 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 29581 (mod 32768): B = 1090475794 (mod 1207959552), clock 27, endpoint 349740740 + 387420489 z. -/
def route262 : Chain :=
  ⟨⟨1090475794, 1207959552⟩, 27, [], 27⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1090475794 1207959552 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 29600 (mod 32768): B = 1091176210 (mod 1207959552), clock 27, endpoint 3149688422 + 3486784401 z. -/
def route263 : Chain :=
  ⟨⟨1091176210, 1207959552⟩, 27, [], 27⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1091176210 1207959552 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 29742 (mod 32768): B = 1096410898 (mod 1207959552), clock 27, endpoint 351644267 + 387420489 z. -/
def route264 : Chain :=
  ⟨⟨1096410898, 1207959552⟩, 27, [], 27⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1096410898 1207959552 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 29911 (mod 32768): B = 1102640914 (mod 1207959552), clock 27, endpoint 353642375 + 387420489 z. -/
def route265 : Chain :=
  ⟨⟨1102640914, 1207959552⟩, 27, [], 27⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1102640914 1207959552 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 29932 (mod 32768): B = 1103415058 (mod 1207959552), clock 27, endpoint 13107062 + 14348907 z. -/
def route266 : Chain :=
  ⟨⟨1103415058, 1207959552⟩, 27, [], 27⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1103415058 1207959552 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 29954 (mod 32768): B = 1104226066 (mod 1207959552), clock 27, endpoint 118050257 + 129140163 z. -/
def route267 : Chain :=
  ⟨⟨1104226066, 1207959552⟩, 27, [], 27⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1104226066 1207959552 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 29964 (mod 32768): B = 1104594706 (mod 1207959552), clock 27, endpoint 13121075 + 14348907 z. -/
def route268 : Chain :=
  ⟨⟨1104594706, 1207959552⟩, 27, [], 27⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1104594706 1207959552 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 29998 (mod 32768): B = 1105848082 (mod 1207959552), clock 27, endpoint 39407888 + 43046721 z. -/
def route269 : Chain :=
  ⟨⟨1105848082, 1207959552⟩, 27, [], 27⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1105848082 1207959552 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 30068 (mod 32768): B = 1108428562 (mod 1207959552), clock 27, endpoint 118499537 + 129140163 z. -/
def route270 : Chain :=
  ⟨⟨1108428562, 1207959552⟩, 27, [], 27⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1108428562 1207959552 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 30194 (mod 32768): B = 1113073426 (mod 1207959552), clock 27, endpoint 356988323 + 387420489 z. -/
def route271 : Chain :=
  ⟨⟨1113073426, 1207959552⟩, 27, [], 27⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1113073426 1207959552 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 30224 (mod 32768): B = 1114179346 (mod 1207959552), clock 27, endpoint 39704780 + 43046721 z. -/
def route272 : Chain :=
  ⟨⟨1114179346, 1207959552⟩, 27, [], 27⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1114179346 1207959552 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 30536 (mod 32768): B = 1125680914 (mod 1207959552), clock 27, endpoint 40114649 + 43046721 z. -/
def route273 : Chain :=
  ⟨⟨1125680914, 1207959552⟩, 27, [], 27⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1125680914 1207959552 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 30562 (mod 32768): B = 1126639378 (mod 1207959552), clock 27, endpoint 361339238 + 387420489 z. -/
def route274 : Chain :=
  ⟨⟨1126639378, 1207959552⟩, 27, [], 27⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1126639378 1207959552 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 30818 (mod 32768): B = 1136076562 (mod 1207959552), clock 27, endpoint 40485107 + 43046721 z. -/
def route275 : Chain :=
  ⟨⟨1136076562, 1207959552⟩, 27, [], 27⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1136076562 1207959552 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 30887 (mod 32768): B = 1138620178 (mod 1207959552), clock 27, endpoint 121727252 + 129140163 z. -/
def route276 : Chain :=
  ⟨⟨1138620178, 1207959552⟩, 27, [], 27⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1138620178 1207959552 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 31377 (mod 32768): B = 1156683538 (mod 1207959552), clock 27, endpoint 123658364 + 129140163 z. -/
def route277 : Chain :=
  ⟨⟨1156683538, 1207959552⟩, 27, [], 27⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1156683538 1207959552 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 31481 (mod 32768): B = 1160517394 (mod 1207959552), clock 27, endpoint 124068233 + 129140163 z. -/
def route278 : Chain :=
  ⟨⟨1160517394, 1207959552⟩, 27, [], 27⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1160517394 1207959552 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 31488 (mod 32768): B = 1160775442 (mod 1207959552), clock 27, endpoint 13788425 + 14348907 z. -/
def route279 : Chain :=
  ⟨⟨1160775442, 1207959552⟩, 27, [], 27⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1160775442 1207959552 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 31565 (mod 32768): B = 1163613970 (mod 1207959552), clock 27, endpoint 124399280 + 129140163 z. -/
def route280 : Chain :=
  ⟨⟨1163613970, 1207959552⟩, 27, [], 27⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1163613970 1207959552 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 31650 (mod 32768): B = 1166747410 (mod 1207959552), clock 27, endpoint 1122608423 + 1162261467 z. -/
def route281 : Chain :=
  ⟨⟨1166747410, 1207959552⟩, 27, [], 27⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1166747410 1207959552 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 31708 (mod 32768): B = 1168885522 (mod 1207959552), clock 27, endpoint 124962851 + 129140163 z. -/
def route282 : Chain :=
  ⟨⟨1168885522, 1207959552⟩, 27, [], 27⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1168885522 1207959552 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 31864 (mod 32768): B = 1174636306 (mod 1207959552), clock 27, endpoint 41859218 + 43046721 z. -/
def route283 : Chain :=
  ⟨⟨1174636306, 1207959552⟩, 27, [], 27⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1174636306 1207959552 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 31981 (mod 32768): B = 1178949394 (mod 1207959552), clock 27, endpoint 378116264 + 387420489 z. -/
def route284 : Chain :=
  ⟨⟨1178949394, 1207959552⟩, 27, [], 27⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1178949394 1207959552 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 31989 (mod 32768): B = 1179244306 (mod 1207959552), clock 27, endpoint 1134632549 + 1162261467 z. -/
def route285 : Chain :=
  ⟨⟨1179244306, 1207959552⟩, 27, [], 27⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1179244306 1207959552 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 32176 (mod 32768): B = 1186137874 (mod 1207959552), clock 27, endpoint 42269087 + 43046721 z. -/
def route286 : Chain :=
  ⟨⟨1186137874, 1207959552⟩, 27, [], 27⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1186137874 1207959552 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 32188 (mod 32768): B = 1186580242 (mod 1207959552), clock 27, endpoint 126854552 + 129140163 z. -/
def route287 : Chain :=
  ⟨⟨1186580242, 1207959552⟩, 27, [], 27⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1186580242 1207959552 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 32203 (mod 32768): B = 1187133202 (mod 1207959552), clock 27, endpoint 42304556 + 43046721 z. -/
def route288 : Chain :=
  ⟨⟨1187133202, 1207959552⟩, 27, [], 27⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1187133202 1207959552 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 32231 (mod 32768): B = 1188165394 (mod 1207959552), clock 27, endpoint 42341339 + 43046721 z. -/
def route289 : Chain :=
  ⟨⟨1188165394, 1207959552⟩, 27, [], 27⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1188165394 1207959552 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 32338 (mod 32768): B = 1192109842 (mod 1207959552), clock 27, endpoint 127445708 + 129140163 z. -/
def route290 : Chain :=
  ⟨⟨1192109842, 1207959552⟩, 27, [], 27⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1192109842 1207959552 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 32386 (mod 32768): B = 1193879314 (mod 1207959552), clock 27, endpoint 127634879 + 129140163 z. -/
def route291 : Chain :=
  ⟨⟨1193879314, 1207959552⟩, 27, [], 27⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1193879314 1207959552 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 32442 (mod 32768): B = 1195943698 (mod 1207959552), clock 27, endpoint 127855577 + 129140163 z. -/
def route292 : Chain :=
  ⟨⟨1195943698, 1207959552⟩, 27, [], 27⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1195943698 1207959552 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 32644 (mod 32768): B = 1203390226 (mod 1207959552), clock 27, endpoint 385955003 + 387420489 z. -/
def route293 : Chain :=
  ⟨⟨1203390226, 1207959552⟩, 27, [], 27⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1203390226 1207959552 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 32684 (mod 32768): B = 1204864786 (mod 1207959552), clock 27, endpoint 42936437 + 43046721 z. -/
def route294 : Chain :=
  ⟨⟨1204864786, 1207959552⟩, 27, [], 27⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1204864786 1207959552 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 32725 (mod 32768): B = 1206376210 (mod 1207959552), clock 27, endpoint 128970893 + 129140163 z. -/
def route295 : Chain :=
  ⟨⟨1206376210, 1207959552⟩, 27, [], 27⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1206376210 1207959552 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 32753 (mod 32768): B = 1207408402 (mod 1207959552), clock 27, endpoint 129081242 + 129140163 z. -/
def route296 : Chain :=
  ⟨⟨1207408402, 1207959552⟩, 27, [], 27⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1207408402 1207959552 :=
  path (face J) hinv route296 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow6Depth15
