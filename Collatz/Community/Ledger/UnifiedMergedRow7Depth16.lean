import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,7) depth 16: 553 merged classes

Row (2,7) is `B = 57106 + 73728 n` (mali's V J map n-70e7a5cbda).
Depth <= 15 merged classes were formalized separately
(UnifiedMergedRow7Depth15 and earlier batches); these are the
minimal equal-clock merged classes at depth 16, excluding largest
subclasses:
n = 178, 186, 272, 507, 538, 733, 783, 809, 932, 1661, 1713, 1872, 1911, 1986, 2026, 2110, 2113, 2138, 2336, 2365, 2605, 2622, 2848, 2931, 3157, 3246, 3496, 3514, 3730, 3797, 3948, 4005, 4023, 4187, 4226, 4344, 4356, 4610, 4628, 4867, 4880, 5163, 5267, 5483, 5502, 5619, 5729, 5732, 5787, 5869, 5871, 6153, 6239, 6241, 6266, 6268, 6379, 6469, 6714, 6746, 6751, 6806, 6840, 6920, 6972, 7133, 7179, 7303, 7642, 7736, 7768, 7908, 7934, 8310, 8360, 8415, 8446, 8868, 9008, 9112, 9121, 9202, 9290, 9328, 9432, 9548, 9554, 9621, 9714, 9771, 9860, 10224, 10449, 10536, 10761, 10865, 11048, 11073, 11186, 11194, 11261, 11553, 11556, 11703, 11808, 11924, 12065, 12088, 12155, 12487, 12505, 12627, 13193, 13240, 13460, 13616, 13691, 13705, 13764, 13799, 13933, 14127, 14197, 14353, 14530, 14562, 14692, 14710, 14780, 14800, 14832, 14875, 15045, 15058, 15119, 15171, 15175, 15314, 15416, 15937, 16336, 16445, 16666, 16815, 16844, 16867, 16914, 17018, 17044, 17115, 17178, 17183, 17235, 17301, 17406, 17476, 17910, 18026, 18225, 18311, 18380, 18422, 18442, 18650, 18719, 18827, 18904, 18964, 18997, 19133, 19217, 19246, 19416, 19443, 19506, 19556, 19588, 19951, 20005, 20195, 20269, 20317, 20421, 20460, 20591, 20599, 20604, 20637, 21025, 21033, 21533, 21704, 21732, 21930, 21964, 22244, 22268, 22269, 22296, 22303, 22522, 22551, 22581, 22635, 22696, 22778, 22833, 23173, 23884, 23927, 24378, 24392, 24501, 24507, 24508, 24549, 24557, 24579, 24728, 24887, 24909, 24925, 25104, 25240, 25662, 25802, 25888, 25906, 26032, 26239, 26373, 26481, 26509, 26528, 26794, 26970, 26993, 27067, 27159, 27433, 27875, 27881, 27885, 27998, 28101, 28121, 28261, 28350, 28619, 28633, 28771, 28827, 28855, 28949, 29281, 29458, 29467, 29703, 30155, 30273, 30355, 30367, 30410, 30485, 30612, 30639, 31085, 31107, 31117, 31330, 31486, 31504, 31607, 31740, 31787, 31940, 31969, 32126, 32219, 32252, 32503, 32537, 32603, 32643, 32706, 32757, 32813, 33370, 33379, 33553, 33661, 33747, 33779, 33892, 33909, 33925, 34058, 34200, 34443, 34570, 34704, 34897, 35056, 35105, 35216, 35249, 35358, 35443, 35565, 35632, 35745, 35871, 35953, 36347, 36460, 36745, 36922, 37111, 37385, 37593, 38101, 38147, 38216, 38355, 38855, 38920, 39042, 39090, 39251, 39410, 39570, 39683, 39775, 39837, 39906, 39966, 40168, 40306, 40340, 40364, 40508, 41130, 41163, 41243, 41285, 41323, 41437, 41442, 41456, 41577, 42174, 42456, 42474, 42709, 42795, 42813, 42826, 43473, 43487, 43525, 43530, 43651, 43682, 43698, 44072, 44411, 44453, 44656, 44792, 44849, 44915, 44975, 45141, 45144, 45168, 45228, 45253, 45427, 45442, 45599, 45653, 45764, 45793, 46045, 46085, 46215, 46219, 46261, 46276, 46319, 46554, 46639, 46640, 46728, 46874, 46941, 46949, 47034, 47383, 47414, 47543, 47634, 47770, 47902, 47940, 48011, 48118, 48280, 48749, 48920, 49013, 49014, 49316, 49858, 49896, 50033, 50173, 50259, 50277, 50386, 50499, 50571, 50614, 50713, 50823, 50852, 50880, 50989, 51050, 51162, 51341, 51373, 51673, 52152, 52256, 52426, 52495, 52552, 52585, 52721, 52795, 52981, 53029, 53086, 53141, 53307, 53622, 53783, 54216, 54361, 54471, 54781, 54983, 55098, 55232, 55268, 55292, 55582, 55607, 55762, 55857, 55965, 56111, 56456, 56477, 56478, 56510, 56623, 56708, 56760, 57610, 57741, 57850, 57854, 57949, 57951, 57957, 57963, 57980, 58032, 58037, 58089, 58174, 58244, 58258, 58363, 58429, 58560, 58579, 58610, 58853, 58941, 58968, 59339, 59381, 59483, 59503, 59564, 59829, 59970, 59985, 60003, 60072, 60129, 60210, 60298, 60482, 60830, 60859, 60908, 61189, 61205, 61260, 61293, 61455, 61473, 61586, 61793, 61827, 61828, 61935, 61982, 62248, 62447, 62491, 62725, 62939, 63226, 63239, 63339, 63434, 63461, 63542, 63547, 63688, 63715, 63735, 63941, 63943, 64158, 64183, 64200, 64208, 64338, 64537, 64696, 64786, 64818, 64912, 64979, 65049, 65078, 65440 (mod 65536).
Arms `B` and `9B-1` meet at equal clock 29, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 553/65536 of row parameter,
pairwise disjoint, disjoint from depth <= 15 classes and from mali's
largest paid row-7 class `n = 28 (mod 64)` (further depth-16
minimal classes excluded as largest subclasses are listed in the note). Ternary overlap not computed, no
net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow7Depth16
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 178 (mod 65536): B = 13180690 (mod 4831838208), clock 29, endpoint 352280 + 129140163 z. -/
def route0 : Chain :=
  ⟨⟨13180690, 4831838208⟩, 29, [], 29⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13180690 4831838208 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 186 (mod 65536): B = 13770514 (mod 4831838208), clock 29, endpoint 9937181 + 3486784401 z. -/
def route1 : Chain :=
  ⟨⟨13770514, 4831838208⟩, 29, [], 29⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13770514 4831838208 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 272 (mod 65536): B = 20111122 (mod 4831838208), clock 29, endpoint 537509 + 129140163 z. -/
def route2 : Chain :=
  ⟨⟨20111122, 4831838208⟩, 29, [], 29⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20111122 4831838208 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 507 (mod 65536): B = 37437202 (mod 4831838208), clock 29, endpoint 3001745 + 387420489 z. -/
def route3 : Chain :=
  ⟨⟨37437202, 4831838208⟩, 29, [], 29⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37437202 4831838208 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 538 (mod 65536): B = 39722770 (mod 4831838208), clock 29, endpoint 3185003 + 387420489 z. -/
def route4 : Chain :=
  ⟨⟨39722770, 4831838208⟩, 29, [], 29⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39722770 4831838208 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 733 (mod 65536): B = 54099730 (mod 4831838208), clock 29, endpoint 4337759 + 387420489 z. -/
def route5 : Chain :=
  ⟨⟨54099730, 4831838208⟩, 29, [], 29⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54099730 4831838208 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 783 (mod 65536): B = 57786130 (mod 4831838208), clock 29, endpoint 1544447 + 129140163 z. -/
def route6 : Chain :=
  ⟨⟨57786130, 4831838208⟩, 29, [], 29⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57786130 4831838208 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 809 (mod 65536): B = 59703058 (mod 4831838208), clock 29, endpoint 4787039 + 387420489 z. -/
def route7 : Chain :=
  ⟨⟨59703058, 4831838208⟩, 29, [], 29⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59703058 4831838208 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 932 (mod 65536): B = 68771602 (mod 4831838208), clock 29, endpoint 1838054 + 129140163 z. -/
def route8 : Chain :=
  ⟨⟨68771602, 4831838208⟩, 29, [], 29⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68771602 4831838208 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1661 (mod 65536): B = 122519314 (mod 4831838208), clock 29, endpoint 1091522 + 43046721 z. -/
def route9 : Chain :=
  ⟨⟨122519314, 4831838208⟩, 29, [], 29⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122519314 4831838208 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 1713 (mod 65536): B = 126353170 (mod 4831838208), clock 29, endpoint 91179857 + 3486784401 z. -/
def route10 : Chain :=
  ⟨⟨126353170, 4831838208⟩, 29, [], 29⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126353170 4831838208 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 1872 (mod 65536): B = 138075922 (mod 4831838208), clock 29, endpoint 11071034 + 387420489 z. -/
def route11 : Chain :=
  ⟨⟨138075922, 4831838208⟩, 29, [], 29⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138075922 4831838208 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 1911 (mod 65536): B = 140951314 (mod 4831838208), clock 29, endpoint 33904757 + 1162261467 z. -/
def route12 : Chain :=
  ⟨⟨140951314, 4831838208⟩, 29, [], 29⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140951314 4831838208 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 1986 (mod 65536): B = 146480914 (mod 4831838208), clock 29, endpoint 35234858 + 1162261467 z. -/
def route13 : Chain :=
  ⟨⟨146480914, 4831838208⟩, 29, [], 29⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146480914 4831838208 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 2026 (mod 65536): B = 149430034 (mod 4831838208), clock 29, endpoint 3993806 + 129140163 z. -/
def route14 : Chain :=
  ⟨⟨149430034, 4831838208⟩, 29, [], 29⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149430034 4831838208 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 2110 (mod 65536): B = 155623186 (mod 4831838208), clock 29, endpoint 12477989 + 387420489 z. -/
def route15 : Chain :=
  ⟨⟨155623186, 4831838208⟩, 29, [], 29⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 155623186 4831838208 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 2113 (mod 65536): B = 155844370 (mod 4831838208), clock 29, endpoint 1388414 + 43046721 z. -/
def route16 : Chain :=
  ⟨⟨155844370, 4831838208⟩, 29, [], 29⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 155844370 4831838208 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 2138 (mod 65536): B = 157687570 (mod 4831838208), clock 29, endpoint 4214504 + 129140163 z. -/
def route17 : Chain :=
  ⟨⟨157687570, 4831838208⟩, 29, [], 29⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 157687570 4831838208 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 2336 (mod 65536): B = 172285714 (mod 4831838208), clock 29, endpoint 13814003 + 387420489 z. -/
def route18 : Chain :=
  ⟨⟨172285714, 4831838208⟩, 29, [], 29⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 172285714 4831838208 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 2365 (mod 65536): B = 174423826 (mod 4831838208), clock 29, endpoint 4661813 + 129140163 z. -/
def route19 : Chain :=
  ⟨⟨174423826, 4831838208⟩, 29, [], 29⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 174423826 4831838208 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 2605 (mod 65536): B = 192118546 (mod 4831838208), clock 29, endpoint 15404213 + 387420489 z. -/
def route20 : Chain :=
  ⟨⟨192118546, 4831838208⟩, 29, [], 29⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 192118546 4831838208 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 2622 (mod 65536): B = 193371922 (mod 4831838208), clock 29, endpoint 1722746 + 43046721 z. -/
def route21 : Chain :=
  ⟨⟨193371922, 4831838208⟩, 29, [], 29⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193371922 4831838208 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 2848 (mod 65536): B = 210034450 (mod 4831838208), clock 29, endpoint 1871192 + 43046721 z. -/
def route22 : Chain :=
  ⟨⟨210034450, 4831838208⟩, 29, [], 29⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 210034450 4831838208 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 2931 (mod 65536): B = 216153874 (mod 4831838208), clock 29, endpoint 5777129 + 129140163 z. -/
def route23 : Chain :=
  ⟨⟨216153874, 4831838208⟩, 29, [], 29⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 216153874 4831838208 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 3157 (mod 65536): B = 232816402 (mod 4831838208), clock 29, endpoint 6222467 + 129140163 z. -/
def route24 : Chain :=
  ⟨⟨232816402, 4831838208⟩, 29, [], 29⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 232816402 4831838208 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 3246 (mod 65536): B = 239378194 (mod 4831838208), clock 29, endpoint 2132615 + 43046721 z. -/
def route25 : Chain :=
  ⟨⟨239378194, 4831838208⟩, 29, [], 29⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 239378194 4831838208 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 3496 (mod 65536): B = 257810194 (mod 4831838208), clock 29, endpoint 6890474 + 129140163 z. -/
def route26 : Chain :=
  ⟨⟨257810194, 4831838208⟩, 29, [], 29⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 257810194 4831838208 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 3514 (mod 65536): B = 259137298 (mod 4831838208), clock 29, endpoint 6925943 + 129140163 z. -/
def route27 : Chain :=
  ⟨⟨259137298, 4831838208⟩, 29, [], 29⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 259137298 4831838208 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 3730 (mod 65536): B = 275062546 (mod 4831838208), clock 29, endpoint 22054727 + 387420489 z. -/
def route28 : Chain :=
  ⟨⟨275062546, 4831838208⟩, 29, [], 29⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 275062546 4831838208 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 3797 (mod 65536): B = 280002322 (mod 4831838208), clock 29, endpoint 7483601 + 129140163 z. -/
def route29 : Chain :=
  ⟨⟨280002322, 4831838208⟩, 29, [], 29⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 280002322 4831838208 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 3948 (mod 65536): B = 291135250 (mod 4831838208), clock 29, endpoint 7781150 + 129140163 z. -/
def route30 : Chain :=
  ⟨⟨291135250, 4831838208⟩, 29, [], 29⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 291135250 4831838208 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 4005 (mod 65536): B = 295337746 (mod 4831838208), clock 29, endpoint 7893470 + 129140163 z. -/
def route31 : Chain :=
  ⟨⟨295337746, 4831838208⟩, 29, [], 29⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 295337746 4831838208 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 4023 (mod 65536): B = 296664850 (mod 4831838208), clock 29, endpoint 7928939 + 129140163 z. -/
def route32 : Chain :=
  ⟨⟨296664850, 4831838208⟩, 29, [], 29⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 296664850 4831838208 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 4187 (mod 65536): B = 308756242 (mod 4831838208), clock 29, endpoint 74268938 + 1162261467 z. -/
def route33 : Chain :=
  ⟨⟨308756242, 4831838208⟩, 29, [], 29⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 308756242 4831838208 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 4226 (mod 65536): B = 311631634 (mod 4831838208), clock 29, endpoint 24986864 + 387420489 z. -/
def route34 : Chain :=
  ⟨⟨311631634, 4831838208⟩, 29, [], 29⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 311631634 4831838208 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 4344 (mod 65536): B = 320331538 (mod 4831838208), clock 29, endpoint 8561477 + 129140163 z. -/
def route35 : Chain :=
  ⟨⟨320331538, 4831838208⟩, 29, [], 29⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 320331538 4831838208 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 4356 (mod 65536): B = 321216274 (mod 4831838208), clock 29, endpoint 953903 + 14348907 z. -/
def route36 : Chain :=
  ⟨⟨321216274, 4831838208⟩, 29, [], 29⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 321216274 4831838208 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 4610 (mod 65536): B = 339943186 (mod 4831838208), clock 29, endpoint 81770717 + 1162261467 z. -/
def route37 : Chain :=
  ⟨⟨339943186, 4831838208⟩, 29, [], 29⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 339943186 4831838208 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 4628 (mod 65536): B = 341270290 (mod 4831838208), clock 29, endpoint 9121106 + 129140163 z. -/
def route38 : Chain :=
  ⟨⟨341270290, 4831838208⟩, 29, [], 29⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 341270290 4831838208 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 4867 (mod 65536): B = 358891282 (mod 4831838208), clock 29, endpoint 28776179 + 387420489 z. -/
def route39 : Chain :=
  ⟨⟨358891282, 4831838208⟩, 29, [], 29⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 358891282 4831838208 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 4880 (mod 65536): B = 359849746 (mod 4831838208), clock 29, endpoint 28853030 + 387420489 z. -/
def route40 : Chain :=
  ⟨⟨359849746, 4831838208⟩, 29, [], 29⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 359849746 4831838208 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 5163 (mod 65536): B = 380714770 (mod 4831838208), clock 29, endpoint 30526004 + 387420489 z. -/
def route41 : Chain :=
  ⟨⟨380714770, 4831838208⟩, 29, [], 29⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 380714770 4831838208 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 5267 (mod 65536): B = 388382482 (mod 4831838208), clock 29, endpoint 10380269 + 129140163 z. -/
def route42 : Chain :=
  ⟨⟨388382482, 4831838208⟩, 29, [], 29⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 388382482 4831838208 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 5483 (mod 65536): B = 404307730 (mod 4831838208), clock 29, endpoint 32417705 + 387420489 z. -/
def route43 : Chain :=
  ⟨⟨404307730, 4831838208⟩, 29, [], 29⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 404307730 4831838208 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 5502 (mod 65536): B = 405708562 (mod 4831838208), clock 29, endpoint 32530025 + 387420489 z. -/
def route44 : Chain :=
  ⟨⟨405708562, 4831838208⟩, 29, [], 29⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 405708562 4831838208 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 5619 (mod 65536): B = 414334738 (mod 4831838208), clock 29, endpoint 3691298 + 43046721 z. -/
def route45 : Chain :=
  ⟨⟨414334738, 4831838208⟩, 29, [], 29⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 414334738 4831838208 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 5729 (mod 65536): B = 422444818 (mod 4831838208), clock 29, endpoint 33871952 + 387420489 z. -/
def route46 : Chain :=
  ⟨⟨422444818, 4831838208⟩, 29, [], 29⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 422444818 4831838208 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 5732 (mod 65536): B = 422666002 (mod 4831838208), clock 29, endpoint 3765521 + 43046721 z. -/
def route47 : Chain :=
  ⟨⟨422666002, 4831838208⟩, 29, [], 29⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 422666002 4831838208 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 5787 (mod 65536): B = 426721042 (mod 4831838208), clock 29, endpoint 102644462 + 1162261467 z. -/
def route48 : Chain :=
  ⟨⟨426721042, 4831838208⟩, 29, [], 29⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 426721042 4831838208 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 5869 (mod 65536): B = 432766738 (mod 4831838208), clock 29, endpoint 104098709 + 1162261467 z. -/
def route49 : Chain :=
  ⟨⟨432766738, 4831838208⟩, 29, [], 29⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 432766738 4831838208 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 5871 (mod 65536): B = 432914194 (mod 4831838208), clock 29, endpoint 11570465 + 129140163 z. -/
def route50 : Chain :=
  ⟨⟨432914194, 4831838208⟩, 29, [], 29⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 432914194 4831838208 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 6153 (mod 65536): B = 453705490 (mod 4831838208), clock 29, endpoint 12126152 + 129140163 z. -/
def route51 : Chain :=
  ⟨⟨453705490, 4831838208⟩, 29, [], 29⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 453705490 4831838208 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 6239 (mod 65536): B = 460046098 (mod 4831838208), clock 29, endpoint 36886853 + 387420489 z. -/
def route52 : Chain :=
  ⟨⟨460046098, 4831838208⟩, 29, [], 29⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 460046098 4831838208 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 6241 (mod 65536): B = 460193554 (mod 4831838208), clock 29, endpoint 4099853 + 43046721 z. -/
def route53 : Chain :=
  ⟨⟨460193554, 4831838208⟩, 29, [], 29⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 460193554 4831838208 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 6266 (mod 65536): B = 462036754 (mod 4831838208), clock 29, endpoint 12348821 + 129140163 z. -/
def route54 : Chain :=
  ⟨⟨462036754, 4831838208⟩, 29, [], 29⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 462036754 4831838208 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 6268 (mod 65536): B = 462184210 (mod 4831838208), clock 29, endpoint 12352763 + 129140163 z. -/
def route55 : Chain :=
  ⟨⟨462184210, 4831838208⟩, 29, [], 29⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 462184210 4831838208 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 6379 (mod 65536): B = 470368018 (mod 4831838208), clock 29, endpoint 12571490 + 129140163 z. -/
def route56 : Chain :=
  ⟨⟨470368018, 4831838208⟩, 29, [], 29⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 470368018 4831838208 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 6469 (mod 65536): B = 477003538 (mod 4831838208), clock 29, endpoint 38246510 + 387420489 z. -/
def route57 : Chain :=
  ⟨⟨477003538, 4831838208⟩, 29, [], 29⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 477003538 4831838208 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 6714 (mod 65536): B = 495066898 (mod 4831838208), clock 29, endpoint 39694844 + 387420489 z. -/
def route58 : Chain :=
  ⟨⟨495066898, 4831838208⟩, 29, [], 29⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 495066898 4831838208 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 6746 (mod 65536): B = 497426194 (mod 4831838208), clock 29, endpoint 39884015 + 387420489 z. -/
def route59 : Chain :=
  ⟨⟨497426194, 4831838208⟩, 29, [], 29⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 497426194 4831838208 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 6751 (mod 65536): B = 497794834 (mod 4831838208), clock 29, endpoint 4434842 + 43046721 z. -/
def route60 : Chain :=
  ⟨⟨497794834, 4831838208⟩, 29, [], 29⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 497794834 4831838208 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 6806 (mod 65536): B = 501849874 (mod 4831838208), clock 29, endpoint 4470968 + 43046721 z. -/
def route61 : Chain :=
  ⟨⟨501849874, 4831838208⟩, 29, [], 29⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 501849874 4831838208 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 6840 (mod 65536): B = 504356626 (mod 4831838208), clock 29, endpoint 40439702 + 387420489 z. -/
def route62 : Chain :=
  ⟨⟨504356626, 4831838208⟩, 29, [], 29⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 504356626 4831838208 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 6920 (mod 65536): B = 510254866 (mod 4831838208), clock 29, endpoint 4545848 + 43046721 z. -/
def route63 : Chain :=
  ⟨⟨510254866, 4831838208⟩, 29, [], 29⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 510254866 4831838208 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 6972 (mod 65536): B = 514088722 (mod 4831838208), clock 29, endpoint 370980263 + 3486784401 z. -/
def route64 : Chain :=
  ⟨⟨514088722, 4831838208⟩, 29, [], 29⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 514088722 4831838208 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 7133 (mod 65536): B = 525958930 (mod 4831838208), clock 29, endpoint 14057264 + 129140163 z. -/
def route65 : Chain :=
  ⟨⟨525958930, 4831838208⟩, 29, [], 29⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 525958930 4831838208 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 7179 (mod 65536): B = 529350418 (mod 4831838208), clock 29, endpoint 42443723 + 387420489 z. -/
def route66 : Chain :=
  ⟨⟨529350418, 4831838208⟩, 29, [], 29⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 529350418 4831838208 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 7303 (mod 65536): B = 538492690 (mod 4831838208), clock 29, endpoint 14392253 + 129140163 z. -/
def route67 : Chain :=
  ⟨⟨538492690, 4831838208⟩, 29, [], 29⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 538492690 4831838208 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 7642 (mod 65536): B = 563486482 (mod 4831838208), clock 29, endpoint 15060260 + 129140163 z. -/
def route68 : Chain :=
  ⟨⟨563486482, 4831838208⟩, 29, [], 29⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 563486482 4831838208 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 7736 (mod 65536): B = 570416914 (mod 4831838208), clock 29, endpoint 15245489 + 129140163 z. -/
def route69 : Chain :=
  ⟨⟨570416914, 4831838208⟩, 29, [], 29⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 570416914 4831838208 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 7768 (mod 65536): B = 572776210 (mod 4831838208), clock 29, endpoint 5102849 + 43046721 z. -/
def route70 : Chain :=
  ⟨⟨572776210, 4831838208⟩, 29, [], 29⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 572776210 4831838208 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 7908 (mod 65536): B = 583098130 (mod 4831838208), clock 29, endpoint 15584420 + 129140163 z. -/
def route71 : Chain :=
  ⟨⟨583098130, 4831838208⟩, 29, [], 29⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 583098130 4831838208 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 7934 (mod 65536): B = 585015058 (mod 4831838208), clock 29, endpoint 46906958 + 387420489 z. -/
def route72 : Chain :=
  ⟨⟨585015058, 4831838208⟩, 29, [], 29⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 585015058 4831838208 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 8310 (mod 65536): B = 612736786 (mod 4831838208), clock 29, endpoint 49129706 + 387420489 z. -/
def route73 : Chain :=
  ⟨⟨612736786, 4831838208⟩, 29, [], 29⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 612736786 4831838208 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 8360 (mod 65536): B = 616423186 (mod 4831838208), clock 29, endpoint 16475096 + 129140163 z. -/
def route74 : Chain :=
  ⟨⟨616423186, 4831838208⟩, 29, [], 29⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 616423186 4831838208 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 8415 (mod 65536): B = 620478226 (mod 4831838208), clock 29, endpoint 149251268 + 1162261467 z. -/
def route75 : Chain :=
  ⟨⟨620478226, 4831838208⟩, 29, [], 29⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 620478226 4831838208 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 8446 (mod 65536): B = 622763794 (mod 4831838208), clock 29, endpoint 5548187 + 43046721 z. -/
def route76 : Chain :=
  ⟨⟨622763794, 4831838208⟩, 29, [], 29⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 622763794 4831838208 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 8868 (mod 65536): B = 653877010 (mod 4831838208), clock 29, endpoint 17476121 + 129140163 z. -/
def route77 : Chain :=
  ⟨⟨653877010, 4831838208⟩, 29, [], 29⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 653877010 4831838208 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 9008 (mod 65536): B = 664198930 (mod 4831838208), clock 29, endpoint 53255981 + 387420489 z. -/
def route78 : Chain :=
  ⟨⟨664198930, 4831838208⟩, 29, [], 29⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 664198930 4831838208 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 9112 (mod 65536): B = 671866642 (mod 4831838208), clock 29, endpoint 17956928 + 129140163 z. -/
def route79 : Chain :=
  ⟨⟨671866642, 4831838208⟩, 29, [], 29⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 671866642 4831838208 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 9121 (mod 65536): B = 672530194 (mod 4831838208), clock 29, endpoint 53923988 + 387420489 z. -/
def route80 : Chain :=
  ⟨⟨672530194, 4831838208⟩, 29, [], 29⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 672530194 4831838208 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 9202 (mod 65536): B = 678502162 (mod 4831838208), clock 29, endpoint 54402824 + 387420489 z. -/
def route81 : Chain :=
  ⟨⟨678502162, 4831838208⟩, 29, [], 29⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 678502162 4831838208 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 9290 (mod 65536): B = 684990226 (mod 4831838208), clock 29, endpoint 494307380 + 3486784401 z. -/
def route82 : Chain :=
  ⟨⟨684990226, 4831838208⟩, 29, [], 29⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 684990226 4831838208 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 9328 (mod 65536): B = 687791890 (mod 4831838208), clock 29, endpoint 55147682 + 387420489 z. -/
def route83 : Chain :=
  ⟨⟨687791890, 4831838208⟩, 29, [], 29⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 687791890 4831838208 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 9432 (mod 65536): B = 695459602 (mod 4831838208), clock 29, endpoint 167287457 + 1162261467 z. -/
def route84 : Chain :=
  ⟨⟨695459602, 4831838208⟩, 29, [], 29⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 695459602 4831838208 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 9548 (mod 65536): B = 704012050 (mod 4831838208), clock 29, endpoint 18816077 + 129140163 z. -/
def route85 : Chain :=
  ⟨⟨704012050, 4831838208⟩, 29, [], 29⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 704012050 4831838208 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 9554 (mod 65536): B = 704454418 (mod 4831838208), clock 29, endpoint 56483696 + 387420489 z. -/
def route86 : Chain :=
  ⟨⟨704454418, 4831838208⟩, 29, [], 29⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 704454418 4831838208 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 9621 (mod 65536): B = 709394194 (mod 4831838208), clock 29, endpoint 18959924 + 129140163 z. -/
def route87 : Chain :=
  ⟨⟨709394194, 4831838208⟩, 29, [], 29⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 709394194 4831838208 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 9714 (mod 65536): B = 716250898 (mod 4831838208), clock 29, endpoint 172288640 + 1162261467 z. -/
def route88 : Chain :=
  ⟨⟨716250898, 4831838208⟩, 29, [], 29⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 716250898 4831838208 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 9771 (mod 65536): B = 720453394 (mod 4831838208), clock 29, endpoint 173299520 + 1162261467 z. -/
def route89 : Chain :=
  ⟨⟨720453394, 4831838208⟩, 29, [], 29⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 720453394 4831838208 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 9860 (mod 65536): B = 727015186 (mod 4831838208), clock 29, endpoint 6476960 + 43046721 z. -/
def route90 : Chain :=
  ⟨⟨727015186, 4831838208⟩, 29, [], 29⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 727015186 4831838208 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 10224 (mod 65536): B = 753852178 (mod 4831838208), clock 29, endpoint 20148149 + 129140163 z. -/
def route91 : Chain :=
  ⟨⟨753852178, 4831838208⟩, 29, [], 29⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 753852178 4831838208 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 10449 (mod 65536): B = 770440978 (mod 4831838208), clock 29, endpoint 1667912816 + 10460353203 z. -/
def route92 : Chain :=
  ⟨⟨770440978, 4831838208⟩, 29, [], 29⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 770440978 4831838208 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 10536 (mod 65536): B = 776855314 (mod 4831838208), clock 29, endpoint 62288858 + 387420489 z. -/
def route93 : Chain :=
  ⟨⟨776855314, 4831838208⟩, 29, [], 29⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 776855314 4831838208 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 10761 (mod 65536): B = 793444114 (mod 4831838208), clock 29, endpoint 63618959 + 387420489 z. -/
def route94 : Chain :=
  ⟨⟨793444114, 4831838208⟩, 29, [], 29⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 793444114 4831838208 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 10865 (mod 65536): B = 801111826 (mod 4831838208), clock 29, endpoint 21411254 + 129140163 z. -/
def route95 : Chain :=
  ⟨⟨801111826, 4831838208⟩, 29, [], 29⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 801111826 4831838208 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 11048 (mod 65536): B = 814604050 (mod 4831838208), clock 29, endpoint 7257287 + 43046721 z. -/
def route96 : Chain :=
  ⟨⟨814604050, 4831838208⟩, 29, [], 29⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 814604050 4831838208 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 11073 (mod 65536): B = 816447250 (mod 4831838208), clock 29, endpoint 21821123 + 129140163 z. -/
def route97 : Chain :=
  ⟨⟨816447250, 4831838208⟩, 29, [], 29⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 816447250 4831838208 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 11186 (mod 65536): B = 824778514 (mod 4831838208), clock 29, endpoint 22043792 + 129140163 z. -/
def route98 : Chain :=
  ⟨⟨824778514, 4831838208⟩, 29, [], 29⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 824778514 4831838208 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 11194 (mod 65536): B = 825368338 (mod 4831838208), clock 29, endpoint 66178667 + 387420489 z. -/
def route99 : Chain :=
  ⟨⟨825368338, 4831838208⟩, 29, [], 29⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 825368338 4831838208 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 11261 (mod 65536): B = 830308114 (mod 4831838208), clock 29, endpoint 22191581 + 129140163 z. -/
def route100 : Chain :=
  ⟨⟨830308114, 4831838208⟩, 29, [], 29⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 830308114 4831838208 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 11553 (mod 65536): B = 851836690 (mod 4831838208), clock 29, endpoint 68300921 + 387420489 z. -/
def route101 : Chain :=
  ⟨⟨851836690, 4831838208⟩, 29, [], 29⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 851836690 4831838208 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 11556 (mod 65536): B = 852057874 (mod 4831838208), clock 29, endpoint 7590962 + 43046721 z. -/
def route102 : Chain :=
  ⟨⟨852057874, 4831838208⟩, 29, [], 29⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 852057874 4831838208 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 11703 (mod 65536): B = 862895890 (mod 4831838208), clock 29, endpoint 69187655 + 387420489 z. -/
def route103 : Chain :=
  ⟨⟨862895890, 4831838208⟩, 29, [], 29⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 862895890 4831838208 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 11808 (mod 65536): B = 870637330 (mod 4831838208), clock 29, endpoint 23269457 + 129140163 z. -/
def route104 : Chain :=
  ⟨⟨870637330, 4831838208⟩, 29, [], 29⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 870637330 4831838208 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 11924 (mod 65536): B = 879189778 (mod 4831838208), clock 29, endpoint 23498039 + 129140163 z. -/
def route105 : Chain :=
  ⟨⟨879189778, 4831838208⟩, 29, [], 29⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 879189778 4831838208 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 12065 (mod 65536): B = 889585426 (mod 4831838208), clock 29, endpoint 7925294 + 43046721 z. -/
def route106 : Chain :=
  ⟨⟨889585426, 4831838208⟩, 29, [], 29⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 889585426 4831838208 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 12088 (mod 65536): B = 891281170 (mod 4831838208), clock 29, endpoint 71463608 + 387420489 z. -/
def route107 : Chain :=
  ⟨⟨891281170, 4831838208⟩, 29, [], 29⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 891281170 4831838208 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 12155 (mod 65536): B = 896220946 (mod 4831838208), clock 29, endpoint 71859683 + 387420489 z. -/
def route108 : Chain :=
  ⟨⟨896220946, 4831838208⟩, 29, [], 29⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 896220946 4831838208 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 12487 (mod 65536): B = 920698642 (mod 4831838208), clock 29, endpoint 24607442 + 129140163 z. -/
def route109 : Chain :=
  ⟨⟨920698642, 4831838208⟩, 29, [], 29⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 920698642 4831838208 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 12505 (mod 65536): B = 922025746 (mod 4831838208), clock 29, endpoint 24642911 + 129140163 z. -/
def route110 : Chain :=
  ⟨⟨922025746, 4831838208⟩, 29, [], 29⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 922025746 4831838208 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 12627 (mod 65536): B = 931020562 (mod 4831838208), clock 29, endpoint 74649944 + 387420489 z. -/
def route111 : Chain :=
  ⟨⟨931020562, 4831838208⟩, 29, [], 29⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 931020562 4831838208 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 13193 (mod 65536): B = 972750610 (mod 4831838208), clock 29, endpoint 77995892 + 387420489 z. -/
def route112 : Chain :=
  ⟨⟨972750610, 4831838208⟩, 29, [], 29⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 972750610 4831838208 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 13240 (mod 65536): B = 976215826 (mod 4831838208), clock 29, endpoint 26091245 + 129140163 z. -/
def route113 : Chain :=
  ⟨⟨976215826, 4831838208⟩, 29, [], 29⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 976215826 4831838208 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 13460 (mod 65536): B = 992435986 (mod 4831838208), clock 29, endpoint 2947196 + 14348907 z. -/
def route114 : Chain :=
  ⟨⟨992435986, 4831838208⟩, 29, [], 29⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 992435986 4831838208 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 13616 (mod 65536): B = 1003937554 (mod 4831838208), clock 29, endpoint 241489451 + 1162261467 z. -/
def route115 : Chain :=
  ⟨⟨1003937554, 4831838208⟩, 29, [], 29⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1003937554 4831838208 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 13691 (mod 65536): B = 1009467154 (mod 4831838208), clock 29, endpoint 242819552 + 1162261467 z. -/
def route116 : Chain :=
  ⟨⟨1009467154, 4831838208⟩, 29, [], 29⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1009467154 4831838208 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 13705 (mod 65536): B = 1010499346 (mod 4831838208), clock 29, endpoint 9002513 + 43046721 z. -/
def route117 : Chain :=
  ⟨⟨1010499346, 4831838208⟩, 29, [], 29⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1010499346 4831838208 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 13764 (mod 65536): B = 1014849298 (mod 4831838208), clock 29, endpoint 9041267 + 43046721 z. -/
def route118 : Chain :=
  ⟨⟨1014849298, 4831838208⟩, 29, [], 29⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1014849298 4831838208 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 13799 (mod 65536): B = 1017429778 (mod 4831838208), clock 29, endpoint 3021419 + 14348907 z. -/
def route119 : Chain :=
  ⟨⟨1017429778, 4831838208⟩, 29, [], 29⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1017429778 4831838208 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 13933 (mod 65536): B = 1027309330 (mod 4831838208), clock 29, endpoint 82370450 + 387420489 z. -/
def route120 : Chain :=
  ⟨⟨1027309330, 4831838208⟩, 29, [], 29⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1027309330 4831838208 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 14127 (mod 65536): B = 1041612562 (mod 4831838208), clock 29, endpoint 27839099 + 129140163 z. -/
def route121 : Chain :=
  ⟨⟨1041612562, 4831838208⟩, 29, [], 29⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1041612562 4831838208 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 14197 (mod 65536): B = 1046773522 (mod 4831838208), clock 29, endpoint 83931104 + 387420489 z. -/
def route122 : Chain :=
  ⟨⟨1046773522, 4831838208⟩, 29, [], 29⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1046773522 4831838208 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 14353 (mod 65536): B = 1058275090 (mod 4831838208), clock 29, endpoint 28284437 + 129140163 z. -/
def route123 : Chain :=
  ⟨⟨1058275090, 4831838208⟩, 29, [], 29⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1058275090 4831838208 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 14530 (mod 65536): B = 1071324946 (mod 4831838208), clock 29, endpoint 85899656 + 387420489 z. -/
def route124 : Chain :=
  ⟨⟨1071324946, 4831838208⟩, 29, [], 29⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1071324946 4831838208 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 14562 (mod 65536): B = 1073684242 (mod 4831838208), clock 29, endpoint 258266477 + 1162261467 z. -/
def route125 : Chain :=
  ⟨⟨1073684242, 4831838208⟩, 29, [], 29⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1073684242 4831838208 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 14692 (mod 65536): B = 1083268882 (mod 4831838208), clock 29, endpoint 28952444 + 129140163 z. -/
def route126 : Chain :=
  ⟨⟨1083268882, 4831838208⟩, 29, [], 29⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1083268882 4831838208 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 14710 (mod 65536): B = 1084595986 (mod 4831838208), clock 29, endpoint 28987913 + 129140163 z. -/
def route127 : Chain :=
  ⟨⟨1084595986, 4831838208⟩, 29, [], 29⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1084595986 4831838208 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 14780 (mod 65536): B = 1089756946 (mod 4831838208), clock 29, endpoint 9708617 + 43046721 z. -/
def route128 : Chain :=
  ⟨⟨1089756946, 4831838208⟩, 29, [], 29⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1089756946 4831838208 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 14800 (mod 65536): B = 1091231506 (mod 4831838208), clock 29, endpoint 87495779 + 387420489 z. -/
def route129 : Chain :=
  ⟨⟨1091231506, 4831838208⟩, 29, [], 29⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1091231506 4831838208 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 14832 (mod 65536): B = 1093590802 (mod 4831838208), clock 29, endpoint 87684950 + 387420489 z. -/
def route130 : Chain :=
  ⟨⟨1093590802, 4831838208⟩, 29, [], 29⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1093590802 4831838208 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 14875 (mod 65536): B = 1096761106 (mod 4831838208), clock 29, endpoint 791452316 + 3486784401 z. -/
def route131 : Chain :=
  ⟨⟨1096761106, 4831838208⟩, 29, [], 29⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1096761106 4831838208 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 15045 (mod 65536): B = 1109294866 (mod 4831838208), clock 29, endpoint 88944113 + 387420489 z. -/
def route132 : Chain :=
  ⟨⟨1109294866, 4831838208⟩, 29, [], 29⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1109294866 4831838208 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 15058 (mod 65536): B = 1110253330 (mod 4831838208), clock 29, endpoint 89020964 + 387420489 z. -/
def route133 : Chain :=
  ⟨⟨1110253330, 4831838208⟩, 29, [], 29⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1110253330 4831838208 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 15119 (mod 65536): B = 1114750738 (mod 4831838208), clock 29, endpoint 9931286 + 43046721 z. -/
def route134 : Chain :=
  ⟨⟨1114750738, 4831838208⟩, 29, [], 29⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1114750738 4831838208 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 15171 (mod 65536): B = 1118584594 (mod 4831838208), clock 29, endpoint 89688971 + 387420489 z. -/
def route135 : Chain :=
  ⟨⟨1118584594, 4831838208⟩, 29, [], 29⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1118584594 4831838208 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 15175 (mod 65536): B = 1118879506 (mod 4831838208), clock 29, endpoint 9968069 + 43046721 z. -/
def route136 : Chain :=
  ⟨⟨1118879506, 4831838208⟩, 29, [], 29⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1118879506 4831838208 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 15314 (mod 65536): B = 1129127698 (mod 4831838208), clock 29, endpoint 30178109 + 129140163 z. -/
def route137 : Chain :=
  ⟨⟨1129127698, 4831838208⟩, 29, [], 29⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1129127698 4831838208 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 15416 (mod 65536): B = 1136647954 (mod 4831838208), clock 29, endpoint 91137305 + 387420489 z. -/
def route138 : Chain :=
  ⟨⟨1136647954, 4831838208⟩, 29, [], 29⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1136647954 4831838208 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 15937 (mod 65536): B = 1175060242 (mod 4831838208), clock 29, endpoint 31405745 + 129140163 z. -/
def route139 : Chain :=
  ⟨⟨1175060242, 4831838208⟩, 29, [], 29⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1175060242 4831838208 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 16336 (mod 65536): B = 1204477714 (mod 4831838208), clock 29, endpoint 289727840 + 1162261467 z. -/
def route140 : Chain :=
  ⟨⟨1204477714, 4831838208⟩, 29, [], 29⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1204477714 4831838208 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 16445 (mod 65536): B = 1212514066 (mod 4831838208), clock 29, endpoint 32406770 + 129140163 z. -/
def route141 : Chain :=
  ⟨⟨1212514066, 4831838208⟩, 29, [], 29⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1212514066 4831838208 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 16666 (mod 65536): B = 1228807954 (mod 4831838208), clock 29, endpoint 98526764 + 387420489 z. -/
def route142 : Chain :=
  ⟨⟨1228807954, 4831838208⟩, 29, [], 29⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1228807954 4831838208 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 16815 (mod 65536): B = 1239793426 (mod 4831838208), clock 29, endpoint 11045288 + 43046721 z. -/
def route143 : Chain :=
  ⟨⟨1239793426, 4831838208⟩, 29, [], 29⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1239793426 4831838208 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 16844 (mod 65536): B = 1241931538 (mod 4831838208), clock 29, endpoint 33193010 + 129140163 z. -/
def route144 : Chain :=
  ⟨⟨1241931538, 4831838208⟩, 29, [], 29⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1241931538 4831838208 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 16867 (mod 65536): B = 1243627282 (mod 4831838208), clock 29, endpoint 897434903 + 3486784401 z. -/
def route145 : Chain :=
  ⟨⟨1243627282, 4831838208⟩, 29, [], 29⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1243627282 4831838208 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 16914 (mod 65536): B = 1247092498 (mod 4831838208), clock 29, endpoint 299978498 + 1162261467 z. -/
def route146 : Chain :=
  ⟨⟨1247092498, 4831838208⟩, 29, [], 29⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1247092498 4831838208 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 17018 (mod 65536): B = 1254760210 (mod 4831838208), clock 29, endpoint 100607636 + 387420489 z. -/
def route147 : Chain :=
  ⟨⟨1254760210, 4831838208⟩, 29, [], 29⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1254760210 4831838208 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 17044 (mod 65536): B = 1256677138 (mod 4831838208), clock 29, endpoint 11195705 + 43046721 z. -/
def route148 : Chain :=
  ⟨⟨1256677138, 4831838208⟩, 29, [], 29⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1256677138 4831838208 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 17115 (mod 65536): B = 1261911826 (mod 4831838208), clock 29, endpoint 303543173 + 1162261467 z. -/
def route149 : Chain :=
  ⟨⟨1261911826, 4831838208⟩, 29, [], 29⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1261911826 4831838208 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 17178 (mod 65536): B = 1266556690 (mod 4831838208), clock 29, endpoint 304660460 + 1162261467 z. -/
def route150 : Chain :=
  ⟨⟨1266556690, 4831838208⟩, 29, [], 29⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1266556690 4831838208 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 17183 (mod 65536): B = 1266925330 (mod 4831838208), clock 29, endpoint 33861017 + 129140163 z. -/
def route151 : Chain :=
  ⟨⟨1266925330, 4831838208⟩, 29, [], 29⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1266925330 4831838208 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 17235 (mod 65536): B = 1270759186 (mod 4831838208), clock 29, endpoint 305671340 + 1162261467 z. -/
def route152 : Chain :=
  ⟨⟨1270759186, 4831838208⟩, 29, [], 29⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1270759186 4831838208 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 17301 (mod 65536): B = 1275625234 (mod 4831838208), clock 29, endpoint 102280610 + 387420489 z. -/
def route153 : Chain :=
  ⟨⟨1275625234, 4831838208⟩, 29, [], 29⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1275625234 4831838208 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 17406 (mod 65536): B = 1283366674 (mod 4831838208), clock 29, endpoint 34300442 + 129140163 z. -/
def route154 : Chain :=
  ⟨⟨1283366674, 4831838208⟩, 29, [], 29⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1283366674 4831838208 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 17476 (mod 65536): B = 1288527634 (mod 4831838208), clock 29, endpoint 3826487 + 14348907 z. -/
def route155 : Chain :=
  ⟨⟨1288527634, 4831838208⟩, 29, [], 29⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1288527634 4831838208 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 17910 (mod 65536): B = 1320525586 (mod 4831838208), clock 29, endpoint 105880754 + 387420489 z. -/
def route156 : Chain :=
  ⟨⟨1320525586, 4831838208⟩, 29, [], 29⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1320525586 4831838208 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 18026 (mod 65536): B = 1329078034 (mod 4831838208), clock 29, endpoint 2877295385 + 10460353203 z. -/
def route157 : Chain :=
  ⟨⟨1329078034, 4831838208⟩, 29, [], 29⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1329078034 4831838208 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 18225 (mod 65536): B = 1343749906 (mod 4831838208), clock 29, endpoint 107742899 + 387420489 z. -/
def route158 : Chain :=
  ⟨⟨1343749906, 4831838208⟩, 29, [], 29⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1343749906 4831838208 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 18311 (mod 65536): B = 1350090514 (mod 4831838208), clock 29, endpoint 36083765 + 129140163 z. -/
def route159 : Chain :=
  ⟨⟨1350090514, 4831838208⟩, 29, [], 29⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1350090514 4831838208 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 18380 (mod 65536): B = 1355177746 (mod 4831838208), clock 29, endpoint 4024415 + 14348907 z. -/
def route160 : Chain :=
  ⟨⟨1355177746, 4831838208⟩, 29, [], 29⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1355177746 4831838208 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 18422 (mod 65536): B = 1358274322 (mod 4831838208), clock 29, endpoint 326722430 + 1162261467 z. -/
def route161 : Chain :=
  ⟨⟨1358274322, 4831838208⟩, 29, [], 29⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1358274322 4831838208 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 18442 (mod 65536): B = 1359748882 (mod 4831838208), clock 29, endpoint 36341903 + 129140163 z. -/
def route162 : Chain :=
  ⟨⟨1359748882, 4831838208⟩, 29, [], 29⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1359748882 4831838208 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 18650 (mod 65536): B = 1375084306 (mod 4831838208), clock 29, endpoint 36751772 + 129140163 z. -/
def route163 : Chain :=
  ⟨⟨1375084306, 4831838208⟩, 29, [], 29⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1375084306 4831838208 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 18719 (mod 65536): B = 1380171538 (mod 4831838208), clock 29, endpoint 4098638 + 14348907 z. -/
def route164 : Chain :=
  ⟨⟨1380171538, 4831838208⟩, 29, [], 29⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1380171538 4831838208 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 18827 (mod 65536): B = 1388134162 (mod 4831838208), clock 29, endpoint 1001714951 + 3486784401 z. -/
def route165 : Chain :=
  ⟨⟨1388134162, 4831838208⟩, 29, [], 29⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1388134162 4831838208 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 18904 (mod 65536): B = 1393811218 (mod 4831838208), clock 29, endpoint 111756854 + 387420489 z. -/
def route166 : Chain :=
  ⟨⟨1393811218, 4831838208⟩, 29, [], 29⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1393811218 4831838208 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 18964 (mod 65536): B = 1398234898 (mod 4831838208), clock 29, endpoint 12456839 + 43046721 z. -/
def route167 : Chain :=
  ⟨⟨1398234898, 4831838208⟩, 29, [], 29⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1398234898 4831838208 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 18997 (mod 65536): B = 1400667922 (mod 4831838208), clock 29, endpoint 112306628 + 387420489 z. -/
def route168 : Chain :=
  ⟨⟨1400667922, 4831838208⟩, 29, [], 29⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1400667922 4831838208 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 19133 (mod 65536): B = 1410694930 (mod 4831838208), clock 29, endpoint 12567845 + 43046721 z. -/
def route169 : Chain :=
  ⟨⟨1410694930, 4831838208⟩, 29, [], 29⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1410694930 4831838208 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 19217 (mod 65536): B = 1416888082 (mod 4831838208), clock 29, endpoint 37869059 + 129140163 z. -/
def route170 : Chain :=
  ⟨⟨1416888082, 4831838208⟩, 29, [], 29⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1416888082 4831838208 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 19246 (mod 65536): B = 1419026194 (mod 4831838208), clock 29, endpoint 12642068 + 43046721 z. -/
def route171 : Chain :=
  ⟨⟨1419026194, 4831838208⟩, 29, [], 29⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1419026194 4831838208 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 19416 (mod 65536): B = 1431559954 (mod 4831838208), clock 29, endpoint 12753731 + 43046721 z. -/
def route172 : Chain :=
  ⟨⟨1431559954, 4831838208⟩, 29, [], 29⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1431559954 4831838208 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 19443 (mod 65536): B = 1433550610 (mod 4831838208), clock 29, endpoint 38314397 + 129140163 z. -/
def route173 : Chain :=
  ⟨⟨1433550610, 4831838208⟩, 29, [], 29⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1433550610 4831838208 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 19506 (mod 65536): B = 1438195474 (mod 4831838208), clock 29, endpoint 115315616 + 387420489 z. -/
def route174 : Chain :=
  ⟨⟨1438195474, 4831838208⟩, 29, [], 29⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1438195474 4831838208 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 19556 (mod 65536): B = 1441881874 (mod 4831838208), clock 29, endpoint 38537066 + 129140163 z. -/
def route175 : Chain :=
  ⟨⟨1441881874, 4831838208⟩, 29, [], 29⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1441881874 4831838208 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 19588 (mod 65536): B = 1444241170 (mod 4831838208), clock 29, endpoint 12866708 + 43046721 z. -/
def route176 : Chain :=
  ⟨⟨1444241170, 4831838208⟩, 29, [], 29⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1444241170 4831838208 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 19951 (mod 65536): B = 1471004434 (mod 4831838208), clock 29, endpoint 39315422 + 129140163 z. -/
def route177 : Chain :=
  ⟨⟨1471004434, 4831838208⟩, 29, [], 29⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1471004434 4831838208 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 20005 (mod 65536): B = 1474985746 (mod 4831838208), clock 29, endpoint 3193168169 + 10460353203 z. -/
def route178 : Chain :=
  ⟨⟨1474985746, 4831838208⟩, 29, [], 29⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1474985746 4831838208 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 20195 (mod 65536): B = 1488994066 (mod 4831838208), clock 29, endpoint 39796229 + 129140163 z. -/
def route179 : Chain :=
  ⟨⟨1488994066, 4831838208⟩, 29, [], 29⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1488994066 4831838208 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 20269 (mod 65536): B = 1494449938 (mod 4831838208), clock 29, endpoint 359478425 + 1162261467 z. -/
def route180 : Chain :=
  ⟨⟨1494449938, 4831838208⟩, 29, [], 29⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1494449938 4831838208 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 20317 (mod 65536): B = 1497988882 (mod 4831838208), clock 29, endpoint 120109898 + 387420489 z. -/
def route181 : Chain :=
  ⟨⟨1497988882, 4831838208⟩, 29, [], 29⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1497988882 4831838208 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 20421 (mod 65536): B = 1505656594 (mod 4831838208), clock 29, endpoint 40241567 + 129140163 z. -/
def route182 : Chain :=
  ⟨⟨1505656594, 4831838208⟩, 29, [], 29⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1505656594 4831838208 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 20460 (mod 65536): B = 1508531986 (mod 4831838208), clock 29, endpoint 40318418 + 129140163 z. -/
def route183 : Chain :=
  ⟨⟨1508531986, 4831838208⟩, 29, [], 29⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1508531986 4831838208 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 20591 (mod 65536): B = 1518190354 (mod 4831838208), clock 29, endpoint 40576556 + 129140163 z. -/
def route184 : Chain :=
  ⟨⟨1518190354, 4831838208⟩, 29, [], 29⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1518190354 4831838208 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 20599 (mod 65536): B = 1518780178 (mod 4831838208), clock 29, endpoint 1095992633 + 3486784401 z. -/
def route185 : Chain :=
  ⟨⟨1518780178, 4831838208⟩, 29, [], 29⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1518780178 4831838208 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 20604 (mod 65536): B = 1519148818 (mod 4831838208), clock 29, endpoint 13534058 + 43046721 z. -/
def route186 : Chain :=
  ⟨⟨1519148818, 4831838208⟩, 29, [], 29⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1519148818 4831838208 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 20637 (mod 65536): B = 1521581842 (mod 4831838208), clock 29, endpoint 122001599 + 387420489 z. -/
def route187 : Chain :=
  ⟨⟨1521581842, 4831838208⟩, 29, [], 29⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1521581842 4831838208 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 21025 (mod 65536): B = 1550188306 (mod 4831838208), clock 29, endpoint 41431763 + 129140163 z. -/
def route188 : Chain :=
  ⟨⟨1550188306, 4831838208⟩, 29, [], 29⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1550188306 4831838208 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 21033 (mod 65536): B = 1550778130 (mod 4831838208), clock 29, endpoint 124342580 + 387420489 z. -/
def route189 : Chain :=
  ⟨⟨1550778130, 4831838208⟩, 29, [], 29⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1550778130 4831838208 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 21533 (mod 65536): B = 1587642130 (mod 4831838208), clock 29, endpoint 42432788 + 129140163 z. -/
def route190 : Chain :=
  ⟨⟨1587642130, 4831838208⟩, 29, [], 29⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1587642130 4831838208 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 21704 (mod 65536): B = 1600249618 (mod 4831838208), clock 29, endpoint 42769748 + 129140163 z. -/
def route191 : Chain :=
  ⟨⟨1600249618, 4831838208⟩, 29, [], 29⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1600249618 4831838208 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 21732 (mod 65536): B = 1602314002 (mod 4831838208), clock 29, endpoint 128474768 + 387420489 z. -/
def route192 : Chain :=
  ⟨⟨1602314002, 4831838208⟩, 29, [], 29⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1602314002 4831838208 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 21930 (mod 65536): B = 1616912146 (mod 4831838208), clock 29, endpoint 43215086 + 129140163 z. -/
def route193 : Chain :=
  ⟨⟨1616912146, 4831838208⟩, 29, [], 29⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1616912146 4831838208 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 21964 (mod 65536): B = 1619418898 (mod 4831838208), clock 29, endpoint 14427362 + 43046721 z. -/
def route194 : Chain :=
  ⟨⟨1619418898, 4831838208⟩, 29, [], 29⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1619418898 4831838208 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 22244 (mod 65536): B = 1640062738 (mod 4831838208), clock 29, endpoint 14611277 + 43046721 z. -/
def route195 : Chain :=
  ⟨⟨1640062738, 4831838208⟩, 29, [], 29⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1640062738 4831838208 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 22268 (mod 65536): B = 1641832210 (mod 4831838208), clock 29, endpoint 394930100 + 1162261467 z. -/
def route196 : Chain :=
  ⟨⟨1641832210, 4831838208⟩, 29, [], 29⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1641832210 4831838208 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 22269 (mod 65536): B = 1641905938 (mod 4831838208), clock 29, endpoint 43883093 + 129140163 z. -/
def route197 : Chain :=
  ⟨⟨1641905938, 4831838208⟩, 29, [], 29⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1641905938 4831838208 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 22296 (mod 65536): B = 1643896594 (mod 4831838208), clock 29, endpoint 131808890 + 387420489 z. -/
def route198 : Chain :=
  ⟨⟨1643896594, 4831838208⟩, 29, [], 29⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1643896594 4831838208 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 22303 (mod 65536): B = 1644412690 (mod 4831838208), clock 29, endpoint 14650031 + 43046721 z. -/
def route199 : Chain :=
  ⟨⟨1644412690, 4831838208⟩, 29, [], 29⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1644412690 4831838208 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 22522 (mod 65536): B = 1660559122 (mod 4831838208), clock 29, endpoint 133144904 + 387420489 z. -/
def route200 : Chain :=
  ⟨⟨1660559122, 4831838208⟩, 29, [], 29⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1660559122 4831838208 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 22551 (mod 65536): B = 1662697234 (mod 4831838208), clock 29, endpoint 44438780 + 129140163 z. -/
def route201 : Chain :=
  ⟨⟨1662697234, 4831838208⟩, 29, [], 29⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1662697234 4831838208 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 22581 (mod 65536): B = 1664909074 (mod 4831838208), clock 29, endpoint 400481057 + 1162261467 z. -/
def route202 : Chain :=
  ⟨⟨1664909074, 4831838208⟩, 29, [], 29⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1664909074 4831838208 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 22635 (mod 65536): B = 1668890386 (mod 4831838208), clock 29, endpoint 133812911 + 387420489 z. -/
def route203 : Chain :=
  ⟨⟨1668890386, 4831838208⟩, 29, [], 29⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1668890386 4831838208 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 22696 (mod 65536): B = 1673387794 (mod 4831838208), clock 29, endpoint 14908169 + 43046721 z. -/
def route204 : Chain :=
  ⟨⟨1673387794, 4831838208⟩, 29, [], 29⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1673387794 4831838208 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 22778 (mod 65536): B = 1679433490 (mod 4831838208), clock 29, endpoint 44886089 + 129140163 z. -/
def route205 : Chain :=
  ⟨⟨1679433490, 4831838208⟩, 29, [], 29⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1679433490 4831838208 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 22833 (mod 65536): B = 1683488530 (mod 4831838208), clock 29, endpoint 404950205 + 1162261467 z. -/
def route206 : Chain :=
  ⟨⟨1683488530, 4831838208⟩, 29, [], 29⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1683488530 4831838208 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 23173 (mod 65536): B = 1708556050 (mod 4831838208), clock 29, endpoint 45664445 + 129140163 z. -/
def route207 : Chain :=
  ⟨⟨1708556050, 4831838208⟩, 29, [], 29⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1708556050 4831838208 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 23884 (mod 65536): B = 1760976658 (mod 4831838208), clock 29, endpoint 15688496 + 43046721 z. -/
def route208 : Chain :=
  ⟨⟨1760976658, 4831838208⟩, 29, [], 29⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1760976658 4831838208 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 23927 (mod 65536): B = 1764146962 (mod 4831838208), clock 29, endpoint 47150219 + 129140163 z. -/
def route209 : Chain :=
  ⟨⟨1764146962, 4831838208⟩, 29, [], 29⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1764146962 4831838208 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 24378 (mod 65536): B = 1797398290 (mod 4831838208), clock 29, endpoint 432350318 + 1162261467 z. -/
def route210 : Chain :=
  ⟨⟨1797398290, 4831838208⟩, 29, [], 29⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1797398290 4831838208 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 24392 (mod 65536): B = 1798430482 (mod 4831838208), clock 29, endpoint 16022171 + 43046721 z. -/
def route211 : Chain :=
  ⟨⟨1798430482, 4831838208⟩, 29, [], 29⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1798430482 4831838208 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 24501 (mod 65536): B = 1806466834 (mod 4831838208), clock 29, endpoint 144843896 + 387420489 z. -/
def route212 : Chain :=
  ⟨⟨1806466834, 4831838208⟩, 29, [], 29⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1806466834 4831838208 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 24507 (mod 65536): B = 1806909202 (mod 4831838208), clock 29, endpoint 144879365 + 387420489 z. -/
def route213 : Chain :=
  ⟨⟨1806909202, 4831838208⟩, 29, [], 29⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1806909202 4831838208 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 24508 (mod 65536): B = 1806982930 (mod 4831838208), clock 29, endpoint 16098365 + 43046721 z. -/
def route214 : Chain :=
  ⟨⟨1806982930, 4831838208⟩, 29, [], 29⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1806982930 4831838208 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 24549 (mod 65536): B = 1810005778 (mod 4831838208), clock 29, endpoint 48375884 + 129140163 z. -/
def route215 : Chain :=
  ⟨⟨1810005778, 4831838208⟩, 29, [], 29⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1810005778 4831838208 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 24557 (mod 65536): B = 1810595602 (mod 4831838208), clock 29, endpoint 1306574489 + 3486784401 z. -/
def route216 : Chain :=
  ⟨⟨1810595602, 4831838208⟩, 29, [], 29⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1810595602 4831838208 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 24579 (mod 65536): B = 1812217618 (mod 4831838208), clock 29, endpoint 435914993 + 1162261467 z. -/
def route217 : Chain :=
  ⟨⟨1812217618, 4831838208⟩, 29, [], 29⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1812217618 4831838208 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 24728 (mod 65536): B = 1823203090 (mod 4831838208), clock 29, endpoint 146185823 + 387420489 z. -/
def route218 : Chain :=
  ⟨⟨1823203090, 4831838208⟩, 29, [], 29⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1823203090 4831838208 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 24887 (mod 65536): B = 1834925842 (mod 4831838208), clock 29, endpoint 441377282 + 1162261467 z. -/
def route219 : Chain :=
  ⟨⟨1834925842, 4831838208⟩, 29, [], 29⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1834925842 4831838208 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 24909 (mod 65536): B = 1836547858 (mod 4831838208), clock 29, endpoint 147255815 + 387420489 z. -/
def route220 : Chain :=
  ⟨⟨1836547858, 4831838208⟩, 29, [], 29⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1836547858 4831838208 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 24925 (mod 65536): B = 1837727506 (mod 4831838208), clock 29, endpoint 442051202 + 1162261467 z. -/
def route221 : Chain :=
  ⟨⟨1837727506, 4831838208⟩, 29, [], 29⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1837727506 4831838208 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 25104 (mod 65536): B = 1850924818 (mod 4831838208), clock 29, endpoint 148408571 + 387420489 z. -/
def route222 : Chain :=
  ⟨⟨1850924818, 4831838208⟩, 29, [], 29⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1850924818 4831838208 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 25240 (mod 65536): B = 1860951826 (mod 4831838208), clock 29, endpoint 16579172 + 43046721 z. -/
def route223 : Chain :=
  ⟨⟨1860951826, 4831838208⟩, 29, [], 29⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1860951826 4831838208 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 25662 (mod 65536): B = 1892065042 (mod 4831838208), clock 29, endpoint 50569076 + 129140163 z. -/
def route224 : Chain :=
  ⟨⟨1892065042, 4831838208⟩, 29, [], 29⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1892065042 4831838208 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 25802 (mod 65536): B = 1902386962 (mod 4831838208), clock 29, endpoint 152534846 + 387420489 z. -/
def route225 : Chain :=
  ⟨⟨1902386962, 4831838208⟩, 29, [], 29⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1902386962 4831838208 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 25888 (mod 65536): B = 1908727570 (mod 4831838208), clock 29, endpoint 51014414 + 129140163 z. -/
def route226 : Chain :=
  ⟨⟨1908727570, 4831838208⟩, 29, [], 29⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1908727570 4831838208 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 25906 (mod 65536): B = 1910054674 (mod 4831838208), clock 29, endpoint 51049883 + 129140163 z. -/
def route227 : Chain :=
  ⟨⟨1910054674, 4831838208⟩, 29, [], 29⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1910054674 4831838208 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 26032 (mod 65536): B = 1919344402 (mod 4831838208), clock 29, endpoint 17099390 + 43046721 z. -/
def route228 : Chain :=
  ⟨⟨1919344402, 4831838208⟩, 29, [], 29⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1919344402 4831838208 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 26239 (mod 65536): B = 1934606098 (mod 4831838208), clock 29, endpoint 1915040 + 4782969 z. -/
def route229 : Chain :=
  ⟨⟨1934606098, 4831838208⟩, 29, [], 29⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1934606098 4831838208 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 26373 (mod 65536): B = 1944485650 (mod 4831838208), clock 29, endpoint 155910350 + 387420489 z. -/
def route230 : Chain :=
  ⟨⟨1944485650, 4831838208⟩, 29, [], 29⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1944485650 4831838208 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 26481 (mod 65536): B = 1952448274 (mod 4831838208), clock 29, endpoint 156548801 + 387420489 z. -/
def route231 : Chain :=
  ⟨⟨1952448274, 4831838208⟩, 29, [], 29⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1952448274 4831838208 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 26509 (mod 65536): B = 1954512658 (mod 4831838208), clock 29, endpoint 52238108 + 129140163 z. -/
def route232 : Chain :=
  ⟨⟨1954512658, 4831838208⟩, 29, [], 29⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1954512658 4831838208 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 26528 (mod 65536): B = 1955913490 (mod 4831838208), clock 29, endpoint 52275548 + 129140163 z. -/
def route233 : Chain :=
  ⟨⟨1955913490, 4831838208⟩, 29, [], 29⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1955913490 4831838208 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 26794 (mod 65536): B = 1975525138 (mod 4831838208), clock 29, endpoint 52799708 + 129140163 z. -/
def route234 : Chain :=
  ⟨⟨1975525138, 4831838208⟩, 29, [], 29⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1975525138 4831838208 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 26970 (mod 65536): B = 1988501266 (mod 4831838208), clock 29, endpoint 159439556 + 387420489 z. -/
def route235 : Chain :=
  ⟨⟨1988501266, 4831838208⟩, 29, [], 29⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1988501266 4831838208 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 26993 (mod 65536): B = 1990197010 (mod 4831838208), clock 29, endpoint 17730614 + 43046721 z. -/
def route236 : Chain :=
  ⟨⟨1990197010, 4831838208⟩, 29, [], 29⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1990197010 4831838208 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 27067 (mod 65536): B = 1995652882 (mod 4831838208), clock 29, endpoint 480038933 + 1162261467 z. -/
def route237 : Chain :=
  ⟨⟨1995652882, 4831838208⟩, 29, [], 29⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1995652882 4831838208 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 27159 (mod 65536): B = 2002435858 (mod 4831838208), clock 29, endpoint 160556843 + 387420489 z. -/
def route238 : Chain :=
  ⟨⟨2002435858, 4831838208⟩, 29, [], 29⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2002435858 4831838208 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 27433 (mod 65536): B = 2022637330 (mod 4831838208), clock 29, endpoint 54058871 + 129140163 z. -/
def route239 : Chain :=
  ⟨⟨2022637330, 4831838208⟩, 29, [], 29⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2022637330 4831838208 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 27875 (mod 65536): B = 2055225106 (mod 4831838208), clock 29, endpoint 164789525 + 387420489 z. -/
def route240 : Chain :=
  ⟨⟨2055225106, 4831838208⟩, 29, [], 29⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2055225106 4831838208 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 27881 (mod 65536): B = 2055667474 (mod 4831838208), clock 29, endpoint 164824994 + 387420489 z. -/
def route241 : Chain :=
  ⟨⟨2055667474, 4831838208⟩, 29, [], 29⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2055667474 4831838208 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 27885 (mod 65536): B = 2055962386 (mod 4831838208), clock 29, endpoint 54949547 + 129140163 z. -/
def route242 : Chain :=
  ⟨⟨2055962386, 4831838208⟩, 29, [], 29⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2055962386 4831838208 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 27998 (mod 65536): B = 2064293650 (mod 4831838208), clock 29, endpoint 55172216 + 129140163 z. -/
def route243 : Chain :=
  ⟨⟨2064293650, 4831838208⟩, 29, [], 29⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2064293650 4831838208 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 28101 (mod 65536): B = 2071887634 (mod 4831838208), clock 29, endpoint 166125539 + 387420489 z. -/
def route244 : Chain :=
  ⟨⟨2071887634, 4831838208⟩, 29, [], 29⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2071887634 4831838208 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 28121 (mod 65536): B = 2073362194 (mod 4831838208), clock 29, endpoint 166243772 + 387420489 z. -/
def route245 : Chain :=
  ⟨⟨2073362194, 4831838208⟩, 29, [], 29⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2073362194 4831838208 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 28261 (mod 65536): B = 2083684114 (mod 4831838208), clock 29, endpoint 501214169 + 1162261467 z. -/
def route246 : Chain :=
  ⟨⟨2083684114, 4831838208⟩, 29, [], 29⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2083684114 4831838208 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 28350 (mod 65536): B = 2090245906 (mod 4831838208), clock 29, endpoint 18621947 + 43046721 z. -/
def route247 : Chain :=
  ⟨⟨2090245906, 4831838208⟩, 29, [], 29⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2090245906 4831838208 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 28619 (mod 65536): B = 2110078738 (mod 4831838208), clock 29, endpoint 507563192 + 1162261467 z. -/
def route248 : Chain :=
  ⟨⟨2110078738, 4831838208⟩, 29, [], 29⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2110078738 4831838208 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 28633 (mod 65536): B = 2111110930 (mod 4831838208), clock 29, endpoint 18807833 + 43046721 z. -/
def route249 : Chain :=
  ⟨⟨2111110930, 4831838208⟩, 29, [], 29⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2111110930 4831838208 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 28771 (mod 65536): B = 2121285394 (mod 4831838208), clock 29, endpoint 56695430 + 129140163 z. -/
def route250 : Chain :=
  ⟨⟨2121285394, 4831838208⟩, 29, [], 29⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2121285394 4831838208 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 28827 (mod 65536): B = 2125414162 (mod 4831838208), clock 29, endpoint 1533756026 + 3486784401 z. -/
def route251 : Chain :=
  ⟨⟨2125414162, 4831838208⟩, 29, [], 29⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2125414162 4831838208 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 28855 (mod 65536): B = 2127478546 (mod 4831838208), clock 29, endpoint 170582861 + 387420489 z. -/
def route252 : Chain :=
  ⟨⟨2127478546, 4831838208⟩, 29, [], 29⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2127478546 4831838208 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 28949 (mod 65536): B = 2134408978 (mod 4831838208), clock 29, endpoint 171138548 + 387420489 z. -/
def route253 : Chain :=
  ⟨⟨2134408978, 4831838208⟩, 29, [], 29⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2134408978 4831838208 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 29281 (mod 65536): B = 2158886674 (mod 4831838208), clock 29, endpoint 57700397 + 129140163 z. -/
def route254 : Chain :=
  ⟨⟨2158886674, 4831838208⟩, 29, [], 29⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2158886674 4831838208 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 29458 (mod 65536): B = 2171936530 (mod 4831838208), clock 29, endpoint 174147536 + 387420489 z. -/
def route255 : Chain :=
  ⟨⟨2171936530, 4831838208⟩, 29, [], 29⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2171936530 4831838208 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 29467 (mod 65536): B = 2172600082 (mod 4831838208), clock 29, endpoint 522602219 + 1162261467 z. -/
def route256 : Chain :=
  ⟨⟨2172600082, 4831838208⟩, 29, [], 29⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2172600082 4831838208 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 29703 (mod 65536): B = 2189999890 (mod 4831838208), clock 29, endpoint 1580362832 + 3486784401 z. -/
def route257 : Chain :=
  ⟨⟨2189999890, 4831838208⟩, 29, [], 29⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2189999890 4831838208 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 30155 (mod 65536): B = 2223324946 (mod 4831838208), clock 29, endpoint 1604411084 + 3486784401 z. -/
def route258 : Chain :=
  ⟨⟨2223324946, 4831838208⟩, 29, [], 29⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2223324946 4831838208 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 30273 (mod 65536): B = 2232024850 (mod 4831838208), clock 29, endpoint 19885052 + 43046721 z. -/
def route259 : Chain :=
  ⟨⟨2232024850, 4831838208⟩, 29, [], 29⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2232024850 4831838208 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 30355 (mod 65536): B = 2238070546 (mod 4831838208), clock 29, endpoint 59816738 + 129140163 z. -/
def route260 : Chain :=
  ⟨⟨2238070546, 4831838208⟩, 29, [], 29⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2238070546 4831838208 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 30367 (mod 65536): B = 2238955282 (mod 4831838208), clock 29, endpoint 6648932 + 14348907 z. -/
def route261 : Chain :=
  ⟨⟨2238955282, 4831838208⟩, 29, [], 29⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2238955282 4831838208 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 30410 (mod 65536): B = 2242125586 (mod 4831838208), clock 29, endpoint 539326046 + 1162261467 z. -/
def route262 : Chain :=
  ⟨⟨2242125586, 4831838208⟩, 29, [], 29⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2242125586 4831838208 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 30485 (mod 65536): B = 2247655186 (mod 4831838208), clock 29, endpoint 540656147 + 1162261467 z. -/
def route263 : Chain :=
  ⟨⟨2247655186, 4831838208⟩, 29, [], 29⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2247655186 4831838208 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 30612 (mod 65536): B = 2257018642 (mod 4831838208), clock 29, endpoint 20107721 + 43046721 z. -/
def route264 : Chain :=
  ⟨⟨2257018642, 4831838208⟩, 29, [], 29⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2257018642 4831838208 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 30639 (mod 65536): B = 2259009298 (mod 4831838208), clock 29, endpoint 60376367 + 129140163 z. -/
def route265 : Chain :=
  ⟨⟨2259009298, 4831838208⟩, 29, [], 29⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2259009298 4831838208 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 31085 (mod 65536): B = 2291891986 (mod 4831838208), clock 29, endpoint 183765656 + 387420489 z. -/
def route266 : Chain :=
  ⟨⟨2291891986, 4831838208⟩, 29, [], 29⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2291891986 4831838208 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 31107 (mod 65536): B = 2293514002 (mod 4831838208), clock 29, endpoint 551687132 + 1162261467 z. -/
def route267 : Chain :=
  ⟨⟨2293514002, 4831838208⟩, 29, [], 29⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2293514002 4831838208 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 31117 (mod 65536): B = 2294251282 (mod 4831838208), clock 29, endpoint 183954827 + 387420489 z. -/
def route268 : Chain :=
  ⟨⟨2294251282, 4831838208⟩, 29, [], 29⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2294251282 4831838208 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 31330 (mod 65536): B = 2309955346 (mod 4831838208), clock 29, endpoint 185213990 + 387420489 z. -/
def route269 : Chain :=
  ⟨⟨2309955346, 4831838208⟩, 29, [], 29⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2309955346 4831838208 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 31486 (mod 65536): B = 2321456914 (mod 4831838208), clock 29, endpoint 62045399 + 129140163 z. -/
def route270 : Chain :=
  ⟨⟨2321456914, 4831838208⟩, 29, [], 29⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2321456914 4831838208 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 31504 (mod 65536): B = 2322784018 (mod 4831838208), clock 29, endpoint 62080868 + 129140163 z. -/
def route271 : Chain :=
  ⟨⟨2322784018, 4831838208⟩, 29, [], 29⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2322784018 4831838208 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 31607 (mod 65536): B = 2330378002 (mod 4831838208), clock 29, endpoint 186851495 + 387420489 z. -/
def route272 : Chain :=
  ⟨⟨2330378002, 4831838208⟩, 29, [], 29⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2330378002 4831838208 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 31740 (mod 65536): B = 2340183826 (mod 4831838208), clock 29, endpoint 187637735 + 387420489 z. -/
def route273 : Chain :=
  ⟨⟨2340183826, 4831838208⟩, 29, [], 29⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2340183826 4831838208 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 31787 (mod 65536): B = 2343649042 (mod 4831838208), clock 29, endpoint 62638526 + 129140163 z. -/
def route274 : Chain :=
  ⟨⟨2343649042, 4831838208⟩, 29, [], 29⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2343649042 4831838208 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 31940 (mod 65536): B = 2354929426 (mod 4831838208), clock 29, endpoint 62940017 + 129140163 z. -/
def route275 : Chain :=
  ⟨⟨2354929426, 4831838208⟩, 29, [], 29⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2354929426 4831838208 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 31969 (mod 65536): B = 2357067538 (mod 4831838208), clock 29, endpoint 20999054 + 43046721 z. -/
def route276 : Chain :=
  ⟨⟨2357067538, 4831838208⟩, 29, [], 29⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2357067538 4831838208 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 32126 (mod 65536): B = 2368642834 (mod 4831838208), clock 29, endpoint 63306533 + 129140163 z. -/
def route277 : Chain :=
  ⟨⟨2368642834, 4831838208⟩, 29, [], 29⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2368642834 4831838208 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 32219 (mod 65536): B = 2375499538 (mod 4831838208), clock 29, endpoint 571408121 + 1162261467 z. -/
def route278 : Chain :=
  ⟨⟨2375499538, 4831838208⟩, 29, [], 29⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2375499538 4831838208 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 32252 (mod 65536): B = 2377932562 (mod 4831838208), clock 29, endpoint 21184940 + 43046721 z. -/
def route279 : Chain :=
  ⟨⟨2377932562, 4831838208⟩, 29, [], 29⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2377932562 4831838208 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 32503 (mod 65536): B = 2396438290 (mod 4831838208), clock 29, endpoint 64049420 + 129140163 z. -/
def route280 : Chain :=
  ⟨⟨2396438290, 4831838208⟩, 29, [], 29⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2396438290 4831838208 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 32537 (mod 65536): B = 2398945042 (mod 4831838208), clock 29, endpoint 21372140 + 43046721 z. -/
def route281 : Chain :=
  ⟨⟨2398945042, 4831838208⟩, 29, [], 29⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2398945042 4831838208 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 32603 (mod 65536): B = 2403811090 (mod 4831838208), clock 29, endpoint 1734654737 + 3486784401 z. -/
def route282 : Chain :=
  ⟨⟨2403811090, 4831838208⟩, 29, [], 29⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2403811090 4831838208 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 32643 (mod 65536): B = 2406760210 (mod 4831838208), clock 29, endpoint 1736782904 + 3486784401 z. -/
def route283 : Chain :=
  ⟨⟨2406760210, 4831838208⟩, 29, [], 29⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2406760210 4831838208 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 32706 (mod 65536): B = 2411405074 (mod 4831838208), clock 29, endpoint 193348307 + 387420489 z. -/
def route284 : Chain :=
  ⟨⟨2411405074, 4831838208⟩, 29, [], 29⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2411405074 4831838208 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 32757 (mod 65536): B = 2415165202 (mod 4831838208), clock 29, endpoint 193649798 + 387420489 z. -/
def route285 : Chain :=
  ⟨⟨2415165202, 4831838208⟩, 29, [], 29⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2415165202 4831838208 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 32813 (mod 65536): B = 2419293970 (mod 4831838208), clock 29, endpoint 193980845 + 387420489 z. -/
def route286 : Chain :=
  ⟨⟨2419293970, 4831838208⟩, 29, [], 29⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2419293970 4831838208 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 33370 (mod 65536): B = 2460360466 (mod 4831838208), clock 29, endpoint 65757863 + 129140163 z. -/
def route287 : Chain :=
  ⟨⟨2460360466, 4831838208⟩, 29, [], 29⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2460360466 4831838208 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 33379 (mod 65536): B = 2461024018 (mod 4831838208), clock 29, endpoint 197326793 + 387420489 z. -/
def route288 : Chain :=
  ⟨⟨2461024018, 4831838208⟩, 29, [], 29⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2461024018 4831838208 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 33553 (mod 65536): B = 2473852690 (mod 4831838208), clock 29, endpoint 22039490 + 43046721 z. -/
def route289 : Chain :=
  ⟨⟨2473852690, 4831838208⟩, 29, [], 29⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2473852690 4831838208 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 33661 (mod 65536): B = 2481815314 (mod 4831838208), clock 29, endpoint 1790944688 + 3486784401 z. -/
def route290 : Chain :=
  ⟨⟨2481815314, 4831838208⟩, 29, [], 29⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2481815314 4831838208 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 33747 (mod 65536): B = 2488155922 (mod 4831838208), clock 29, endpoint 66500750 + 129140163 z. -/
def route291 : Chain :=
  ⟨⟨2488155922, 4831838208⟩, 29, [], 29⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2488155922 4831838208 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 33779 (mod 65536): B = 2490515218 (mod 4831838208), clock 29, endpoint 22187936 + 43046721 z. -/
def route292 : Chain :=
  ⟨⟨2490515218, 4831838208⟩, 29, [], 29⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2490515218 4831838208 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 33892 (mod 65536): B = 2498846482 (mod 4831838208), clock 29, endpoint 22262159 + 43046721 z. -/
def route293 : Chain :=
  ⟨⟨2498846482, 4831838208⟩, 29, [], 29⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2498846482 4831838208 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 33909 (mod 65536): B = 2500099858 (mod 4831838208), clock 29, endpoint 601379768 + 1162261467 z. -/
def route294 : Chain :=
  ⟨⟨2500099858, 4831838208⟩, 29, [], 29⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2500099858 4831838208 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 33925 (mod 65536): B = 2501279506 (mod 4831838208), clock 29, endpoint 200554508 + 387420489 z. -/
def route295 : Chain :=
  ⟨⟨2501279506, 4831838208⟩, 29, [], 29⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2501279506 4831838208 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 34058 (mod 65536): B = 2511085330 (mod 4831838208), clock 29, endpoint 201340748 + 387420489 z. -/
def route296 : Chain :=
  ⟨⟨2511085330, 4831838208⟩, 29, [], 29⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2511085330 4831838208 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 34200 (mod 65536): B = 2521554706 (mod 4831838208), clock 29, endpoint 67393397 + 129140163 z. -/
def route297 : Chain :=
  ⟨⟨2521554706, 4831838208⟩, 29, [], 29⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2521554706 4831838208 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 34443 (mod 65536): B = 2539470610 (mod 4831838208), clock 29, endpoint 610850099 + 1162261467 z. -/
def route298 : Chain :=
  ⟨⟨2539470610, 4831838208⟩, 29, [], 29⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2539470610 4831838208 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 34570 (mod 65536): B = 2548834066 (mod 4831838208), clock 29, endpoint 22707497 + 43046721 z. -/
def route299 : Chain :=
  ⟨⟨2548834066, 4831838208⟩, 29, [], 29⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2548834066 4831838208 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 34704 (mod 65536): B = 2558713618 (mod 4831838208), clock 29, endpoint 205159619 + 387420489 z. -/
def route300 : Chain :=
  ⟨⟨2558713618, 4831838208⟩, 29, [], 29⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2558713618 4831838208 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 34897 (mod 65536): B = 2572943122 (mod 4831838208), clock 29, endpoint 68766851 + 129140163 z. -/
def route301 : Chain :=
  ⟨⟨2572943122, 4831838208⟩, 29, [], 29⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2572943122 4831838208 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 35056 (mod 65536): B = 2584665874 (mod 4831838208), clock 29, endpoint 207240491 + 387420489 z. -/
def route302 : Chain :=
  ⟨⟨2584665874, 4831838208⟩, 29, [], 29⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2584665874 4831838208 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 35105 (mod 65536): B = 2588278546 (mod 4831838208), clock 29, endpoint 69176720 + 129140163 z. -/
def route303 : Chain :=
  ⟨⟨2588278546, 4831838208⟩, 29, [], 29⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2588278546 4831838208 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 35216 (mod 65536): B = 2596462354 (mod 4831838208), clock 29, endpoint 624559025 + 1162261467 z. -/
def route304 : Chain :=
  ⟨⟨2596462354, 4831838208⟩, 29, [], 29⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2596462354 4831838208 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 35249 (mod 65536): B = 2598895378 (mod 4831838208), clock 29, endpoint 23153492 + 43046721 z. -/
def route305 : Chain :=
  ⟨⟨2598895378, 4831838208⟩, 29, [], 29⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2598895378 4831838208 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 35358 (mod 65536): B = 2606931730 (mod 4831838208), clock 29, endpoint 209025785 + 387420489 z. -/
def route306 : Chain :=
  ⟨⟨2606931730, 4831838208⟩, 29, [], 29⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2606931730 4831838208 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 35443 (mod 65536): B = 2613198610 (mod 4831838208), clock 29, endpoint 628584806 + 1162261467 z. -/
def route307 : Chain :=
  ⟨⟨2613198610, 4831838208⟩, 29, [], 29⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2613198610 4831838208 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 35565 (mod 65536): B = 2622193426 (mod 4831838208), clock 29, endpoint 210249479 + 387420489 z. -/
def route308 : Chain :=
  ⟨⟨2622193426, 4831838208⟩, 29, [], 29⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2622193426 4831838208 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 35632 (mod 65536): B = 2627133202 (mod 4831838208), clock 29, endpoint 70215185 + 129140163 z. -/
def route309 : Chain :=
  ⟨⟨2627133202, 4831838208⟩, 29, [], 29⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2627133202 4831838208 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 35745 (mod 65536): B = 2635464466 (mod 4831838208), clock 29, endpoint 70437854 + 129140163 z. -/
def route310 : Chain :=
  ⟨⟨2635464466, 4831838208⟩, 29, [], 29⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2635464466 4831838208 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 35871 (mod 65536): B = 2644754194 (mod 4831838208), clock 29, endpoint 23562047 + 43046721 z. -/
def route311 : Chain :=
  ⟨⟨2644754194, 4831838208⟩, 29, [], 29⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2644754194 4831838208 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 35953 (mod 65536): B = 2650799890 (mod 4831838208), clock 29, endpoint 70847723 + 129140163 z. -/
def route312 : Chain :=
  ⟨⟨2650799890, 4831838208⟩, 29, [], 29⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2650799890 4831838208 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 36347 (mod 65536): B = 2679848722 (mod 4831838208), clock 29, endpoint 644616974 + 1162261467 z. -/
def route313 : Chain :=
  ⟨⟨2679848722, 4831838208⟩, 29, [], 29⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2679848722 4831838208 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 36460 (mod 65536): B = 2688179986 (mod 4831838208), clock 29, endpoint 5819588957 + 10460353203 z. -/
def route314 : Chain :=
  ⟨⟨2688179986, 4831838208⟩, 29, [], 29⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2688179986 4831838208 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 36745 (mod 65536): B = 2709192466 (mod 4831838208), clock 29, endpoint 72408377 + 129140163 z. -/
def route315 : Chain :=
  ⟨⟨2709192466, 4831838208⟩, 29, [], 29⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2709192466 4831838208 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 36922 (mod 65536): B = 2722242322 (mod 4831838208), clock 29, endpoint 218271476 + 387420489 z. -/
def route316 : Chain :=
  ⟨⟨2722242322, 4831838208⟩, 29, [], 29⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2722242322 4831838208 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 37111 (mod 65536): B = 2736176914 (mod 4831838208), clock 29, endpoint 219388763 + 387420489 z. -/
def route317 : Chain :=
  ⟨⟨2736176914, 4831838208⟩, 29, [], 29⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2736176914 4831838208 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 37385 (mod 65536): B = 2756378386 (mod 4831838208), clock 29, endpoint 73669511 + 129140163 z. -/
def route318 : Chain :=
  ⟨⟨2756378386, 4831838208⟩, 29, [], 29⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2756378386 4831838208 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 37593 (mod 65536): B = 2771713810 (mod 4831838208), clock 29, endpoint 74079380 + 129140163 z. -/
def route319 : Chain :=
  ⟨⟨2771713810, 4831838208⟩, 29, [], 29⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2771713810 4831838208 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 38101 (mod 65536): B = 2809167634 (mod 4831838208), clock 29, endpoint 75080405 + 129140163 z. -/
def route320 : Chain :=
  ⟨⟨2809167634, 4831838208⟩, 29, [], 29⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2809167634 4831838208 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 38147 (mod 65536): B = 2812559122 (mod 4831838208), clock 29, endpoint 225513146 + 387420489 z. -/
def route321 : Chain :=
  ⟨⟨2812559122, 4831838208⟩, 29, [], 29⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2812559122 4831838208 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 38216 (mod 65536): B = 2817646354 (mod 4831838208), clock 29, endpoint 75307016 + 129140163 z. -/
def route322 : Chain :=
  ⟨⟨2817646354, 4831838208⟩, 29, [], 29⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2817646354 4831838208 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 38355 (mod 65536): B = 2827894546 (mod 4831838208), clock 29, endpoint 226742753 + 387420489 z. -/
def route323 : Chain :=
  ⟨⟨2827894546, 4831838208⟩, 29, [], 29⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2827894546 4831838208 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 38855 (mod 65536): B = 2864758546 (mod 4831838208), clock 29, endpoint 76566179 + 129140163 z. -/
def route324 : Chain :=
  ⟨⟨2864758546, 4831838208⟩, 29, [], 29⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2864758546 4831838208 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 38920 (mod 65536): B = 2869550866 (mod 4831838208), clock 29, endpoint 2070745094 + 3486784401 z. -/
def route325 : Chain :=
  ⟨⟨2869550866, 4831838208⟩, 29, [], 29⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2869550866 4831838208 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 39042 (mod 65536): B = 2878545682 (mod 4831838208), clock 29, endpoint 692411996 + 1162261467 z. -/
def route326 : Chain :=
  ⟨⟨2878545682, 4831838208⟩, 29, [], 29⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2878545682 4831838208 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 39090 (mod 65536): B = 2882084626 (mod 4831838208), clock 29, endpoint 231087755 + 387420489 z. -/
def route327 : Chain :=
  ⟨⟨2882084626, 4831838208⟩, 29, [], 29⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2882084626 4831838208 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 39251 (mod 65536): B = 2893954834 (mod 4831838208), clock 29, endpoint 77346506 + 129140163 z. -/
def route328 : Chain :=
  ⟨⟨2893954834, 4831838208⟩, 29, [], 29⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2893954834 4831838208 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 39410 (mod 65536): B = 2905677586 (mod 4831838208), clock 29, endpoint 232979456 + 387420489 z. -/
def route329 : Chain :=
  ⟨⟨2905677586, 4831838208⟩, 29, [], 29⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2905677586 4831838208 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 39570 (mod 65536): B = 2917474066 (mod 4831838208), clock 29, endpoint 701775920 + 1162261467 z. -/
def route330 : Chain :=
  ⟨⟨2917474066, 4831838208⟩, 29, [], 29⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2917474066 4831838208 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 39683 (mod 65536): B = 2925805330 (mod 4831838208), clock 29, endpoint 703779941 + 1162261467 z. -/
def route331 : Chain :=
  ⟨⟨2925805330, 4831838208⟩, 29, [], 29⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2925805330 4831838208 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 39775 (mod 65536): B = 2932588306 (mod 4831838208), clock 29, endpoint 26126354 + 43046721 z. -/
def route332 : Chain :=
  ⟨⟨2932588306, 4831838208⟩, 29, [], 29⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2932588306 4831838208 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 39837 (mod 65536): B = 2937159442 (mod 4831838208), clock 29, endpoint 235503695 + 387420489 z. -/
def route333 : Chain :=
  ⟨⟨2937159442, 4831838208⟩, 29, [], 29⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2937159442 4831838208 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 39906 (mod 65536): B = 2942246674 (mod 4831838208), clock 29, endpoint 235911593 + 387420489 z. -/
def route334 : Chain :=
  ⟨⟨2942246674, 4831838208⟩, 29, [], 29⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2942246674 4831838208 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 39966 (mod 65536): B = 2946670354 (mod 4831838208), clock 29, endpoint 708798863 + 1162261467 z. -/
def route335 : Chain :=
  ⟨⟨2946670354, 4831838208⟩, 29, [], 29⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2946670354 4831838208 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 40168 (mod 65536): B = 2961563410 (mod 4831838208), clock 29, endpoint 26384492 + 43046721 z. -/
def route336 : Chain :=
  ⟨⟨2961563410, 4831838208⟩, 29, [], 29⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2961563410 4831838208 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 40306 (mod 65536): B = 2971737874 (mod 4831838208), clock 29, endpoint 79425407 + 129140163 z. -/
def route337 : Chain :=
  ⟨⟨2971737874, 4831838208⟩, 29, [], 29⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2971737874 4831838208 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 40340 (mod 65536): B = 2974244626 (mod 4831838208), clock 29, endpoint 26497469 + 43046721 z. -/
def route338 : Chain :=
  ⟨⟨2974244626, 4831838208⟩, 29, [], 29⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2974244626 4831838208 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 40364 (mod 65536): B = 2976014098 (mod 4831838208), clock 29, endpoint 79539698 + 129140163 z. -/
def route339 : Chain :=
  ⟨⟨2976014098, 4831838208⟩, 29, [], 29⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2976014098 4831838208 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 40508 (mod 65536): B = 2986630930 (mod 4831838208), clock 29, endpoint 26607818 + 43046721 z. -/
def route340 : Chain :=
  ⟨⟨2986630930, 4831838208⟩, 29, [], 29⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2986630930 4831838208 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 41130 (mod 65536): B = 3032489746 (mod 4831838208), clock 29, endpoint 27016373 + 43046721 z. -/
def route341 : Chain :=
  ⟨⟨3032489746, 4831838208⟩, 29, [], 29⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3032489746 4831838208 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 41163 (mod 65536): B = 3034922770 (mod 4831838208), clock 29, endpoint 243342434 + 387420489 z. -/
def route342 : Chain :=
  ⟨⟨3034922770, 4831838208⟩, 29, [], 29⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3034922770 4831838208 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 41243 (mod 65536): B = 3040821010 (mod 4831838208), clock 29, endpoint 731446076 + 1162261467 z. -/
def route343 : Chain :=
  ⟨⟨3040821010, 4831838208⟩, 29, [], 29⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3040821010 4831838208 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 41285 (mod 65536): B = 3043917586 (mod 4831838208), clock 29, endpoint 732190934 + 1162261467 z. -/
def route344 : Chain :=
  ⟨⟨3043917586, 4831838208⟩, 29, [], 29⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3043917586 4831838208 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 41323 (mod 65536): B = 3046719250 (mod 4831838208), clock 29, endpoint 732864854 + 1162261467 z. -/
def route345 : Chain :=
  ⟨⟨3046719250, 4831838208⟩, 29, [], 29⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3046719250 4831838208 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 41437 (mod 65536): B = 3055124242 (mod 4831838208), clock 29, endpoint 81654068 + 129140163 z. -/
def route346 : Chain :=
  ⟨⟨3055124242, 4831838208⟩, 29, [], 29⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3055124242 4831838208 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 41442 (mod 65536): B = 3055492882 (mod 4831838208), clock 29, endpoint 734975282 + 1162261467 z. -/
def route347 : Chain :=
  ⟨⟨3055492882, 4831838208⟩, 29, [], 29⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3055492882 4831838208 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 41456 (mod 65536): B = 3056525074 (mod 4831838208), clock 29, endpoint 81691508 + 129140163 z. -/
def route348 : Chain :=
  ⟨⟨3056525074, 4831838208⟩, 29, [], 29⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3056525074 4831838208 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 41577 (mod 65536): B = 3065446162 (mod 4831838208), clock 29, endpoint 19908975602 + 31381059609 z. -/
def route349 : Chain :=
  ⟨⟨3065446162, 4831838208⟩, 29, [], 29⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3065446162 4831838208 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 42174 (mod 65536): B = 3109461778 (mod 4831838208), clock 29, endpoint 83106344 + 129140163 z. -/
def route350 : Chain :=
  ⟨⟨3109461778, 4831838208⟩, 29, [], 29⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3109461778 4831838208 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 42456 (mod 65536): B = 3130253074 (mod 4831838208), clock 29, endpoint 83662031 + 129140163 z. -/
def route351 : Chain :=
  ⟨⟨3130253074, 4831838208⟩, 29, [], 29⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3130253074 4831838208 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 42474 (mod 65536): B = 3131580178 (mod 4831838208), clock 29, endpoint 83697500 + 129140163 z. -/
def route352 : Chain :=
  ⟨⟨3131580178, 4831838208⟩, 29, [], 29⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3131580178 4831838208 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 42709 (mod 65536): B = 3148906258 (mod 4831838208), clock 29, endpoint 252481718 + 387420489 z. -/
def route353 : Chain :=
  ⟨⟨3148906258, 4831838208⟩, 29, [], 29⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3148906258 4831838208 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 42795 (mod 65536): B = 3155246866 (mod 4831838208), clock 29, endpoint 84330038 + 129140163 z. -/
def route354 : Chain :=
  ⟨⟨3155246866, 4831838208⟩, 29, [], 29⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3155246866 4831838208 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 42813 (mod 65536): B = 3156573970 (mod 4831838208), clock 29, endpoint 84365507 + 129140163 z. -/
def route355 : Chain :=
  ⟨⟨3156573970, 4831838208⟩, 29, [], 29⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3156573970 4831838208 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 42826 (mod 65536): B = 3157532434 (mod 4831838208), clock 29, endpoint 28130375 + 43046721 z. -/
def route356 : Chain :=
  ⟨⟨3157532434, 4831838208⟩, 29, [], 29⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3157532434 4831838208 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 43473 (mod 65536): B = 3205234450 (mod 4831838208), clock 29, endpoint 85666052 + 129140163 z. -/
def route357 : Chain :=
  ⟨⟨3205234450, 4831838208⟩, 29, [], 29⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3205234450 4831838208 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 43487 (mod 65536): B = 3206266642 (mod 4831838208), clock 29, endpoint 9521516 + 14348907 z. -/
def route358 : Chain :=
  ⟨⟨3206266642, 4831838208⟩, 29, [], 29⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3206266642 4831838208 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 43525 (mod 65536): B = 3209068306 (mod 4831838208), clock 29, endpoint 257305556 + 387420489 z. -/
def route359 : Chain :=
  ⟨⟨3209068306, 4831838208⟩, 29, [], 29⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3209068306 4831838208 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 43530 (mod 65536): B = 3209436946 (mod 4831838208), clock 29, endpoint 85778372 + 129140163 z. -/
def route360 : Chain :=
  ⟨⟨3209436946, 4831838208⟩, 29, [], 29⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3209436946 4831838208 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 43651 (mod 65536): B = 3218358034 (mod 4831838208), clock 29, endpoint 258050414 + 387420489 z. -/
def route361 : Chain :=
  ⟨⟨3218358034, 4831838208⟩, 29, [], 29⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3218358034 4831838208 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 43682 (mod 65536): B = 3220643602 (mod 4831838208), clock 29, endpoint 258233672 + 387420489 z. -/
def route362 : Chain :=
  ⟨⟨3220643602, 4831838208⟩, 29, [], 29⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3220643602 4831838208 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 43698 (mod 65536): B = 3221823250 (mod 4831838208), clock 29, endpoint 774984773 + 1162261467 z. -/
def route363 : Chain :=
  ⟨⟨3221823250, 4831838208⟩, 29, [], 29⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3221823250 4831838208 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 44072 (mod 65536): B = 3249397522 (mod 4831838208), clock 29, endpoint 28948799 + 43046721 z. -/
def route364 : Chain :=
  ⟨⟨3249397522, 4831838208⟩, 29, [], 29⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3249397522 4831838208 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 44411 (mod 65536): B = 3274391314 (mod 4831838208), clock 29, endpoint 262543205 + 387420489 z. -/
def route365 : Chain :=
  ⟨⟨3274391314, 4831838208⟩, 29, [], 29⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3274391314 4831838208 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 44453 (mod 65536): B = 3277487890 (mod 4831838208), clock 29, endpoint 87597164 + 129140163 z. -/
def route366 : Chain :=
  ⟨⟨3277487890, 4831838208⟩, 29, [], 29⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3277487890 4831838208 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 44656 (mod 65536): B = 3292454674 (mod 4831838208), clock 29, endpoint 263991539 + 387420489 z. -/
def route367 : Chain :=
  ⟨⟨3292454674, 4831838208⟩, 29, [], 29⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3292454674 4831838208 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 44792 (mod 65536): B = 3302481682 (mod 4831838208), clock 29, endpoint 88265171 + 129140163 z. -/
def route368 : Chain :=
  ⟨⟨3302481682, 4831838208⟩, 29, [], 29⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3302481682 4831838208 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 44849 (mod 65536): B = 3306684178 (mod 4831838208), clock 29, endpoint 88377491 + 129140163 z. -/
def route369 : Chain :=
  ⟨⟨3306684178, 4831838208⟩, 29, [], 29⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3306684178 4831838208 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 44915 (mod 65536): B = 3311550226 (mod 4831838208), clock 29, endpoint 265522637 + 387420489 z. -/
def route370 : Chain :=
  ⟨⟨3311550226, 4831838208⟩, 29, [], 29⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3311550226 4831838208 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 44975 (mod 65536): B = 3315973906 (mod 4831838208), clock 29, endpoint 29541926 + 43046721 z. -/
def route371 : Chain :=
  ⟨⟨3315973906, 4831838208⟩, 29, [], 29⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3315973906 4831838208 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 45141 (mod 65536): B = 3328212754 (mod 4831838208), clock 29, endpoint 266858651 + 387420489 z. -/
def route372 : Chain :=
  ⟨⟨3328212754, 4831838208⟩, 29, [], 29⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3328212754 4831838208 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 45144 (mod 65536): B = 3328433938 (mod 4831838208), clock 29, endpoint 29652932 + 43046721 z. -/
def route373 : Chain :=
  ⟨⟨3328433938, 4831838208⟩, 29, [], 29⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3328433938 4831838208 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 45168 (mod 65536): B = 3330203410 (mod 4831838208), clock 29, endpoint 801054785 + 1162261467 z. -/
def route374 : Chain :=
  ⟨⟨3330203410, 4831838208⟩, 29, [], 29⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3330203410 4831838208 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 45228 (mod 65536): B = 3334627090 (mod 4831838208), clock 29, endpoint 89124320 + 129140163 z. -/
def route375 : Chain :=
  ⟨⟨3334627090, 4831838208⟩, 29, [], 29⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3334627090 4831838208 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 45253 (mod 65536): B = 3336470290 (mod 4831838208), clock 29, endpoint 267520745 + 387420489 z. -/
def route376 : Chain :=
  ⟨⟨3336470290, 4831838208⟩, 29, [], 29⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3336470290 4831838208 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 45427 (mod 65536): B = 3349298962 (mod 4831838208), clock 29, endpoint 29838818 + 43046721 z. -/
def route377 : Chain :=
  ⟨⟨3349298962, 4831838208⟩, 29, [], 29⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3349298962 4831838208 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 45442 (mod 65536): B = 3350404882 (mod 4831838208), clock 29, endpoint 805914092 + 1162261467 z. -/
def route378 : Chain :=
  ⟨⟨3350404882, 4831838208⟩, 29, [], 29⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3350404882 4831838208 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 45599 (mod 65536): B = 3361980178 (mod 4831838208), clock 29, endpoint 29951795 + 43046721 z. -/
def route379 : Chain :=
  ⟨⟨3361980178, 4831838208⟩, 29, [], 29⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3361980178 4831838208 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 45653 (mod 65536): B = 3365961490 (mod 4831838208), clock 29, endpoint 29987264 + 43046721 z. -/
def route380 : Chain :=
  ⟨⟨3365961490, 4831838208⟩, 29, [], 29⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3365961490 4831838208 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 45764 (mod 65536): B = 3374145298 (mod 4831838208), clock 29, endpoint 270541559 + 387420489 z. -/
def route381 : Chain :=
  ⟨⟨3374145298, 4831838208⟩, 29, [], 29⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3374145298 4831838208 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 45793 (mod 65536): B = 3376283410 (mod 4831838208), clock 29, endpoint 90237665 + 129140163 z. -/
def route382 : Chain :=
  ⟨⟨3376283410, 4831838208⟩, 29, [], 29⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3376283410 4831838208 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 46045 (mod 65536): B = 3394862866 (mod 4831838208), clock 29, endpoint 272202707 + 387420489 z. -/
def route383 : Chain :=
  ⟨⟨3394862866, 4831838208⟩, 29, [], 29⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3394862866 4831838208 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 46085 (mod 65536): B = 3397811986 (mod 4831838208), clock 29, endpoint 817317506 + 1162261467 z. -/
def route384 : Chain :=
  ⟨⟨3397811986, 4831838208⟩, 29, [], 29⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3397811986 4831838208 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 46215 (mod 65536): B = 3407396626 (mod 4831838208), clock 29, endpoint 273207674 + 387420489 z. -/
def route385 : Chain :=
  ⟨⟨3407396626, 4831838208⟩, 29, [], 29⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3407396626 4831838208 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 46219 (mod 65536): B = 3407691538 (mod 4831838208), clock 29, endpoint 819693956 + 1162261467 z. -/
def route386 : Chain :=
  ⟨⟨3407691538, 4831838208⟩, 29, [], 29⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3407691538 4831838208 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 46261 (mod 65536): B = 3410788114 (mod 4831838208), clock 29, endpoint 820438814 + 1162261467 z. -/
def route387 : Chain :=
  ⟨⟨3410788114, 4831838208⟩, 29, [], 29⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3410788114 4831838208 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 46276 (mod 65536): B = 3411894034 (mod 4831838208), clock 29, endpoint 30396476 + 43046721 z. -/
def route388 : Chain :=
  ⟨⟨3411894034, 4831838208⟩, 29, [], 29⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3411894034 4831838208 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 46319 (mod 65536): B = 3415064338 (mod 4831838208), clock 29, endpoint 91274159 + 129140163 z. -/
def route389 : Chain :=
  ⟨⟨3415064338, 4831838208⟩, 29, [], 29⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3415064338 4831838208 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 46554 (mod 65536): B = 3432390418 (mod 4831838208), clock 29, endpoint 275211695 + 387420489 z. -/
def route390 : Chain :=
  ⟨⟨3432390418, 4831838208⟩, 29, [], 29⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3432390418 4831838208 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 46639 (mod 65536): B = 3438657298 (mod 4831838208), clock 29, endpoint 827142536 + 1162261467 z. -/
def route391 : Chain :=
  ⟨⟨3438657298, 4831838208⟩, 29, [], 29⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3438657298 4831838208 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 46640 (mod 65536): B = 3438731026 (mod 4831838208), clock 29, endpoint 91906697 + 129140163 z. -/
def route392 : Chain :=
  ⟨⟨3438731026, 4831838208⟩, 29, [], 29⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3438731026 4831838208 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 46728 (mod 65536): B = 3445219090 (mod 4831838208), clock 29, endpoint 30693368 + 43046721 z. -/
def route393 : Chain :=
  ⟨⟨3445219090, 4831838208⟩, 29, [], 29⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3445219090 4831838208 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 46874 (mod 65536): B = 3455983378 (mod 4831838208), clock 29, endpoint 277103396 + 387420489 z. -/
def route394 : Chain :=
  ⟨⟨3455983378, 4831838208⟩, 29, [], 29⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3455983378 4831838208 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 46941 (mod 65536): B = 3460923154 (mod 4831838208), clock 29, endpoint 92499824 + 129140163 z. -/
def route395 : Chain :=
  ⟨⟨3460923154, 4831838208⟩, 29, [], 29⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3460923154 4831838208 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 46949 (mod 65536): B = 3461512978 (mod 4831838208), clock 29, endpoint 2497920869 + 3486784401 z. -/
def route396 : Chain :=
  ⟨⟨3461512978, 4831838208⟩, 29, [], 29⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3461512978 4831838208 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 47034 (mod 65536): B = 3467779858 (mod 4831838208), clock 29, endpoint 834147740 + 1162261467 z. -/
def route397 : Chain :=
  ⟨⟨3467779858, 4831838208⟩, 29, [], 29⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3467779858 4831838208 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 47383 (mod 65536): B = 3493510930 (mod 4831838208), clock 29, endpoint 280112384 + 387420489 z. -/
def route398 : Chain :=
  ⟨⟨3493510930, 4831838208⟩, 29, [], 29⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3493510930 4831838208 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 47414 (mod 65536): B = 3495796498 (mod 4831838208), clock 29, endpoint 280295642 + 387420489 z. -/
def route399 : Chain :=
  ⟨⟨3495796498, 4831838208⟩, 29, [], 29⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3495796498 4831838208 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 47543 (mod 65536): B = 3505307410 (mod 4831838208), clock 29, endpoint 843174704 + 1162261467 z. -/
def route400 : Chain :=
  ⟨⟨3505307410, 4831838208⟩, 29, [], 29⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3505307410 4831838208 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 47634 (mod 65536): B = 3512016658 (mod 4831838208), clock 29, endpoint 281596187 + 387420489 z. -/
def route401 : Chain :=
  ⟨⟨3512016658, 4831838208⟩, 29, [], 29⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3512016658 4831838208 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 47770 (mod 65536): B = 3522043666 (mod 4831838208), clock 29, endpoint 94133387 + 129140163 z. -/
def route402 : Chain :=
  ⟨⟨3522043666, 4831838208⟩, 29, [], 29⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3522043666 4831838208 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 47902 (mod 65536): B = 3531775762 (mod 4831838208), clock 29, endpoint 94393496 + 129140163 z. -/
def route403 : Chain :=
  ⟨⟨3531775762, 4831838208⟩, 29, [], 29⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3531775762 4831838208 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 47940 (mod 65536): B = 3534577426 (mod 4831838208), clock 29, endpoint 850215386 + 1162261467 z. -/
def route404 : Chain :=
  ⟨⟨3534577426, 4831838208⟩, 29, [], 29⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3534577426 4831838208 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 48011 (mod 65536): B = 3539812114 (mod 4831838208), clock 29, endpoint 283824848 + 387420489 z. -/
def route405 : Chain :=
  ⟨⟨3539812114, 4831838208⟩, 29, [], 29⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3539812114 4831838208 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 48118 (mod 65536): B = 3547701010 (mod 4831838208), clock 29, endpoint 284457386 + 387420489 z. -/
def route406 : Chain :=
  ⟨⟨3547701010, 4831838208⟩, 29, [], 29⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3547701010 4831838208 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 48280 (mod 65536): B = 3559644946 (mod 4831838208), clock 29, endpoint 95138354 + 129140163 z. -/
def route407 : Chain :=
  ⟨⟨3559644946, 4831838208⟩, 29, [], 29⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3559644946 4831838208 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 48749 (mod 65536): B = 3594223378 (mod 4831838208), clock 29, endpoint 864562754 + 1162261467 z. -/
def route408 : Chain :=
  ⟨⟨3594223378, 4831838208⟩, 29, [], 29⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3594223378 4831838208 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 48920 (mod 65536): B = 3606830866 (mod 4831838208), clock 29, endpoint 96399488 + 129140163 z. -/
def route409 : Chain :=
  ⟨⟨3606830866, 4831838208⟩, 29, [], 29⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3606830866 4831838208 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 49013 (mod 65536): B = 3613687570 (mod 4831838208), clock 29, endpoint 869244716 + 1162261467 z. -/
def route410 : Chain :=
  ⟨⟨3613687570, 4831838208⟩, 29, [], 29⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3613687570 4831838208 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 49014 (mod 65536): B = 3613761298 (mod 4831838208), clock 29, endpoint 96584717 + 129140163 z. -/
def route411 : Chain :=
  ⟨⟨3613761298, 4831838208⟩, 29, [], 29⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3613761298 4831838208 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 49316 (mod 65536): B = 3636027154 (mod 4831838208), clock 29, endpoint 97179815 + 129140163 z. -/
def route412 : Chain :=
  ⟨⟨3636027154, 4831838208⟩, 29, [], 29⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3636027154 4831838208 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 49858 (mod 65536): B = 3675987730 (mod 4831838208), clock 29, endpoint 294743513 + 387420489 z. -/
def route413 : Chain :=
  ⟨⟨3675987730, 4831838208⟩, 29, [], 29⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3675987730 4831838208 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 49896 (mod 65536): B = 3678789394 (mod 4831838208), clock 29, endpoint 32774240 + 43046721 z. -/
def route414 : Chain :=
  ⟨⟨3678789394, 4831838208⟩, 29, [], 29⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3678789394 4831838208 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 50033 (mod 65536): B = 3688890130 (mod 4831838208), clock 29, endpoint 98592680 + 129140163 z. -/
def route415 : Chain :=
  ⟨⟨3688890130, 4831838208⟩, 29, [], 29⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3688890130 4831838208 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 50173 (mod 65536): B = 3699212050 (mod 4831838208), clock 29, endpoint 296605658 + 387420489 z. -/
def route416 : Chain :=
  ⟨⟨3699212050, 4831838208⟩, 29, [], 29⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3699212050 4831838208 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 50259 (mod 65536): B = 3705552658 (mod 4831838208), clock 29, endpoint 99038018 + 129140163 z. -/
def route417 : Chain :=
  ⟨⟨3705552658, 4831838208⟩, 29, [], 29⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3705552658 4831838208 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 50277 (mod 65536): B = 3706879762 (mod 4831838208), clock 29, endpoint 99073487 + 129140163 z. -/
def route418 : Chain :=
  ⟨⟨3706879762, 4831838208⟩, 29, [], 29⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3706879762 4831838208 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 50386 (mod 65536): B = 3714916114 (mod 4831838208), clock 29, endpoint 297864821 + 387420489 z. -/
def route419 : Chain :=
  ⟨⟨3714916114, 4831838208⟩, 29, [], 29⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3714916114 4831838208 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 50499 (mod 65536): B = 3723247378 (mod 4831838208), clock 29, endpoint 298532828 + 387420489 z. -/
def route420 : Chain :=
  ⟨⟨3723247378, 4831838208⟩, 29, [], 29⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3723247378 4831838208 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 50571 (mod 65536): B = 3728555794 (mod 4831838208), clock 29, endpoint 896875382 + 1162261467 z. -/
def route421 : Chain :=
  ⟨⟨3728555794, 4831838208⟩, 29, [], 29⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3728555794 4831838208 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 50614 (mod 65536): B = 3731726098 (mod 4831838208), clock 29, endpoint 299212658 + 387420489 z. -/
def route422 : Chain :=
  ⟨⟨3731726098, 4831838208⟩, 29, [], 29⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3731726098 4831838208 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 50713 (mod 65536): B = 3739025170 (mod 4831838208), clock 29, endpoint 99932636 + 129140163 z. -/
def route423 : Chain :=
  ⟨⟨3739025170, 4831838208⟩, 29, [], 29⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3739025170 4831838208 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 50823 (mod 65536): B = 3747135250 (mod 4831838208), clock 29, endpoint 901344530 + 1162261467 z. -/
def route424 : Chain :=
  ⟨⟨3747135250, 4831838208⟩, 29, [], 29⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3747135250 4831838208 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 50852 (mod 65536): B = 3749273362 (mod 4831838208), clock 29, endpoint 300619613 + 387420489 z. -/
def route425 : Chain :=
  ⟨⟨3749273362, 4831838208⟩, 29, [], 29⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3749273362 4831838208 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 50880 (mod 65536): B = 3751337746 (mod 4831838208), clock 29, endpoint 100261712 + 129140163 z. -/
def route426 : Chain :=
  ⟨⟨3751337746, 4831838208⟩, 29, [], 29⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3751337746 4831838208 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 50989 (mod 65536): B = 3759374098 (mod 4831838208), clock 29, endpoint 301429496 + 387420489 z. -/
def route427 : Chain :=
  ⟨⟨3759374098, 4831838208⟩, 29, [], 29⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3759374098 4831838208 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 51050 (mod 65536): B = 3763871506 (mod 4831838208), clock 29, endpoint 100596701 + 129140163 z. -/
def route428 : Chain :=
  ⟨⟨3763871506, 4831838208⟩, 29, [], 29⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3763871506 4831838208 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 51162 (mod 65536): B = 3772129042 (mod 4831838208), clock 29, endpoint 907356593 + 1162261467 z. -/
def route429 : Chain :=
  ⟨⟨3772129042, 4831838208⟩, 29, [], 29⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3772129042 4831838208 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 51341 (mod 65536): B = 3785326354 (mod 4831838208), clock 29, endpoint 303510368 + 387420489 z. -/
def route430 : Chain :=
  ⟨⟨3785326354, 4831838208⟩, 29, [], 29⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3785326354 4831838208 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 51373 (mod 65536): B = 3787685650 (mod 4831838208), clock 29, endpoint 911098613 + 1162261467 z. -/
def route431 : Chain :=
  ⟨⟨3787685650, 4831838208⟩, 29, [], 29⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3787685650 4831838208 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 51673 (mod 65536): B = 3809804050 (mod 4831838208), clock 29, endpoint 101824337 + 129140163 z. -/
def route432 : Chain :=
  ⟨⟨3809804050, 4831838208⟩, 29, [], 29⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3809804050 4831838208 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 52152 (mod 65536): B = 3845119762 (mod 4831838208), clock 29, endpoint 308304650 + 387420489 z. -/
def route433 : Chain :=
  ⟨⟨3845119762, 4831838208⟩, 29, [], 29⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3845119762 4831838208 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 52256 (mod 65536): B = 3852787474 (mod 4831838208), clock 29, endpoint 102973151 + 129140163 z. -/
def route434 : Chain :=
  ⟨⟨3852787474, 4831838208⟩, 29, [], 29⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3852787474 4831838208 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 52426 (mod 65536): B = 3865321234 (mod 4831838208), clock 29, endpoint 103308140 + 129140163 z. -/
def route435 : Chain :=
  ⟨⟨3865321234, 4831838208⟩, 29, [], 29⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3865321234 4831838208 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 52495 (mod 65536): B = 3870408466 (mod 4831838208), clock 29, endpoint 34481369 + 43046721 z. -/
def route436 : Chain :=
  ⟨⟨3870408466, 4831838208⟩, 29, [], 29⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3870408466 4831838208 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 52552 (mod 65536): B = 3874610962 (mod 4831838208), clock 29, endpoint 34518809 + 43046721 z. -/
def route437 : Chain :=
  ⟨⟨3874610962, 4831838208⟩, 29, [], 29⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3874610962 4831838208 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 52585 (mod 65536): B = 3877043986 (mod 4831838208), clock 29, endpoint 310864358 + 387420489 z. -/
def route438 : Chain :=
  ⟨⟨3877043986, 4831838208⟩, 29, [], 29⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3877043986 4831838208 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 52721 (mod 65536): B = 3887070994 (mod 4831838208), clock 29, endpoint 34629815 + 43046721 z. -/
def route439 : Chain :=
  ⟨⟨3887070994, 4831838208⟩, 29, [], 29⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3887070994 4831838208 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 52795 (mod 65536): B = 3892526866 (mod 4831838208), clock 29, endpoint 936317360 + 1162261467 z. -/
def route440 : Chain :=
  ⟨⟨3892526866, 4831838208⟩, 29, [], 29⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3892526866 4831838208 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 52981 (mod 65536): B = 3906240274 (mod 4831838208), clock 29, endpoint 313205339 + 387420489 z. -/
def route441 : Chain :=
  ⟨⟨3906240274, 4831838208⟩, 29, [], 29⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3906240274 4831838208 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 53029 (mod 65536): B = 3909779218 (mod 4831838208), clock 29, endpoint 104496365 + 129140163 z. -/
def route442 : Chain :=
  ⟨⟨3909779218, 4831838208⟩, 29, [], 29⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3909779218 4831838208 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 53086 (mod 65536): B = 3913981714 (mod 4831838208), clock 29, endpoint 104608685 + 129140163 z. -/
def route443 : Chain :=
  ⟨⟨3913981714, 4831838208⟩, 29, [], 29⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3913981714 4831838208 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 53141 (mod 65536): B = 3918036754 (mod 4831838208), clock 29, endpoint 942453569 + 1162261467 z. -/
def route444 : Chain :=
  ⟨⟨3918036754, 4831838208⟩, 29, [], 29⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3918036754 4831838208 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 53307 (mod 65536): B = 3930275602 (mod 4831838208), clock 29, endpoint 2836192583 + 3486784401 z. -/
def route445 : Chain :=
  ⟨⟨3930275602, 4831838208⟩, 29, [], 29⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3930275602 4831838208 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 53622 (mod 65536): B = 3953499922 (mod 4831838208), clock 29, endpoint 316994654 + 387420489 z. -/
def route446 : Chain :=
  ⟨⟨3953499922, 4831838208⟩, 29, [], 29⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3953499922 4831838208 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 53783 (mod 65536): B = 3965370130 (mod 4831838208), clock 29, endpoint 105982139 + 129140163 z. -/
def route447 : Chain :=
  ⟨⟨3965370130, 4831838208⟩, 29, [], 29⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3965370130 4831838208 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 54216 (mod 65536): B = 3997294354 (mod 4831838208), clock 29, endpoint 961518377 + 1162261467 z. -/
def route448 : Chain :=
  ⟨⟨3997294354, 4831838208⟩, 29, [], 29⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3997294354 4831838208 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 54361 (mod 65536): B = 4007984914 (mod 4831838208), clock 29, endpoint 35707034 + 43046721 z. -/
def route449 : Chain :=
  ⟨⟨4007984914, 4831838208⟩, 29, [], 29⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4007984914 4831838208 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 54471 (mod 65536): B = 4016094994 (mod 4831838208), clock 29, endpoint 322013576 + 387420489 z. -/
def route450 : Chain :=
  ⟨⟨4016094994, 4831838208⟩, 29, [], 29⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4016094994 4831838208 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 54781 (mod 65536): B = 4038950674 (mod 4831838208), clock 29, endpoint 971538482 + 1162261467 z. -/
def route451 : Chain :=
  ⟨⟨4038950674, 4831838208⟩, 29, [], 29⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4038950674 4831838208 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 54983 (mod 65536): B = 4053843730 (mod 4831838208), clock 29, endpoint 36115589 + 43046721 z. -/
def route452 : Chain :=
  ⟨⟨4053843730, 4831838208⟩, 29, [], 29⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4053843730 4831838208 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 55098 (mod 65536): B = 4062322450 (mod 4831838208), clock 29, endpoint 325720127 + 387420489 z. -/
def route453 : Chain :=
  ⟨⟨4062322450, 4831838208⟩, 29, [], 29⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4062322450 4831838208 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 55232 (mod 65536): B = 4072202002 (mod 4831838208), clock 29, endpoint 326512277 + 387420489 z. -/
def route454 : Chain :=
  ⟨⟨4072202002, 4831838208⟩, 29, [], 29⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4072202002 4831838208 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 55268 (mod 65536): B = 4074856210 (mod 4831838208), clock 29, endpoint 36302789 + 43046721 z. -/
def route455 : Chain :=
  ⟨⟨4074856210, 4831838208⟩, 29, [], 29⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4074856210 4831838208 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 55292 (mod 65536): B = 4076625682 (mod 4831838208), clock 29, endpoint 108955658 + 129140163 z. -/
def route456 : Chain :=
  ⟨⟨4076625682, 4831838208⟩, 29, [], 29⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4076625682 4831838208 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 55582 (mod 65536): B = 4098006802 (mod 4831838208), clock 29, endpoint 328581326 + 387420489 z. -/
def route457 : Chain :=
  ⟨⟨4098006802, 4831838208⟩, 29, [], 29⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4098006802 4831838208 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 55607 (mod 65536): B = 4099850002 (mod 4831838208), clock 29, endpoint 328729115 + 387420489 z. -/
def route458 : Chain :=
  ⟨⟨4099850002, 4831838208⟩, 29, [], 29⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4099850002 4831838208 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 55762 (mod 65536): B = 4111277842 (mod 4831838208), clock 29, endpoint 109881803 + 129140163 z. -/
def route459 : Chain :=
  ⟨⟨4111277842, 4831838208⟩, 29, [], 29⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4111277842 4831838208 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 55857 (mod 65536): B = 4118282002 (mod 4831838208), clock 29, endpoint 110069003 + 129140163 z. -/
def route460 : Chain :=
  ⟨⟨4118282002, 4831838208⟩, 29, [], 29⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4118282002 4831838208 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 55965 (mod 65536): B = 4126244626 (mod 4831838208), clock 29, endpoint 330845456 + 387420489 z. -/
def route461 : Chain :=
  ⟨⟨4126244626, 4831838208⟩, 29, [], 29⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4126244626 4831838208 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 56111 (mod 65536): B = 4137008914 (mod 4831838208), clock 29, endpoint 331708547 + 387420489 z. -/
def route462 : Chain :=
  ⟨⟨4137008914, 4831838208⟩, 29, [], 29⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4137008914 4831838208 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 56456 (mod 65536): B = 4162445074 (mod 4831838208), clock 29, endpoint 37083116 + 43046721 z. -/
def route463 : Chain :=
  ⟨⟨4162445074, 4831838208⟩, 29, [], 29⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4162445074 4831838208 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 56477 (mod 65536): B = 4163993362 (mod 4831838208), clock 29, endpoint 1001616536 + 1162261467 z. -/
def route464 : Chain :=
  ⟨⟨4163993362, 4831838208⟩, 29, [], 29⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4163993362 4831838208 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 56478 (mod 65536): B = 4164067090 (mod 4831838208), clock 29, endpoint 111292697 + 129140163 z. -/
def route465 : Chain :=
  ⟨⟨4164067090, 4831838208⟩, 29, [], 29⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4164067090 4831838208 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 56510 (mod 65536): B = 4166426386 (mod 4831838208), clock 29, endpoint 37118585 + 43046721 z. -/
def route466 : Chain :=
  ⟨⟨4166426386, 4831838208⟩, 29, [], 29⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4166426386 4831838208 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 56623 (mod 65536): B = 4174757650 (mod 4831838208), clock 29, endpoint 37192808 + 43046721 z. -/
def route467 : Chain :=
  ⟨⟨4174757650, 4831838208⟩, 29, [], 29⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4174757650 4831838208 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 56708 (mod 65536): B = 4181024530 (mod 4831838208), clock 29, endpoint 111745919 + 129140163 z. -/
def route468 : Chain :=
  ⟨⟨4181024530, 4831838208⟩, 29, [], 29⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4181024530 4831838208 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 56760 (mod 65536): B = 4184858386 (mod 4831838208), clock 29, endpoint 1006635458 + 1162261467 z. -/
def route469 : Chain :=
  ⟨⟨4184858386, 4831838208⟩, 29, [], 29⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4184858386 4831838208 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 57610 (mod 65536): B = 4247527186 (mod 4831838208), clock 29, endpoint 113523329 + 129140163 z. -/
def route470 : Chain :=
  ⟨⟨4247527186, 4831838208⟩, 29, [], 29⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4247527186 4831838208 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 57741 (mod 65536): B = 4257185554 (mod 4831838208), clock 29, endpoint 113781467 + 129140163 z. -/
def route471 : Chain :=
  ⟨⟨4257185554, 4831838208⟩, 29, [], 29⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4257185554 4831838208 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 57850 (mod 65536): B = 4265221906 (mod 4831838208), clock 29, endpoint 341988761 + 387420489 z. -/
def route472 : Chain :=
  ⟨⟨4265221906, 4831838208⟩, 29, [], 29⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4265221906 4831838208 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 57854 (mod 65536): B = 4265516818 (mod 4831838208), clock 29, endpoint 114004136 + 129140163 z. -/
def route473 : Chain :=
  ⟨⟨4265516818, 4831838208⟩, 29, [], 29⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4265516818 4831838208 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 57949 (mod 65536): B = 4272520978 (mod 4831838208), clock 29, endpoint 114191336 + 129140163 z. -/
def route474 : Chain :=
  ⟨⟨4272520978, 4831838208⟩, 29, [], 29⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4272520978 4831838208 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 57951 (mod 65536): B = 4272668434 (mod 4831838208), clock 29, endpoint 114195278 + 129140163 z. -/
def route475 : Chain :=
  ⟨⟨4272668434, 4831838208⟩, 29, [], 29⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4272668434 4831838208 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 57957 (mod 65536): B = 4273110802 (mod 4831838208), clock 29, endpoint 342621299 + 387420489 z. -/
def route476 : Chain :=
  ⟨⟨4273110802, 4831838208⟩, 29, [], 29⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4273110802 4831838208 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 57963 (mod 65536): B = 4273553170 (mod 4831838208), clock 29, endpoint 342656768 + 387420489 z. -/
def route477 : Chain :=
  ⟨⟨4273553170, 4831838208⟩, 29, [], 29⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4273553170 4831838208 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 57980 (mod 65536): B = 4274806546 (mod 4831838208), clock 29, endpoint 38084141 + 43046721 z. -/
def route478 : Chain :=
  ⟨⟨4274806546, 4831838208⟩, 29, [], 29⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4274806546 4831838208 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 58032 (mod 65536): B = 4278640402 (mod 4831838208), clock 29, endpoint 3087581996 + 3486784401 z. -/
def route479 : Chain :=
  ⟨⟨4278640402, 4831838208⟩, 29, [], 29⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4278640402 4831838208 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 58037 (mod 65536): B = 4279009042 (mod 4831838208), clock 29, endpoint 1029282671 + 1162261467 z. -/
def route480 : Chain :=
  ⟨⟨4279009042, 4831838208⟩, 29, [], 29⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4279009042 4831838208 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 58089 (mod 65536): B = 4282842898 (mod 4831838208), clock 29, endpoint 343401626 + 387420489 z. -/
def route481 : Chain :=
  ⟨⟨4282842898, 4831838208⟩, 29, [], 29⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4282842898 4831838208 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 58174 (mod 65536): B = 4289109778 (mod 4831838208), clock 29, endpoint 1031712329 + 1162261467 z. -/
def route482 : Chain :=
  ⟨⟨4289109778, 4831838208⟩, 29, [], 29⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4289109778 4831838208 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 58244 (mod 65536): B = 4294270738 (mod 4831838208), clock 29, endpoint 12752516 + 14348907 z. -/
def route483 : Chain :=
  ⟨⟨4294270738, 4831838208⟩, 29, [], 29⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4294270738 4831838208 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 58258 (mod 65536): B = 4295302930 (mod 4831838208), clock 29, endpoint 3099606122 + 3486784401 z. -/
def route484 : Chain :=
  ⟨⟨4295302930, 4831838208⟩, 29, [], 29⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4295302930 4831838208 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 58363 (mod 65536): B = 4303044370 (mod 4831838208), clock 29, endpoint 115007132 + 129140163 z. -/
def route485 : Chain :=
  ⟨⟨4303044370, 4831838208⟩, 29, [], 29⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4303044370 4831838208 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 58429 (mod 65536): B = 4307910418 (mod 4831838208), clock 29, endpoint 345411560 + 387420489 z. -/
def route486 : Chain :=
  ⟨⟨4307910418, 4831838208⟩, 29, [], 29⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4307910418 4831838208 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 58560 (mod 65536): B = 4317568786 (mod 4831838208), clock 29, endpoint 346185974 + 387420489 z. -/
def route487 : Chain :=
  ⟨⟨4317568786, 4831838208⟩, 29, [], 29⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4317568786 4831838208 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 58579 (mod 65536): B = 4318969618 (mod 4831838208), clock 29, endpoint 346298294 + 387420489 z. -/
def route488 : Chain :=
  ⟨⟨4318969618, 4831838208⟩, 29, [], 29⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4318969618 4831838208 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 58610 (mod 65536): B = 4321255186 (mod 4831838208), clock 29, endpoint 346481552 + 387420489 z. -/
def route489 : Chain :=
  ⟨⟨4321255186, 4831838208⟩, 29, [], 29⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4321255186 4831838208 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 58853 (mod 65536): B = 4339171090 (mod 4831838208), clock 29, endpoint 115972688 + 129140163 z. -/
def route490 : Chain :=
  ⟨⟨4339171090, 4831838208⟩, 29, [], 29⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4339171090 4831838208 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 58941 (mod 65536): B = 4345659154 (mod 4831838208), clock 29, endpoint 38715365 + 43046721 z. -/
def route491 : Chain :=
  ⟨⟨4345659154, 4831838208⟩, 29, [], 29⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4345659154 4831838208 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 58968 (mod 65536): B = 4347649810 (mod 4831838208), clock 29, endpoint 116199299 + 129140163 z. -/
def route492 : Chain :=
  ⟨⟨4347649810, 4831838208⟩, 29, [], 29⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4347649810 4831838208 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 59339 (mod 65536): B = 4375002898 (mod 4831838208), clock 29, endpoint 350791085 + 387420489 z. -/
def route493 : Chain :=
  ⟨⟨4375002898, 4831838208⟩, 29, [], 29⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4375002898 4831838208 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 59381 (mod 65536): B = 4378099474 (mod 4831838208), clock 29, endpoint 117013124 + 129140163 z. -/
def route494 : Chain :=
  ⟨⟨4378099474, 4831838208⟩, 29, [], 29⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4378099474 4831838208 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 59483 (mod 65536): B = 4385619730 (mod 4831838208), clock 29, endpoint 3164781152 + 3486784401 z. -/
def route495 : Chain :=
  ⟨⟨4385619730, 4831838208⟩, 29, [], 29⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4385619730 4831838208 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 59503 (mod 65536): B = 4387094290 (mod 4831838208), clock 29, endpoint 351760583 + 387420489 z. -/
def route496 : Chain :=
  ⟨⟨4387094290, 4831838208⟩, 29, [], 29⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4387094290 4831838208 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 59564 (mod 65536): B = 4391591698 (mod 4831838208), clock 29, endpoint 39124577 + 43046721 z. -/
def route497 : Chain :=
  ⟨⟨4391591698, 4831838208⟩, 29, [], 29⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4391591698 4831838208 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 59829 (mod 65536): B = 4411129618 (mod 4831838208), clock 29, endpoint 353687753 + 387420489 z. -/
def route498 : Chain :=
  ⟨⟨4411129618, 4831838208⟩, 29, [], 29⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4411129618 4831838208 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 59970 (mod 65536): B = 4421525266 (mod 4831838208), clock 29, endpoint 1063563851 + 1162261467 z. -/
def route499 : Chain :=
  ⟨⟨4421525266, 4831838208⟩, 29, [], 29⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4421525266 4831838208 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 59985 (mod 65536): B = 4422631186 (mod 4831838208), clock 29, endpoint 118203320 + 129140163 z. -/
def route500 : Chain :=
  ⟨⟨4422631186, 4831838208⟩, 29, [], 29⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4422631186 4831838208 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 60003 (mod 65536): B = 4423958290 (mod 4831838208), clock 29, endpoint 118238789 + 129140163 z. -/
def route501 : Chain :=
  ⟨⟨4423958290, 4831838208⟩, 29, [], 29⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4423958290 4831838208 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 60072 (mod 65536): B = 4429045522 (mod 4831838208), clock 29, endpoint 39458252 + 43046721 z. -/
def route502 : Chain :=
  ⟨⟨4429045522, 4831838208⟩, 29, [], 29⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4429045522 4831838208 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 60129 (mod 65536): B = 4433248018 (mod 4831838208), clock 29, endpoint 39495692 + 43046721 z. -/
def route503 : Chain :=
  ⟨⟨4433248018, 4831838208⟩, 29, [], 29⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4433248018 4831838208 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 60210 (mod 65536): B = 4439219986 (mod 4831838208), clock 29, endpoint 118646687 + 129140163 z. -/
def route504 : Chain :=
  ⟨⟨4439219986, 4831838208⟩, 29, [], 29⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4439219986 4831838208 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 60298 (mod 65536): B = 4445708050 (mod 4831838208), clock 29, endpoint 39606698 + 43046721 z. -/
def route505 : Chain :=
  ⟨⟨4445708050, 4831838208⟩, 29, [], 29⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4445708050 4831838208 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 60482 (mod 65536): B = 4459274002 (mod 4831838208), clock 29, endpoint 3217932056 + 3486784401 z. -/
def route506 : Chain :=
  ⟨⟨4459274002, 4831838208⟩, 29, [], 29⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4459274002 4831838208 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 60830 (mod 65536): B = 4484931346 (mod 4831838208), clock 29, endpoint 359605232 + 387420489 z. -/
def route507 : Chain :=
  ⟨⟨4484931346, 4831838208⟩, 29, [], 29⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4484931346 4831838208 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 60859 (mod 65536): B = 4487069458 (mod 4831838208), clock 29, endpoint 3237990005 + 3486784401 z. -/
def route508 : Chain :=
  ⟨⟨4487069458, 4831838208⟩, 29, [], 29⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4487069458 4831838208 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 60908 (mod 65536): B = 4490682130 (mod 4831838208), clock 29, endpoint 120022112 + 129140163 z. -/
def route509 : Chain :=
  ⟨⟨4490682130, 4831838208⟩, 29, [], 29⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4490682130 4831838208 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 61189 (mod 65536): B = 4511399698 (mod 4831838208), clock 29, endpoint 1085182454 + 1162261467 z. -/
def route510 : Chain :=
  ⟨⟨4511399698, 4831838208⟩, 29, [], 29⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4511399698 4831838208 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 61205 (mod 65536): B = 4512579346 (mod 4831838208), clock 29, endpoint 361822070 + 387420489 z. -/
def route511 : Chain :=
  ⟨⟨4512579346, 4831838208⟩, 29, [], 29⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4512579346 4831838208 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 61260 (mod 65536): B = 4516634386 (mod 4831838208), clock 29, endpoint 40238579 + 43046721 z. -/
def route512 : Chain :=
  ⟨⟨4516634386, 4831838208⟩, 29, [], 29⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4516634386 4831838208 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 61293 (mod 65536): B = 4519067410 (mod 4831838208), clock 29, endpoint 362342288 + 387420489 z. -/
def route513 : Chain :=
  ⟨⟨4519067410, 4831838208⟩, 29, [], 29⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4519067410 4831838208 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 61455 (mod 65536): B = 4531011346 (mod 4831838208), clock 29, endpoint 121099988 + 129140163 z. -/
def route514 : Chain :=
  ⟨⟨4531011346, 4831838208⟩, 29, [], 29⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4531011346 4831838208 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 61473 (mod 65536): B = 4532338450 (mod 4831838208), clock 29, endpoint 121135457 + 129140163 z. -/
def route515 : Chain :=
  ⟨⟨4532338450, 4831838208⟩, 29, [], 29⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4532338450 4831838208 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 61586 (mod 65536): B = 4540669714 (mod 4831838208), clock 29, endpoint 121358126 + 129140163 z. -/
def route516 : Chain :=
  ⟨⟨4540669714, 4831838208⟩, 29, [], 29⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4540669714 4831838208 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 61793 (mod 65536): B = 4555931410 (mod 4831838208), clock 29, endpoint 1095894218 + 1162261467 z. -/
def route517 : Chain :=
  ⟨⟨4555931410, 4831838208⟩, 29, [], 29⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4555931410 4831838208 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 61827 (mod 65536): B = 4558438162 (mod 4831838208), clock 29, endpoint 365499065 + 387420489 z. -/
def route518 : Chain :=
  ⟨⟨4558438162, 4831838208⟩, 29, [], 29⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4558438162 4831838208 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 61828 (mod 65536): B = 4558511890 (mod 4831838208), clock 29, endpoint 40611665 + 43046721 z. -/
def route519 : Chain :=
  ⟨⟨4558511890, 4831838208⟩, 29, [], 29⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4558511890 4831838208 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 61935 (mod 65536): B = 4566400786 (mod 4831838208), clock 29, endpoint 366137516 + 387420489 z. -/
def route520 : Chain :=
  ⟨⟨4566400786, 4831838208⟩, 29, [], 29⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4566400786 4831838208 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 61982 (mod 65536): B = 4569866002 (mod 4831838208), clock 29, endpoint 122138453 + 129140163 z. -/
def route521 : Chain :=
  ⟨⟨4569866002, 4831838208⟩, 29, [], 29⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4569866002 4831838208 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 62248 (mod 65536): B = 4589477650 (mod 4831838208), clock 29, endpoint 122662613 + 129140163 z. -/
def route522 : Chain :=
  ⟨⟨4589477650, 4831838208⟩, 29, [], 29⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4589477650 4831838208 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 62447 (mod 65536): B = 4604149522 (mod 4831838208), clock 29, endpoint 41018249 + 43046721 z. -/
def route523 : Chain :=
  ⟨⟨4604149522, 4831838208⟩, 29, [], 29⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4604149522 4831838208 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 62491 (mod 65536): B = 4607393554 (mod 4831838208), clock 29, endpoint 3324819107 + 3486784401 z. -/
def route524 : Chain :=
  ⟨⟨4607393554, 4831838208⟩, 29, [], 29⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4607393554 4831838208 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 62725 (mod 65536): B = 4624645906 (mod 4831838208), clock 29, endpoint 3337268870 + 3486784401 z. -/
def route525 : Chain :=
  ⟨⟨4624645906, 4831838208⟩, 29, [], 29⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4624645906 4831838208 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 62939 (mod 65536): B = 4640423698 (mod 4831838208), clock 29, endpoint 372072728 + 387420489 z. -/
def route526 : Chain :=
  ⟨⟨4640423698, 4831838208⟩, 29, [], 29⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4640423698 4831838208 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 63226 (mod 65536): B = 4661583634 (mod 4831838208), clock 29, endpoint 124589783 + 129140163 z. -/
def route527 : Chain :=
  ⟨⟨4661583634, 4831838208⟩, 29, [], 29⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4661583634 4831838208 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 63239 (mod 65536): B = 4662542098 (mod 4831838208), clock 29, endpoint 41538467 + 43046721 z. -/
def route528 : Chain :=
  ⟨⟨4662542098, 4831838208⟩, 29, [], 29⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4662542098 4831838208 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 63339 (mod 65536): B = 4669914898 (mod 4831838208), clock 29, endpoint 124812452 + 129140163 z. -/
def route529 : Chain :=
  ⟨⟨4669914898, 4831838208⟩, 29, [], 29⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4669914898 4831838208 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 63434 (mod 65536): B = 4676919058 (mod 4831838208), clock 29, endpoint 124999652 + 129140163 z. -/
def route530 : Chain :=
  ⟨⟨4676919058, 4831838208⟩, 29, [], 29⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4676919058 4831838208 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 63461 (mod 65536): B = 4678909714 (mod 4831838208), clock 29, endpoint 375158567 + 387420489 z. -/
def route531 : Chain :=
  ⟨⟨4678909714, 4831838208⟩, 29, [], 29⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4678909714 4831838208 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 63542 (mod 65536): B = 4684881682 (mod 4831838208), clock 29, endpoint 375637403 + 387420489 z. -/
def route532 : Chain :=
  ⟨⟨4684881682, 4831838208⟩, 29, [], 29⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4684881682 4831838208 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 63547 (mod 65536): B = 4685250322 (mod 4831838208), clock 29, endpoint 1127000882 + 1162261467 z. -/
def route533 : Chain :=
  ⟨⟨4685250322, 4831838208⟩, 29, [], 29⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4685250322 4831838208 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 63688 (mod 65536): B = 4695645970 (mod 4831838208), clock 29, endpoint 376500494 + 387420489 z. -/
def route534 : Chain :=
  ⟨⟨4695645970, 4831838208⟩, 29, [], 29⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4695645970 4831838208 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 63715 (mod 65536): B = 4697636626 (mod 4831838208), clock 29, endpoint 1129980314 + 1162261467 z. -/
def route535 : Chain :=
  ⟨⟨4697636626, 4831838208⟩, 29, [], 29⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4697636626 4831838208 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 63735 (mod 65536): B = 4699111186 (mod 4831838208), clock 29, endpoint 125592779 + 129140163 z. -/
def route536 : Chain :=
  ⟨⟨4699111186, 4831838208⟩, 29, [], 29⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4699111186 4831838208 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 63941 (mod 65536): B = 4714299154 (mod 4831838208), clock 29, endpoint 1133988356 + 1162261467 z. -/
def route537 : Chain :=
  ⟨⟨4714299154, 4831838208⟩, 29, [], 29⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4714299154 4831838208 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 63943 (mod 65536): B = 4714446610 (mod 4831838208), clock 29, endpoint 126002648 + 129140163 z. -/
def route538 : Chain :=
  ⟨⟨4714446610, 4831838208⟩, 29, [], 29⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4714446610 4831838208 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 64158 (mod 65536): B = 4730298130 (mod 4831838208), clock 29, endpoint 379278929 + 387420489 z. -/
def route539 : Chain :=
  ⟨⟨4730298130, 4831838208⟩, 29, [], 29⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4730298130 4831838208 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 64183 (mod 65536): B = 4732141330 (mod 4831838208), clock 29, endpoint 379426718 + 387420489 z. -/
def route540 : Chain :=
  ⟨⟨4732141330, 4831838208⟩, 29, [], 29⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4732141330 4831838208 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 64200 (mod 65536): B = 4733394706 (mod 4831838208), clock 29, endpoint 42169691 + 43046721 z. -/
def route541 : Chain :=
  ⟨⟨4733394706, 4831838208⟩, 29, [], 29⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4733394706 4831838208 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 64208 (mod 65536): B = 4733984530 (mod 4831838208), clock 29, endpoint 379574507 + 387420489 z. -/
def route542 : Chain :=
  ⟨⟨4733984530, 4831838208⟩, 29, [], 29⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4733984530 4831838208 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 64338 (mod 65536): B = 4743569170 (mod 4831838208), clock 29, endpoint 126781004 + 129140163 z. -/
def route543 : Chain :=
  ⟨⟨4743569170, 4831838208⟩, 29, [], 29⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4743569170 4831838208 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 64537 (mod 65536): B = 4758241042 (mod 4831838208), clock 29, endpoint 381519416 + 387420489 z. -/
def route544 : Chain :=
  ⟨⟨4758241042, 4831838208⟩, 29, [], 29⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4758241042 4831838208 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 64696 (mod 65536): B = 4769963794 (mod 4831838208), clock 29, endpoint 127486451 + 129140163 z. -/
def route545 : Chain :=
  ⟨⟨4769963794, 4831838208⟩, 29, [], 29⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4769963794 4831838208 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 64786 (mod 65536): B = 4776599314 (mod 4831838208), clock 29, endpoint 382991393 + 387420489 z. -/
def route546 : Chain :=
  ⟨⟨4776599314, 4831838208⟩, 29, [], 29⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4776599314 4831838208 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 64818 (mod 65536): B = 4778958610 (mod 4831838208), clock 29, endpoint 383180564 + 387420489 z. -/
def route547 : Chain :=
  ⟨⟨4778958610, 4831838208⟩, 29, [], 29⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4778958610 4831838208 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 64912 (mod 65536): B = 4785889042 (mod 4831838208), clock 29, endpoint 383736251 + 387420489 z. -/
def route548 : Chain :=
  ⟨⟨4785889042, 4831838208⟩, 29, [], 29⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4785889042 4831838208 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 64979 (mod 65536): B = 4790828818 (mod 4831838208), clock 29, endpoint 128044109 + 129140163 z. -/
def route549 : Chain :=
  ⟨⟨4790828818, 4831838208⟩, 29, [], 29⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4790828818 4831838208 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 65049 (mod 65536): B = 4795989778 (mod 4831838208), clock 29, endpoint 42727349 + 43046721 z. -/
def route550 : Chain :=
  ⟨⟨4795989778, 4831838208⟩, 29, [], 29⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4795989778 4831838208 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 65078 (mod 65536): B = 4798127890 (mod 4831838208), clock 29, endpoint 1154152712 + 1162261467 z. -/
def route551 : Chain :=
  ⟨⟨4798127890, 4831838208⟩, 29, [], 29⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4798127890 4831838208 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 65440 (mod 65536): B = 4824817426 (mod 4831838208), clock 29, endpoint 386857559 + 387420489 z. -/
def route552 : Chain :=
  ⟨⟨4824817426, 4831838208⟩, 29, [], 29⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4824817426 4831838208 :=
  path (face J) hinv route552 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow7Depth16
