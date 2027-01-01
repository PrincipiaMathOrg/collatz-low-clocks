import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,7) depth 15: 302 merged classes

Row (2,7) is `B = 57106 + 73728 n` (mali's V J map n-70e7a5cbda).
Depth <= 14 merged classes were formalized separately; these are the
minimal equal-clock merged classes at depth 15 excluding subclasses
of mali's largest paid row-7 class `n = 28 (mod 64)` (the six further
depth-15 minimal classes n = 988, 19548, 20316, 22108, 26140, 28892
are largest subclasses, excluded):
n = 152, 168, 223, 325, 363, 482, 528, 613, 676, 688, 745, 914, 1085, 1214, 1216, 1226, 1235, 1240, 1356, 1496, 1522, 1579, 1835, 1905, 2139, 2159, 2257, 2394, 2570, 2583, 2738, 2881, 2994, 3138, 3299, 3515, 3525, 3545, 3616, 3732, 3949, 4208, 4268, 4279, 4295, 4482, 4484, 4591, 4833, 4882, 5125, 5127, 5301, 5381, 5424, 5499, 5579, 5679, 5680, 5935, 6074, 6117, 6161, 6344, 6370, 6500, 6541, 6583, 6814, 6980, 7031, 7122, 7164, 7193, 7320, 7474, 7568, 7745, 7789, 7961, 8027, 8053, 8067, 8096, 8144, 8181, 8237, 8253, 8378, 8652, 8699, 8722, 8803, 8923, 8925, 8986, 8991, 9001, 9043, 9073, 9085, 9214, 9299, 9482, 9611, 9753, 9834, 9863, 9905, 10119, 10202, 10230, 10302, 10413, 10458, 10480, 10528, 10713, 10782, 10989, 11025, 11251, 11364, 11438, 11759, 11813, 11922, 12077, 12126, 12181, 12268, 12346, 12535, 12833, 13072, 13256, 13355, 13512, 13675, 13694, 13738, 13779, 13821, 13921, 14076, 14077, 14332, 14344, 14431, 14514, 14586, 14641, 14834, 14897, 14938, 15032, 15164, 15199, 15517, 15748, 15764, 15800, 16126, 16186, 16387, 16502, 16587, 16650, 16695, 16733, 16989, 16991, 17001, 17200, 17214, 17313, 17470, 17482, 17520, 17696, 18008, 18133, 18602, 18728, 18875, 18953, 19010, 19025, 19075, 19386, 19496, 19745, 19895, 20069, 20229, 20339, 20427, 20495, 20565, 20677, 20819, 20833, 21023, 21089, 21188, 21275, 21288, 21385, 21469, 21639, 21956, 21978, 22163, 22218, 22293, 22298, 22373, 22447, 22474, 22722, 22755, 22807, 22915, 22981, 22983, 23024, 23067, 23250, 23294, 23363, 23542, 23608, 23748, 24027, 24118, 25059, 25236, 25320, 25359, 25493, 25597, 25717, 26008, 26251, 26276, 26417, 26487, 26562, 26602, 26765, 26913, 26941, 27019, 27024, 27096, 27251, 27507, 27576, 27698, 27733, 27761, 27780, 28072, 28155, 28268, 28405, 28509, 28553, 28581, 28731, 28791, 28829, 28920, 29046, 29186, 29204, 29225, 29401, 29895, 29924, 30024, 30156, 30445, 30447, 30488, 30495, 30692, 30714, 30827, 30844, 30850, 31006, 31378, 31491, 31535, 31774, 31880, 32172, 32484, 32693, 32700, 32749 (mod 32768).
Arms `B` and `9B-1` meet at equal clock 28, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 302/32768 of row parameter,
pairwise disjoint, disjoint from depth <= 14 classes and from the
largest paid class. Ternary overlap not computed, no net coverage
claimed. Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow7Depth15
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 152 (mod 32768): B = 11263762 (mod 2415919104), clock 28, endpoint 602093 + 129140163 z. -/
def route0 : Chain :=
  ⟨⟨11263762, 2415919104⟩, 28, [], 28⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11263762 2415919104 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 168 (mod 32768): B = 12443410 (mod 2415919104), clock 28, endpoint 221717 + 43046721 z. -/
def route1 : Chain :=
  ⟨⟨12443410, 2415919104⟩, 28, [], 28⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12443410 2415919104 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 223 (mod 32768): B = 16498450 (mod 2415919104), clock 28, endpoint 2645723 + 387420489 z. -/
def route2 : Chain :=
  ⟨⟨16498450, 2415919104⟩, 28, [], 28⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16498450 2415919104 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 325 (mod 32768): B = 24018706 (mod 2415919104), clock 28, endpoint 3851678 + 387420489 z. -/
def route3 : Chain :=
  ⟨⟨24018706, 2415919104⟩, 28, [], 28⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24018706 2415919104 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 363 (mod 32768): B = 26820370 (mod 2415919104), clock 28, endpoint 4300958 + 387420489 z. -/
def route4 : Chain :=
  ⟨⟨26820370, 2415919104⟩, 28, [], 28⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26820370 2415919104 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 482 (mod 32768): B = 35594002 (mod 2415919104), clock 28, endpoint 5707910 + 387420489 z. -/
def route5 : Chain :=
  ⟨⟨35594002, 2415919104⟩, 28, [], 28⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35594002 2415919104 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 528 (mod 32768): B = 38985490 (mod 2415919104), clock 28, endpoint 2083925 + 129140163 z. -/
def route6 : Chain :=
  ⟨⟨38985490, 2415919104⟩, 28, [], 28⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38985490 2415919104 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 613 (mod 32768): B = 45252370 (mod 2415919104), clock 28, endpoint 2418914 + 129140163 z. -/
def route7 : Chain :=
  ⟨⟨45252370, 2415919104⟩, 28, [], 28⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45252370 2415919104 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 676 (mod 32768): B = 49897234 (mod 2415919104), clock 28, endpoint 889067 + 43046721 z. -/
def route8 : Chain :=
  ⟨⟨49897234, 2415919104⟩, 28, [], 28⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49897234 2415919104 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 688 (mod 32768): B = 50781970 (mod 2415919104), clock 28, endpoint 24430430 + 1162261467 z. -/
def route9 : Chain :=
  ⟨⟨50781970, 2415919104⟩, 28, [], 28⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50781970 2415919104 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 745 (mod 32768): B = 54984466 (mod 2415919104), clock 28, endpoint 2939132 + 129140163 z. -/
def route10 : Chain :=
  ⟨⟨54984466, 2415919104⟩, 28, [], 28⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54984466 2415919104 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 914 (mod 32768): B = 67444498 (mod 2415919104), clock 28, endpoint 32446514 + 1162261467 z. -/
def route11 : Chain :=
  ⟨⟨67444498, 2415919104⟩, 28, [], 28⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67444498 2415919104 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 1085 (mod 32768): B = 80051986 (mod 2415919104), clock 28, endpoint 4279088 + 129140163 z. -/
def route12 : Chain :=
  ⟨⟨80051986, 2415919104⟩, 28, [], 28⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80051986 2415919104 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 1214 (mod 32768): B = 89562898 (mod 2415919104), clock 28, endpoint 1595828 + 43046721 z. -/
def route13 : Chain :=
  ⟨⟨89562898, 2415919104⟩, 28, [], 28⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89562898 2415919104 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 1216 (mod 32768): B = 89710354 (mod 2415919104), clock 28, endpoint 4795364 + 129140163 z. -/
def route14 : Chain :=
  ⟨⟨89710354, 2415919104⟩, 28, [], 28⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89710354 2415919104 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 1226 (mod 32768): B = 90447634 (mod 2415919104), clock 28, endpoint 4834775 + 129140163 z. -/
def route15 : Chain :=
  ⟨⟨90447634, 2415919104⟩, 28, [], 28⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90447634 2415919104 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 1235 (mod 32768): B = 91111186 (mod 2415919104), clock 28, endpoint 4870244 + 129140163 z. -/
def route16 : Chain :=
  ⟨⟨91111186, 2415919104⟩, 28, [], 28⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91111186 2415919104 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 1240 (mod 32768): B = 91479826 (mod 2415919104), clock 28, endpoint 14669849 + 387420489 z. -/
def route17 : Chain :=
  ⟨⟨91479826, 2415919104⟩, 28, [], 28⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91479826 2415919104 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 1356 (mod 32768): B = 100032274 (mod 2415919104), clock 28, endpoint 1782371 + 43046721 z. -/
def route18 : Chain :=
  ⟨⟨100032274, 2415919104⟩, 28, [], 28⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100032274 2415919104 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 1496 (mod 32768): B = 110354194 (mod 2415919104), clock 28, endpoint 1966286 + 43046721 z. -/
def route19 : Chain :=
  ⟨⟨110354194, 2415919104⟩, 28, [], 28⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110354194 2415919104 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 1522 (mod 32768): B = 112271122 (mod 2415919104), clock 28, endpoint 18003971 + 387420489 z. -/
def route20 : Chain :=
  ⟨⟨112271122, 2415919104⟩, 28, [], 28⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112271122 2415919104 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 1579 (mod 32768): B = 116473618 (mod 2415919104), clock 28, endpoint 18677891 + 387420489 z. -/
def route21 : Chain :=
  ⟨⟨116473618, 2415919104⟩, 28, [], 28⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116473618 2415919104 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 1835 (mod 32768): B = 135347986 (mod 2415919104), clock 28, endpoint 2411624 + 43046721 z. -/
def route22 : Chain :=
  ⟨⟨135347986, 2415919104⟩, 28, [], 28⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135347986 2415919104 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 1905 (mod 32768): B = 140508946 (mod 2415919104), clock 28, endpoint 7510745 + 129140163 z. -/
def route23 : Chain :=
  ⟨⟨140508946, 2415919104⟩, 28, [], 28⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140508946 2415919104 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 2139 (mod 32768): B = 157761298 (mod 2415919104), clock 28, endpoint 75896534 + 1162261467 z. -/
def route24 : Chain :=
  ⟨⟨157761298, 2415919104⟩, 28, [], 28⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 157761298 2415919104 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 2159 (mod 32768): B = 159235858 (mod 2415919104), clock 28, endpoint 8511770 + 129140163 z. -/
def route25 : Chain :=
  ⟨⟨159235858, 2415919104⟩, 28, [], 28⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 159235858 2415919104 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 2257 (mod 32768): B = 166461202 (mod 2415919104), clock 28, endpoint 240245777 + 3486784401 z. -/
def route26 : Chain :=
  ⟨⟨166461202, 2415919104⟩, 28, [], 28⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 166461202 2415919104 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 2394 (mod 32768): B = 176561938 (mod 2415919104), clock 28, endpoint 9437915 + 129140163 z. -/
def route27 : Chain :=
  ⟨⟨176561938, 2415919104⟩, 28, [], 28⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 176561938 2415919104 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 2570 (mod 32768): B = 189538066 (mod 2415919104), clock 28, endpoint 3377180 + 43046721 z. -/
def route28 : Chain :=
  ⟨⟨189538066, 2415919104⟩, 28, [], 28⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 189538066 2415919104 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 2583 (mod 32768): B = 190496530 (mod 2415919104), clock 28, endpoint 10182773 + 129140163 z. -/
def route29 : Chain :=
  ⟨⟨190496530, 2415919104⟩, 28, [], 28⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 190496530 2415919104 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 2738 (mod 32768): B = 201924370 (mod 2415919104), clock 28, endpoint 32380904 + 387420489 z. -/
def route30 : Chain :=
  ⟨⟨201924370, 2415919104⟩, 28, [], 28⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 201924370 2415919104 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 2881 (mod 32768): B = 212467474 (mod 2415919104), clock 28, endpoint 3785735 + 43046721 z. -/
def route31 : Chain :=
  ⟨⟨212467474, 2415919104⟩, 28, [], 28⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 212467474 2415919104 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 2994 (mod 32768): B = 220798738 (mod 2415919104), clock 28, endpoint 3934181 + 43046721 z. -/
def route32 : Chain :=
  ⟨⟨220798738, 2415919104⟩, 28, [], 28⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 220798738 2415919104 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 3138 (mod 32768): B = 231415570 (mod 2415919104), clock 28, endpoint 111330470 + 1162261467 z. -/
def route33 : Chain :=
  ⟨⟨231415570, 2415919104⟩, 28, [], 28⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 231415570 2415919104 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 3299 (mod 32768): B = 243285778 (mod 2415919104), clock 28, endpoint 13004561 + 129140163 z. -/
def route34 : Chain :=
  ⟨⟨243285778, 2415919104⟩, 28, [], 28⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 243285778 2415919104 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 3515 (mod 32768): B = 259211026 (mod 2415919104), clock 28, endpoint 124702436 + 1162261467 z. -/
def route35 : Chain :=
  ⟨⟨259211026, 2415919104⟩, 28, [], 28⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 259211026 2415919104 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 3525 (mod 32768): B = 259948306 (mod 2415919104), clock 28, endpoint 13895237 + 129140163 z. -/
def route36 : Chain :=
  ⟨⟨259948306, 2415919104⟩, 28, [], 28⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 259948306 2415919104 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 3545 (mod 32768): B = 261422866 (mod 2415919104), clock 28, endpoint 13974059 + 129140163 z. -/
def route37 : Chain :=
  ⟨⟨261422866, 2415919104⟩, 28, [], 28⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 261422866 2415919104 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 3616 (mod 32768): B = 266657554 (mod 2415919104), clock 28, endpoint 4751291 + 43046721 z. -/
def route38 : Chain :=
  ⟨⟨266657554, 2415919104⟩, 28, [], 28⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 266657554 2415919104 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 3732 (mod 32768): B = 275210002 (mod 2415919104), clock 28, endpoint 4903679 + 43046721 z. -/
def route39 : Chain :=
  ⟨⟨275210002, 2415919104⟩, 28, [], 28⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 275210002 2415919104 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 3949 (mod 32768): B = 291208978 (mod 2415919104), clock 28, endpoint 15566240 + 129140163 z. -/
def route40 : Chain :=
  ⟨⟨291208978, 2415919104⟩, 28, [], 28⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 291208978 2415919104 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 4208 (mod 32768): B = 310304530 (mod 2415919104), clock 28, endpoint 49760912 + 387420489 z. -/
def route41 : Chain :=
  ⟨⟨310304530, 2415919104⟩, 28, [], 28⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 310304530 2415919104 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 4268 (mod 32768): B = 314728210 (mod 2415919104), clock 28, endpoint 5607812 + 43046721 z. -/
def route42 : Chain :=
  ⟨⟨314728210, 2415919104⟩, 28, [], 28⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 314728210 2415919104 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 4279 (mod 32768): B = 315539218 (mod 2415919104), clock 28, endpoint 16866785 + 129140163 z. -/
def route43 : Chain :=
  ⟨⟨315539218, 2415919104⟩, 28, [], 28⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 315539218 2415919104 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 4295 (mod 32768): B = 316718866 (mod 2415919104), clock 28, endpoint 5643281 + 43046721 z. -/
def route44 : Chain :=
  ⟨⟨316718866, 2415919104⟩, 28, [], 28⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 316718866 2415919104 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 4482 (mod 32768): B = 330506002 (mod 2415919104), clock 28, endpoint 53000450 + 387420489 z. -/
def route45 : Chain :=
  ⟨⟨330506002, 2415919104⟩, 28, [], 28⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 330506002 2415919104 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 4484 (mod 32768): B = 330653458 (mod 2415919104), clock 28, endpoint 1963856 + 14348907 z. -/
def route46 : Chain :=
  ⟨⟨330653458, 2415919104⟩, 28, [], 28⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 330653458 2415919104 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 4591 (mod 32768): B = 338542354 (mod 2415919104), clock 28, endpoint 18096392 + 129140163 z. -/
def route47 : Chain :=
  ⟨⟨338542354, 2415919104⟩, 28, [], 28⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 338542354 2415919104 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 4833 (mod 32768): B = 356384530 (mod 2415919104), clock 28, endpoint 6350042 + 43046721 z. -/
def route48 : Chain :=
  ⟨⟨356384530, 2415919104⟩, 28, [], 28⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 356384530 2415919104 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 4882 (mod 32768): B = 359997202 (mod 2415919104), clock 28, endpoint 19243235 + 129140163 z. -/
def route49 : Chain :=
  ⟨⟨359997202, 2415919104⟩, 28, [], 28⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 359997202 2415919104 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 5125 (mod 32768): B = 377913106 (mod 2415919104), clock 28, endpoint 60602726 + 387420489 z. -/
def route50 : Chain :=
  ⟨⟨377913106, 2415919104⟩, 28, [], 28⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 377913106 2415919104 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 5127 (mod 32768): B = 378060562 (mod 2415919104), clock 28, endpoint 181879121 + 1162261467 z. -/
def route51 : Chain :=
  ⟨⟨378060562, 2415919104⟩, 28, [], 28⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 378060562 2415919104 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 5301 (mod 32768): B = 390889234 (mod 2415919104), clock 28, endpoint 62683598 + 387420489 z. -/
def route52 : Chain :=
  ⟨⟨390889234, 2415919104⟩, 28, [], 28⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 390889234 2415919104 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 5381 (mod 32768): B = 396787474 (mod 2415919104), clock 28, endpoint 190888346 + 1162261467 z. -/
def route53 : Chain :=
  ⟨⟨396787474, 2415919104⟩, 28, [], 28⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 396787474 2415919104 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 5424 (mod 32768): B = 399957778 (mod 2415919104), clock 28, endpoint 64137845 + 387420489 z. -/
def route54 : Chain :=
  ⟨⟨399957778, 2415919104⟩, 28, [], 28⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 399957778 2415919104 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 5499 (mod 32768): B = 405487378 (mod 2415919104), clock 28, endpoint 65024579 + 387420489 z. -/
def route55 : Chain :=
  ⟨⟨405487378, 2415919104⟩, 28, [], 28⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 405487378 2415919104 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 5579 (mod 32768): B = 411385618 (mod 2415919104), clock 28, endpoint 197911289 + 1162261467 z. -/
def route56 : Chain :=
  ⟨⟨411385618, 2415919104⟩, 28, [], 28⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 411385618 2415919104 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 5679 (mod 32768): B = 418758418 (mod 2415919104), clock 28, endpoint 67152746 + 387420489 z. -/
def route57 : Chain :=
  ⟨⟨418758418, 2415919104⟩, 28, [], 28⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 418758418 2415919104 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 5680 (mod 32768): B = 418832146 (mod 2415919104), clock 28, endpoint 7462730 + 43046721 z. -/
def route58 : Chain :=
  ⟨⟨418832146, 2415919104⟩, 28, [], 28⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 418832146 2415919104 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 5935 (mod 32768): B = 437632786 (mod 2415919104), clock 28, endpoint 7797719 + 43046721 z. -/
def route59 : Chain :=
  ⟨⟨437632786, 2415919104⟩, 28, [], 28⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 437632786 2415919104 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 6074 (mod 32768): B = 447880978 (mod 2415919104), clock 28, endpoint 71822882 + 387420489 z. -/
def route60 : Chain :=
  ⟨⟨447880978, 2415919104⟩, 28, [], 28⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 447880978 2415919104 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 6117 (mod 32768): B = 451051282 (mod 2415919104), clock 28, endpoint 24110426 + 129140163 z. -/
def route61 : Chain :=
  ⟨⟨451051282, 2415919104⟩, 28, [], 28⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 451051282 2415919104 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 6161 (mod 32768): B = 454295314 (mod 2415919104), clock 28, endpoint 8094611 + 43046721 z. -/
def route62 : Chain :=
  ⟨⟨454295314, 2415919104⟩, 28, [], 28⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 454295314 2415919104 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 6344 (mod 32768): B = 467787538 (mod 2415919104), clock 28, endpoint 25005044 + 129140163 z. -/
def route63 : Chain :=
  ⟨⟨467787538, 2415919104⟩, 28, [], 28⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 467787538 2415919104 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 6370 (mod 32768): B = 469704466 (mod 2415919104), clock 28, endpoint 75322529 + 387420489 z. -/
def route64 : Chain :=
  ⟨⟨469704466, 2415919104⟩, 28, [], 28⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 469704466 2415919104 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 6500 (mod 32768): B = 479289106 (mod 2415919104), clock 28, endpoint 8539949 + 43046721 z. -/
def route65 : Chain :=
  ⟨⟨479289106, 2415919104⟩, 28, [], 28⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 479289106 2415919104 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 6541 (mod 32768): B = 482311954 (mod 2415919104), clock 28, endpoint 25781429 + 129140163 z. -/
def route66 : Chain :=
  ⟨⟨482311954, 2415919104⟩, 28, [], 28⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 482311954 2415919104 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 6583 (mod 32768): B = 485408530 (mod 2415919104), clock 28, endpoint 77840858 + 387420489 z. -/
def route67 : Chain :=
  ⟨⟨485408530, 2415919104⟩, 28, [], 28⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 485408530 2415919104 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 6814 (mod 32768): B = 502439698 (mod 2415919104), clock 28, endpoint 26857334 + 129140163 z. -/
def route68 : Chain :=
  ⟨⟨502439698, 2415919104⟩, 28, [], 28⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 502439698 2415919104 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 6980 (mod 32768): B = 514678546 (mod 2415919104), clock 28, endpoint 82534646 + 387420489 z. -/
def route69 : Chain :=
  ⟨⟨514678546, 2415919104⟩, 28, [], 28⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 514678546 2415919104 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 7031 (mod 32768): B = 518438674 (mod 2415919104), clock 28, endpoint 27712541 + 129140163 z. -/
def route70 : Chain :=
  ⟨⟨518438674, 2415919104⟩, 28, [], 28⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 518438674 2415919104 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 7122 (mod 32768): B = 525147922 (mod 2415919104), clock 28, endpoint 9357059 + 43046721 z. -/
def route71 : Chain :=
  ⟨⟨525147922, 2415919104⟩, 28, [], 28⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 525147922 2415919104 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 7164 (mod 32768): B = 528244498 (mod 2415919104), clock 28, endpoint 28236701 + 129140163 z. -/
def route72 : Chain :=
  ⟨⟨528244498, 2415919104⟩, 28, [], 28⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 528244498 2415919104 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 7193 (mod 32768): B = 530382610 (mod 2415919104), clock 28, endpoint 28350992 + 129140163 z. -/
def route73 : Chain :=
  ⟨⟨530382610, 2415919104⟩, 28, [], 28⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 530382610 2415919104 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 7320 (mod 32768): B = 539746066 (mod 2415919104), clock 28, endpoint 9617168 + 43046721 z. -/
def route74 : Chain :=
  ⟨⟨539746066, 2415919104⟩, 28, [], 28⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 539746066 2415919104 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 7474 (mod 32768): B = 551100178 (mod 2415919104), clock 28, endpoint 29458424 + 129140163 z. -/
def route75 : Chain :=
  ⟨⟨551100178, 2415919104⟩, 28, [], 28⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 551100178 2415919104 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 7568 (mod 32768): B = 558030610 (mod 2415919104), clock 28, endpoint 29828882 + 129140163 z. -/
def route76 : Chain :=
  ⟨⟨558030610, 2415919104⟩, 28, [], 28⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 558030610 2415919104 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 7745 (mod 32768): B = 571080466 (mod 2415919104), clock 28, endpoint 10175483 + 43046721 z. -/
def route77 : Chain :=
  ⟨⟨571080466, 2415919104⟩, 28, [], 28⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 571080466 2415919104 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 7789 (mod 32768): B = 574324498 (mod 2415919104), clock 28, endpoint 92099558 + 387420489 z. -/
def route78 : Chain :=
  ⟨⟨574324498, 2415919104⟩, 28, [], 28⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 574324498 2415919104 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 7961 (mod 32768): B = 587005714 (mod 2415919104), clock 28, endpoint 3486413 + 14348907 z. -/
def route79 : Chain :=
  ⟨⟨587005714, 2415919104⟩, 28, [], 28⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 587005714 2415919104 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 8027 (mod 32768): B = 591871762 (mod 2415919104), clock 28, endpoint 284740391 + 1162261467 z. -/
def route80 : Chain :=
  ⟨⟨591871762, 2415919104⟩, 28, [], 28⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 591871762 2415919104 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 8053 (mod 32768): B = 593788690 (mod 2415919104), clock 28, endpoint 95220866 + 387420489 z. -/
def route81 : Chain :=
  ⟨⟨593788690, 2415919104⟩, 28, [], 28⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 593788690 2415919104 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 8067 (mod 32768): B = 594820882 (mod 2415919104), clock 28, endpoint 286159169 + 1162261467 z. -/
def route82 : Chain :=
  ⟨⟨594820882, 2415919104⟩, 28, [], 28⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 594820882 2415919104 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 8096 (mod 32768): B = 596958994 (mod 2415919104), clock 28, endpoint 31909754 + 129140163 z. -/
def route83 : Chain :=
  ⟨⟨596958994, 2415919104⟩, 28, [], 28⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 596958994 2415919104 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 8144 (mod 32768): B = 600497938 (mod 2415919104), clock 28, endpoint 96296771 + 387420489 z. -/
def route84 : Chain :=
  ⟨⟨600497938, 2415919104⟩, 28, [], 28⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 600497938 2415919104 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 8181 (mod 32768): B = 603225874 (mod 2415919104), clock 28, endpoint 32244743 + 129140163 z. -/
def route85 : Chain :=
  ⟨⟨603225874, 2415919104⟩, 28, [], 28⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 603225874 2415919104 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 8237 (mod 32768): B = 607354642 (mod 2415919104), clock 28, endpoint 32465441 + 129140163 z. -/
def route86 : Chain :=
  ⟨⟨607354642, 2415919104⟩, 28, [], 28⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 607354642 2415919104 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 8253 (mod 32768): B = 608534290 (mod 2415919104), clock 28, endpoint 10842833 + 43046721 z. -/
def route87 : Chain :=
  ⟨⟨608534290, 2415919104⟩, 28, [], 28⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 608534290 2415919104 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 8378 (mod 32768): B = 617750290 (mod 2415919104), clock 28, endpoint 297190154 + 1162261467 z. -/
def route88 : Chain :=
  ⟨⟨617750290, 2415919104⟩, 28, [], 28⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 617750290 2415919104 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 8652 (mod 32768): B = 637951762 (mod 2415919104), clock 28, endpoint 11366993 + 43046721 z. -/
def route89 : Chain :=
  ⟨⟨637951762, 2415919104⟩, 28, [], 28⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 637951762 2415919104 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 8699 (mod 32768): B = 641416978 (mod 2415919104), clock 28, endpoint 34286204 + 129140163 z. -/
def route90 : Chain :=
  ⟨⟨641416978, 2415919104⟩, 28, [], 28⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 641416978 2415919104 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 8722 (mod 32768): B = 643112722 (mod 2415919104), clock 28, endpoint 103130543 + 387420489 z. -/
def route91 : Chain :=
  ⟨⟨643112722, 2415919104⟩, 28, [], 28⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 643112722 2415919104 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 8803 (mod 32768): B = 649084690 (mod 2415919104), clock 28, endpoint 34696073 + 129140163 z. -/
def route92 : Chain :=
  ⟨⟨649084690, 2415919104⟩, 28, [], 28⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 649084690 2415919104 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 8923 (mod 32768): B = 657932050 (mod 2415919104), clock 28, endpoint 105506993 + 387420489 z. -/
def route93 : Chain :=
  ⟨⟨657932050, 2415919104⟩, 28, [], 28⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 657932050 2415919104 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 8925 (mod 32768): B = 658079506 (mod 2415919104), clock 28, endpoint 35176880 + 129140163 z. -/
def route94 : Chain :=
  ⟨⟨658079506, 2415919104⟩, 28, [], 28⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 658079506 2415919104 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 8986 (mod 32768): B = 662576914 (mod 2415919104), clock 28, endpoint 106251851 + 387420489 z. -/
def route95 : Chain :=
  ⟨⟨662576914, 2415919104⟩, 28, [], 28⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 662576914 2415919104 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 8991 (mod 32768): B = 662945554 (mod 2415919104), clock 28, endpoint 11812331 + 43046721 z. -/
def route96 : Chain :=
  ⟨⟨662945554, 2415919104⟩, 28, [], 28⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 662945554 2415919104 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 9001 (mod 32768): B = 663682834 (mod 2415919104), clock 28, endpoint 35476400 + 129140163 z. -/
def route97 : Chain :=
  ⟨⟨663682834, 2415919104⟩, 28, [], 28⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 663682834 2415919104 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 9043 (mod 32768): B = 666779410 (mod 2415919104), clock 28, endpoint 106925771 + 387420489 z. -/
def route98 : Chain :=
  ⟨⟨666779410, 2415919104⟩, 28, [], 28⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 666779410 2415919104 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 9073 (mod 32768): B = 668991250 (mod 2415919104), clock 28, endpoint 11920052 + 43046721 z. -/
def route99 : Chain :=
  ⟨⟨668991250, 2415919104⟩, 28, [], 28⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 668991250 2415919104 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 9085 (mod 32768): B = 669875986 (mod 2415919104), clock 28, endpoint 322267025 + 1162261467 z. -/
def route100 : Chain :=
  ⟨⟨669875986, 2415919104⟩, 28, [], 28⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 669875986 2415919104 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 9214 (mod 32768): B = 679386898 (mod 2415919104), clock 28, endpoint 12105281 + 43046721 z. -/
def route101 : Chain :=
  ⟨⟨679386898, 2415919104⟩, 28, [], 28⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 679386898 2415919104 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 9299 (mod 32768): B = 685653778 (mod 2415919104), clock 28, endpoint 12216944 + 43046721 z. -/
def route102 : Chain :=
  ⟨⟨685653778, 2415919104⟩, 28, [], 28⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 685653778 2415919104 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 9482 (mod 32768): B = 699146002 (mod 2415919104), clock 28, endpoint 37372043 + 129140163 z. -/
def route103 : Chain :=
  ⟨⟨699146002, 2415919104⟩, 28, [], 28⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 699146002 2415919104 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 9611 (mod 32768): B = 708656914 (mod 2415919104), clock 28, endpoint 113641310 + 387420489 z. -/
def route104 : Chain :=
  ⟨⟨708656914, 2415919104⟩, 28, [], 28⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 708656914 2415919104 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 9753 (mod 32768): B = 719126290 (mod 2415919104), clock 28, endpoint 12813356 + 43046721 z. -/
def route105 : Chain :=
  ⟨⟨719126290, 2415919104⟩, 28, [], 28⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 719126290 2415919104 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 9834 (mod 32768): B = 725098258 (mod 2415919104), clock 28, endpoint 1046500823 + 3486784401 z. -/
def route106 : Chain :=
  ⟨⟨725098258, 2415919104⟩, 28, [], 28⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 725098258 2415919104 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 9863 (mod 32768): B = 727236370 (mod 2415919104), clock 28, endpoint 116620742 + 387420489 z. -/
def route107 : Chain :=
  ⟨⟨727236370, 2415919104⟩, 28, [], 28⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 727236370 2415919104 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 9905 (mod 32768): B = 730332946 (mod 2415919104), clock 28, endpoint 351351938 + 1162261467 z. -/
def route108 : Chain :=
  ⟨⟨730332946, 2415919104⟩, 28, [], 28⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 730332946 2415919104 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 10119 (mod 32768): B = 746110738 (mod 2415919104), clock 28, endpoint 13294163 + 43046721 z. -/
def route109 : Chain :=
  ⟨⟨746110738, 2415919104⟩, 28, [], 28⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 746110738 2415919104 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 10202 (mod 32768): B = 752230162 (mod 2415919104), clock 28, endpoint 120628784 + 387420489 z. -/
def route110 : Chain :=
  ⟨⟨752230162, 2415919104⟩, 28, [], 28⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 752230162 2415919104 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 10230 (mod 32768): B = 754294546 (mod 2415919104), clock 28, endpoint 120959831 + 387420489 z. -/
def route111 : Chain :=
  ⟨⟨754294546, 2415919104⟩, 28, [], 28⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 754294546 2415919104 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 10302 (mod 32768): B = 759602962 (mod 2415919104), clock 28, endpoint 40603700 + 129140163 z. -/
def route112 : Chain :=
  ⟨⟨759602962, 2415919104⟩, 28, [], 28⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 759602962 2415919104 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 10413 (mod 32768): B = 767786770 (mod 2415919104), clock 28, endpoint 123123464 + 387420489 z. -/
def route113 : Chain :=
  ⟨⟨767786770, 2415919104⟩, 28, [], 28⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 767786770 2415919104 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 10458 (mod 32768): B = 771104530 (mod 2415919104), clock 28, endpoint 13739501 + 43046721 z. -/
def route114 : Chain :=
  ⟨⟨771104530, 2415919104⟩, 28, [], 28⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 771104530 2415919104 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 10480 (mod 32768): B = 772726546 (mod 2415919104), clock 28, endpoint 41305205 + 129140163 z. -/
def route115 : Chain :=
  ⟨⟨772726546, 2415919104⟩, 28, [], 28⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 772726546 2415919104 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 10528 (mod 32768): B = 776265490 (mod 2415919104), clock 28, endpoint 41494376 + 129140163 z. -/
def route116 : Chain :=
  ⟨⟨776265490, 2415919104⟩, 28, [], 28⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 776265490 2415919104 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 10713 (mod 32768): B = 789905170 (mod 2415919104), clock 28, endpoint 14074490 + 43046721 z. -/
def route117 : Chain :=
  ⟨⟨789905170, 2415919104⟩, 28, [], 28⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 789905170 2415919104 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 10782 (mod 32768): B = 794992402 (mod 2415919104), clock 28, endpoint 42495401 + 129140163 z. -/
def route118 : Chain :=
  ⟨⟨794992402, 2415919104⟩, 28, [], 28⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 794992402 2415919104 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 10989 (mod 32768): B = 810254098 (mod 2415919104), clock 28, endpoint 43311197 + 129140163 z. -/
def route119 : Chain :=
  ⟨⟨810254098, 2415919104⟩, 28, [], 28⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 810254098 2415919104 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 11025 (mod 32768): B = 812908306 (mod 2415919104), clock 28, endpoint 14484359 + 43046721 z. -/
def route120 : Chain :=
  ⟨⟨812908306, 2415919104⟩, 28, [], 28⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 812908306 2415919104 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 11251 (mod 32768): B = 829570834 (mod 2415919104), clock 28, endpoint 14781251 + 43046721 z. -/
def route121 : Chain :=
  ⟨⟨829570834, 2415919104⟩, 28, [], 28⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 829570834 2415919104 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 11364 (mod 32768): B = 837902098 (mod 2415919104), clock 28, endpoint 14929697 + 43046721 z. -/
def route122 : Chain :=
  ⟨⟨837902098, 2415919104⟩, 28, [], 28⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 837902098 2415919104 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 11438 (mod 32768): B = 843357970 (mod 2415919104), clock 28, endpoint 5008970 + 14348907 z. -/
def route123 : Chain :=
  ⟨⟨843357970, 2415919104⟩, 28, [], 28⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 843357970 2415919104 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 11759 (mod 32768): B = 867024658 (mod 2415919104), clock 28, endpoint 15448601 + 43046721 z. -/
def route124 : Chain :=
  ⟨⟨867024658, 2415919104⟩, 28, [], 28⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 867024658 2415919104 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 11813 (mod 32768): B = 871005970 (mod 2415919104), clock 28, endpoint 1257082679 + 3486784401 z. -/
def route125 : Chain :=
  ⟨⟨871005970, 2415919104⟩, 28, [], 28⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 871005970 2415919104 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 11922 (mod 32768): B = 879042322 (mod 2415919104), clock 28, endpoint 46988192 + 129140163 z. -/
def route126 : Chain :=
  ⟨⟨879042322, 2415919104⟩, 28, [], 28⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 879042322 2415919104 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 12077 (mod 32768): B = 890470162 (mod 2415919104), clock 28, endpoint 142797161 + 387420489 z. -/
def route127 : Chain :=
  ⟨⟨890470162, 2415919104⟩, 28, [], 28⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 890470162 2415919104 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 12126 (mod 32768): B = 894082834 (mod 2415919104), clock 28, endpoint 15930722 + 43046721 z. -/
def route128 : Chain :=
  ⟨⟨894082834, 2415919104⟩, 28, [], 28⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 894082834 2415919104 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 12181 (mod 32768): B = 898137874 (mod 2415919104), clock 28, endpoint 144026768 + 387420489 z. -/
def route129 : Chain :=
  ⟨⟨898137874, 2415919104⟩, 28, [], 28⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 898137874 2415919104 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 12268 (mod 32768): B = 904552210 (mod 2415919104), clock 28, endpoint 16117265 + 43046721 z. -/
def route130 : Chain :=
  ⟨⟨904552210, 2415919104⟩, 28, [], 28⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 904552210 2415919104 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 12346 (mod 32768): B = 910302994 (mod 2415919104), clock 28, endpoint 48659195 + 129140163 z. -/
def route131 : Chain :=
  ⟨⟨910302994, 2415919104⟩, 28, [], 28⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 910302994 2415919104 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 12535 (mod 32768): B = 924237586 (mod 2415919104), clock 28, endpoint 49404053 + 129140163 z. -/
def route132 : Chain :=
  ⟨⟨924237586, 2415919104⟩, 28, [], 28⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 924237586 2415919104 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 12833 (mod 32768): B = 946208530 (mod 2415919104), clock 28, endpoint 16859495 + 43046721 z. -/
def route133 : Chain :=
  ⟨⟨946208530, 2415919104⟩, 28, [], 28⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 946208530 2415919104 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 13072 (mod 32768): B = 963829522 (mod 2415919104), clock 28, endpoint 51520394 + 129140163 z. -/
def route134 : Chain :=
  ⟨⟨963829522, 2415919104⟩, 28, [], 28⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 963829522 2415919104 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 13256 (mod 32768): B = 977395474 (mod 2415919104), clock 28, endpoint 156736640 + 387420489 z. -/
def route135 : Chain :=
  ⟨⟨977395474, 2415919104⟩, 28, [], 28⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 977395474 2415919104 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 13355 (mod 32768): B = 984694546 (mod 2415919104), clock 28, endpoint 52635710 + 129140163 z. -/
def route136 : Chain :=
  ⟨⟨984694546, 2415919104⟩, 28, [], 28⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 984694546 2415919104 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 13512 (mod 32768): B = 996269842 (mod 2415919104), clock 28, endpoint 17751485 + 43046721 z. -/
def route137 : Chain :=
  ⟨⟨996269842, 2415919104⟩, 28, [], 28⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 996269842 2415919104 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 13675 (mod 32768): B = 1008287506 (mod 2415919104), clock 28, endpoint 53896844 + 129140163 z. -/
def route138 : Chain :=
  ⟨⟨1008287506, 2415919104⟩, 28, [], 28⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1008287506 2415919104 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 13694 (mod 32768): B = 1009688338 (mod 2415919104), clock 28, endpoint 53971724 + 129140163 z. -/
def route139 : Chain :=
  ⟨⟨1009688338, 2415919104⟩, 28, [], 28⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1009688338 2415919104 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 13738 (mod 32768): B = 1012932370 (mod 2415919104), clock 28, endpoint 18048377 + 43046721 z. -/
def route140 : Chain :=
  ⟨⟨1012932370, 2415919104⟩, 28, [], 28⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1012932370 2415919104 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 13779 (mod 32768): B = 1015955218 (mod 2415919104), clock 28, endpoint 54306713 + 129140163 z. -/
def route141 : Chain :=
  ⟨⟨1015955218, 2415919104⟩, 28, [], 28⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1015955218 2415919104 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 13821 (mod 32768): B = 1019051794 (mod 2415919104), clock 28, endpoint 163416710 + 387420489 z. -/
def route142 : Chain :=
  ⟨⟨1019051794, 2415919104⟩, 28, [], 28⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1019051794 2415919104 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 13921 (mod 32768): B = 1026424594 (mod 2415919104), clock 28, endpoint 54866342 + 129140163 z. -/
def route143 : Chain :=
  ⟨⟨1026424594, 2415919104⟩, 28, [], 28⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1026424594 2415919104 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 14076 (mod 32768): B = 1037852434 (mod 2415919104), clock 28, endpoint 166431611 + 387420489 z. -/
def route144 : Chain :=
  ⟨⟨1037852434, 2415919104⟩, 28, [], 28⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1037852434 2415919104 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 14077 (mod 32768): B = 1037926162 (mod 2415919104), clock 28, endpoint 18493715 + 43046721 z. -/
def route145 : Chain :=
  ⟨⟨1037926162, 2415919104⟩, 28, [], 28⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1037926162 2415919104 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 14332 (mod 32768): B = 1056726802 (mod 2415919104), clock 28, endpoint 18828704 + 43046721 z. -/
def route146 : Chain :=
  ⟨⟨1056726802, 2415919104⟩, 28, [], 28⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1056726802 2415919104 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 14344 (mod 32768): B = 1057611538 (mod 2415919104), clock 28, endpoint 508800629 + 1162261467 z. -/
def route147 : Chain :=
  ⟨⟨1057611538, 2415919104⟩, 28, [], 28⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1057611538 2415919104 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 14431 (mod 32768): B = 1064025874 (mod 2415919104), clock 28, endpoint 56876276 + 129140163 z. -/
def route148 : Chain :=
  ⟨⟨1064025874, 2415919104⟩, 28, [], 28⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1064025874 2415919104 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 14514 (mod 32768): B = 1070145298 (mod 2415919104), clock 28, endpoint 57203381 + 129140163 z. -/
def route149 : Chain :=
  ⟨⟨1070145298, 2415919104⟩, 28, [], 28⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1070145298 2415919104 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 14586 (mod 32768): B = 1075453714 (mod 2415919104), clock 28, endpoint 19162379 + 43046721 z. -/
def route150 : Chain :=
  ⟨⟨1075453714, 2415919104⟩, 28, [], 28⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1075453714 2415919104 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 14641 (mod 32768): B = 1079508754 (mod 2415919104), clock 28, endpoint 173111681 + 387420489 z. -/
def route151 : Chain :=
  ⟨⟨1079508754, 2415919104⟩, 28, [], 28⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1079508754 2415919104 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 14834 (mod 32768): B = 1093738258 (mod 2415919104), clock 28, endpoint 58464515 + 129140163 z. -/
def route152 : Chain :=
  ⟨⟨1093738258, 2415919104⟩, 28, [], 28⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1093738258 2415919104 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 14897 (mod 32768): B = 1098383122 (mod 2415919104), clock 28, endpoint 19570934 + 43046721 z. -/
def route153 : Chain :=
  ⟨⟨1098383122, 2415919104⟩, 28, [], 28⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1098383122 2415919104 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 14938 (mod 32768): B = 1101405970 (mod 2415919104), clock 28, endpoint 58874384 + 129140163 z. -/
def route154 : Chain :=
  ⟨⟨1101405970, 2415919104⟩, 28, [], 28⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1101405970 2415919104 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 15032 (mod 32768): B = 1108336402 (mod 2415919104), clock 28, endpoint 59244842 + 129140163 z. -/
def route155 : Chain :=
  ⟨⟨1108336402, 2415919104⟩, 28, [], 28⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1108336402 2415919104 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 15164 (mod 32768): B = 1118068498 (mod 2415919104), clock 28, endpoint 537885542 + 1162261467 z. -/
def route156 : Chain :=
  ⟨⟨1118068498, 2415919104⟩, 28, [], 28⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1118068498 2415919104 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 15199 (mod 32768): B = 1120648978 (mod 2415919104), clock 28, endpoint 6655889 + 14348907 z. -/
def route157 : Chain :=
  ⟨⟨1120648978, 2415919104⟩, 28, [], 28⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1120648978 2415919104 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 15517 (mod 32768): B = 1144094482 (mod 2415919104), clock 28, endpoint 183468746 + 387420489 z. -/
def route158 : Chain :=
  ⟨⟨1144094482, 2415919104⟩, 28, [], 28⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1144094482 2415919104 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 15748 (mod 32768): B = 1161125650 (mod 2415919104), clock 28, endpoint 20688878 + 43046721 z. -/
def route159 : Chain :=
  ⟨⟨1161125650, 2415919104⟩, 28, [], 28⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1161125650 2415919104 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 15764 (mod 32768): B = 1162305298 (mod 2415919104), clock 28, endpoint 6903299 + 14348907 z. -/
def route160 : Chain :=
  ⟨⟨1162305298, 2415919104⟩, 28, [], 28⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1162305298 2415919104 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 15800 (mod 32768): B = 1164959506 (mod 2415919104), clock 28, endpoint 186814694 + 387420489 z. -/
def route161 : Chain :=
  ⟨⟨1164959506, 2415919104⟩, 28, [], 28⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1164959506 2415919104 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 16126 (mod 32768): B = 1188994834 (mod 2415919104), clock 28, endpoint 63556346 + 129140163 z. -/
def route162 : Chain :=
  ⟨⟨1188994834, 2415919104⟩, 28, [], 28⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1188994834 2415919104 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 16186 (mod 32768): B = 1193418514 (mod 2415919104), clock 28, endpoint 191378423 + 387420489 z. -/
def route163 : Chain :=
  ⟨⟨1193418514, 2415919104⟩, 28, [], 28⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1193418514 2415919104 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 16387 (mod 32768): B = 1208237842 (mod 2415919104), clock 28, endpoint 193754873 + 387420489 z. -/
def route164 : Chain :=
  ⟨⟨1208237842, 2415919104⟩, 28, [], 28⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1208237842 2415919104 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 16502 (mod 32768): B = 1216716562 (mod 2415919104), clock 28, endpoint 65038178 + 129140163 z. -/
def route165 : Chain :=
  ⟨⟨1216716562, 2415919104⟩, 28, [], 28⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1216716562 2415919104 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 16587 (mod 32768): B = 1222983442 (mod 2415919104), clock 28, endpoint 65373167 + 129140163 z. -/
def route166 : Chain :=
  ⟨⟨1222983442, 2415919104⟩, 28, [], 28⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1222983442 2415919104 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 16650 (mod 32768): B = 1227628306 (mod 2415919104), clock 28, endpoint 21873818 + 43046721 z. -/
def route167 : Chain :=
  ⟨⟨1227628306, 2415919104⟩, 28, [], 28⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1227628306 2415919104 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 16695 (mod 32768): B = 1230946066 (mod 2415919104), clock 28, endpoint 197396399 + 387420489 z. -/
def route168 : Chain :=
  ⟨⟨1230946066, 2415919104⟩, 28, [], 28⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1230946066 2415919104 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 16733 (mod 32768): B = 1233747730 (mod 2415919104), clock 28, endpoint 197845679 + 387420489 z. -/
def route169 : Chain :=
  ⟨⟨1233747730, 2415919104⟩, 28, [], 28⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1233747730 2415919104 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 16989 (mod 32768): B = 1252622098 (mod 2415919104), clock 28, endpoint 22319156 + 43046721 z. -/
def route170 : Chain :=
  ⟨⟨1252622098, 2415919104⟩, 28, [], 28⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1252622098 2415919104 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 16991 (mod 32768): B = 1252769554 (mod 2415919104), clock 28, endpoint 22321784 + 43046721 z. -/
def route171 : Chain :=
  ⟨⟨1252769554, 2415919104⟩, 28, [], 28⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1252769554 2415919104 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 17001 (mod 32768): B = 1253506834 (mod 2415919104), clock 28, endpoint 5427385499 + 10460353203 z. -/
def route172 : Chain :=
  ⟨⟨1253506834, 2415919104⟩, 28, [], 28⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1253506834 2415919104 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 17200 (mod 32768): B = 1268178706 (mod 2415919104), clock 28, endpoint 67789028 + 129140163 z. -/
def route173 : Chain :=
  ⟨⟨1268178706, 2415919104⟩, 28, [], 28⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1268178706 2415919104 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 17214 (mod 32768): B = 1269210898 (mod 2415919104), clock 28, endpoint 203532608 + 387420489 z. -/
def route174 : Chain :=
  ⟨⟨1269210898, 2415919104⟩, 28, [], 28⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1269210898 2415919104 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 17313 (mod 32768): B = 1276509970 (mod 2415919104), clock 28, endpoint 68234366 + 129140163 z. -/
def route175 : Chain :=
  ⟨⟨1276509970, 2415919104⟩, 28, [], 28⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1276509970 2415919104 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 17470 (mod 32768): B = 1288085266 (mod 2415919104), clock 28, endpoint 22951037 + 43046721 z. -/
def route176 : Chain :=
  ⟨⟨1288085266, 2415919104⟩, 28, [], 28⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1288085266 2415919104 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 17482 (mod 32768): B = 1288970002 (mod 2415919104), clock 28, endpoint 620103620 + 1162261467 z. -/
def route177 : Chain :=
  ⟨⟨1288970002, 2415919104⟩, 28, [], 28⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1288970002 2415919104 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 17520 (mod 32768): B = 1291771666 (mod 2415919104), clock 28, endpoint 69050162 + 129140163 z. -/
def route178 : Chain :=
  ⟨⟨1291771666, 2415919104⟩, 28, [], 28⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1291771666 2415919104 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 17696 (mod 32768): B = 1304747794 (mod 2415919104), clock 28, endpoint 23247929 + 43046721 z. -/
def route179 : Chain :=
  ⟨⟨1304747794, 2415919104⟩, 28, [], 28⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1304747794 2415919104 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 18008 (mod 32768): B = 1327750930 (mod 2415919104), clock 28, endpoint 23657798 + 43046721 z. -/
def route180 : Chain :=
  ⟨⟨1327750930, 2415919104⟩, 28, [], 28⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1327750930 2415919104 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 18133 (mod 32768): B = 1336966930 (mod 2415919104), clock 28, endpoint 71466023 + 129140163 z. -/
def route181 : Chain :=
  ⟨⟨1336966930, 2415919104⟩, 28, [], 28⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1336966930 2415919104 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 18602 (mod 32768): B = 1371545362 (mod 2415919104), clock 28, endpoint 24438125 + 43046721 z. -/
def route182 : Chain :=
  ⟨⟨1371545362, 2415919104⟩, 28, [], 28⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1371545362 2415919104 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 18728 (mod 32768): B = 1380835090 (mod 2415919104), clock 28, endpoint 73810946 + 129140163 z. -/
def route183 : Chain :=
  ⟨⟨1380835090, 2415919104⟩, 28, [], 28⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1380835090 2415919104 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 18875 (mod 32768): B = 1391673106 (mod 2415919104), clock 28, endpoint 223170833 + 387420489 z. -/
def route184 : Chain :=
  ⟨⟨1391673106, 2415919104⟩, 28, [], 28⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1391673106 2415919104 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 18953 (mod 32768): B = 1397423890 (mod 2415919104), clock 28, endpoint 74697680 + 129140163 z. -/
def route185 : Chain :=
  ⟨⟨1397423890, 2415919104⟩, 28, [], 28⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1397423890 2415919104 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 19010 (mod 32768): B = 1401626386 (mod 2415919104), clock 28, endpoint 224766956 + 387420489 z. -/
def route186 : Chain :=
  ⟨⟨1401626386, 2415919104⟩, 28, [], 28⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1401626386 2415919104 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 19025 (mod 32768): B = 1402732306 (mod 2415919104), clock 28, endpoint 24993812 + 43046721 z. -/
def route187 : Chain :=
  ⟨⟨1402732306, 2415919104⟩, 28, [], 28⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1402732306 2415919104 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 19075 (mod 32768): B = 1406418706 (mod 2415919104), clock 28, endpoint 75178487 + 129140163 z. -/
def route188 : Chain :=
  ⟨⟨1406418706, 2415919104⟩, 28, [], 28⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1406418706 2415919104 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 19386 (mod 32768): B = 1429348114 (mod 2415919104), clock 28, endpoint 76404152 + 129140163 z. -/
def route189 : Chain :=
  ⟨⟨1429348114, 2415919104⟩, 28, [], 28⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1429348114 2415919104 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 19496 (mod 32768): B = 1437458194 (mod 2415919104), clock 28, endpoint 8537519 + 14348907 z. -/
def route190 : Chain :=
  ⟨⟨1437458194, 2415919104⟩, 28, [], 28⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1437458194 2415919104 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 19745 (mod 32768): B = 1455816466 (mod 2415919104), clock 28, endpoint 77818988 + 129140163 z. -/
def route191 : Chain :=
  ⟨⟨1455816466, 2415919104⟩, 28, [], 28⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1455816466 2415919104 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 19895 (mod 32768): B = 1466875666 (mod 2415919104), clock 28, endpoint 78410144 + 129140163 z. -/
def route192 : Chain :=
  ⟨⟨1466875666, 2415919104⟩, 28, [], 28⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1466875666 2415919104 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 20069 (mod 32768): B = 1479704338 (mod 2415919104), clock 28, endpoint 237287657 + 387420489 z. -/
def route193 : Chain :=
  ⟨⟨1479704338, 2415919104⟩, 28, [], 28⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1479704338 2415919104 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 20229 (mod 32768): B = 1491500818 (mod 2415919104), clock 28, endpoint 239179358 + 387420489 z. -/
def route194 : Chain :=
  ⟨⟨1491500818, 2415919104⟩, 28, [], 28⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1491500818 2415919104 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 20339 (mod 32768): B = 1499610898 (mod 2415919104), clock 28, endpoint 80159969 + 129140163 z. -/
def route195 : Chain :=
  ⟨⟨1499610898, 2415919104⟩, 28, [], 28⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1499610898 2415919104 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 20427 (mod 32768): B = 1506098962 (mod 2415919104), clock 28, endpoint 241520339 + 387420489 z. -/
def route196 : Chain :=
  ⟨⟨1506098962, 2415919104⟩, 28, [], 28⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1506098962 2415919104 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 20495 (mod 32768): B = 1511112466 (mod 2415919104), clock 28, endpoint 26924924 + 43046721 z. -/
def route197 : Chain :=
  ⟨⟨1511112466, 2415919104⟩, 28, [], 28⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1511112466 2415919104 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 20565 (mod 32768): B = 1516273426 (mod 2415919104), clock 28, endpoint 81050645 + 129140163 z. -/
def route198 : Chain :=
  ⟨⟨1516273426, 2415919104⟩, 28, [], 28⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1516273426 2415919104 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 20677 (mod 32768): B = 1524530962 (mod 2415919104), clock 28, endpoint 81492041 + 129140163 z. -/
def route199 : Chain :=
  ⟨⟨1524530962, 2415919104⟩, 28, [], 28⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1524530962 2415919104 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 20819 (mod 32768): B = 1535000338 (mod 2415919104), clock 28, endpoint 82051670 + 129140163 z. -/
def route200 : Chain :=
  ⟨⟨1535000338, 2415919104⟩, 28, [], 28⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1535000338 2415919104 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 20833 (mod 32768): B = 1536032530 (mod 2415919104), clock 28, endpoint 246320534 + 387420489 z. -/
def route201 : Chain :=
  ⟨⟨1536032530, 2415919104⟩, 28, [], 28⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1536032530 2415919104 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 21023 (mod 32768): B = 1550040850 (mod 2415919104), clock 28, endpoint 9206183 + 14348907 z. -/
def route202 : Chain :=
  ⟨⟨1550040850, 2415919104⟩, 28, [], 28⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1550040850 2415919104 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 21089 (mod 32768): B = 1554906898 (mod 2415919104), clock 28, endpoint 27705251 + 43046721 z. -/
def route203 : Chain :=
  ⟨⟨1554906898, 2415919104⟩, 28, [], 28⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1554906898 2415919104 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 21188 (mod 32768): B = 1562205970 (mod 2415919104), clock 28, endpoint 83505917 + 129140163 z. -/
def route204 : Chain :=
  ⟨⟨1562205970, 2415919104⟩, 28, [], 28⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1562205970 2415919104 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 21275 (mod 32768): B = 1568620306 (mod 2415919104), clock 28, endpoint 251546357 + 387420489 z. -/
def route205 : Chain :=
  ⟨⟨1568620306, 2415919104⟩, 28, [], 28⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1568620306 2415919104 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 21288 (mod 32768): B = 1569578770 (mod 2415919104), clock 28, endpoint 27966674 + 43046721 z. -/
def route206 : Chain :=
  ⟨⟨1569578770, 2415919104⟩, 28, [], 28⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1569578770 2415919104 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 21385 (mod 32768): B = 1576730386 (mod 2415919104), clock 28, endpoint 84282302 + 129140163 z. -/
def route207 : Chain :=
  ⟨⟨1576730386, 2415919104⟩, 28, [], 28⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1576730386 2415919104 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 21469 (mod 32768): B = 1582923538 (mod 2415919104), clock 28, endpoint 84613349 + 129140163 z. -/
def route208 : Chain :=
  ⟨⟨1582923538, 2415919104⟩, 28, [], 28⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1582923538 2415919104 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 21639 (mod 32768): B = 1595457298 (mod 2415919104), clock 28, endpoint 85283327 + 129140163 z. -/
def route209 : Chain :=
  ⟨⟨1595457298, 2415919104⟩, 28, [], 28⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1595457298 2415919104 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 21956 (mod 32768): B = 1618829074 (mod 2415919104), clock 28, endpoint 9614738 + 14348907 z. -/
def route210 : Chain :=
  ⟨⟨1618829074, 2415919104⟩, 28, [], 28⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1618829074 2415919104 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 21978 (mod 32768): B = 1620451090 (mod 2415919104), clock 28, endpoint 86619341 + 129140163 z. -/
def route211 : Chain :=
  ⟨⟨1620451090, 2415919104⟩, 28, [], 28⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1620451090 2415919104 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 22163 (mod 32768): B = 1634090770 (mod 2415919104), clock 28, endpoint 29116145 + 43046721 z. -/
def route212 : Chain :=
  ⟨⟨1634090770, 2415919104⟩, 28, [], 28⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1634090770 2415919104 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 22218 (mod 32768): B = 1638145810 (mod 2415919104), clock 28, endpoint 262695575 + 387420489 z. -/
def route213 : Chain :=
  ⟨⟨1638145810, 2415919104⟩, 28, [], 28⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1638145810 2415919104 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 22293 (mod 32768): B = 1643675410 (mod 2415919104), clock 28, endpoint 263582309 + 387420489 z. -/
def route214 : Chain :=
  ⟨⟨1643675410, 2415919104⟩, 28, [], 28⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1643675410 2415919104 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 22298 (mod 32768): B = 1644044050 (mod 2415919104), clock 28, endpoint 87880475 + 129140163 z. -/
def route215 : Chain :=
  ⟨⟨1644044050, 2415919104⟩, 28, [], 28⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1644044050 2415919104 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 22373 (mod 32768): B = 1649573650 (mod 2415919104), clock 28, endpoint 793584479 + 1162261467 z. -/
def route216 : Chain :=
  ⟨⟨1649573650, 2415919104⟩, 28, [], 28⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1649573650 2415919104 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 22447 (mod 32768): B = 1655029522 (mod 2415919104), clock 28, endpoint 29489231 + 43046721 z. -/
def route217 : Chain :=
  ⟨⟨1655029522, 2415919104⟩, 28, [], 28⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1655029522 2415919104 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 22474 (mod 32768): B = 1657020178 (mod 2415919104), clock 28, endpoint 29524700 + 43046721 z. -/
def route218 : Chain :=
  ⟨⟨1657020178, 2415919104⟩, 28, [], 28⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1657020178 2415919104 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 22722 (mod 32768): B = 1675304722 (mod 2415919104), clock 28, endpoint 89551478 + 129140163 z. -/
def route219 : Chain :=
  ⟨⟨1675304722, 2415919104⟩, 28, [], 28⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1675304722 2415919104 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 22755 (mod 32768): B = 1677737746 (mod 2415919104), clock 28, endpoint 269044598 + 387420489 z. -/
def route220 : Chain :=
  ⟨⟨1677737746, 2415919104⟩, 28, [], 28⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1677737746 2415919104 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 22807 (mod 32768): B = 1681571602 (mod 2415919104), clock 28, endpoint 89886467 + 129140163 z. -/
def route221 : Chain :=
  ⟨⟨1681571602, 2415919104⟩, 28, [], 28⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1681571602 2415919104 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 22915 (mod 32768): B = 1689534226 (mod 2415919104), clock 28, endpoint 270936299 + 387420489 z. -/
def route222 : Chain :=
  ⟨⟨1689534226, 2415919104⟩, 28, [], 28⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1689534226 2415919104 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 22981 (mod 32768): B = 1694400274 (mod 2415919104), clock 28, endpoint 271716626 + 387420489 z. -/
def route223 : Chain :=
  ⟨⟨1694400274, 2415919104⟩, 28, [], 28⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1694400274 2415919104 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 22983 (mod 32768): B = 1694547730 (mod 2415919104), clock 28, endpoint 30193364 + 43046721 z. -/
def route224 : Chain :=
  ⟨⟨1694547730, 2415919104⟩, 28, [], 28⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1694547730 2415919104 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 23024 (mod 32768): B = 1697570578 (mod 2415919104), clock 28, endpoint 90741674 + 129140163 z. -/
def route225 : Chain :=
  ⟨⟨1697570578, 2415919104⟩, 28, [], 28⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1697570578 2415919104 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 23067 (mod 32768): B = 1700740882 (mod 2415919104), clock 28, endpoint 818200244 + 1162261467 z. -/
def route226 : Chain :=
  ⟨⟨1700740882, 2415919104⟩, 28, [], 28⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1700740882 2415919104 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 23250 (mod 32768): B = 1714233106 (mod 2415919104), clock 28, endpoint 91632350 + 129140163 z. -/
def route227 : Chain :=
  ⟨⟨1714233106, 2415919104⟩, 28, [], 28⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1714233106 2415919104 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 23294 (mod 32768): B = 1717477138 (mod 2415919104), clock 28, endpoint 30601919 + 43046721 z. -/
def route228 : Chain :=
  ⟨⟨1717477138, 2415919104⟩, 28, [], 28⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1717477138 2415919104 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 23363 (mod 32768): B = 1722564370 (mod 2415919104), clock 28, endpoint 92077688 + 129140163 z. -/
def route229 : Chain :=
  ⟨⟨1722564370, 2415919104⟩, 28, [], 28⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1722564370 2415919104 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 23542 (mod 32768): B = 1735761682 (mod 2415919104), clock 28, endpoint 92783135 + 129140163 z. -/
def route230 : Chain :=
  ⟨⟨1735761682, 2415919104⟩, 28, [], 28⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1735761682 2415919104 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 23608 (mod 32768): B = 1740627730 (mod 2415919104), clock 28, endpoint 93043244 + 129140163 z. -/
def route231 : Chain :=
  ⟨⟨1740627730, 2415919104⟩, 28, [], 28⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1740627730 2415919104 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 23748 (mod 32768): B = 1750949650 (mod 2415919104), clock 28, endpoint 31198331 + 43046721 z. -/
def route232 : Chain :=
  ⟨⟨1750949650, 2415919104⟩, 28, [], 28⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1750949650 2415919104 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 24027 (mod 32768): B = 1771519762 (mod 2415919104), clock 28, endpoint 284083625 + 387420489 z. -/
def route233 : Chain :=
  ⟨⟨1771519762, 2415919104⟩, 28, [], 28⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1771519762 2415919104 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 24118 (mod 32768): B = 1778229010 (mod 2415919104), clock 28, endpoint 285159530 + 387420489 z. -/
def route234 : Chain :=
  ⟨⟨1778229010, 2415919104⟩, 28, [], 28⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1778229010 2415919104 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 25059 (mod 32768): B = 1847607058 (mod 2415919104), clock 28, endpoint 888855302 + 1162261467 z. -/
def route235 : Chain :=
  ⟨⟨1847607058, 2415919104⟩, 28, [], 28⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1847607058 2415919104 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 25236 (mod 32768): B = 1860656914 (mod 2415919104), clock 28, endpoint 11051030 + 14348907 z. -/
def route236 : Chain :=
  ⟨⟨1860656914, 2415919104⟩, 28, [], 28⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1860656914 2415919104 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 25320 (mod 32768): B = 1866850066 (mod 2415919104), clock 28, endpoint 11087813 + 14348907 z. -/
def route237 : Chain :=
  ⟨⟨1866850066, 2415919104⟩, 28, [], 28⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1866850066 2415919104 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 25359 (mod 32768): B = 1869725458 (mod 2415919104), clock 28, endpoint 33314672 + 43046721 z. -/
def route238 : Chain :=
  ⟨⟨1869725458, 2415919104⟩, 28, [], 28⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1869725458 2415919104 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 25493 (mod 32768): B = 1879605010 (mod 2415919104), clock 28, endpoint 100472114 + 129140163 z. -/
def route239 : Chain :=
  ⟨⟨1879605010, 2415919104⟩, 28, [], 28⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1879605010 2415919104 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 25597 (mod 32768): B = 1887272722 (mod 2415919104), clock 28, endpoint 100881983 + 129140163 z. -/
def route240 : Chain :=
  ⟨⟨1887272722, 2415919104⟩, 28, [], 28⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1887272722 2415919104 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 25717 (mod 32768): B = 1896120082 (mod 2415919104), clock 28, endpoint 304064723 + 387420489 z. -/
def route241 : Chain :=
  ⟨⟨1896120082, 2415919104⟩, 28, [], 28⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1896120082 2415919104 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 26008 (mod 32768): B = 1917574930 (mod 2415919104), clock 28, endpoint 34167251 + 43046721 z. -/
def route242 : Chain :=
  ⟨⟨1917574930, 2415919104⟩, 28, [], 28⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1917574930 2415919104 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 26251 (mod 32768): B = 1935490834 (mod 2415919104), clock 28, endpoint 310378277 + 387420489 z. -/
def route243 : Chain :=
  ⟨⟨1935490834, 2415919104⟩, 28, [], 28⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1935490834 2415919104 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 26276 (mod 32768): B = 1937334034 (mod 2415919104), clock 28, endpoint 103557953 + 129140163 z. -/
def route244 : Chain :=
  ⟨⟨1937334034, 2415919104⟩, 28, [], 28⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1937334034 2415919104 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 26417 (mod 32768): B = 1947729682 (mod 2415919104), clock 28, endpoint 104113640 + 129140163 z. -/
def route245 : Chain :=
  ⟨⟨1947729682, 2415919104⟩, 28, [], 28⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1947729682 2415919104 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 26487 (mod 32768): B = 1952890642 (mod 2415919104), clock 28, endpoint 313168538 + 387420489 z. -/
def route246 : Chain :=
  ⟨⟨1952890642, 2415919104⟩, 28, [], 28⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1952890642 2415919104 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 26562 (mod 32768): B = 1958420242 (mod 2415919104), clock 28, endpoint 314055272 + 387420489 z. -/
def route247 : Chain :=
  ⟨⟨1958420242, 2415919104⟩, 28, [], 28⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1958420242 2415919104 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 26602 (mod 32768): B = 1961369362 (mod 2415919104), clock 28, endpoint 34947578 + 43046721 z. -/
def route248 : Chain :=
  ⟨⟨1961369362, 2415919104⟩, 28, [], 28⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1961369362 2415919104 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 26765 (mod 32768): B = 1973387026 (mod 2415919104), clock 28, endpoint 105485123 + 129140163 z. -/
def route249 : Chain :=
  ⟨⟨1973387026, 2415919104⟩, 28, [], 28⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1973387026 2415919104 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 26913 (mod 32768): B = 1984298770 (mod 2415919104), clock 28, endpoint 35356133 + 43046721 z. -/
def route250 : Chain :=
  ⟨⟨1984298770, 2415919104⟩, 28, [], 28⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1984298770 2415919104 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 26941 (mod 32768): B = 1986363154 (mod 2415919104), clock 28, endpoint 35392916 + 43046721 z. -/
def route251 : Chain :=
  ⟨⟨1986363154, 2415919104⟩, 28, [], 28⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1986363154 2415919104 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 27019 (mod 32768): B = 1992113938 (mod 2415919104), clock 28, endpoint 958375334 + 1162261467 z. -/
def route252 : Chain :=
  ⟨⟨1992113938, 2415919104⟩, 28, [], 28⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1992113938 2415919104 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 27024 (mod 32768): B = 1992482578 (mod 2415919104), clock 28, endpoint 319517561 + 387420489 z. -/
def route253 : Chain :=
  ⟨⟨1992482578, 2415919104⟩, 28, [], 28⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1992482578 2415919104 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 27096 (mod 32768): B = 1997790994 (mod 2415919104), clock 28, endpoint 106789610 + 129140163 z. -/
def route254 : Chain :=
  ⟨⟨1997790994, 2415919104⟩, 28, [], 28⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1997790994 2415919104 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 27251 (mod 32768): B = 2009218834 (mod 2415919104), clock 28, endpoint 322201415 + 387420489 z. -/
def route255 : Chain :=
  ⟨⟨2009218834, 2415919104⟩, 28, [], 28⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2009218834 2415919104 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 27507 (mod 32768): B = 2028093202 (mod 2415919104), clock 28, endpoint 36136460 + 43046721 z. -/
def route256 : Chain :=
  ⟨⟨2028093202, 2415919104⟩, 28, [], 28⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2028093202 2415919104 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 27576 (mod 32768): B = 2033180434 (mod 2415919104), clock 28, endpoint 108681311 + 129140163 z. -/
def route257 : Chain :=
  ⟨⟨2033180434, 2415919104⟩, 28, [], 28⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2033180434 2415919104 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 27698 (mod 32768): B = 2042175250 (mod 2415919104), clock 28, endpoint 109162118 + 129140163 z. -/
def route258 : Chain :=
  ⟨⟨2042175250, 2415919104⟩, 28, [], 28⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2042175250 2415919104 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 27733 (mod 32768): B = 2044755730 (mod 2415919104), clock 28, endpoint 36433352 + 43046721 z. -/
def route259 : Chain :=
  ⟨⟨2044755730, 2415919104⟩, 28, [], 28⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2044755730 2415919104 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 27761 (mod 32768): B = 2046820114 (mod 2415919104), clock 28, endpoint 36470135 + 43046721 z. -/
def route260 : Chain :=
  ⟨⟨2046820114, 2415919104⟩, 28, [], 28⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2046820114 2415919104 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 27780 (mod 32768): B = 2048220946 (mod 2415919104), clock 28, endpoint 12165032 + 14348907 z. -/
def route261 : Chain :=
  ⟨⟨2048220946, 2415919104⟩, 28, [], 28⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2048220946 2415919104 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 28072 (mod 32768): B = 2069749522 (mod 2415919104), clock 28, endpoint 36878690 + 43046721 z. -/
def route262 : Chain :=
  ⟨⟨2069749522, 2415919104⟩, 28, [], 28⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2069749522 2415919104 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 28155 (mod 32768): B = 2075868946 (mod 2415919104), clock 28, endpoint 332889527 + 387420489 z. -/
def route263 : Chain :=
  ⟨⟨2075868946, 2415919104⟩, 28, [], 28⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2075868946 2415919104 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 28268 (mod 32768): B = 2084200210 (mod 2415919104), clock 28, endpoint 3008029871 + 3486784401 z. -/
def route264 : Chain :=
  ⟨⟨2084200210, 2415919104⟩, 28, [], 28⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2084200210 2415919104 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 28405 (mod 32768): B = 2094300946 (mod 2415919104), clock 28, endpoint 111948437 + 129140163 z. -/
def route265 : Chain :=
  ⟨⟨2094300946, 2415919104⟩, 28, [], 28⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2094300946 2415919104 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 28509 (mod 32768): B = 2101968658 (mod 2415919104), clock 28, endpoint 112358306 + 129140163 z. -/
def route266 : Chain :=
  ⟨⟨2101968658, 2415919104⟩, 28, [], 28⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2101968658 2415919104 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 28553 (mod 32768): B = 2105212690 (mod 2415919104), clock 28, endpoint 37510571 + 43046721 z. -/
def route267 : Chain :=
  ⟨⟨2105212690, 2415919104⟩, 28, [], 28⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2105212690 2415919104 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 28581 (mod 32768): B = 2107277074 (mod 2415919104), clock 28, endpoint 37547354 + 43046721 z. -/
def route268 : Chain :=
  ⟨⟨2107277074, 2415919104⟩, 28, [], 28⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2107277074 2415919104 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 28731 (mod 32768): B = 2118336274 (mod 2415919104), clock 28, endpoint 1019098955 + 1162261467 z. -/
def route269 : Chain :=
  ⟨⟨2118336274, 2415919104⟩, 28, [], 28⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2118336274 2415919104 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 28791 (mod 32768): B = 2122759954 (mod 2415919104), clock 28, endpoint 1021227122 + 1162261467 z. -/
def route270 : Chain :=
  ⟨⟨2122759954, 2415919104⟩, 28, [], 28⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2122759954 2415919104 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 28829 (mod 32768): B = 2125561618 (mod 2415919104), clock 28, endpoint 113619440 + 129140163 z. -/
def route271 : Chain :=
  ⟨⟨2125561618, 2415919104⟩, 28, [], 28⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2125561618 2415919104 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 28920 (mod 32768): B = 2132270866 (mod 2415919104), clock 28, endpoint 37992692 + 43046721 z. -/
def route272 : Chain :=
  ⟨⟨2132270866, 2415919104⟩, 28, [], 28⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2132270866 2415919104 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 29046 (mod 32768): B = 2141560594 (mod 2415919104), clock 28, endpoint 114474647 + 129140163 z. -/
def route273 : Chain :=
  ⟨⟨2141560594, 2415919104⟩, 28, [], 28⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2141560594 2415919104 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 29186 (mod 32768): B = 2151882514 (mod 2415919104), clock 28, endpoint 345079178 + 387420489 z. -/
def route274 : Chain :=
  ⟨⟨2151882514, 2415919104⟩, 28, [], 28⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2151882514 2415919104 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 29204 (mod 32768): B = 2153209618 (mod 2415919104), clock 28, endpoint 38365778 + 43046721 z. -/
def route275 : Chain :=
  ⟨⟨2153209618, 2415919104⟩, 28, [], 28⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2153209618 2415919104 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 29225 (mod 32768): B = 2154757906 (mod 2415919104), clock 28, endpoint 115180094 + 129140163 z. -/
def route276 : Chain :=
  ⟨⟨2154757906, 2415919104⟩, 28, [], 28⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2154757906 2415919104 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 29401 (mod 32768): B = 2167734034 (mod 2415919104), clock 28, endpoint 38624573 + 43046721 z. -/
def route277 : Chain :=
  ⟨⟨2167734034, 2415919104⟩, 28, [], 28⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2167734034 2415919104 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 29895 (mod 32768): B = 2204155666 (mod 2415919104), clock 28, endpoint 117820595 + 129140163 z. -/
def route278 : Chain :=
  ⟨⟨2204155666, 2415919104⟩, 28, [], 28⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2204155666 2415919104 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 29924 (mod 32768): B = 2206293778 (mod 2415919104), clock 28, endpoint 117934886 + 129140163 z. -/
def route279 : Chain :=
  ⟨⟨2206293778, 2415919104⟩, 28, [], 28⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2206293778 2415919104 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 30024 (mod 32768): B = 2213666578 (mod 2415919104), clock 28, endpoint 39442997 + 43046721 z. -/
def route280 : Chain :=
  ⟨⟨2213666578, 2415919104⟩, 28, [], 28⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2213666578 2415919104 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 30156 (mod 32768): B = 2223398674 (mod 2415919104), clock 28, endpoint 13205468 + 14348907 z. -/
def route281 : Chain :=
  ⟨⟨2223398674, 2415919104⟩, 28, [], 28⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2223398674 2415919104 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 30445 (mod 32768): B = 2244706066 (mod 2415919104), clock 28, endpoint 359964506 + 387420489 z. -/
def route282 : Chain :=
  ⟨⟨2244706066, 2415919104⟩, 28, [], 28⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2244706066 2415919104 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 30447 (mod 32768): B = 2244853522 (mod 2415919104), clock 28, endpoint 39998684 + 43046721 z. -/
def route283 : Chain :=
  ⟨⟨2244853522, 2415919104⟩, 28, [], 28⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2244853522 2415919104 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 30488 (mod 32768): B = 2247876370 (mod 2415919104), clock 28, endpoint 120157634 + 129140163 z. -/
def route284 : Chain :=
  ⟨⟨2247876370, 2415919104⟩, 28, [], 28⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2247876370 2415919104 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 30495 (mod 32768): B = 2248392466 (mod 2415919104), clock 28, endpoint 13353914 + 14348907 z. -/
def route285 : Chain :=
  ⟨⟨2248392466, 2415919104⟩, 28, [], 28⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2248392466 2415919104 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 30692 (mod 32768): B = 2262916882 (mod 2415919104), clock 28, endpoint 13440179 + 14348907 z. -/
def route286 : Chain :=
  ⟨⟨2262916882, 2415919104⟩, 28, [], 28⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2262916882 2415919104 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 30714 (mod 32768): B = 2264538898 (mod 2415919104), clock 28, endpoint 121048310 + 129140163 z. -/
def route287 : Chain :=
  ⟨⟨2264538898, 2415919104⟩, 28, [], 28⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2264538898 2415919104 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 30827 (mod 32768): B = 2272870162 (mod 2415919104), clock 28, endpoint 121493648 + 129140163 z. -/
def route288 : Chain :=
  ⟨⟨2272870162, 2415919104⟩, 28, [], 28⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2272870162 2415919104 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 30844 (mod 32768): B = 2274123538 (mod 2415919104), clock 28, endpoint 40520216 + 43046721 z. -/
def route289 : Chain :=
  ⟨⟨2274123538, 2415919104⟩, 28, [], 28⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2274123538 2415919104 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 30850 (mod 32768): B = 2274565906 (mod 2415919104), clock 28, endpoint 364752875 + 387420489 z. -/
def route290 : Chain :=
  ⟨⟨2274565906, 2415919104⟩, 28, [], 28⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2274565906 2415919104 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 31006 (mod 32768): B = 2286067474 (mod 2415919104), clock 28, endpoint 122199095 + 129140163 z. -/
def route291 : Chain :=
  ⟨⟨2286067474, 2415919104⟩, 28, [], 28⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2286067474 2415919104 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 31378 (mod 32768): B = 2313494290 (mod 2415919104), clock 28, endpoint 370995491 + 387420489 z. -/
def route292 : Chain :=
  ⟨⟨2313494290, 2415919104⟩, 28, [], 28⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2313494290 2415919104 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 31491 (mod 32768): B = 2321825554 (mod 2415919104), clock 28, endpoint 372331505 + 387420489 z. -/
def route293 : Chain :=
  ⟨⟨2321825554, 2415919104⟩, 28, [], 28⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2321825554 2415919104 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 31535 (mod 32768): B = 2325069586 (mod 2415919104), clock 28, endpoint 124283909 + 129140163 z. -/
def route294 : Chain :=
  ⟨⟨2325069586, 2415919104⟩, 28, [], 28⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2325069586 2415919104 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 31774 (mod 32768): B = 2342690578 (mod 2415919104), clock 28, endpoint 375677453 + 387420489 z. -/
def route295 : Chain :=
  ⟨⟨2342690578, 2415919104⟩, 28, [], 28⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2342690578 2415919104 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 31880 (mod 32768): B = 2350505746 (mod 2415919104), clock 28, endpoint 13960397 + 14348907 z. -/
def route296 : Chain :=
  ⟨⟨2350505746, 2415919104⟩, 28, [], 28⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2350505746 2415919104 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 32172 (mod 32768): B = 2372034322 (mod 2415919104), clock 28, endpoint 42264785 + 43046721 z. -/
def route297 : Chain :=
  ⟨⟨2372034322, 2415919104⟩, 28, [], 28⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2372034322 2415919104 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 32484 (mod 32768): B = 2395037458 (mod 2415919104), clock 28, endpoint 42674654 + 43046721 z. -/
def route298 : Chain :=
  ⟨⟨2395037458, 2415919104⟩, 28, [], 28⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2395037458 2415919104 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 32693 (mod 32768): B = 2410446610 (mod 2415919104), clock 28, endpoint 128847638 + 129140163 z. -/
def route299 : Chain :=
  ⟨⟨2410446610, 2415919104⟩, 28, [], 28⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2410446610 2415919104 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 32700 (mod 32768): B = 2410962706 (mod 2415919104), clock 28, endpoint 14319470 + 14348907 z. -/
def route300 : Chain :=
  ⟨⟨2410962706, 2415919104⟩, 28, [], 28⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2410962706 2415919104 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 32749 (mod 32768): B = 2414575378 (mod 2415919104), clock 28, endpoint 1161615026 + 1162261467 z. -/
def route301 : Chain :=
  ⟨⟨2414575378, 2415919104⟩, 28, [], 28⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2414575378 2415919104 :=
  path (face J) hinv route301 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow7Depth15
