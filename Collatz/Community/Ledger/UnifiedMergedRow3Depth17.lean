import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,3) depth 17: 354 merged classes

Row (2,3) is `B = 4114 + 4608 n` (mali's V J map n-70e7a5cbda).
Depth <= 16 merged classes were formalized separately
(UnifiedMergedRow3, UnifiedMergedRow3Depth12, UnifiedMergedRow3Depth13,
UnifiedMergedRow3Depth14, UnifiedMergedRow3Depth15,
UnifiedMergedRow3Depth16); these are the
minimal equal-clock merged classes at depth 17, excluding largest
subclasses:
n = 179, 692, 839, 863, 2033, 2347, 2893, 3236, 3668, 3972, 5328, 5591, 5927, 5951, 6223, 8219, 8251, 8663, 8871, 8927, 9503, 11665, 11729, 11871, 11943, 12315, 12452, 12944, 13489, 14148, 14276, 15113, 15333, 15831, 16145, 16391, 16524, 16564, 17295, 18161, 18344, 19111, 19279, 19671, 19723, 19844, 20049, 20363, 20881, 21143, 21823, 22351, 22383, 22495, 22559, 22951, 23303, 23403, 23420, 24043, 24117, 24587, 24849, 25063, 25551, 25627, 25631, 25741, 25794, 26229, 27249, 27561, 27665, 27703, 28039, 28383, 28487, 28491, 28831, 28939, 29017, 29511, 29739, 30391, 30588, 31095, 31147, 31316, 31319, 31327, 31355, 32411, 32619, 33108, 33956, 34375, 34599, 35900, 35935, 36119, 36235, 36500, 36548, 36977, 37099, 37505, 37713, 37725, 37860, 37877, 38050, 39063, 39917, 40591, 40599, 40785, 40935, 41511, 42385, 42660, 42761, 42859, 42967, 44743, 45476, 45739, 45748, 46209, 47267, 47451, 47543, 47744, 48811, 49028, 49489, 50031, 50384, 50671, 51007, 51523, 51787, 51840, 51932, 52036, 52653, 53259, 53711, 53935, 54351, 54389, 55175, 55979, 56657, 56991, 57631, 58199, 58292, 58651, 58743, 58799, 58987, 59115, 59329, 59819, 61572, 61580, 61705, 61931, 62423, 62927, 63327, 63548, 63551, 63605, 63849, 64735, 64907, 65076, 65152, 65340, 66207, 66225, 66543, 67407, 67508, 67908, 67997, 68039, 68239, 68356, 68412, 69543, 70119, 70687, 70788, 71069, 71819, 72721, 72767, 72785, 73123, 73167, 73335, 73361, 73393, 73481, 73845, 73915, 74119, 75051, 75204, 75287, 76103, 76407, 76447, 77024, 77399, 77457, 77685, 77748, 77803, 78276, 78359, 78705, 79327, 79435, 79953, 80567, 81028, 81083, 81191, 81364, 82399, 82561, 83007, 83111, 83132, 83575, 84433, 85841, 87127, 87221, 87415, 88260, 88959, 88999, 89295, 89423, 89447, 89567, 90300, 90532, 90596, 90769, 90779, 90934, 91293, 92239, 92575, 92703, 93236, 93407, 93876, 93959, 94459, 95215, 95360, 95519, 96516, 97092, 97156, 97553, 97764, 98347, 99135, 99851, 100647, 100674, 101756, 102127, 102130, 102983, 103111, 103313, 104385, 104468, 104577, 106263, 106353, 106411, 106428, 106580, 106987, 107393, 108111, 108145, 108559, 108639, 108687, 109355, 109636, 109824, 109891, 110783, 111217, 111347, 111391, 113927, 114567, 114775, 115364, 115516, 115799, 116497, 117383, 117951, 118173, 118247, 118791, 118852, 119307, 119755, 119883, 119959, 119979, 120043, 120375, 120564, 120663, 120813, 120884, 121865, 122071, 122183, 122676, 123115, 123143, 123332, 124164, 124636, 125090, 125244, 125351, 125463, 125713, 125867, 125937, 125956, 126315, 127901, 128811, 128967, 129092, 130103 (mod 131072).
Arms `B` and `9B-1` meet at equal clock 26, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 354/131072 of row parameter,
pairwise disjoint, disjoint from depth <= 16 classes and from mali's
largest paid row-3 class `n = 499 (mod 512)` (excluded largest
subclasses: none). Ternary overlap not computed, no
net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow3Depth17
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 179 (mod 131072): B = 828946 (mod 603979776), clock 26, endpoint 19694 + 14348907 z. -/
def route0 : Chain :=
  ⟨⟨828946, 603979776⟩, 26, [], 26⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 828946 603979776 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 692 (mod 131072): B = 3192850 (mod 603979776), clock 26, endpoint 75854 + 14348907 z. -/
def route1 : Chain :=
  ⟨⟨3192850, 603979776⟩, 26, [], 26⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3192850 603979776 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 839 (mod 131072): B = 3870226 (mod 603979776), clock 26, endpoint 827516 + 129140163 z. -/
def route2 : Chain :=
  ⟨⟨3870226, 603979776⟩, 26, [], 26⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3870226 603979776 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 863 (mod 131072): B = 3980818 (mod 603979776), clock 26, endpoint 94574 + 14348907 z. -/
def route3 : Chain :=
  ⟨⟨3980818, 603979776⟩, 26, [], 26⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3980818 603979776 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 2033 (mod 131072): B = 9372178 (mod 603979776), clock 26, endpoint 667973 + 43046721 z. -/
def route4 : Chain :=
  ⟨⟨9372178, 603979776⟩, 26, [], 26⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9372178 603979776 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 2347 (mod 131072): B = 10819090 (mod 603979776), clock 26, endpoint 257033 + 14348907 z. -/
def route5 : Chain :=
  ⟨⟨10819090, 603979776⟩, 26, [], 26⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10819090 603979776 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 2893 (mod 131072): B = 13335058 (mod 603979776), clock 26, endpoint 35201 + 1594323 z. -/
def route6 : Chain :=
  ⟨⟨13335058, 603979776⟩, 26, [], 26⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13335058 603979776 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 3236 (mod 131072): B = 14915602 (mod 603979776), clock 26, endpoint 1063064 + 43046721 z. -/
def route7 : Chain :=
  ⟨⟨14915602, 603979776⟩, 26, [], 26⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14915602 603979776 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 3668 (mod 131072): B = 16906258 (mod 603979776), clock 26, endpoint 1204940 + 43046721 z. -/
def route8 : Chain :=
  ⟨⟨16906258, 603979776⟩, 26, [], 26⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16906258 603979776 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 3972 (mod 131072): B = 18307090 (mod 603979776), clock 26, endpoint 434927 + 14348907 z. -/
def route9 : Chain :=
  ⟨⟨18307090, 603979776⟩, 26, [], 26⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18307090 603979776 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 5328 (mod 131072): B = 24555538 (mod 603979776), clock 26, endpoint 583373 + 14348907 z. -/
def route10 : Chain :=
  ⟨⟨24555538, 603979776⟩, 26, [], 26⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24555538 603979776 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 5591 (mod 131072): B = 25767442 (mod 603979776), clock 26, endpoint 5509478 + 129140163 z. -/
def route11 : Chain :=
  ⟨⟨25767442, 603979776⟩, 26, [], 26⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25767442 603979776 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 5927 (mod 131072): B = 27315730 (mod 603979776), clock 26, endpoint 5840525 + 129140163 z. -/
def route12 : Chain :=
  ⟨⟨27315730, 603979776⟩, 26, [], 26⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27315730 603979776 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 5951 (mod 131072): B = 27426322 (mod 603979776), clock 26, endpoint 651575 + 14348907 z. -/
def route13 : Chain :=
  ⟨⟨27426322, 603979776⟩, 26, [], 26⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27426322 603979776 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 6223 (mod 131072): B = 28679698 (mod 603979776), clock 26, endpoint 2044055 + 43046721 z. -/
def route14 : Chain :=
  ⟨⟨28679698, 603979776⟩, 26, [], 26⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28679698 603979776 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 8219 (mod 131072): B = 37877266 (mod 603979776), clock 26, endpoint 299954 + 4782969 z. -/
def route15 : Chain :=
  ⟨⟨37877266, 603979776⟩, 26, [], 26⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37877266 603979776 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 8251 (mod 131072): B = 38024722 (mod 603979776), clock 26, endpoint 2710091 + 43046721 z. -/
def route16 : Chain :=
  ⟨⟨38024722, 603979776⟩, 26, [], 26⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38024722 603979776 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 8663 (mod 131072): B = 39923218 (mod 603979776), clock 26, endpoint 948467 + 14348907 z. -/
def route17 : Chain :=
  ⟨⟨39923218, 603979776⟩, 26, [], 26⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39923218 603979776 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 8871 (mod 131072): B = 40881682 (mod 603979776), clock 26, endpoint 8741135 + 129140163 z. -/
def route18 : Chain :=
  ⟨⟨40881682, 603979776⟩, 26, [], 26⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40881682 603979776 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 8927 (mod 131072): B = 41139730 (mod 603979776), clock 26, endpoint 2932103 + 43046721 z. -/
def route19 : Chain :=
  ⟨⟨41139730, 603979776⟩, 26, [], 26⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41139730 603979776 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 9503 (mod 131072): B = 43793938 (mod 603979776), clock 26, endpoint 3121274 + 43046721 z. -/
def route20 : Chain :=
  ⟨⟨43793938, 603979776⟩, 26, [], 26⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43793938 603979776 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 11665 (mod 131072): B = 53756434 (mod 603979776), clock 26, endpoint 3831320 + 43046721 z. -/
def route21 : Chain :=
  ⟨⟨53756434, 603979776⟩, 26, [], 26⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53756434 603979776 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 11729 (mod 131072): B = 54051346 (mod 603979776), clock 26, endpoint 1284113 + 14348907 z. -/
def route22 : Chain :=
  ⟨⟨54051346, 603979776⟩, 26, [], 26⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54051346 603979776 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 11871 (mod 131072): B = 54705682 (mod 603979776), clock 26, endpoint 3898973 + 43046721 z. -/
def route23 : Chain :=
  ⟨⟨54705682, 603979776⟩, 26, [], 26⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54705682 603979776 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 11943 (mod 131072): B = 55037458 (mod 603979776), clock 26, endpoint 1307540 + 14348907 z. -/
def route24 : Chain :=
  ⟨⟨55037458, 603979776⟩, 26, [], 26⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55037458 603979776 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 12315 (mod 131072): B = 56751634 (mod 603979776), clock 26, endpoint 1348265 + 14348907 z. -/
def route25 : Chain :=
  ⟨⟨56751634, 603979776⟩, 26, [], 26⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56751634 603979776 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 12452 (mod 131072): B = 57382930 (mod 603979776), clock 26, endpoint 454421 + 4782969 z. -/
def route26 : Chain :=
  ⟨⟨57382930, 603979776⟩, 26, [], 26⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57382930 603979776 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 12944 (mod 131072): B = 59650066 (mod 603979776), clock 26, endpoint 4251368 + 43046721 z. -/
def route27 : Chain :=
  ⟨⟨59650066, 603979776⟩, 26, [], 26⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59650066 603979776 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 13489 (mod 131072): B = 62161426 (mod 603979776), clock 26, endpoint 4430357 + 43046721 z. -/
def route28 : Chain :=
  ⟨⟨62161426, 603979776⟩, 26, [], 26⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62161426 603979776 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 14148 (mod 131072): B = 65198098 (mod 603979776), clock 26, endpoint 1548929 + 14348907 z. -/
def route29 : Chain :=
  ⟨⟨65198098, 603979776⟩, 26, [], 26⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65198098 603979776 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 14276 (mod 131072): B = 65787922 (mod 603979776), clock 26, endpoint 1562942 + 14348907 z. -/
def route30 : Chain :=
  ⟨⟨65787922, 603979776⟩, 26, [], 26⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65787922 603979776 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 15113 (mod 131072): B = 69644818 (mod 603979776), clock 26, endpoint 1654571 + 14348907 z. -/
def route31 : Chain :=
  ⟨⟨69644818, 603979776⟩, 26, [], 26⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69644818 603979776 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 15333 (mod 131072): B = 70658578 (mod 603979776), clock 26, endpoint 1678655 + 14348907 z. -/
def route32 : Chain :=
  ⟨⟨70658578, 603979776⟩, 26, [], 26⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70658578 603979776 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 15831 (mod 131072): B = 72953362 (mod 603979776), clock 26, endpoint 5199518 + 43046721 z. -/
def route33 : Chain :=
  ⟨⟨72953362, 603979776⟩, 26, [], 26⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72953362 603979776 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 16145 (mod 131072): B = 74400274 (mod 603979776), clock 26, endpoint 1767548 + 14348907 z. -/
def route34 : Chain :=
  ⟨⟨74400274, 603979776⟩, 26, [], 26⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74400274 603979776 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 16391 (mod 131072): B = 75533842 (mod 603979776), clock 26, endpoint 5383433 + 43046721 z. -/
def route35 : Chain :=
  ⟨⟨75533842, 603979776⟩, 26, [], 26⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75533842 603979776 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 16524 (mod 131072): B = 76146706 (mod 603979776), clock 26, endpoint 1809038 + 14348907 z. -/
def route36 : Chain :=
  ⟨⟨76146706, 603979776⟩, 26, [], 26⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76146706 603979776 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 16564 (mod 131072): B = 76331026 (mod 603979776), clock 26, endpoint 5440250 + 43046721 z. -/
def route37 : Chain :=
  ⟨⟨76331026, 603979776⟩, 26, [], 26⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76331026 603979776 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 17295 (mod 131072): B = 79699474 (mod 603979776), clock 26, endpoint 5680325 + 43046721 z. -/
def route38 : Chain :=
  ⟨⟨79699474, 603979776⟩, 26, [], 26⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79699474 603979776 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 18161 (mod 131072): B = 83690002 (mod 603979776), clock 26, endpoint 1988246 + 14348907 z. -/
def route39 : Chain :=
  ⟨⟨83690002, 603979776⟩, 26, [], 26⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83690002 603979776 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 18344 (mod 131072): B = 84533266 (mod 603979776), clock 26, endpoint 2008280 + 14348907 z. -/
def route40 : Chain :=
  ⟨⟨84533266, 603979776⟩, 26, [], 26⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84533266 603979776 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 19111 (mod 131072): B = 88067602 (mod 603979776), clock 26, endpoint 6276737 + 43046721 z. -/
def route41 : Chain :=
  ⟨⟨88067602, 603979776⟩, 26, [], 26⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88067602 603979776 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 19279 (mod 131072): B = 88841746 (mod 603979776), clock 26, endpoint 18995735 + 129140163 z. -/
def route42 : Chain :=
  ⟨⟨88841746, 603979776⟩, 26, [], 26⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88841746 603979776 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 19671 (mod 131072): B = 90648082 (mod 603979776), clock 26, endpoint 6460652 + 43046721 z. -/
def route43 : Chain :=
  ⟨⟨90648082, 603979776⟩, 26, [], 26⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90648082 603979776 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 19723 (mod 131072): B = 90887698 (mod 603979776), clock 26, endpoint 19433189 + 129140163 z. -/
def route44 : Chain :=
  ⟨⟨90887698, 603979776⟩, 26, [], 26⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90887698 603979776 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 19844 (mod 131072): B = 91445266 (mod 603979776), clock 26, endpoint 6517469 + 43046721 z. -/
def route45 : Chain :=
  ⟨⟨91445266, 603979776⟩, 26, [], 26⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91445266 603979776 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 20049 (mod 131072): B = 92389906 (mod 603979776), clock 26, endpoint 6584795 + 43046721 z. -/
def route46 : Chain :=
  ⟨⟨92389906, 603979776⟩, 26, [], 26⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 92389906 603979776 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 20363 (mod 131072): B = 93836818 (mod 603979776), clock 26, endpoint 20063756 + 129140163 z. -/
def route47 : Chain :=
  ⟨⟨93836818, 603979776⟩, 26, [], 26⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93836818 603979776 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 20881 (mod 131072): B = 96223762 (mod 603979776), clock 26, endpoint 762005 + 4782969 z. -/
def route48 : Chain :=
  ⟨⟨96223762, 603979776⟩, 26, [], 26⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96223762 603979776 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 21143 (mod 131072): B = 97431058 (mod 603979776), clock 26, endpoint 6944087 + 43046721 z. -/
def route49 : Chain :=
  ⟨⟨97431058, 603979776⟩, 26, [], 26⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97431058 603979776 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 21823 (mod 131072): B = 100564498 (mod 603979776), clock 26, endpoint 7167413 + 43046721 z. -/
def route50 : Chain :=
  ⟨⟨100564498, 603979776⟩, 26, [], 26⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100564498 603979776 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 22351 (mod 131072): B = 102997522 (mod 603979776), clock 26, endpoint 2446940 + 14348907 z. -/
def route51 : Chain :=
  ⟨⟨102997522, 603979776⟩, 26, [], 26⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102997522 603979776 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 22383 (mod 131072): B = 103144978 (mod 603979776), clock 26, endpoint 7351328 + 43046721 z. -/
def route52 : Chain :=
  ⟨⟨103144978, 603979776⟩, 26, [], 26⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103144978 603979776 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 22495 (mod 131072): B = 103661074 (mod 603979776), clock 26, endpoint 66493001 + 387420489 z. -/
def route53 : Chain :=
  ⟨⟨103661074, 603979776⟩, 26, [], 26⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103661074 603979776 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 22559 (mod 131072): B = 103955986 (mod 603979776), clock 26, endpoint 22227392 + 129140163 z. -/
def route54 : Chain :=
  ⟨⟨103955986, 603979776⟩, 26, [], 26⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103955986 603979776 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 22951 (mod 131072): B = 105762322 (mod 603979776), clock 26, endpoint 7537871 + 43046721 z. -/
def route55 : Chain :=
  ⟨⟨105762322, 603979776⟩, 26, [], 26⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105762322 603979776 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 23303 (mod 131072): B = 107384338 (mod 603979776), clock 26, endpoint 22960424 + 129140163 z. -/
def route56 : Chain :=
  ⟨⟨107384338, 603979776⟩, 26, [], 26⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107384338 603979776 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 23403 (mod 131072): B = 107845138 (mod 603979776), clock 26, endpoint 7686317 + 43046721 z. -/
def route57 : Chain :=
  ⟨⟨107845138, 603979776⟩, 26, [], 26⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107845138 603979776 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 23420 (mod 131072): B = 107923474 (mod 603979776), clock 26, endpoint 2563967 + 14348907 z. -/
def route58 : Chain :=
  ⟨⟨107923474, 603979776⟩, 26, [], 26⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107923474 603979776 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 24043 (mod 131072): B = 110794258 (mod 603979776), clock 26, endpoint 2632169 + 14348907 z. -/
def route59 : Chain :=
  ⟨⟨110794258, 603979776⟩, 26, [], 26⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110794258 603979776 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 24117 (mod 131072): B = 111135250 (mod 603979776), clock 26, endpoint 7920809 + 43046721 z. -/
def route60 : Chain :=
  ⟨⟨111135250, 603979776⟩, 26, [], 26⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111135250 603979776 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 24587 (mod 131072): B = 113301010 (mod 603979776), clock 26, endpoint 24225500 + 129140163 z. -/
def route61 : Chain :=
  ⟨⟨113301010, 603979776⟩, 26, [], 26⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113301010 603979776 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 24849 (mod 131072): B = 114508306 (mod 603979776), clock 26, endpoint 2720405 + 14348907 z. -/
def route62 : Chain :=
  ⟨⟨114508306, 603979776⟩, 26, [], 26⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114508306 603979776 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 25063 (mod 131072): B = 115494418 (mod 603979776), clock 26, endpoint 2743832 + 14348907 z. -/
def route63 : Chain :=
  ⟨⟨115494418, 603979776⟩, 26, [], 26⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115494418 603979776 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 25551 (mod 131072): B = 117743122 (mod 603979776), clock 26, endpoint 8391764 + 43046721 z. -/
def route64 : Chain :=
  ⟨⟨117743122, 603979776⟩, 26, [], 26⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117743122 603979776 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 25627 (mod 131072): B = 118093330 (mod 603979776), clock 26, endpoint 935192 + 4782969 z. -/
def route65 : Chain :=
  ⟨⟨118093330, 603979776⟩, 26, [], 26⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118093330 603979776 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 25631 (mod 131072): B = 118111762 (mod 603979776), clock 26, endpoint 2806013 + 14348907 z. -/
def route66 : Chain :=
  ⟨⟨118111762, 603979776⟩, 26, [], 26⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118111762 603979776 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 25741 (mod 131072): B = 118618642 (mod 603979776), clock 26, endpoint 2818055 + 14348907 z. -/
def route67 : Chain :=
  ⟨⟨118618642, 603979776⟩, 26, [], 26⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118618642 603979776 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 25794 (mod 131072): B = 118862866 (mod 603979776), clock 26, endpoint 2823857 + 14348907 z. -/
def route68 : Chain :=
  ⟨⟨118862866, 603979776⟩, 26, [], 26⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118862866 603979776 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 26229 (mod 131072): B = 120867346 (mod 603979776), clock 26, endpoint 8614433 + 43046721 z. -/
def route69 : Chain :=
  ⟨⟨120867346, 603979776⟩, 26, [], 26⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 120867346 603979776 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 27249 (mod 131072): B = 125567506 (mod 603979776), clock 26, endpoint 8949422 + 43046721 z. -/
def route70 : Chain :=
  ⟨⟨125567506, 603979776⟩, 26, [], 26⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125567506 603979776 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 27561 (mod 131072): B = 127005202 (mod 603979776), clock 26, endpoint 3017297 + 14348907 z. -/
def route71 : Chain :=
  ⟨⟨127005202, 603979776⟩, 26, [], 26⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127005202 603979776 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 27665 (mod 131072): B = 127484434 (mod 603979776), clock 26, endpoint 3028682 + 14348907 z. -/
def route72 : Chain :=
  ⟨⟨127484434, 603979776⟩, 26, [], 26⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127484434 603979776 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 27703 (mod 131072): B = 127659538 (mod 603979776), clock 26, endpoint 9098525 + 43046721 z. -/
def route73 : Chain :=
  ⟨⟨127659538, 603979776⟩, 26, [], 26⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127659538 603979776 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 28039 (mod 131072): B = 129207826 (mod 603979776), clock 26, endpoint 9208874 + 43046721 z. -/
def route74 : Chain :=
  ⟨⟨129207826, 603979776⟩, 26, [], 26⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129207826 603979776 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 28383 (mod 131072): B = 130792978 (mod 603979776), clock 26, endpoint 9321851 + 43046721 z. -/
def route75 : Chain :=
  ⟨⟨130792978, 603979776⟩, 26, [], 26⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 130792978 603979776 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 28487 (mod 131072): B = 131272210 (mod 603979776), clock 26, endpoint 84204056 + 387420489 z. -/
def route76 : Chain :=
  ⟨⟨131272210, 603979776⟩, 26, [], 26⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131272210 603979776 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 28491 (mod 131072): B = 131290642 (mod 603979776), clock 26, endpoint 9357320 + 43046721 z. -/
def route77 : Chain :=
  ⟨⟨131290642, 603979776⟩, 26, [], 26⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131290642 603979776 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 28831 (mod 131072): B = 132857362 (mod 603979776), clock 26, endpoint 9468983 + 43046721 z. -/
def route78 : Chain :=
  ⟨⟨132857362, 603979776⟩, 26, [], 26⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132857362 603979776 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 28939 (mod 131072): B = 133355026 (mod 603979776), clock 26, endpoint 85540070 + 387420489 z. -/
def route79 : Chain :=
  ⟨⟨133355026, 603979776⟩, 26, [], 26⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133355026 603979776 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 29017 (mod 131072): B = 133714450 (mod 603979776), clock 26, endpoint 1058897 + 4782969 z. -/
def route80 : Chain :=
  ⟨⟨133714450, 603979776⟩, 26, [], 26⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133714450 603979776 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 29511 (mod 131072): B = 135990802 (mod 603979776), clock 26, endpoint 9692309 + 43046721 z. -/
def route81 : Chain :=
  ⟨⟨135990802, 603979776⟩, 26, [], 26⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135990802 603979776 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 29739 (mod 131072): B = 137041426 (mod 603979776), clock 26, endpoint 9767189 + 43046721 z. -/
def route82 : Chain :=
  ⟨⟨137041426, 603979776⟩, 26, [], 26⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137041426 603979776 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 30391 (mod 131072): B = 140045842 (mod 603979776), clock 26, endpoint 29943956 + 129140163 z. -/
def route83 : Chain :=
  ⟨⟨140045842, 603979776⟩, 26, [], 26⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140045842 603979776 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 30588 (mod 131072): B = 140953618 (mod 603979776), clock 26, endpoint 10046018 + 43046721 z. -/
def route84 : Chain :=
  ⟨⟨140953618, 603979776⟩, 26, [], 26⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140953618 603979776 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 31095 (mod 131072): B = 143289874 (mod 603979776), clock 26, endpoint 10212527 + 43046721 z. -/
def route85 : Chain :=
  ⟨⟨143289874, 603979776⟩, 26, [], 26⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143289874 603979776 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 31147 (mod 131072): B = 143529490 (mod 603979776), clock 26, endpoint 30688814 + 129140163 z. -/
def route86 : Chain :=
  ⟨⟨143529490, 603979776⟩, 26, [], 26⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143529490 603979776 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 31316 (mod 131072): B = 144308242 (mod 603979776), clock 26, endpoint 30855323 + 129140163 z. -/
def route87 : Chain :=
  ⟨⟨144308242, 603979776⟩, 26, [], 26⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144308242 603979776 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 31319 (mod 131072): B = 144322066 (mod 603979776), clock 26, endpoint 10286093 + 43046721 z. -/
def route88 : Chain :=
  ⟨⟨144322066, 603979776⟩, 26, [], 26⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144322066 603979776 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 31327 (mod 131072): B = 144358930 (mod 603979776), clock 26, endpoint 10288721 + 43046721 z. -/
def route89 : Chain :=
  ⟨⟨144358930, 603979776⟩, 26, [], 26⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144358930 603979776 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 31355 (mod 131072): B = 144487954 (mod 603979776), clock 26, endpoint 10297916 + 43046721 z. -/
def route90 : Chain :=
  ⟨⟨144487954, 603979776⟩, 26, [], 26⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144487954 603979776 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 32411 (mod 131072): B = 149354002 (mod 603979776), clock 26, endpoint 3548243 + 14348907 z. -/
def route91 : Chain :=
  ⟨⟨149354002, 603979776⟩, 26, [], 26⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149354002 603979776 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 32619 (mod 131072): B = 150312466 (mod 603979776), clock 26, endpoint 32139119 + 129140163 z. -/
def route92 : Chain :=
  ⟨⟨150312466, 603979776⟩, 26, [], 26⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150312466 603979776 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 33108 (mod 131072): B = 152565778 (mod 603979776), clock 26, endpoint 10873637 + 43046721 z. -/
def route93 : Chain :=
  ⟨⟨152565778, 603979776⟩, 26, [], 26⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 152565778 603979776 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 33956 (mod 131072): B = 156473362 (mod 603979776), clock 26, endpoint 3717380 + 14348907 z. -/
def route94 : Chain :=
  ⟨⟨156473362, 603979776⟩, 26, [], 26⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 156473362 603979776 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 34375 (mod 131072): B = 158404114 (mod 603979776), clock 26, endpoint 11289746 + 43046721 z. -/
def route95 : Chain :=
  ⟨⟨158404114, 603979776⟩, 26, [], 26⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 158404114 603979776 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 34599 (mod 131072): B = 159436306 (mod 603979776), clock 26, endpoint 11363312 + 43046721 z. -/
def route96 : Chain :=
  ⟨⟨159436306, 603979776⟩, 26, [], 26⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 159436306 603979776 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 35900 (mod 131072): B = 165431314 (mod 603979776), clock 26, endpoint 11790587 + 43046721 z. -/
def route97 : Chain :=
  ⟨⟨165431314, 603979776⟩, 26, [], 26⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 165431314 603979776 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 35935 (mod 131072): B = 165592594 (mod 603979776), clock 26, endpoint 3934028 + 14348907 z. -/
def route98 : Chain :=
  ⟨⟨165592594, 603979776⟩, 26, [], 26⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 165592594 603979776 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 36119 (mod 131072): B = 166440466 (mod 603979776), clock 26, endpoint 320287790 + 1162261467 z. -/
def route99 : Chain :=
  ⟨⟨166440466, 603979776⟩, 26, [], 26⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 166440466 603979776 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 36235 (mod 131072): B = 166974994 (mod 603979776), clock 26, endpoint 35701823 + 129140163 z. -/
def route100 : Chain :=
  ⟨⟨166974994, 603979776⟩, 26, [], 26⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 166974994 603979776 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 36500 (mod 131072): B = 168196114 (mod 603979776), clock 26, endpoint 11987639 + 43046721 z. -/
def route101 : Chain :=
  ⟨⟨168196114, 603979776⟩, 26, [], 26⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 168196114 603979776 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 36548 (mod 131072): B = 168417298 (mod 603979776), clock 26, endpoint 1333712 + 4782969 z. -/
def route102 : Chain :=
  ⟨⟨168417298, 603979776⟩, 26, [], 26⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 168417298 603979776 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 36977 (mod 131072): B = 170394130 (mod 603979776), clock 26, endpoint 12144296 + 43046721 z. -/
def route103 : Chain :=
  ⟨⟨170394130, 603979776⟩, 26, [], 26⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 170394130 603979776 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 37099 (mod 131072): B = 170956306 (mod 603979776), clock 26, endpoint 12184364 + 43046721 z. -/
def route104 : Chain :=
  ⟨⟨170956306, 603979776⟩, 26, [], 26⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 170956306 603979776 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 37505 (mod 131072): B = 172827154 (mod 603979776), clock 26, endpoint 4105901 + 14348907 z. -/
def route105 : Chain :=
  ⟨⟨172827154, 603979776⟩, 26, [], 26⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 172827154 603979776 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 37713 (mod 131072): B = 173785618 (mod 603979776), clock 26, endpoint 37158041 + 129140163 z. -/
def route106 : Chain :=
  ⟨⟨173785618, 603979776⟩, 26, [], 26⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 173785618 603979776 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 37725 (mod 131072): B = 173840914 (mod 603979776), clock 26, endpoint 4129985 + 14348907 z. -/
def route107 : Chain :=
  ⟨⟨173840914, 603979776⟩, 26, [], 26⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 173840914 603979776 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 37860 (mod 131072): B = 174462994 (mod 603979776), clock 26, endpoint 12434291 + 43046721 z. -/
def route108 : Chain :=
  ⟨⟨174462994, 603979776⟩, 26, [], 26⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 174462994 603979776 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 37877 (mod 131072): B = 174541330 (mod 603979776), clock 26, endpoint 12439874 + 43046721 z. -/
def route109 : Chain :=
  ⟨⟨174541330, 603979776⟩, 26, [], 26⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 174541330 603979776 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 38050 (mod 131072): B = 175338514 (mod 603979776), clock 26, endpoint 1388522 + 4782969 z. -/
def route110 : Chain :=
  ⟨⟨175338514, 603979776⟩, 26, [], 26⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 175338514 603979776 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 39063 (mod 131072): B = 180006418 (mod 603979776), clock 26, endpoint 38488142 + 129140163 z. -/
def route111 : Chain :=
  ⟨⟨180006418, 603979776⟩, 26, [], 26⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 180006418 603979776 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 39917 (mod 131072): B = 183941650 (mod 603979776), clock 26, endpoint 13109852 + 43046721 z. -/
def route112 : Chain :=
  ⟨⟨183941650, 603979776⟩, 26, [], 26⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 183941650 603979776 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 40591 (mod 131072): B = 187047442 (mod 603979776), clock 26, endpoint 13331207 + 43046721 z. -/
def route113 : Chain :=
  ⟨⟨187047442, 603979776⟩, 26, [], 26⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 187047442 603979776 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 40599 (mod 131072): B = 187084306 (mod 603979776), clock 26, endpoint 13333835 + 43046721 z. -/
def route114 : Chain :=
  ⟨⟨187084306, 603979776⟩, 26, [], 26⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 187084306 603979776 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 40785 (mod 131072): B = 187941394 (mod 603979776), clock 26, endpoint 4464974 + 14348907 z. -/
def route115 : Chain :=
  ⟨⟨187941394, 603979776⟩, 26, [], 26⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 187941394 603979776 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 40935 (mod 131072): B = 188632594 (mod 603979776), clock 26, endpoint 13444184 + 43046721 z. -/
def route116 : Chain :=
  ⟨⟨188632594, 603979776⟩, 26, [], 26⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 188632594 603979776 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 41511 (mod 131072): B = 191286802 (mod 603979776), clock 26, endpoint 40900061 + 129140163 z. -/
def route117 : Chain :=
  ⟨⟨191286802, 603979776⟩, 26, [], 26⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 191286802 603979776 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 42385 (mod 131072): B = 195314194 (mod 603979776), clock 26, endpoint 4640132 + 14348907 z. -/
def route118 : Chain :=
  ⟨⟨195314194, 603979776⟩, 26, [], 26⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 195314194 603979776 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 42660 (mod 131072): B = 196581394 (mod 603979776), clock 26, endpoint 4670237 + 14348907 z. -/
def route119 : Chain :=
  ⟨⟨196581394, 603979776⟩, 26, [], 26⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 196581394 603979776 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 42761 (mod 131072): B = 197046802 (mod 603979776), clock 26, endpoint 14043881 + 43046721 z. -/
def route120 : Chain :=
  ⟨⟨197046802, 603979776⟩, 26, [], 26⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 197046802 603979776 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 42859 (mod 131072): B = 197498386 (mod 603979776), clock 26, endpoint 14076065 + 43046721 z. -/
def route121 : Chain :=
  ⟨⟨197498386, 603979776⟩, 26, [], 26⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 197498386 603979776 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 42967 (mod 131072): B = 197996050 (mod 603979776), clock 26, endpoint 14111534 + 43046721 z. -/
def route122 : Chain :=
  ⟨⟨197996050, 603979776⟩, 26, [], 26⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 197996050 603979776 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 44743 (mod 131072): B = 206179858 (mod 603979776), clock 26, endpoint 4898270 + 14348907 z. -/
def route123 : Chain :=
  ⟨⟨206179858, 603979776⟩, 26, [], 26⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 206179858 603979776 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 45476 (mod 131072): B = 209557522 (mod 603979776), clock 26, endpoint 4978514 + 14348907 z. -/
def route124 : Chain :=
  ⟨⟨209557522, 603979776⟩, 26, [], 26⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 209557522 603979776 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 45739 (mod 131072): B = 210769426 (mod 603979776), clock 26, endpoint 45065747 + 129140163 z. -/
def route125 : Chain :=
  ⟨⟨210769426, 603979776⟩, 26, [], 26⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 210769426 603979776 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 45748 (mod 131072): B = 210810898 (mod 603979776), clock 26, endpoint 15024872 + 43046721 z. -/
def route126 : Chain :=
  ⟨⟨210810898, 603979776⟩, 26, [], 26⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 210810898 603979776 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 46209 (mod 131072): B = 212935186 (mod 603979776), clock 26, endpoint 5058758 + 14348907 z. -/
def route127 : Chain :=
  ⟨⟨212935186, 603979776⟩, 26, [], 26⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 212935186 603979776 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 47267 (mod 131072): B = 217810450 (mod 603979776), clock 26, endpoint 1724861 + 4782969 z. -/
def route128 : Chain :=
  ⟨⟨217810450, 603979776⟩, 26, [], 26⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 217810450 603979776 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 47451 (mod 131072): B = 218658322 (mod 603979776), clock 26, endpoint 1731575 + 4782969 z. -/
def route129 : Chain :=
  ⟨⟨218658322, 603979776⟩, 26, [], 26⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 218658322 603979776 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 47543 (mod 131072): B = 219082258 (mod 603979776), clock 26, endpoint 46843157 + 129140163 z. -/
def route130 : Chain :=
  ⟨⟨219082258, 603979776⟩, 26, [], 26⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 219082258 603979776 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 47744 (mod 131072): B = 220008466 (mod 603979776), clock 26, endpoint 1742267 + 4782969 z. -/
def route131 : Chain :=
  ⟨⟨220008466, 603979776⟩, 26, [], 26⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 220008466 603979776 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 48811 (mod 131072): B = 224925202 (mod 603979776), clock 26, endpoint 5343608 + 14348907 z. -/
def route132 : Chain :=
  ⟨⟨224925202, 603979776⟩, 26, [], 26⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 224925202 603979776 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 49028 (mod 131072): B = 225925138 (mod 603979776), clock 26, endpoint 16102091 + 43046721 z. -/
def route133 : Chain :=
  ⟨⟨225925138, 603979776⟩, 26, [], 26⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 225925138 603979776 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 49489 (mod 131072): B = 228049426 (mod 603979776), clock 26, endpoint 5417831 + 14348907 z. -/
def route134 : Chain :=
  ⟨⟨228049426, 603979776⟩, 26, [], 26⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 228049426 603979776 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 50031 (mod 131072): B = 230546962 (mod 603979776), clock 26, endpoint 49294487 + 129140163 z. -/
def route135 : Chain :=
  ⟨⟨230546962, 603979776⟩, 26, [], 26⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 230546962 603979776 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 50384 (mod 131072): B = 232173586 (mod 603979776), clock 26, endpoint 16547429 + 43046721 z. -/
def route136 : Chain :=
  ⟨⟨232173586, 603979776⟩, 26, [], 26⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 232173586 603979776 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 50671 (mod 131072): B = 233496082 (mod 603979776), clock 26, endpoint 49925054 + 129140163 z. -/
def route137 : Chain :=
  ⟨⟨233496082, 603979776⟩, 26, [], 26⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 233496082 603979776 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 51007 (mod 131072): B = 235044370 (mod 603979776), clock 26, endpoint 16752035 + 43046721 z. -/
def route138 : Chain :=
  ⟨⟨235044370, 603979776⟩, 26, [], 26⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 235044370 603979776 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 51523 (mod 131072): B = 237422098 (mod 603979776), clock 26, endpoint 5640500 + 14348907 z. -/
def route139 : Chain :=
  ⟨⟨237422098, 603979776⟩, 26, [], 26⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 237422098 603979776 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 51787 (mod 131072): B = 238638610 (mod 603979776), clock 26, endpoint 17008202 + 43046721 z. -/
def route140 : Chain :=
  ⟨⟨238638610, 603979776⟩, 26, [], 26⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 238638610 603979776 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 51840 (mod 131072): B = 238882834 (mod 603979776), clock 26, endpoint 5675204 + 14348907 z. -/
def route141 : Chain :=
  ⟨⟨238882834, 603979776⟩, 26, [], 26⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 238882834 603979776 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 51932 (mod 131072): B = 239306770 (mod 603979776), clock 26, endpoint 5685275 + 14348907 z. -/
def route142 : Chain :=
  ⟨⟨239306770, 603979776⟩, 26, [], 26⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 239306770 603979776 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 52036 (mod 131072): B = 239786002 (mod 603979776), clock 26, endpoint 5696660 + 14348907 z. -/
def route143 : Chain :=
  ⟨⟨239786002, 603979776⟩, 26, [], 26⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 239786002 603979776 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 52653 (mod 131072): B = 242629138 (mod 603979776), clock 26, endpoint 5764205 + 14348907 z. -/
def route144 : Chain :=
  ⟨⟨242629138, 603979776⟩, 26, [], 26⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 242629138 603979776 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 53259 (mod 131072): B = 245421586 (mod 603979776), clock 26, endpoint 17491637 + 43046721 z. -/
def route145 : Chain :=
  ⟨⟨245421586, 603979776⟩, 26, [], 26⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 245421586 603979776 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 53711 (mod 131072): B = 247504402 (mod 603979776), clock 26, endpoint 17640083 + 43046721 z. -/
def route146 : Chain :=
  ⟨⟨247504402, 603979776⟩, 26, [], 26⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 247504402 603979776 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 53935 (mod 131072): B = 248536594 (mod 603979776), clock 26, endpoint 17713649 + 43046721 z. -/
def route147 : Chain :=
  ⟨⟨248536594, 603979776⟩, 26, [], 26⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 248536594 603979776 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 54351 (mod 131072): B = 250453522 (mod 603979776), clock 26, endpoint 5950091 + 14348907 z. -/
def route148 : Chain :=
  ⟨⟨250453522, 603979776⟩, 26, [], 26⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250453522 603979776 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 54389 (mod 131072): B = 250628626 (mod 603979776), clock 26, endpoint 17862752 + 43046721 z. -/
def route149 : Chain :=
  ⟨⟨250628626, 603979776⟩, 26, [], 26⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250628626 603979776 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 55175 (mod 131072): B = 254250514 (mod 603979776), clock 26, endpoint 163088012 + 387420489 z. -/
def route150 : Chain :=
  ⟨⟨254250514, 603979776⟩, 26, [], 26⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 254250514 603979776 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 55979 (mod 131072): B = 257955346 (mod 603979776), clock 26, endpoint 18384941 + 43046721 z. -/
def route151 : Chain :=
  ⟨⟨257955346, 603979776⟩, 26, [], 26⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 257955346 603979776 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 56657 (mod 131072): B = 261079570 (mod 603979776), clock 26, endpoint 18607610 + 43046721 z. -/
def route152 : Chain :=
  ⟨⟨261079570, 603979776⟩, 26, [], 26⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 261079570 603979776 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 56991 (mod 131072): B = 262618642 (mod 603979776), clock 26, endpoint 18717302 + 43046721 z. -/
def route153 : Chain :=
  ⟨⟨262618642, 603979776⟩, 26, [], 26⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 262618642 603979776 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 57631 (mod 131072): B = 265567762 (mod 603979776), clock 26, endpoint 6309164 + 14348907 z. -/
def route154 : Chain :=
  ⟨⟨265567762, 603979776⟩, 26, [], 26⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 265567762 603979776 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 58199 (mod 131072): B = 268185106 (mod 603979776), clock 26, endpoint 6371345 + 14348907 z. -/
def route155 : Chain :=
  ⟨⟨268185106, 603979776⟩, 26, [], 26⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 268185106 603979776 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 58292 (mod 131072): B = 268613650 (mod 603979776), clock 26, endpoint 19144577 + 43046721 z. -/
def route156 : Chain :=
  ⟨⟨268613650, 603979776⟩, 26, [], 26⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 268613650 603979776 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 58651 (mod 131072): B = 270267922 (mod 603979776), clock 26, endpoint 6420827 + 14348907 z. -/
def route157 : Chain :=
  ⟨⟨270267922, 603979776⟩, 26, [], 26⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 270267922 603979776 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 58743 (mod 131072): B = 270691858 (mod 603979776), clock 26, endpoint 57878084 + 129140163 z. -/
def route158 : Chain :=
  ⟨⟨270691858, 603979776⟩, 26, [], 26⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 270691858 603979776 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 58799 (mod 131072): B = 270949906 (mod 603979776), clock 26, endpoint 19311086 + 43046721 z. -/
def route159 : Chain :=
  ⟨⟨270949906, 603979776⟩, 26, [], 26⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 270949906 603979776 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 58987 (mod 131072): B = 271816210 (mod 603979776), clock 26, endpoint 6457610 + 14348907 z. -/
def route160 : Chain :=
  ⟨⟨271816210, 603979776⟩, 26, [], 26⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 271816210 603979776 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 59115 (mod 131072): B = 272406034 (mod 603979776), clock 26, endpoint 6471623 + 14348907 z. -/
def route161 : Chain :=
  ⟨⟨272406034, 603979776⟩, 26, [], 26⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 272406034 603979776 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 59329 (mod 131072): B = 273392146 (mod 603979776), clock 26, endpoint 6495050 + 14348907 z. -/
def route162 : Chain :=
  ⟨⟨273392146, 603979776⟩, 26, [], 26⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 273392146 603979776 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 59819 (mod 131072): B = 275650066 (mod 603979776), clock 26, endpoint 19646075 + 43046721 z. -/
def route163 : Chain :=
  ⟨⟨275650066, 603979776⟩, 26, [], 26⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 275650066 603979776 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 61572 (mod 131072): B = 283727890 (mod 603979776), clock 26, endpoint 20221796 + 43046721 z. -/
def route164 : Chain :=
  ⟨⟨283727890, 603979776⟩, 26, [], 26⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 283727890 603979776 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 61580 (mod 131072): B = 283764754 (mod 603979776), clock 26, endpoint 20224424 + 43046721 z. -/
def route165 : Chain :=
  ⟨⟨283764754, 603979776⟩, 26, [], 26⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 283764754 603979776 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 61705 (mod 131072): B = 284340754 (mod 603979776), clock 26, endpoint 6755159 + 14348907 z. -/
def route166 : Chain :=
  ⟨⟨284340754, 603979776⟩, 26, [], 26⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 284340754 603979776 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 61931 (mod 131072): B = 285382162 (mod 603979776), clock 26, endpoint 6779900 + 14348907 z. -/
def route167 : Chain :=
  ⟨⟨285382162, 603979776⟩, 26, [], 26⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 285382162 603979776 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 62423 (mod 131072): B = 287649298 (mod 603979776), clock 26, endpoint 20501282 + 43046721 z. -/
def route168 : Chain :=
  ⟨⟨287649298, 603979776⟩, 26, [], 26⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 287649298 603979776 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 62927 (mod 131072): B = 289971730 (mod 603979776), clock 26, endpoint 62000417 + 129140163 z. -/
def route169 : Chain :=
  ⟨⟨289971730, 603979776⟩, 26, [], 26⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 289971730 603979776 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 63327 (mod 131072): B = 291814930 (mod 603979776), clock 26, endpoint 20798174 + 43046721 z. -/
def route170 : Chain :=
  ⟨⟨291814930, 603979776⟩, 26, [], 26⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 291814930 603979776 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 63548 (mod 131072): B = 292833298 (mod 603979776), clock 26, endpoint 62612264 + 129140163 z. -/
def route171 : Chain :=
  ⟨⟨292833298, 603979776⟩, 26, [], 26⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 292833298 603979776 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 63551 (mod 131072): B = 292847122 (mod 603979776), clock 26, endpoint 20871740 + 43046721 z. -/
def route172 : Chain :=
  ⟨⟨292847122, 603979776⟩, 26, [], 26⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 292847122 603979776 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 63605 (mod 131072): B = 293095954 (mod 603979776), clock 26, endpoint 62668424 + 129140163 z. -/
def route173 : Chain :=
  ⟨⟨293095954, 603979776⟩, 26, [], 26⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 293095954 603979776 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 63849 (mod 131072): B = 294220306 (mod 603979776), clock 26, endpoint 6989870 + 14348907 z. -/
def route174 : Chain :=
  ⟨⟨294220306, 603979776⟩, 26, [], 26⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 294220306 603979776 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 64735 (mod 131072): B = 298302994 (mod 603979776), clock 26, endpoint 63781769 + 129140163 z. -/
def route175 : Chain :=
  ⟨⟨298302994, 603979776⟩, 26, [], 26⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 298302994 603979776 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 64907 (mod 131072): B = 299095570 (mod 603979776), clock 26, endpoint 21317078 + 43046721 z. -/
def route176 : Chain :=
  ⟨⟨299095570, 603979776⟩, 26, [], 26⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 299095570 603979776 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 65076 (mod 131072): B = 299874322 (mod 603979776), clock 26, endpoint 21372581 + 43046721 z. -/
def route177 : Chain :=
  ⟨⟨299874322, 603979776⟩, 26, [], 26⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 299874322 603979776 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 65152 (mod 131072): B = 300224530 (mod 603979776), clock 26, endpoint 2377505 + 4782969 z. -/
def route178 : Chain :=
  ⟨⟨300224530, 603979776⟩, 26, [], 26⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 300224530 603979776 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 65340 (mod 131072): B = 301090834 (mod 603979776), clock 26, endpoint 21459284 + 43046721 z. -/
def route179 : Chain :=
  ⟨⟨301090834, 603979776⟩, 26, [], 26⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 301090834 603979776 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 66207 (mod 131072): B = 305085970 (mod 603979776), clock 26, endpoint 65232074 + 129140163 z. -/
def route180 : Chain :=
  ⟨⟨305085970, 603979776⟩, 26, [], 26⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 305085970 603979776 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 66225 (mod 131072): B = 305168914 (mod 603979776), clock 26, endpoint 7249979 + 14348907 z. -/
def route181 : Chain :=
  ⟨⟨305168914, 603979776⟩, 26, [], 26⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 305168914 603979776 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 66543 (mod 131072): B = 306634258 (mod 603979776), clock 26, endpoint 65563121 + 129140163 z. -/
def route182 : Chain :=
  ⟨⟨306634258, 603979776⟩, 26, [], 26⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 306634258 603979776 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 67407 (mod 131072): B = 310615570 (mod 603979776), clock 26, endpoint 22138130 + 43046721 z. -/
def route183 : Chain :=
  ⟨⟨310615570, 603979776⟩, 26, [], 26⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 310615570 603979776 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 67508 (mod 131072): B = 311080978 (mod 603979776), clock 26, endpoint 66513899 + 129140163 z. -/
def route184 : Chain :=
  ⟨⟨311080978, 603979776⟩, 26, [], 26⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 311080978 603979776 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 67908 (mod 131072): B = 312924178 (mod 603979776), clock 26, endpoint 22302668 + 43046721 z. -/
def route185 : Chain :=
  ⟨⟨312924178, 603979776⟩, 26, [], 26⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 312924178 603979776 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 67997 (mod 131072): B = 313334290 (mod 603979776), clock 26, endpoint 22331897 + 43046721 z. -/
def route186 : Chain :=
  ⟨⟨313334290, 603979776⟩, 26, [], 26⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 313334290 603979776 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 68039 (mod 131072): B = 313527826 (mod 603979776), clock 26, endpoint 7448564 + 14348907 z. -/
def route187 : Chain :=
  ⟨⟨313527826, 603979776⟩, 26, [], 26⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 313527826 603979776 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 68239 (mod 131072): B = 314449426 (mod 603979776), clock 26, endpoint 67234124 + 129140163 z. -/
def route188 : Chain :=
  ⟨⟨314449426, 603979776⟩, 26, [], 26⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 314449426 603979776 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 68356 (mod 131072): B = 314988562 (mod 603979776), clock 26, endpoint 22449800 + 43046721 z. -/
def route189 : Chain :=
  ⟨⟨314988562, 603979776⟩, 26, [], 26⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 314988562 603979776 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 68412 (mod 131072): B = 315246610 (mod 603979776), clock 26, endpoint 67404575 + 129140163 z. -/
def route190 : Chain :=
  ⟨⟨315246610, 603979776⟩, 26, [], 26⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 315246610 603979776 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 69543 (mod 131072): B = 320458258 (mod 603979776), clock 26, endpoint 22839635 + 43046721 z. -/
def route191 : Chain :=
  ⟨⟨320458258, 603979776⟩, 26, [], 26⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 320458258 603979776 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 70119 (mod 131072): B = 323112466 (mod 603979776), clock 26, endpoint 23028806 + 43046721 z. -/
def route192 : Chain :=
  ⟨⟨323112466, 603979776⟩, 26, [], 26⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 323112466 603979776 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 70687 (mod 131072): B = 325729810 (mod 603979776), clock 26, endpoint 23215349 + 43046721 z. -/
def route193 : Chain :=
  ⟨⟨325729810, 603979776⟩, 26, [], 26⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 325729810 603979776 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 70788 (mod 131072): B = 326195218 (mod 603979776), clock 26, endpoint 69745556 + 129140163 z. -/
def route194 : Chain :=
  ⟨⟨326195218, 603979776⟩, 26, [], 26⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 326195218 603979776 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 71069 (mod 131072): B = 327490066 (mod 603979776), clock 26, endpoint 70022414 + 129140163 z. -/
def route195 : Chain :=
  ⟨⟨327490066, 603979776⟩, 26, [], 26⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 327490066 603979776 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 71819 (mod 131072): B = 330946066 (mod 603979776), clock 26, endpoint 70761359 + 129140163 z. -/
def route196 : Chain :=
  ⟨⟨330946066, 603979776⟩, 26, [], 26⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 330946066 603979776 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 72721 (mod 131072): B = 335102482 (mod 603979776), clock 26, endpoint 23883356 + 43046721 z. -/
def route197 : Chain :=
  ⟨⟨335102482, 603979776⟩, 26, [], 26⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 335102482 603979776 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 72767 (mod 131072): B = 335314450 (mod 603979776), clock 26, endpoint 71695388 + 129140163 z. -/
def route198 : Chain :=
  ⟨⟨335314450, 603979776⟩, 26, [], 26⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 335314450 603979776 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 72785 (mod 131072): B = 335397394 (mod 603979776), clock 26, endpoint 7968125 + 14348907 z. -/
def route199 : Chain :=
  ⟨⟨335397394, 603979776⟩, 26, [], 26⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 335397394 603979776 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 73123 (mod 131072): B = 336954898 (mod 603979776), clock 26, endpoint 2668376 + 4782969 z. -/
def route200 : Chain :=
  ⟨⟨336954898, 603979776⟩, 26, [], 26⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 336954898 603979776 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 73167 (mod 131072): B = 337157650 (mod 603979776), clock 26, endpoint 24029831 + 43046721 z. -/
def route201 : Chain :=
  ⟨⟨337157650, 603979776⟩, 26, [], 26⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 337157650 603979776 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 73335 (mod 131072): B = 337931794 (mod 603979776), clock 26, endpoint 72255017 + 129140163 z. -/
def route202 : Chain :=
  ⟨⟨337931794, 603979776⟩, 26, [], 26⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 337931794 603979776 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 73361 (mod 131072): B = 338051602 (mod 603979776), clock 26, endpoint 2677061 + 4782969 z. -/
def route203 : Chain :=
  ⟨⟨338051602, 603979776⟩, 26, [], 26⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 338051602 603979776 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 73393 (mod 131072): B = 338199058 (mod 603979776), clock 26, endpoint 24104054 + 43046721 z. -/
def route204 : Chain :=
  ⟨⟨338199058, 603979776⟩, 26, [], 26⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 338199058 603979776 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 73481 (mod 131072): B = 338604562 (mod 603979776), clock 26, endpoint 8044319 + 14348907 z. -/
def route205 : Chain :=
  ⟨⟨338604562, 603979776⟩, 26, [], 26⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 338604562 603979776 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 73845 (mod 131072): B = 340281874 (mod 603979776), clock 26, endpoint 24252500 + 43046721 z. -/
def route206 : Chain :=
  ⟨⟨340281874, 603979776⟩, 26, [], 26⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 340281874 603979776 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 73915 (mod 131072): B = 340604434 (mod 603979776), clock 26, endpoint 8091830 + 14348907 z. -/
def route207 : Chain :=
  ⟨⟨340604434, 603979776⟩, 26, [], 26⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 340604434 603979776 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 74119 (mod 131072): B = 341544466 (mod 603979776), clock 26, endpoint 73027460 + 129140163 z. -/
def route208 : Chain :=
  ⟨⟨341544466, 603979776⟩, 26, [], 26⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 341544466 603979776 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 75051 (mod 131072): B = 345839122 (mod 603979776), clock 26, endpoint 8216192 + 14348907 z. -/
def route209 : Chain :=
  ⟨⟨345839122, 603979776⟩, 26, [], 26⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 345839122 603979776 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 75204 (mod 131072): B = 346544146 (mod 603979776), clock 26, endpoint 74096471 + 129140163 z. -/
def route210 : Chain :=
  ⟨⟨346544146, 603979776⟩, 26, [], 26⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 346544146 603979776 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 75287 (mod 131072): B = 346926610 (mod 603979776), clock 26, endpoint 74178245 + 129140163 z. -/
def route211 : Chain :=
  ⟨⟨346926610, 603979776⟩, 26, [], 26⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 346926610 603979776 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 76103 (mod 131072): B = 350686738 (mod 603979776), clock 26, endpoint 24994073 + 43046721 z. -/
def route212 : Chain :=
  ⟨⟨350686738, 603979776⟩, 26, [], 26⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 350686738 603979776 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 76407 (mod 131072): B = 352087570 (mod 603979776), clock 26, endpoint 8364638 + 14348907 z. -/
def route213 : Chain :=
  ⟨⟨352087570, 603979776⟩, 26, [], 26⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 352087570 603979776 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 76447 (mod 131072): B = 352271890 (mod 603979776), clock 26, endpoint 25107050 + 43046721 z. -/
def route214 : Chain :=
  ⟨⟨352271890, 603979776⟩, 26, [], 26⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 352271890 603979776 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 77024 (mod 131072): B = 354930706 (mod 603979776), clock 26, endpoint 8432183 + 14348907 z. -/
def route215 : Chain :=
  ⟨⟨354930706, 603979776⟩, 26, [], 26⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 354930706 603979776 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 77399 (mod 131072): B = 356658706 (mod 603979776), clock 26, endpoint 76259117 + 129140163 z. -/
def route216 : Chain :=
  ⟨⟨356658706, 603979776⟩, 26, [], 26⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 356658706 603979776 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 77457 (mod 131072): B = 356925970 (mod 603979776), clock 26, endpoint 8479586 + 14348907 z. -/
def route217 : Chain :=
  ⟨⟨356925970, 603979776⟩, 26, [], 26⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 356925970 603979776 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 77685 (mod 131072): B = 357976594 (mod 603979776), clock 26, endpoint 25513634 + 43046721 z. -/
def route218 : Chain :=
  ⟨⟨357976594, 603979776⟩, 26, [], 26⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 357976594 603979776 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 77748 (mod 131072): B = 358266898 (mod 603979776), clock 26, endpoint 25534325 + 43046721 z. -/
def route219 : Chain :=
  ⟨⟨358266898, 603979776⟩, 26, [], 26⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 358266898 603979776 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 77803 (mod 131072): B = 358520338 (mod 603979776), clock 26, endpoint 25552388 + 43046721 z. -/
def route220 : Chain :=
  ⟨⟨358520338, 603979776⟩, 26, [], 26⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 358520338 603979776 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 78276 (mod 131072): B = 360699922 (mod 603979776), clock 26, endpoint 8569244 + 14348907 z. -/
def route221 : Chain :=
  ⟨⟨360699922, 603979776⟩, 26, [], 26⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 360699922 603979776 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 78359 (mod 131072): B = 361082386 (mod 603979776), clock 26, endpoint 231614903 + 387420489 z. -/
def route222 : Chain :=
  ⟨⟨361082386, 603979776⟩, 26, [], 26⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 361082386 603979776 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 78705 (mod 131072): B = 362676754 (mod 603979776), clock 26, endpoint 25848623 + 43046721 z. -/
def route223 : Chain :=
  ⟨⟨362676754, 603979776⟩, 26, [], 26⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 362676754 603979776 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 79327 (mod 131072): B = 365542930 (mod 603979776), clock 26, endpoint 78158702 + 129140163 z. -/
def route224 : Chain :=
  ⟨⟨365542930, 603979776⟩, 26, [], 26⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 365542930 603979776 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 79435 (mod 131072): B = 366040594 (mod 603979776), clock 26, endpoint 78265109 + 129140163 z. -/
def route225 : Chain :=
  ⟨⟨366040594, 603979776⟩, 26, [], 26⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 366040594 603979776 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 79953 (mod 131072): B = 368427538 (mod 603979776), clock 26, endpoint 26258492 + 43046721 z. -/
def route226 : Chain :=
  ⟨⟨368427538, 603979776⟩, 26, [], 26⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 368427538 603979776 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 80567 (mod 131072): B = 371256850 (mod 603979776), clock 26, endpoint 79380425 + 129140163 z. -/
def route227 : Chain :=
  ⟨⟨371256850, 603979776⟩, 26, [], 26⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 371256850 603979776 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 81028 (mod 131072): B = 373381138 (mod 603979776), clock 26, endpoint 26611544 + 43046721 z. -/
def route228 : Chain :=
  ⟨⟨373381138, 603979776⟩, 26, [], 26⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 373381138 603979776 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 81083 (mod 131072): B = 373634578 (mod 603979776), clock 26, endpoint 26629607 + 43046721 z. -/
def route229 : Chain :=
  ⟨⟨373634578, 603979776⟩, 26, [], 26⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 373634578 603979776 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 81191 (mod 131072): B = 374132242 (mod 603979776), clock 26, endpoint 26665076 + 43046721 z. -/
def route230 : Chain :=
  ⟨⟨374132242, 603979776⟩, 26, [], 26⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 374132242 603979776 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 81364 (mod 131072): B = 374929426 (mod 603979776), clock 26, endpoint 26721893 + 43046721 z. -/
def route231 : Chain :=
  ⟨⟨374929426, 603979776⟩, 26, [], 26⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 374929426 603979776 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 82399 (mod 131072): B = 379698706 (mod 603979776), clock 26, endpoint 9020603 + 14348907 z. -/
def route232 : Chain :=
  ⟨⟨379698706, 603979776⟩, 26, [], 26⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 379698706 603979776 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 82561 (mod 131072): B = 380445202 (mod 603979776), clock 26, endpoint 27115013 + 43046721 z. -/
def route233 : Chain :=
  ⟨⟨380445202, 603979776⟩, 26, [], 26⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 380445202 603979776 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 83007 (mod 131072): B = 382500370 (mod 603979776), clock 26, endpoint 27261488 + 43046721 z. -/
def route234 : Chain :=
  ⟨⟨382500370, 603979776⟩, 26, [], 26⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 382500370 603979776 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 83111 (mod 131072): B = 382979602 (mod 603979776), clock 26, endpoint 245660789 + 387420489 z. -/
def route235 : Chain :=
  ⟨⟨382979602, 603979776⟩, 26, [], 26⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 382979602 603979776 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 83132 (mod 131072): B = 383076370 (mod 603979776), clock 26, endpoint 9100847 + 14348907 z. -/
def route236 : Chain :=
  ⟨⟨383076370, 603979776⟩, 26, [], 26⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 383076370 603979776 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 83575 (mod 131072): B = 385117714 (mod 603979776), clock 26, endpoint 27448031 + 43046721 z. -/
def route237 : Chain :=
  ⟨⟨385117714, 603979776⟩, 26, [], 26⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 385117714 603979776 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 84433 (mod 131072): B = 389071378 (mod 603979776), clock 26, endpoint 9243272 + 14348907 z. -/
def route238 : Chain :=
  ⟨⟨389071378, 603979776⟩, 26, [], 26⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 389071378 603979776 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 85841 (mod 131072): B = 395559442 (mod 603979776), clock 26, endpoint 28192232 + 43046721 z. -/
def route239 : Chain :=
  ⟨⟨395559442, 603979776⟩, 26, [], 26⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 395559442 603979776 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 87127 (mod 131072): B = 401485330 (mod 603979776), clock 26, endpoint 85843739 + 129140163 z. -/
def route240 : Chain :=
  ⟨⟨401485330, 603979776⟩, 26, [], 26⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 401485330 603979776 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 87221 (mod 131072): B = 401918482 (mod 603979776), clock 26, endpoint 28645451 + 43046721 z. -/
def route241 : Chain :=
  ⟨⟨401918482, 603979776⟩, 26, [], 26⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 401918482 603979776 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 87415 (mod 131072): B = 402812434 (mod 603979776), clock 26, endpoint 28709165 + 43046721 z. -/
def route242 : Chain :=
  ⟨⟨402812434, 603979776⟩, 26, [], 26⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 402812434 603979776 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 88260 (mod 131072): B = 406706194 (mod 603979776), clock 26, endpoint 260880122 + 387420489 z. -/
def route243 : Chain :=
  ⟨⟨406706194, 603979776⟩, 26, [], 26⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 406706194 603979776 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 88959 (mod 131072): B = 409927186 (mod 603979776), clock 26, endpoint 9738749 + 14348907 z. -/
def route244 : Chain :=
  ⟨⟨409927186, 603979776⟩, 26, [], 26⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 409927186 603979776 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 88999 (mod 131072): B = 410111506 (mod 603979776), clock 26, endpoint 29229383 + 43046721 z. -/
def route245 : Chain :=
  ⟨⟨410111506, 603979776⟩, 26, [], 26⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 410111506 603979776 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 89295 (mod 131072): B = 411475474 (mod 603979776), clock 26, endpoint 9775532 + 14348907 z. -/
def route246 : Chain :=
  ⟨⟨411475474, 603979776⟩, 26, [], 26⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 411475474 603979776 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 89423 (mod 131072): B = 412065298 (mod 603979776), clock 26, endpoint 9789545 + 14348907 z. -/
def route247 : Chain :=
  ⟨⟨412065298, 603979776⟩, 26, [], 26⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 412065298 603979776 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 89447 (mod 131072): B = 412175890 (mod 603979776), clock 26, endpoint 29376515 + 43046721 z. -/
def route248 : Chain :=
  ⟨⟨412175890, 603979776⟩, 26, [], 26⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 412175890 603979776 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 89567 (mod 131072): B = 412728850 (mod 603979776), clock 26, endpoint 29415926 + 43046721 z. -/
def route249 : Chain :=
  ⟨⟨412728850, 603979776⟩, 26, [], 26⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 412728850 603979776 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 90300 (mod 131072): B = 416106514 (mod 603979776), clock 26, endpoint 29656658 + 43046721 z. -/
def route250 : Chain :=
  ⟨⟨416106514, 603979776⟩, 26, [], 26⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 416106514 603979776 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 90532 (mod 131072): B = 417175570 (mod 603979776), clock 26, endpoint 29732852 + 43046721 z. -/
def route251 : Chain :=
  ⟨⟨417175570, 603979776⟩, 26, [], 26⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 417175570 603979776 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 90596 (mod 131072): B = 417470482 (mod 603979776), clock 26, endpoint 9917957 + 14348907 z. -/
def route252 : Chain :=
  ⟨⟨417470482, 603979776⟩, 26, [], 26⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 417470482 603979776 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 90769 (mod 131072): B = 418267666 (mod 603979776), clock 26, endpoint 3312299 + 4782969 z. -/
def route253 : Chain :=
  ⟨⟨418267666, 603979776⟩, 26, [], 26⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 418267666 603979776 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 90779 (mod 131072): B = 418313746 (mod 603979776), clock 26, endpoint 9937991 + 14348907 z. -/
def route254 : Chain :=
  ⟨⟨418313746, 603979776⟩, 26, [], 26⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 418313746 603979776 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 90934 (mod 131072): B = 419027986 (mod 603979776), clock 26, endpoint 3318320 + 4782969 z. -/
def route255 : Chain :=
  ⟨⟨419027986, 603979776⟩, 26, [], 26⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 419027986 603979776 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 91293 (mod 131072): B = 420682258 (mod 603979776), clock 26, endpoint 29982779 + 43046721 z. -/
def route256 : Chain :=
  ⟨⟨420682258, 603979776⟩, 26, [], 26⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 420682258 603979776 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 92239 (mod 131072): B = 425041426 (mod 603979776), clock 26, endpoint 10097822 + 14348907 z. -/
def route257 : Chain :=
  ⟨⟨425041426, 603979776⟩, 26, [], 26⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 425041426 603979776 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 92575 (mod 131072): B = 426589714 (mod 603979776), clock 26, endpoint 10134605 + 14348907 z. -/
def route258 : Chain :=
  ⟨⟨426589714, 603979776⟩, 26, [], 26⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 426589714 603979776 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 92703 (mod 131072): B = 427179538 (mod 603979776), clock 26, endpoint 10148618 + 14348907 z. -/
def route259 : Chain :=
  ⟨⟨427179538, 603979776⟩, 26, [], 26⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 427179538 603979776 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 93236 (mod 131072): B = 429635602 (mod 603979776), clock 26, endpoint 30620900 + 43046721 z. -/
def route260 : Chain :=
  ⟨⟨429635602, 603979776⟩, 26, [], 26⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 429635602 603979776 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 93407 (mod 131072): B = 430423570 (mod 603979776), clock 26, endpoint 30677060 + 43046721 z. -/
def route261 : Chain :=
  ⟨⟨430423570, 603979776⟩, 26, [], 26⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 430423570 603979776 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 93876 (mod 131072): B = 432584722 (mod 603979776), clock 26, endpoint 10277030 + 14348907 z. -/
def route262 : Chain :=
  ⟨⟨432584722, 603979776⟩, 26, [], 26⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 432584722 603979776 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 93959 (mod 131072): B = 432967186 (mod 603979776), clock 26, endpoint 92575043 + 129140163 z. -/
def route263 : Chain :=
  ⟨⟨432967186, 603979776⟩, 26, [], 26⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 432967186 603979776 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 94459 (mod 131072): B = 435271186 (mod 603979776), clock 26, endpoint 31022558 + 43046721 z. -/
def route264 : Chain :=
  ⟨⟨435271186, 603979776⟩, 26, [], 26⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 435271186 603979776 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 95215 (mod 131072): B = 438754834 (mod 603979776), clock 26, endpoint 31270844 + 43046721 z. -/
def route265 : Chain :=
  ⟨⟨438754834, 603979776⟩, 26, [], 26⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 438754834 603979776 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 95360 (mod 131072): B = 439422994 (mod 603979776), clock 26, endpoint 10439489 + 14348907 z. -/
def route266 : Chain :=
  ⟨⟨439422994, 603979776⟩, 26, [], 26⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 439422994 603979776 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 95519 (mod 131072): B = 440155666 (mod 603979776), clock 26, endpoint 10456895 + 14348907 z. -/
def route267 : Chain :=
  ⟨⟨440155666, 603979776⟩, 26, [], 26⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 440155666 603979776 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 96516 (mod 131072): B = 444749842 (mod 603979776), clock 26, endpoint 31698119 + 43046721 z. -/
def route268 : Chain :=
  ⟨⟨444749842, 603979776⟩, 26, [], 26⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 444749842 603979776 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 97092 (mod 131072): B = 447404050 (mod 603979776), clock 26, endpoint 31887290 + 43046721 z. -/
def route269 : Chain :=
  ⟨⟨447404050, 603979776⟩, 26, [], 26⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 447404050 603979776 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 97156 (mod 131072): B = 447698962 (mod 603979776), clock 26, endpoint 10636103 + 14348907 z. -/
def route270 : Chain :=
  ⟨⟨447698962, 603979776⟩, 26, [], 26⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 447698962 603979776 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 97553 (mod 131072): B = 449528338 (mod 603979776), clock 26, endpoint 10679564 + 14348907 z. -/
def route271 : Chain :=
  ⟨⟨449528338, 603979776⟩, 26, [], 26⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 449528338 603979776 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 97764 (mod 131072): B = 450500626 (mod 603979776), clock 26, endpoint 32107988 + 43046721 z. -/
def route272 : Chain :=
  ⟨⟨450500626, 603979776⟩, 26, [], 26⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 450500626 603979776 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 98347 (mod 131072): B = 453187090 (mod 603979776), clock 26, endpoint 10766486 + 14348907 z. -/
def route273 : Chain :=
  ⟨⟨453187090, 603979776⟩, 26, [], 26⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 453187090 603979776 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 99135 (mod 131072): B = 456818194 (mod 603979776), clock 26, endpoint 10852751 + 14348907 z. -/
def route274 : Chain :=
  ⟨⟨456818194, 603979776⟩, 26, [], 26⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 456818194 603979776 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 99851 (mod 131072): B = 460117522 (mod 603979776), clock 26, endpoint 32793401 + 43046721 z. -/
def route275 : Chain :=
  ⟨⟨460117522, 603979776⟩, 26, [], 26⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 460117522 603979776 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 100647 (mod 131072): B = 463785490 (mod 603979776), clock 26, endpoint 33054824 + 43046721 z. -/
def route276 : Chain :=
  ⟨⟨463785490, 603979776⟩, 26, [], 26⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 463785490 603979776 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 100674 (mod 131072): B = 463909906 (mod 603979776), clock 26, endpoint 11021231 + 14348907 z. -/
def route277 : Chain :=
  ⟨⟨463909906, 603979776⟩, 26, [], 26⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 463909906 603979776 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 101756 (mod 131072): B = 468895762 (mod 603979776), clock 26, endpoint 33419042 + 43046721 z. -/
def route278 : Chain :=
  ⟨⟨468895762, 603979776⟩, 26, [], 26⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 468895762 603979776 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 102127 (mod 131072): B = 470605330 (mod 603979776), clock 26, endpoint 100622657 + 129140163 z. -/
def route279 : Chain :=
  ⟨⟨470605330, 603979776⟩, 26, [], 26⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 470605330 603979776 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 102130 (mod 131072): B = 470619154 (mod 603979776), clock 26, endpoint 3726875 + 4782969 z. -/
def route280 : Chain :=
  ⟨⟨470619154, 603979776⟩, 26, [], 26⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 470619154 603979776 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 102983 (mod 131072): B = 474549778 (mod 603979776), clock 26, endpoint 11274005 + 14348907 z. -/
def route281 : Chain :=
  ⟨⟨474549778, 603979776⟩, 26, [], 26⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 474549778 603979776 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 103111 (mod 131072): B = 475139602 (mod 603979776), clock 26, endpoint 11288018 + 14348907 z. -/
def route282 : Chain :=
  ⟨⟨475139602, 603979776⟩, 26, [], 26⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 475139602 603979776 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 103313 (mod 131072): B = 476070418 (mod 603979776), clock 26, endpoint 101791181 + 129140163 z. -/
def route283 : Chain :=
  ⟨⟨476070418, 603979776⟩, 26, [], 26⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 476070418 603979776 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 104385 (mod 131072): B = 481010194 (mod 603979776), clock 26, endpoint 34282460 + 43046721 z. -/
def route284 : Chain :=
  ⟨⟨481010194, 603979776⟩, 26, [], 26⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 481010194 603979776 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 104468 (mod 131072): B = 481392658 (mod 603979776), clock 26, endpoint 34309718 + 43046721 z. -/
def route285 : Chain :=
  ⟨⟨481392658, 603979776⟩, 26, [], 26⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 481392658 603979776 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 104577 (mod 131072): B = 481894930 (mod 603979776), clock 26, endpoint 11448506 + 14348907 z. -/
def route286 : Chain :=
  ⟨⟨481894930, 603979776⟩, 26, [], 26⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 481894930 603979776 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 106263 (mod 131072): B = 489664018 (mod 603979776), clock 26, endpoint 11633078 + 14348907 z. -/
def route287 : Chain :=
  ⟨⟨489664018, 603979776⟩, 26, [], 26⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 489664018 603979776 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 106353 (mod 131072): B = 490078738 (mod 603979776), clock 26, endpoint 104786372 + 129140163 z. -/
def route288 : Chain :=
  ⟨⟨490078738, 603979776⟩, 26, [], 26⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 490078738 603979776 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 106411 (mod 131072): B = 490346002 (mod 603979776), clock 26, endpoint 34947839 + 43046721 z. -/
def route289 : Chain :=
  ⟨⟨490346002, 603979776⟩, 26, [], 26⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 490346002 603979776 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 106428 (mod 131072): B = 490424338 (mod 603979776), clock 26, endpoint 11651141 + 14348907 z. -/
def route290 : Chain :=
  ⟨⟨490424338, 603979776⟩, 26, [], 26⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 490424338 603979776 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 106580 (mod 131072): B = 491124754 (mod 603979776), clock 26, endpoint 35003342 + 43046721 z. -/
def route291 : Chain :=
  ⟨⟨491124754, 603979776⟩, 26, [], 26⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 491124754 603979776 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 106987 (mod 131072): B = 493000210 (mod 603979776), clock 26, endpoint 35137010 + 43046721 z. -/
def route292 : Chain :=
  ⟨⟨493000210, 603979776⟩, 26, [], 26⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 493000210 603979776 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 107393 (mod 131072): B = 494871058 (mod 603979776), clock 26, endpoint 11756783 + 14348907 z. -/
def route293 : Chain :=
  ⟨⟨494871058, 603979776⟩, 26, [], 26⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 494871058 603979776 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 108111 (mod 131072): B = 498179602 (mod 603979776), clock 26, endpoint 35506154 + 43046721 z. -/
def route294 : Chain :=
  ⟨⟨498179602, 603979776⟩, 26, [], 26⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 498179602 603979776 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 108145 (mod 131072): B = 498336274 (mod 603979776), clock 26, endpoint 35517320 + 43046721 z. -/
def route295 : Chain :=
  ⟨⟨498336274, 603979776⟩, 26, [], 26⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 498336274 603979776 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 108559 (mod 131072): B = 500243986 (mod 603979776), clock 26, endpoint 35653286 + 43046721 z. -/
def route296 : Chain :=
  ⟨⟨500243986, 603979776⟩, 26, [], 26⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 500243986 603979776 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 108639 (mod 131072): B = 500612626 (mod 603979776), clock 26, endpoint 11893187 + 14348907 z. -/
def route297 : Chain :=
  ⟨⟨500612626, 603979776⟩, 26, [], 26⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 500612626 603979776 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 108687 (mod 131072): B = 500833810 (mod 603979776), clock 26, endpoint 107085971 + 129140163 z. -/
def route298 : Chain :=
  ⟨⟨500833810, 603979776⟩, 26, [], 26⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 500833810 603979776 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 109355 (mod 131072): B = 503911954 (mod 603979776), clock 26, endpoint 35914709 + 43046721 z. -/
def route299 : Chain :=
  ⟨⟨503911954, 603979776⟩, 26, [], 26⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 503911954 603979776 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 109636 (mod 131072): B = 505206802 (mod 603979776), clock 26, endpoint 36006995 + 43046721 z. -/
def route300 : Chain :=
  ⟨⟨505206802, 603979776⟩, 26, [], 26⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 505206802 603979776 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 109824 (mod 131072): B = 506073106 (mod 603979776), clock 26, endpoint 12022913 + 14348907 z. -/
def route301 : Chain :=
  ⟨⟨506073106, 603979776⟩, 26, [], 26⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 506073106 603979776 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 109891 (mod 131072): B = 506381842 (mod 603979776), clock 26, endpoint 12030248 + 14348907 z. -/
def route302 : Chain :=
  ⟨⟨506381842, 603979776⟩, 26, [], 26⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 506381842 603979776 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 110783 (mod 131072): B = 510492178 (mod 603979776), clock 26, endpoint 12127898 + 14348907 z. -/
def route303 : Chain :=
  ⟨⟨510492178, 603979776⟩, 26, [], 26⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 510492178 603979776 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 111217 (mod 131072): B = 512492050 (mod 603979776), clock 26, endpoint 109578683 + 129140163 z. -/
def route304 : Chain :=
  ⟨⟨512492050, 603979776⟩, 26, [], 26⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 512492050 603979776 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 111347 (mod 131072): B = 513091090 (mod 603979776), clock 26, endpoint 4063214 + 4782969 z. -/
def route305 : Chain :=
  ⟨⟨513091090, 603979776⟩, 26, [], 26⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 513091090 603979776 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 111391 (mod 131072): B = 513293842 (mod 603979776), clock 26, endpoint 36583373 + 43046721 z. -/
def route306 : Chain :=
  ⟨⟨513293842, 603979776⟩, 26, [], 26⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 513293842 603979776 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 113927 (mod 131072): B = 524979730 (mod 603979776), clock 26, endpoint 112248740 + 129140163 z. -/
def route307 : Chain :=
  ⟨⟨524979730, 603979776⟩, 26, [], 26⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 524979730 603979776 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 114567 (mod 131072): B = 527928850 (mod 603979776), clock 26, endpoint 112879307 + 129140163 z. -/
def route308 : Chain :=
  ⟨⟨527928850, 603979776⟩, 26, [], 26⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 527928850 603979776 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 114775 (mod 131072): B = 528887314 (mod 603979776), clock 26, endpoint 339252725 + 387420489 z. -/
def route309 : Chain :=
  ⟨⟨528887314, 603979776⟩, 26, [], 26⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 528887314 603979776 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 115364 (mod 131072): B = 531601426 (mod 603979776), clock 26, endpoint 12629396 + 14348907 z. -/
def route310 : Chain :=
  ⟨⟨531601426, 603979776⟩, 26, [], 26⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 531601426 603979776 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 115516 (mod 131072): B = 532301842 (mod 603979776), clock 26, endpoint 37938107 + 43046721 z. -/
def route311 : Chain :=
  ⟨⟨532301842, 603979776⟩, 26, [], 26⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 532301842 603979776 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 115799 (mod 131072): B = 533605906 (mod 603979776), clock 26, endpoint 38031050 + 43046721 z. -/
def route312 : Chain :=
  ⟨⟨533605906, 603979776⟩, 26, [], 26⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 533605906 603979776 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 116497 (mod 131072): B = 536822290 (mod 603979776), clock 26, endpoint 38260289 + 43046721 z. -/
def route313 : Chain :=
  ⟨⟨536822290, 603979776⟩, 26, [], 26⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 536822290 603979776 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 117383 (mod 131072): B = 540904978 (mod 603979776), clock 26, endpoint 38551268 + 43046721 z. -/
def route314 : Chain :=
  ⟨⟨540904978, 603979776⟩, 26, [], 26⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 540904978 603979776 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 117951 (mod 131072): B = 543522322 (mod 603979776), clock 26, endpoint 38737811 + 43046721 z. -/
def route315 : Chain :=
  ⟨⟨543522322, 603979776⟩, 26, [], 26⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 543522322 603979776 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 118173 (mod 131072): B = 544545298 (mod 603979776), clock 26, endpoint 38810720 + 43046721 z. -/
def route316 : Chain :=
  ⟨⟨544545298, 603979776⟩, 26, [], 26⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 544545298 603979776 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 118247 (mod 131072): B = 544886290 (mod 603979776), clock 26, endpoint 12945008 + 14348907 z. -/
def route317 : Chain :=
  ⟨⟨544886290, 603979776⟩, 26, [], 26⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 544886290 603979776 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 118791 (mod 131072): B = 547393042 (mod 603979776), clock 26, endpoint 117041051 + 129140163 z. -/
def route318 : Chain :=
  ⟨⟨547393042, 603979776⟩, 26, [], 26⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 547393042 603979776 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 118852 (mod 131072): B = 547674130 (mod 603979776), clock 26, endpoint 117101153 + 129140163 z. -/
def route319 : Chain :=
  ⟨⟨547674130, 603979776⟩, 26, [], 26⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 547674130 603979776 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 119307 (mod 131072): B = 549770770 (mod 603979776), clock 26, endpoint 39183149 + 43046721 z. -/
def route320 : Chain :=
  ⟨⟨549770770, 603979776⟩, 26, [], 26⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 549770770 603979776 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 119755 (mod 131072): B = 551835154 (mod 603979776), clock 26, endpoint 39330281 + 43046721 z. -/
def route321 : Chain :=
  ⟨⟨551835154, 603979776⟩, 26, [], 26⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 551835154 603979776 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 119883 (mod 131072): B = 552424978 (mod 603979776), clock 26, endpoint 118116956 + 129140163 z. -/
def route322 : Chain :=
  ⟨⟨552424978, 603979776⟩, 26, [], 26⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 552424978 603979776 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 119959 (mod 131072): B = 552775186 (mod 603979776), clock 26, endpoint 118191836 + 129140163 z. -/
def route323 : Chain :=
  ⟨⟨552775186, 603979776⟩, 26, [], 26⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 552775186 603979776 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 119979 (mod 131072): B = 552867346 (mod 603979776), clock 26, endpoint 354634625 + 387420489 z. -/
def route324 : Chain :=
  ⟨⟨552867346, 603979776⟩, 26, [], 26⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 552867346 603979776 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 120043 (mod 131072): B = 553162258 (mod 603979776), clock 26, endpoint 118274600 + 129140163 z. -/
def route325 : Chain :=
  ⟨⟨553162258, 603979776⟩, 26, [], 26⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 553162258 603979776 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 120375 (mod 131072): B = 554692114 (mod 603979776), clock 26, endpoint 118601705 + 129140163 z. -/
def route326 : Chain :=
  ⟨⟨554692114, 603979776⟩, 26, [], 26⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 554692114 603979776 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 120564 (mod 131072): B = 555563026 (mod 603979776), clock 26, endpoint 4399553 + 4782969 z. -/
def route327 : Chain :=
  ⟨⟨555563026, 603979776⟩, 26, [], 26⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 555563026 603979776 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 120663 (mod 131072): B = 556019218 (mod 603979776), clock 26, endpoint 39628487 + 43046721 z. -/
def route328 : Chain :=
  ⟨⟨556019218, 603979776⟩, 26, [], 26⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 556019218 603979776 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 120813 (mod 131072): B = 556710418 (mod 603979776), clock 26, endpoint 39677750 + 43046721 z. -/
def route329 : Chain :=
  ⟨⟨556710418, 603979776⟩, 26, [], 26⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 556710418 603979776 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 120884 (mod 131072): B = 557037586 (mod 603979776), clock 26, endpoint 119103203 + 129140163 z. -/
def route330 : Chain :=
  ⟨⟨557037586, 603979776⟩, 26, [], 26⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 557037586 603979776 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 121865 (mod 131072): B = 561558034 (mod 603979776), clock 26, endpoint 4447028 + 4782969 z. -/
def route331 : Chain :=
  ⟨⟨561558034, 603979776⟩, 26, [], 26⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 561558034 603979776 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 122071 (mod 131072): B = 562507282 (mod 603979776), clock 26, endpoint 120272708 + 129140163 z. -/
def route332 : Chain :=
  ⟨⟨562507282, 603979776⟩, 26, [], 26⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 562507282 603979776 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 122183 (mod 131072): B = 563023378 (mod 603979776), clock 26, endpoint 120383057 + 129140163 z. -/
def route333 : Chain :=
  ⟨⟨563023378, 603979776⟩, 26, [], 26⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 563023378 603979776 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 122676 (mod 131072): B = 565295122 (mod 603979776), clock 26, endpoint 40289597 + 43046721 z. -/
def route334 : Chain :=
  ⟨⟨565295122, 603979776⟩, 26, [], 26⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 565295122 603979776 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 123115 (mod 131072): B = 567318034 (mod 603979776), clock 26, endpoint 13477925 + 14348907 z. -/
def route335 : Chain :=
  ⟨⟨567318034, 603979776⟩, 26, [], 26⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 567318034 603979776 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 123143 (mod 131072): B = 567447058 (mod 603979776), clock 26, endpoint 363986723 + 387420489 z. -/
def route336 : Chain :=
  ⟨⟨567447058, 603979776⟩, 26, [], 26⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 567447058 603979776 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 123332 (mod 131072): B = 568317970 (mod 603979776), clock 26, endpoint 40505042 + 43046721 z. -/
def route337 : Chain :=
  ⟨⟨568317970, 603979776⟩, 26, [], 26⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 568317970 603979776 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 124164 (mod 131072): B = 572151826 (mod 603979776), clock 26, endpoint 122334860 + 129140163 z. -/
def route338 : Chain :=
  ⟨⟨572151826, 603979776⟩, 26, [], 26⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 572151826 603979776 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 124636 (mod 131072): B = 574326802 (mod 603979776), clock 26, endpoint 13644434 + 14348907 z. -/
def route339 : Chain :=
  ⟨⟨574326802, 603979776⟩, 26, [], 26⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 574326802 603979776 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 125090 (mod 131072): B = 576418834 (mod 603979776), clock 26, endpoint 4564712 + 4782969 z. -/
def route340 : Chain :=
  ⟨⟨576418834, 603979776⟩, 26, [], 26⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 576418834 603979776 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 125244 (mod 131072): B = 577128466 (mod 603979776), clock 26, endpoint 41132981 + 43046721 z. -/
def route341 : Chain :=
  ⟨⟨577128466, 603979776⟩, 26, [], 26⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 577128466 603979776 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 125351 (mod 131072): B = 577621522 (mod 603979776), clock 26, endpoint 123504365 + 129140163 z. -/
def route342 : Chain :=
  ⟨⟨577621522, 603979776⟩, 26, [], 26⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 577621522 603979776 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 125463 (mod 131072): B = 578137618 (mod 603979776), clock 26, endpoint 123614714 + 129140163 z. -/
def route343 : Chain :=
  ⟨⟨578137618, 603979776⟩, 26, [], 26⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 578137618 603979776 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 125713 (mod 131072): B = 579289618 (mod 603979776), clock 26, endpoint 4587446 + 4782969 z. -/
def route344 : Chain :=
  ⟨⟨579289618, 603979776⟩, 26, [], 26⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 579289618 603979776 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 125867 (mod 131072): B = 579999250 (mod 603979776), clock 26, endpoint 41337587 + 43046721 z. -/
def route345 : Chain :=
  ⟨⟨579999250, 603979776⟩, 26, [], 26⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 579999250 603979776 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 125937 (mod 131072): B = 580321810 (mod 603979776), clock 26, endpoint 13786859 + 14348907 z. -/
def route346 : Chain :=
  ⟨⟨580321810, 603979776⟩, 26, [], 26⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 580321810 603979776 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 125956 (mod 131072): B = 580409362 (mod 603979776), clock 26, endpoint 41366816 + 43046721 z. -/
def route347 : Chain :=
  ⟨⟨580409362, 603979776⟩, 26, [], 26⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 580409362 603979776 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 126315 (mod 131072): B = 582063634 (mod 603979776), clock 26, endpoint 41484719 + 43046721 z. -/
def route348 : Chain :=
  ⟨⟨582063634, 603979776⟩, 26, [], 26⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 582063634 603979776 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 127901 (mod 131072): B = 589371922 (mod 603979776), clock 26, endpoint 42005594 + 43046721 z. -/
def route349 : Chain :=
  ⟨⟨589371922, 603979776⟩, 26, [], 26⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 589371922 603979776 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 128811 (mod 131072): B = 593565202 (mod 603979776), clock 26, endpoint 42304457 + 43046721 z. -/
def route350 : Chain :=
  ⟨⟨593565202, 603979776⟩, 26, [], 26⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 593565202 603979776 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 128967 (mod 131072): B = 594284050 (mod 603979776), clock 26, endpoint 1143603623 + 1162261467 z. -/
def route351 : Chain :=
  ⟨⟨594284050, 603979776⟩, 26, [], 26⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 594284050 603979776 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 129092 (mod 131072): B = 594860050 (mod 603979776), clock 26, endpoint 42396743 + 43046721 z. -/
def route352 : Chain :=
  ⟨⟨594860050, 603979776⟩, 26, [], 26⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 594860050 603979776 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 130103 (mod 131072): B = 599518738 (mod 603979776), clock 26, endpoint 128186327 + 129140163 z. -/
def route353 : Chain :=
  ⟨⟨599518738, 603979776⟩, 26, [], 26⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 599518738 603979776 :=
  path (face J) hinv route353 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow3Depth17
