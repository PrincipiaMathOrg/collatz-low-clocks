import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,2) depth 15: 163 merged classes

Row (2,2) is `B = 658 + 2304 n` (mali's V J map n-70e7a5cbda).
Depth <= 14 merged classes were formalized separately
(UnifiedMergedRow2, UnifiedMergedRow2Depth12, UnifiedMergedRow2Depth13,
UnifiedMergedRow2Depth14, vadymshvydun's landed depth-8 class);
these are the minimal equal-clock merged classes at depth 15 excluding
largest-class subclasses:
n = 497, 526, 616, 723, 878, 911, 1010, 1118, 1138, 1150, 1314, 1410, 1570, 1782, 1795, 1798, 1830, 2047, 2198, 2334, 2454, 2651, 2682, 2758, 3864, 3942, 3971, 4067, 4131, 4136, 4227, 4368, 4424, 4482, 4658, 4762, 4966, 4982, 5030, 5786, 5826, 5840, 6008, 7011, 7032, 7086, 7096, 7139, 7315, 7512, 7730, 7768, 8483, 8694, 8784, 8912, 9682, 9886, 10073, 10296, 10329, 10344, 10387, 10440, 10563, 10760, 10943, 10948, 11122, 11170, 11290, 11322, 11858, 11942, 12336, 12346, 12410, 12536, 13342, 13605, 13635, 13704, 13827, 13832, 14008, 14754, 15286, 15376, 15610, 16074, 16654, 16958, 17343, 17352, 17411, 17850, 18030, 18358, 18896, 19018, 19146, 19160, 19322, 19775, 19803, 19806, 19902, 20030, 20159, 20314, 20424, 20690, 21250, 21318, 21846, 22014, 22298, 22376, 23038, 23544, 23590, 23622, 23651, 23816, 23874, 24210, 24498, 24552, 24646, 24822, 25094, 25104, 25294, 25314, 25621, 25905, 26318, 26382, 26798, 26899, 27155, 27160, 27266, 27862, 28062, 28070, 28342, 28464, 28768, 28858, 29130, 29646, 29866, 29870, 29923, 30062, 30136, 30150, 30168, 30418, 30514, 30834, 31906 mod 32768.
Arms `B` and `9B-1` meet at equal clock 23, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 163/32768 of row parameter,
pairwise disjoint, disjoint from depth <= 14 classes and from mali's
largest paid row-2 class `n = 20 (mod 32)`; the five further depth-15
minimal classes n = 3380, 9972, 13044, 29556, 29812 mod 32768 are largest subclasses and were
excluded. Ternary overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow2Depth15
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 497 (mod 32768): B = 1145746 (mod 75497472), clock 23, endpoint 8066 + 531441 z. -/
def route0 : Chain :=
  ⟨⟨1145746, 75497472⟩, 23, [], 23⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1145746 75497472 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 526 (mod 32768): B = 1212562 (mod 75497472), clock 23, endpoint 25607 + 1594323 z. -/
def route1 : Chain :=
  ⟨⟨1212562, 75497472⟩, 23, [], 23⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1212562 75497472 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 616 (mod 32768): B = 1419922 (mod 75497472), clock 23, endpoint 89957 + 4782969 z. -/
def route2 : Chain :=
  ⟨⟨1419922, 75497472⟩, 23, [], 23⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1419922 75497472 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 723 (mod 32768): B = 1666450 (mod 75497472), clock 23, endpoint 35192 + 1594323 z. -/
def route3 : Chain :=
  ⟨⟨1666450, 75497472⟩, 23, [], 23⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1666450 75497472 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 878 (mod 32768): B = 2023570 (mod 75497472), clock 23, endpoint 42734 + 1594323 z. -/
def route4 : Chain :=
  ⟨⟨2023570, 75497472⟩, 23, [], 23⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2023570 75497472 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 911 (mod 32768): B = 2099602 (mod 75497472), clock 23, endpoint 14780 + 531441 z. -/
def route5 : Chain :=
  ⟨⟨2099602, 75497472⟩, 23, [], 23⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2099602 75497472 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1010 (mod 32768): B = 2327698 (mod 75497472), clock 23, endpoint 147467 + 4782969 z. -/
def route6 : Chain :=
  ⟨⟨2327698, 75497472⟩, 23, [], 23⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2327698 75497472 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1118 (mod 32768): B = 2576530 (mod 75497472), clock 23, endpoint 489692 + 14348907 z. -/
def route7 : Chain :=
  ⟨⟨2576530, 75497472⟩, 23, [], 23⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2576530 75497472 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1138 (mod 32768): B = 2622610 (mod 75497472), clock 23, endpoint 166151 + 4782969 z. -/
def route8 : Chain :=
  ⟨⟨2622610, 75497472⟩, 23, [], 23⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2622610 75497472 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1150 (mod 32768): B = 2650258 (mod 75497472), clock 23, endpoint 503705 + 14348907 z. -/
def route9 : Chain :=
  ⟨⟨2650258, 75497472⟩, 23, [], 23⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2650258 75497472 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 1314 (mod 32768): B = 3028114 (mod 75497472), clock 23, endpoint 63947 + 1594323 z. -/
def route10 : Chain :=
  ⟨⟨3028114, 75497472⟩, 23, [], 23⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3028114 75497472 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 1410 (mod 32768): B = 3249298 (mod 75497472), clock 23, endpoint 68618 + 1594323 z. -/
def route11 : Chain :=
  ⟨⟨3249298, 75497472⟩, 23, [], 23⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3249298 75497472 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 1570 (mod 32768): B = 3617938 (mod 75497472), clock 23, endpoint 76403 + 1594323 z. -/
def route12 : Chain :=
  ⟨⟨3617938, 75497472⟩, 23, [], 23⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3617938 75497472 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 1782 (mod 32768): B = 4106386 (mod 75497472), clock 23, endpoint 780455 + 14348907 z. -/
def route13 : Chain :=
  ⟨⟨4106386, 75497472⟩, 23, [], 23⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4106386 75497472 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 1795 (mod 32768): B = 4136338 (mod 75497472), clock 23, endpoint 29117 + 531441 z. -/
def route14 : Chain :=
  ⟨⟨4136338, 75497472⟩, 23, [], 23⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4136338 75497472 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 1798 (mod 32768): B = 4143250 (mod 75497472), clock 23, endpoint 262487 + 4782969 z. -/
def route15 : Chain :=
  ⟨⟨4143250, 75497472⟩, 23, [], 23⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4143250 75497472 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 1830 (mod 32768): B = 4216978 (mod 75497472), clock 23, endpoint 267158 + 4782969 z. -/
def route16 : Chain :=
  ⟨⟨4216978, 75497472⟩, 23, [], 23⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4216978 75497472 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 2047 (mod 32768): B = 4716946 (mod 75497472), clock 23, endpoint 99611 + 1594323 z. -/
def route17 : Chain :=
  ⟨⟨4716946, 75497472⟩, 23, [], 23⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4716946 75497472 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 2198 (mod 32768): B = 5064850 (mod 75497472), clock 23, endpoint 106958 + 1594323 z. -/
def route18 : Chain :=
  ⟨⟨5064850, 75497472⟩, 23, [], 23⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5064850 75497472 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 2334 (mod 32768): B = 5378194 (mod 75497472), clock 23, endpoint 340724 + 4782969 z. -/
def route19 : Chain :=
  ⟨⟨5378194, 75497472⟩, 23, [], 23⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5378194 75497472 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 2454 (mod 32768): B = 5654674 (mod 75497472), clock 23, endpoint 119414 + 1594323 z. -/
def route20 : Chain :=
  ⟨⟨5654674, 75497472⟩, 23, [], 23⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5654674 75497472 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 2651 (mod 32768): B = 6108562 (mod 75497472), clock 23, endpoint 128999 + 1594323 z. -/
def route21 : Chain :=
  ⟨⟨6108562, 75497472⟩, 23, [], 23⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6108562 75497472 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 2682 (mod 32768): B = 6179986 (mod 75497472), clock 23, endpoint 391520 + 4782969 z. -/
def route22 : Chain :=
  ⟨⟨6179986, 75497472⟩, 23, [], 23⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6179986 75497472 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 2758 (mod 32768): B = 6355090 (mod 75497472), clock 23, endpoint 1207838 + 14348907 z. -/
def route23 : Chain :=
  ⟨⟨6355090, 75497472⟩, 23, [], 23⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6355090 75497472 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 3864 (mod 32768): B = 8903314 (mod 75497472), clock 23, endpoint 564050 + 4782969 z. -/
def route24 : Chain :=
  ⟨⟨8903314, 75497472⟩, 23, [], 23⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8903314 75497472 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 3942 (mod 32768): B = 9083026 (mod 75497472), clock 23, endpoint 575435 + 4782969 z. -/
def route25 : Chain :=
  ⟨⟨9083026, 75497472⟩, 23, [], 23⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9083026 75497472 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 3971 (mod 32768): B = 9149842 (mod 75497472), clock 23, endpoint 193223 + 1594323 z. -/
def route26 : Chain :=
  ⟨⟨9149842, 75497472⟩, 23, [], 23⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9149842 75497472 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 4067 (mod 32768): B = 9371026 (mod 75497472), clock 23, endpoint 197894 + 1594323 z. -/
def route27 : Chain :=
  ⟨⟨9371026, 75497472⟩, 23, [], 23⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9371026 75497472 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 4131 (mod 32768): B = 9518482 (mod 75497472), clock 23, endpoint 201008 + 1594323 z. -/
def route28 : Chain :=
  ⟨⟨9518482, 75497472⟩, 23, [], 23⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9518482 75497472 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 4136 (mod 32768): B = 9530002 (mod 75497472), clock 23, endpoint 201251 + 1594323 z. -/
def route29 : Chain :=
  ⟨⟨9530002, 75497472⟩, 23, [], 23⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9530002 75497472 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 4227 (mod 32768): B = 9739666 (mod 75497472), clock 23, endpoint 205679 + 1594323 z. -/
def route30 : Chain :=
  ⟨⟨9739666, 75497472⟩, 23, [], 23⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9739666 75497472 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 4368 (mod 32768): B = 10064530 (mod 75497472), clock 23, endpoint 637616 + 4782969 z. -/
def route31 : Chain :=
  ⟨⟨10064530, 75497472⟩, 23, [], 23⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10064530 75497472 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 4424 (mod 32768): B = 10193554 (mod 75497472), clock 23, endpoint 215264 + 1594323 z. -/
def route32 : Chain :=
  ⟨⟨10193554, 75497472⟩, 23, [], 23⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10193554 75497472 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 4482 (mod 32768): B = 10327186 (mod 75497472), clock 23, endpoint 654257 + 4782969 z. -/
def route33 : Chain :=
  ⟨⟨10327186, 75497472⟩, 23, [], 23⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10327186 75497472 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 4658 (mod 32768): B = 10732690 (mod 75497472), clock 23, endpoint 226649 + 1594323 z. -/
def route34 : Chain :=
  ⟨⟨10732690, 75497472⟩, 23, [], 23⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10732690 75497472 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 4762 (mod 32768): B = 10972306 (mod 75497472), clock 23, endpoint 695126 + 4782969 z. -/
def route35 : Chain :=
  ⟨⟨10972306, 75497472⟩, 23, [], 23⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10972306 75497472 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 4966 (mod 32768): B = 11442322 (mod 75497472), clock 23, endpoint 2174708 + 14348907 z. -/
def route36 : Chain :=
  ⟨⟨11442322, 75497472⟩, 23, [], 23⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11442322 75497472 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 4982 (mod 32768): B = 11479186 (mod 75497472), clock 23, endpoint 6545144 + 43046721 z. -/
def route37 : Chain :=
  ⟨⟨11479186, 75497472⟩, 23, [], 23⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11479186 75497472 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 5030 (mod 32768): B = 11589778 (mod 75497472), clock 23, endpoint 2202734 + 14348907 z. -/
def route38 : Chain :=
  ⟨⟨11589778, 75497472⟩, 23, [], 23⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11589778 75497472 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 5786 (mod 32768): B = 13331602 (mod 75497472), clock 23, endpoint 2533781 + 14348907 z. -/
def route39 : Chain :=
  ⟨⟨13331602, 75497472⟩, 23, [], 23⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13331602 75497472 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 5826 (mod 32768): B = 13423762 (mod 75497472), clock 23, endpoint 94493 + 531441 z. -/
def route40 : Chain :=
  ⟨⟨13423762, 75497472⟩, 23, [], 23⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13423762 75497472 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 5840 (mod 32768): B = 13456018 (mod 75497472), clock 23, endpoint 284159 + 1594323 z. -/
def route41 : Chain :=
  ⟨⟨13456018, 75497472⟩, 23, [], 23⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13456018 75497472 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 6008 (mod 32768): B = 13843090 (mod 75497472), clock 23, endpoint 876998 + 4782969 z. -/
def route42 : Chain :=
  ⟨⟨13843090, 75497472⟩, 23, [], 23⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13843090 75497472 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 7011 (mod 32768): B = 16154002 (mod 75497472), clock 23, endpoint 1023401 + 4782969 z. -/
def route43 : Chain :=
  ⟨⟨16154002, 75497472⟩, 23, [], 23⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16154002 75497472 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 7032 (mod 32768): B = 16202386 (mod 75497472), clock 23, endpoint 3079397 + 14348907 z. -/
def route44 : Chain :=
  ⟨⟨16202386, 75497472⟩, 23, [], 23⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16202386 75497472 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 7086 (mod 32768): B = 16326802 (mod 75497472), clock 23, endpoint 344783 + 1594323 z. -/
def route45 : Chain :=
  ⟨⟨16326802, 75497472⟩, 23, [], 23⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16326802 75497472 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 7096 (mod 32768): B = 16349842 (mod 75497472), clock 23, endpoint 3107423 + 14348907 z. -/
def route46 : Chain :=
  ⟨⟨16349842, 75497472⟩, 23, [], 23⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16349842 75497472 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 7139 (mod 32768): B = 16448914 (mod 75497472), clock 23, endpoint 1042085 + 4782969 z. -/
def route47 : Chain :=
  ⟨⟨16448914, 75497472⟩, 23, [], 23⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16448914 75497472 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 7315 (mod 32768): B = 16854418 (mod 75497472), clock 23, endpoint 355925 + 1594323 z. -/
def route48 : Chain :=
  ⟨⟨16854418, 75497472⟩, 23, [], 23⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16854418 75497472 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 7512 (mod 32768): B = 17308306 (mod 75497472), clock 23, endpoint 365510 + 1594323 z. -/
def route49 : Chain :=
  ⟨⟨17308306, 75497472⟩, 23, [], 23⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17308306 75497472 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 7730 (mod 32768): B = 17810578 (mod 75497472), clock 23, endpoint 1128350 + 4782969 z. -/
def route50 : Chain :=
  ⟨⟨17810578, 75497472⟩, 23, [], 23⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17810578 75497472 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 7768 (mod 32768): B = 17898130 (mod 75497472), clock 23, endpoint 377966 + 1594323 z. -/
def route51 : Chain :=
  ⟨⟨17898130, 75497472⟩, 23, [], 23⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17898130 75497472 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 8483 (mod 32768): B = 19545490 (mod 75497472), clock 23, endpoint 137585 + 531441 z. -/
def route52 : Chain :=
  ⟨⟨19545490, 75497472⟩, 23, [], 23⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19545490 75497472 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 8694 (mod 32768): B = 20031634 (mod 75497472), clock 23, endpoint 423020 + 1594323 z. -/
def route53 : Chain :=
  ⟨⟨20031634, 75497472⟩, 23, [], 23⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20031634 75497472 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 8784 (mod 32768): B = 20238994 (mod 75497472), clock 23, endpoint 1282196 + 4782969 z. -/
def route54 : Chain :=
  ⟨⟨20238994, 75497472⟩, 23, [], 23⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20238994 75497472 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 8912 (mod 32768): B = 20533906 (mod 75497472), clock 23, endpoint 1300880 + 4782969 z. -/
def route55 : Chain :=
  ⟨⟨20533906, 75497472⟩, 23, [], 23⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20533906 75497472 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 9682 (mod 32768): B = 22307986 (mod 75497472), clock 23, endpoint 1413272 + 4782969 z. -/
def route56 : Chain :=
  ⟨⟨22307986, 75497472⟩, 23, [], 23⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22307986 75497472 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 9886 (mod 32768): B = 22778002 (mod 75497472), clock 23, endpoint 4329146 + 14348907 z. -/
def route57 : Chain :=
  ⟨⟨22778002, 75497472⟩, 23, [], 23⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22778002 75497472 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 10073 (mod 32768): B = 23208850 (mod 75497472), clock 23, endpoint 490115 + 1594323 z. -/
def route58 : Chain :=
  ⟨⟨23208850, 75497472⟩, 23, [], 23⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23208850 75497472 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 10296 (mod 32768): B = 23722642 (mod 75497472), clock 23, endpoint 13526048 + 43046721 z. -/
def route59 : Chain :=
  ⟨⟨23722642, 75497472⟩, 23, [], 23⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23722642 75497472 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 10329 (mod 32768): B = 23798674 (mod 75497472), clock 23, endpoint 502571 + 1594323 z. -/
def route60 : Chain :=
  ⟨⟨23798674, 75497472⟩, 23, [], 23⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23798674 75497472 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 10344 (mod 32768): B = 23833234 (mod 75497472), clock 23, endpoint 4529702 + 14348907 z. -/
def route61 : Chain :=
  ⟨⟨23833234, 75497472⟩, 23, [], 23⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23833234 75497472 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 10387 (mod 32768): B = 23932306 (mod 75497472), clock 23, endpoint 1516178 + 4782969 z. -/
def route62 : Chain :=
  ⟨⟨23932306, 75497472⟩, 23, [], 23⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23932306 75497472 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 10440 (mod 32768): B = 24054418 (mod 75497472), clock 23, endpoint 4571741 + 14348907 z. -/
def route63 : Chain :=
  ⟨⟨24054418, 75497472⟩, 23, [], 23⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24054418 75497472 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 10563 (mod 32768): B = 24337810 (mod 75497472), clock 23, endpoint 513956 + 1594323 z. -/
def route64 : Chain :=
  ⟨⟨24337810, 75497472⟩, 23, [], 23⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24337810 75497472 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 10760 (mod 32768): B = 24791698 (mod 75497472), clock 23, endpoint 523541 + 1594323 z. -/
def route65 : Chain :=
  ⟨⟨24791698, 75497472⟩, 23, [], 23⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24791698 75497472 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 10943 (mod 32768): B = 25213330 (mod 75497472), clock 23, endpoint 177482 + 531441 z. -/
def route66 : Chain :=
  ⟨⟨25213330, 75497472⟩, 23, [], 23⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25213330 75497472 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 10948 (mod 32768): B = 25224850 (mod 75497472), clock 23, endpoint 177563 + 531441 z. -/
def route67 : Chain :=
  ⟨⟨25224850, 75497472⟩, 23, [], 23⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25224850 75497472 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 11122 (mod 32768): B = 25625746 (mod 75497472), clock 23, endpoint 541154 + 1594323 z. -/
def route68 : Chain :=
  ⟨⟨25625746, 75497472⟩, 23, [], 23⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25625746 75497472 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 11170 (mod 32768): B = 25736338 (mod 75497472), clock 23, endpoint 1630469 + 4782969 z. -/
def route69 : Chain :=
  ⟨⟨25736338, 75497472⟩, 23, [], 23⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25736338 75497472 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 11290 (mod 32768): B = 26012818 (mod 75497472), clock 23, endpoint 1647983 + 4782969 z. -/
def route70 : Chain :=
  ⟨⟨26012818, 75497472⟩, 23, [], 23⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26012818 75497472 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 11322 (mod 32768): B = 26086546 (mod 75497472), clock 23, endpoint 1652654 + 4782969 z. -/
def route71 : Chain :=
  ⟨⟨26086546, 75497472⟩, 23, [], 23⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26086546 75497472 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 11858 (mod 32768): B = 27321490 (mod 75497472), clock 23, endpoint 1730891 + 4782969 z. -/
def route72 : Chain :=
  ⟨⟨27321490, 75497472⟩, 23, [], 23⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27321490 75497472 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 11942 (mod 32768): B = 27515026 (mod 75497472), clock 23, endpoint 581051 + 1594323 z. -/
def route73 : Chain :=
  ⟨⟨27515026, 75497472⟩, 23, [], 23⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27515026 75497472 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 12336 (mod 32768): B = 28422802 (mod 75497472), clock 23, endpoint 600221 + 1594323 z. -/
def route74 : Chain :=
  ⟨⟨28422802, 75497472⟩, 23, [], 23⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28422802 75497472 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 12346 (mod 32768): B = 28445842 (mod 75497472), clock 23, endpoint 5406365 + 14348907 z. -/
def route75 : Chain :=
  ⟨⟨28445842, 75497472⟩, 23, [], 23⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28445842 75497472 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 12410 (mod 32768): B = 28593298 (mod 75497472), clock 23, endpoint 5434391 + 14348907 z. -/
def route76 : Chain :=
  ⟨⟨28593298, 75497472⟩, 23, [], 23⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28593298 75497472 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 12536 (mod 32768): B = 28883602 (mod 75497472), clock 23, endpoint 1829855 + 4782969 z. -/
def route77 : Chain :=
  ⟨⟨28883602, 75497472⟩, 23, [], 23⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28883602 75497472 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 13342 (mod 32768): B = 30740626 (mod 75497472), clock 23, endpoint 1947503 + 4782969 z. -/
def route78 : Chain :=
  ⟨⟨30740626, 75497472⟩, 23, [], 23⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30740626 75497472 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 13605 (mod 32768): B = 31346578 (mod 75497472), clock 23, endpoint 220655 + 531441 z. -/
def route79 : Chain :=
  ⟨⟨31346578, 75497472⟩, 23, [], 23⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31346578 75497472 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 13635 (mod 32768): B = 31415698 (mod 75497472), clock 23, endpoint 1990271 + 4782969 z. -/
def route80 : Chain :=
  ⟨⟨31415698, 75497472⟩, 23, [], 23⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31415698 75497472 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 13704 (mod 32768): B = 31574674 (mod 75497472), clock 23, endpoint 2000342 + 4782969 z. -/
def route81 : Chain :=
  ⟨⟨31574674, 75497472⟩, 23, [], 23⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31574674 75497472 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 13827 (mod 32768): B = 31858066 (mod 75497472), clock 23, endpoint 2018297 + 4782969 z. -/
def route82 : Chain :=
  ⟨⟨31858066, 75497472⟩, 23, [], 23⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31858066 75497472 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 13832 (mod 32768): B = 31869586 (mod 75497472), clock 23, endpoint 2019026 + 4782969 z. -/
def route83 : Chain :=
  ⟨⟨31869586, 75497472⟩, 23, [], 23⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31869586 75497472 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 14008 (mod 32768): B = 32275090 (mod 75497472), clock 23, endpoint 681572 + 1594323 z. -/
def route84 : Chain :=
  ⟨⟨32275090, 75497472⟩, 23, [], 23⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32275090 75497472 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 14754 (mod 32768): B = 33993874 (mod 75497472), clock 23, endpoint 717869 + 1594323 z. -/
def route85 : Chain :=
  ⟨⟨33993874, 75497472⟩, 23, [], 23⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33993874 75497472 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 15286 (mod 32768): B = 35219602 (mod 75497472), clock 23, endpoint 743753 + 1594323 z. -/
def route86 : Chain :=
  ⟨⟨35219602, 75497472⟩, 23, [], 23⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35219602 75497472 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 15376 (mod 32768): B = 35426962 (mod 75497472), clock 23, endpoint 2244395 + 4782969 z. -/
def route87 : Chain :=
  ⟨⟨35426962, 75497472⟩, 23, [], 23⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35426962 75497472 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 15610 (mod 32768): B = 35966098 (mod 75497472), clock 23, endpoint 20506952 + 43046721 z. -/
def route88 : Chain :=
  ⟨⟨35966098, 75497472⟩, 23, [], 23⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35966098 75497472 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 16074 (mod 32768): B = 37035154 (mod 75497472), clock 23, endpoint 782093 + 1594323 z. -/
def route89 : Chain :=
  ⟨⟨37035154, 75497472⟩, 23, [], 23⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37035154 75497472 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 16654 (mod 32768): B = 38371474 (mod 75497472), clock 23, endpoint 2430938 + 4782969 z. -/
def route90 : Chain :=
  ⟨⟨38371474, 75497472⟩, 23, [], 23⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38371474 75497472 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 16958 (mod 32768): B = 39071890 (mod 75497472), clock 23, endpoint 825104 + 1594323 z. -/
def route91 : Chain :=
  ⟨⟨39071890, 75497472⟩, 23, [], 23⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39071890 75497472 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 17343 (mod 32768): B = 39958930 (mod 75497472), clock 23, endpoint 281279 + 531441 z. -/
def route92 : Chain :=
  ⟨⟨39958930, 75497472⟩, 23, [], 23⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39958930 75497472 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 17352 (mod 32768): B = 39979666 (mod 75497472), clock 23, endpoint 844274 + 1594323 z. -/
def route93 : Chain :=
  ⟨⟨39979666, 75497472⟩, 23, [], 23⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39979666 75497472 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 17411 (mod 32768): B = 40115602 (mod 75497472), clock 23, endpoint 847145 + 1594323 z. -/
def route94 : Chain :=
  ⟨⟨40115602, 75497472⟩, 23, [], 23⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40115602 75497472 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 17850 (mod 32768): B = 41127058 (mod 75497472), clock 23, endpoint 2605511 + 4782969 z. -/
def route95 : Chain :=
  ⟨⟨41127058, 75497472⟩, 23, [], 23⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41127058 75497472 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 18030 (mod 32768): B = 41541778 (mod 75497472), clock 23, endpoint 292421 + 531441 z. -/
def route96 : Chain :=
  ⟨⟨41541778, 75497472⟩, 23, [], 23⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41541778 75497472 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 18358 (mod 32768): B = 42297490 (mod 75497472), clock 23, endpoint 2679662 + 4782969 z. -/
def route97 : Chain :=
  ⟨⟨42297490, 75497472⟩, 23, [], 23⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42297490 75497472 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 18896 (mod 32768): B = 43537042 (mod 75497472), clock 23, endpoint 919397 + 1594323 z. -/
def route98 : Chain :=
  ⟨⟨43537042, 75497472⟩, 23, [], 23⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43537042 75497472 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 19018 (mod 32768): B = 43818130 (mod 75497472), clock 23, endpoint 2775998 + 4782969 z. -/
def route99 : Chain :=
  ⟨⟨43818130, 75497472⟩, 23, [], 23⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43818130 75497472 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 19146 (mod 32768): B = 44113042 (mod 75497472), clock 23, endpoint 2794682 + 4782969 z. -/
def route100 : Chain :=
  ⟨⟨44113042, 75497472⟩, 23, [], 23⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44113042 75497472 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 19160 (mod 32768): B = 44145298 (mod 75497472), clock 23, endpoint 2796725 + 4782969 z. -/
def route101 : Chain :=
  ⟨⟨44145298, 75497472⟩, 23, [], 23⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44145298 75497472 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 19322 (mod 32768): B = 44518546 (mod 75497472), clock 23, endpoint 940124 + 1594323 z. -/
def route102 : Chain :=
  ⟨⟨44518546, 75497472⟩, 23, [], 23⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44518546 75497472 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 19775 (mod 32768): B = 45562258 (mod 75497472), clock 23, endpoint 962165 + 1594323 z. -/
def route103 : Chain :=
  ⟨⟨45562258, 75497472⟩, 23, [], 23⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45562258 75497472 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 19803 (mod 32768): B = 45626770 (mod 75497472), clock 23, endpoint 321176 + 531441 z. -/
def route104 : Chain :=
  ⟨⟨45626770, 75497472⟩, 23, [], 23⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45626770 75497472 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 19806 (mod 32768): B = 45633682 (mod 75497472), clock 23, endpoint 2891018 + 4782969 z. -/
def route105 : Chain :=
  ⟨⟨45633682, 75497472⟩, 23, [], 23⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45633682 75497472 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 19902 (mod 32768): B = 45854866 (mod 75497472), clock 23, endpoint 2905031 + 4782969 z. -/
def route106 : Chain :=
  ⟨⟨45854866, 75497472⟩, 23, [], 23⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45854866 75497472 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 20030 (mod 32768): B = 46149778 (mod 75497472), clock 23, endpoint 2923715 + 4782969 z. -/
def route107 : Chain :=
  ⟨⟨46149778, 75497472⟩, 23, [], 23⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46149778 75497472 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 20159 (mod 32768): B = 46446994 (mod 75497472), clock 23, endpoint 980849 + 1594323 z. -/
def route108 : Chain :=
  ⟨⟨46446994, 75497472⟩, 23, [], 23⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46446994 75497472 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 20314 (mod 32768): B = 46804114 (mod 75497472), clock 23, endpoint 8895503 + 14348907 z. -/
def route109 : Chain :=
  ⟨⟨46804114, 75497472⟩, 23, [], 23⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46804114 75497472 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 20424 (mod 32768): B = 47057554 (mod 75497472), clock 23, endpoint 2981225 + 4782969 z. -/
def route110 : Chain :=
  ⟨⟨47057554, 75497472⟩, 23, [], 23⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47057554 75497472 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 20690 (mod 32768): B = 47670418 (mod 75497472), clock 23, endpoint 3020051 + 4782969 z. -/
def route111 : Chain :=
  ⟨⟨47670418, 75497472⟩, 23, [], 23⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47670418 75497472 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 21250 (mod 32768): B = 48960658 (mod 75497472), clock 23, endpoint 1033931 + 1594323 z. -/
def route112 : Chain :=
  ⟨⟨48960658, 75497472⟩, 23, [], 23⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48960658 75497472 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 21318 (mod 32768): B = 49117330 (mod 75497472), clock 23, endpoint 28005446 + 43046721 z. -/
def route113 : Chain :=
  ⟨⟨49117330, 75497472⟩, 23, [], 23⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49117330 75497472 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 21846 (mod 32768): B = 50333842 (mod 75497472), clock 23, endpoint 1062929 + 1594323 z. -/
def route114 : Chain :=
  ⟨⟨50333842, 75497472⟩, 23, [], 23⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50333842 75497472 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 22014 (mod 32768): B = 50720914 (mod 75497472), clock 23, endpoint 3213308 + 4782969 z. -/
def route115 : Chain :=
  ⟨⟨50720914, 75497472⟩, 23, [], 23⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50720914 75497472 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 22298 (mod 32768): B = 51375250 (mod 75497472), clock 23, endpoint 3254762 + 4782969 z. -/
def route116 : Chain :=
  ⟨⟨51375250, 75497472⟩, 23, [], 23⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51375250 75497472 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 22376 (mod 32768): B = 51554962 (mod 75497472), clock 23, endpoint 3266147 + 4782969 z. -/
def route117 : Chain :=
  ⟨⟨51554962, 75497472⟩, 23, [], 23⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51554962 75497472 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 23038 (mod 32768): B = 53080210 (mod 75497472), clock 23, endpoint 10088327 + 14348907 z. -/
def route118 : Chain :=
  ⟨⟨53080210, 75497472⟩, 23, [], 23⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53080210 75497472 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 23544 (mod 32768): B = 54246034 (mod 75497472), clock 23, endpoint 3436634 + 4782969 z. -/
def route119 : Chain :=
  ⟨⟨54246034, 75497472⟩, 23, [], 23⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54246034 75497472 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 23590 (mod 32768): B = 54352018 (mod 75497472), clock 23, endpoint 3443348 + 4782969 z. -/
def route120 : Chain :=
  ⟨⟨54352018, 75497472⟩, 23, [], 23⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54352018 75497472 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 23622 (mod 32768): B = 54425746 (mod 75497472), clock 23, endpoint 3448019 + 4782969 z. -/
def route121 : Chain :=
  ⟨⟨54425746, 75497472⟩, 23, [], 23⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54425746 75497472 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 23651 (mod 32768): B = 54492562 (mod 75497472), clock 23, endpoint 1150751 + 1594323 z. -/
def route122 : Chain :=
  ⟨⟨54492562, 75497472⟩, 23, [], 23⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54492562 75497472 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 23816 (mod 32768): B = 54872722 (mod 75497472), clock 23, endpoint 1158779 + 1594323 z. -/
def route123 : Chain :=
  ⟨⟨54872722, 75497472⟩, 23, [], 23⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54872722 75497472 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 23874 (mod 32768): B = 55006354 (mod 75497472), clock 23, endpoint 31363220 + 43046721 z. -/
def route124 : Chain :=
  ⟨⟨55006354, 75497472⟩, 23, [], 23⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55006354 75497472 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 24210 (mod 32768): B = 55780498 (mod 75497472), clock 23, endpoint 1177949 + 1594323 z. -/
def route125 : Chain :=
  ⟨⟨55780498, 75497472⟩, 23, [], 23⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55780498 75497472 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 24498 (mod 32768): B = 56444050 (mod 75497472), clock 23, endpoint 1191962 + 1594323 z. -/
def route126 : Chain :=
  ⟨⟨56444050, 75497472⟩, 23, [], 23⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56444050 75497472 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 24552 (mod 32768): B = 56568466 (mod 75497472), clock 23, endpoint 3583766 + 4782969 z. -/
def route127 : Chain :=
  ⟨⟨56568466, 75497472⟩, 23, [], 23⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56568466 75497472 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 24646 (mod 32768): B = 56785042 (mod 75497472), clock 23, endpoint 10792460 + 14348907 z. -/
def route128 : Chain :=
  ⟨⟨56785042, 75497472⟩, 23, [], 23⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56785042 75497472 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 24822 (mod 32768): B = 57190546 (mod 75497472), clock 23, endpoint 3623177 + 4782969 z. -/
def route129 : Chain :=
  ⟨⟨57190546, 75497472⟩, 23, [], 23⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57190546 75497472 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 25094 (mod 32768): B = 57817234 (mod 75497472), clock 23, endpoint 1220960 + 1594323 z. -/
def route130 : Chain :=
  ⟨⟨57817234, 75497472⟩, 23, [], 23⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57817234 75497472 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 25104 (mod 32768): B = 57840274 (mod 75497472), clock 23, endpoint 10993016 + 14348907 z. -/
def route131 : Chain :=
  ⟨⟨57840274, 75497472⟩, 23, [], 23⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57840274 75497472 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 25294 (mod 32768): B = 58278034 (mod 75497472), clock 23, endpoint 3692072 + 4782969 z. -/
def route132 : Chain :=
  ⟨⟨58278034, 75497472⟩, 23, [], 23⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58278034 75497472 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 25314 (mod 32768): B = 58324114 (mod 75497472), clock 23, endpoint 410555 + 531441 z. -/
def route133 : Chain :=
  ⟨⟨58324114, 75497472⟩, 23, [], 23⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58324114 75497472 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 25621 (mod 32768): B = 59031442 (mod 75497472), clock 23, endpoint 1246601 + 1594323 z. -/
def route134 : Chain :=
  ⟨⟨59031442, 75497472⟩, 23, [], 23⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59031442 75497472 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 25905 (mod 32768): B = 59685778 (mod 75497472), clock 23, endpoint 420140 + 531441 z. -/
def route135 : Chain :=
  ⟨⟨59685778, 75497472⟩, 23, [], 23⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59685778 75497472 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 26318 (mod 32768): B = 60637330 (mod 75497472), clock 23, endpoint 11524619 + 14348907 z. -/
def route136 : Chain :=
  ⟨⟨60637330, 75497472⟩, 23, [], 23⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60637330 75497472 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 26382 (mod 32768): B = 60784786 (mod 75497472), clock 23, endpoint 11552645 + 14348907 z. -/
def route137 : Chain :=
  ⟨⟨60784786, 75497472⟩, 23, [], 23⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60784786 75497472 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 26798 (mod 32768): B = 61743250 (mod 75497472), clock 23, endpoint 1303868 + 1594323 z. -/
def route138 : Chain :=
  ⟨⟨61743250, 75497472⟩, 23, [], 23⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61743250 75497472 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 26899 (mod 32768): B = 61975954 (mod 75497472), clock 23, endpoint 1308782 + 1594323 z. -/
def route139 : Chain :=
  ⟨⟨61975954, 75497472⟩, 23, [], 23⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61975954 75497472 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 27155 (mod 32768): B = 62565778 (mod 75497472), clock 23, endpoint 1321238 + 1594323 z. -/
def route140 : Chain :=
  ⟨⟨62565778, 75497472⟩, 23, [], 23⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62565778 75497472 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 27160 (mod 32768): B = 62577298 (mod 75497472), clock 23, endpoint 1321481 + 1594323 z. -/
def route141 : Chain :=
  ⟨⟨62577298, 75497472⟩, 23, [], 23⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62577298 75497472 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 27266 (mod 32768): B = 62821522 (mod 75497472), clock 23, endpoint 11939744 + 14348907 z. -/
def route142 : Chain :=
  ⟨⟨62821522, 75497472⟩, 23, [], 23⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62821522 75497472 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 27862 (mod 32768): B = 64194706 (mod 75497472), clock 23, endpoint 109806536 + 129140163 z. -/
def route143 : Chain :=
  ⟨⟨64194706, 75497472⟩, 23, [], 23⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64194706 75497472 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 28062 (mod 32768): B = 64655506 (mod 75497472), clock 23, endpoint 12288305 + 14348907 z. -/
def route144 : Chain :=
  ⟨⟨64655506, 75497472⟩, 23, [], 23⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64655506 75497472 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 28070 (mod 32768): B = 64673938 (mod 75497472), clock 23, endpoint 4097270 + 4782969 z. -/
def route145 : Chain :=
  ⟨⟨64673938, 75497472⟩, 23, [], 23⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64673938 75497472 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 28342 (mod 32768): B = 65300626 (mod 75497472), clock 23, endpoint 1378991 + 1594323 z. -/
def route146 : Chain :=
  ⟨⟨65300626, 75497472⟩, 23, [], 23⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65300626 75497472 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 28464 (mod 32768): B = 65581714 (mod 75497472), clock 23, endpoint 4154780 + 4782969 z. -/
def route147 : Chain :=
  ⟨⟨65581714, 75497472⟩, 23, [], 23⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65581714 75497472 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 28768 (mod 32768): B = 66282130 (mod 75497472), clock 23, endpoint 1399718 + 1594323 z. -/
def route148 : Chain :=
  ⟨⟨66282130, 75497472⟩, 23, [], 23⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66282130 75497472 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 28858 (mod 32768): B = 66489490 (mod 75497472), clock 23, endpoint 4212290 + 4782969 z. -/
def route149 : Chain :=
  ⟨⟨66489490, 75497472⟩, 23, [], 23⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66489490 75497472 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 29130 (mod 32768): B = 67116178 (mod 75497472), clock 23, endpoint 1417331 + 1594323 z. -/
def route150 : Chain :=
  ⟨⟨67116178, 75497472⟩, 23, [], 23⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67116178 75497472 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 29646 (mod 32768): B = 68305042 (mod 75497472), clock 23, endpoint 4327310 + 4782969 z. -/
def route151 : Chain :=
  ⟨⟨68305042, 75497472⟩, 23, [], 23⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68305042 75497472 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 29866 (mod 32768): B = 68811922 (mod 75497472), clock 23, endpoint 4359422 + 4782969 z. -/
def route152 : Chain :=
  ⟨⟨68811922, 75497472⟩, 23, [], 23⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68811922 75497472 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 29870 (mod 32768): B = 68821138 (mod 75497472), clock 23, endpoint 4360007 + 4782969 z. -/
def route153 : Chain :=
  ⟨⟨68821138, 75497472⟩, 23, [], 23⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68821138 75497472 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 29923 (mod 32768): B = 68943250 (mod 75497472), clock 23, endpoint 13103228 + 14348907 z. -/
def route154 : Chain :=
  ⟨⟨68943250, 75497472⟩, 23, [], 23⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68943250 75497472 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 30062 (mod 32768): B = 69263506 (mod 75497472), clock 23, endpoint 4388033 + 4782969 z. -/
def route155 : Chain :=
  ⟨⟨69263506, 75497472⟩, 23, [], 23⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69263506 75497472 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 30136 (mod 32768): B = 69434002 (mod 75497472), clock 23, endpoint 4398833 + 4782969 z. -/
def route156 : Chain :=
  ⟨⟨69434002, 75497472⟩, 23, [], 23⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69434002 75497472 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 30150 (mod 32768): B = 69466258 (mod 75497472), clock 23, endpoint 4400876 + 4782969 z. -/
def route157 : Chain :=
  ⟨⟨69466258, 75497472⟩, 23, [], 23⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69466258 75497472 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 30168 (mod 32768): B = 69507730 (mod 75497472), clock 23, endpoint 4403504 + 4782969 z. -/
def route158 : Chain :=
  ⟨⟨69507730, 75497472⟩, 23, [], 23⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69507730 75497472 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 30418 (mod 32768): B = 70083730 (mod 75497472), clock 23, endpoint 13319984 + 14348907 z. -/
def route159 : Chain :=
  ⟨⟨70083730, 75497472⟩, 23, [], 23⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70083730 75497472 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 30514 (mod 32768): B = 70304914 (mod 75497472), clock 23, endpoint 13362023 + 14348907 z. -/
def route160 : Chain :=
  ⟨⟨70304914, 75497472⟩, 23, [], 23⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70304914 75497472 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 30834 (mod 32768): B = 71042194 (mod 75497472), clock 23, endpoint 1500239 + 1594323 z. -/
def route161 : Chain :=
  ⟨⟨71042194, 75497472⟩, 23, [], 23⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71042194 75497472 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 31906 (mod 32768): B = 73512082 (mod 75497472), clock 23, endpoint 517466 + 531441 z. -/
def route162 : Chain :=
  ⟨⟨73512082, 75497472⟩, 23, [], 23⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73512082 75497472 :=
  path (face J) hinv route162 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow2Depth15
