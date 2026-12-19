import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,4) depth 15: 184 merged classes

Row (2,4) is `B = 6418 + 9216 n` (mali's V J map n-70e7a5cbda).
Depth <= 14 merged classes were formalized separately
(UnifiedMergedRow4, UnifiedMergedRow4Depth12, UnifiedMergedRow4Depth13,
UnifiedMergedRow4Depth14); these are the minimal equal-clock merged
classes at depth 15 except n = 17647, excluded as a subclass of
mali's largest paid row-4 class `n = 239 (mod 256)`:
n = 57, 222, 570, 949, 1033, 1390, 1442, 1645, 1797, 1862, 2239, 2617, 2842, 2901, 2946, 3087, 3182, 3437, 3577, 3621, 4114, 4389, 4638, 4680, 5009, 5274, 5330, 5406, 5813, 5824, 6272, 6633, 6724, 6801, 6809, 6885, 6914, 6965, 7040, 7410, 7453, 7469, 7582, 7613, 7634, 7753, 8129, 8463, 8610, 8637, 9093, 9261, 9374, 9647, 9769, 10194, 10197, 10259, 10381, 10489, 10720, 10733, 11154, 11700, 11965, 12073, 12229, 12455, 12512, 12586, 13401, 13406, 13661, 13699, 13803, 13813, 13849, 14127, 14210, 14378, 14386, 14406, 14533, 14633, 15041, 15101, 15198, 15330, 15376, 15489, 15653, 15706, 15828, 15979, 16257, 16318, 16544, 16596, 16670, 17093, 17346, 17590, 18066, 18397, 18665, 18816, 18919, 19093, 19259, 19487, 19650, 19937, 20117, 20511, 20655, 20701, 20974, 20978, 21096, 21125, 21157, 21248, 21426, 21652, 21729, 21897, 22210, 22618, 22803, 22888, 23066, 23369, 23834, 23839, 23855, 23886, 24593, 24957, 24973, 25067, 25141, 25761, 26077, 26242, 26252, 26633, 26725, 26807, 26920, 27053, 27261, 27514, 28033, 28137, 28253, 28372, 28560, 28957, 29305, 29306, 29474, 30352, 30455, 30465, 30521, 30523, 30571, 30597, 30767, 30804, 30910, 30946, 30965, 30997, 31275, 31391, 31469, 31680, 31701, 32105, 32170, 32237, 32601, 32637 (mod 32768).
Arms `B` and `9B-1` meet at equal clock 25, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 184/32768 of row parameter,
pairwise disjoint, disjoint from depth <= 14 classes and from the
largest paid class (none of the 184 is a largest subclass). Ternary
overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow4Depth15
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 57 (mod 32768): B = 531730 (mod 301989888), clock 25, endpoint 227387 + 129140163 z. -/
def route0 : Chain :=
  ⟨⟨531730, 301989888⟩, 25, [], 25⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 531730 301989888 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 222 (mod 32768): B = 2052370 (mod 301989888), clock 25, endpoint 292553 + 43046721 z. -/
def route1 : Chain :=
  ⟨⟨2052370, 301989888⟩, 25, [], 25⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2052370 301989888 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 570 (mod 32768): B = 5259538 (mod 301989888), clock 25, endpoint 249905 + 14348907 z. -/
def route2 : Chain :=
  ⟨⟨5259538, 301989888⟩, 25, [], 25⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5259538 301989888 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 949 (mod 32768): B = 8752402 (mod 301989888), clock 25, endpoint 1247600 + 43046721 z. -/
def route3 : Chain :=
  ⟨⟨8752402, 301989888⟩, 25, [], 25⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8752402 301989888 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 1033 (mod 32768): B = 9526546 (mod 301989888), clock 25, endpoint 1357949 + 43046721 z. -/
def route4 : Chain :=
  ⟨⟨9526546, 301989888⟩, 25, [], 25⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9526546 301989888 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1390 (mod 32768): B = 12816658 (mod 301989888), clock 25, endpoint 608978 + 14348907 z. -/
def route5 : Chain :=
  ⟨⟨12816658, 301989888⟩, 25, [], 25⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12816658 301989888 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1442 (mod 32768): B = 13295890 (mod 301989888), clock 25, endpoint 5685734 + 129140163 z. -/
def route6 : Chain :=
  ⟨⟨13295890, 301989888⟩, 25, [], 25⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13295890 301989888 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1645 (mod 32768): B = 15166738 (mod 301989888), clock 25, endpoint 720641 + 14348907 z. -/
def route7 : Chain :=
  ⟨⟨15166738, 301989888⟩, 25, [], 25⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15166738 301989888 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1797 (mod 32768): B = 16567570 (mod 301989888), clock 25, endpoint 2361602 + 43046721 z. -/
def route8 : Chain :=
  ⟨⟨16567570, 301989888⟩, 25, [], 25⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16567570 301989888 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1862 (mod 32768): B = 17166610 (mod 301989888), clock 25, endpoint 2446991 + 43046721 z. -/
def route9 : Chain :=
  ⟨⟨17166610, 301989888⟩, 25, [], 25⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17166610 301989888 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 2239 (mod 32768): B = 20641042 (mod 301989888), clock 25, endpoint 980750 + 14348907 z. -/
def route10 : Chain :=
  ⟨⟨20641042, 301989888⟩, 25, [], 25⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20641042 301989888 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 2617 (mod 32768): B = 24124690 (mod 301989888), clock 25, endpoint 3438821 + 43046721 z. -/
def route11 : Chain :=
  ⟨⟨24124690, 301989888⟩, 25, [], 25⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24124690 301989888 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 2842 (mod 32768): B = 26198290 (mod 301989888), clock 25, endpoint 3734399 + 43046721 z. -/
def route12 : Chain :=
  ⟨⟨26198290, 301989888⟩, 25, [], 25⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26198290 301989888 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 2901 (mod 32768): B = 26742034 (mod 301989888), clock 25, endpoint 3811907 + 43046721 z. -/
def route13 : Chain :=
  ⟨⟨26742034, 301989888⟩, 25, [], 25⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26742034 301989888 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 2946 (mod 32768): B = 27156754 (mod 301989888), clock 25, endpoint 1290341 + 14348907 z. -/
def route14 : Chain :=
  ⟨⟨27156754, 301989888⟩, 25, [], 25⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27156754 301989888 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 3087 (mod 32768): B = 28456210 (mod 301989888), clock 25, endpoint 450695 + 4782969 z. -/
def route15 : Chain :=
  ⟨⟨28456210, 301989888⟩, 25, [], 25⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28456210 301989888 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 3182 (mod 32768): B = 29331730 (mod 301989888), clock 25, endpoint 4181051 + 43046721 z. -/
def route16 : Chain :=
  ⟨⟨29331730, 301989888⟩, 25, [], 25⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29331730 301989888 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 3437 (mod 32768): B = 31681810 (mod 301989888), clock 25, endpoint 4516040 + 43046721 z. -/
def route17 : Chain :=
  ⟨⟨31681810, 301989888⟩, 25, [], 25⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31681810 301989888 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 3577 (mod 32768): B = 32972050 (mod 301989888), clock 25, endpoint 4699955 + 43046721 z. -/
def route18 : Chain :=
  ⟨⟨32972050, 301989888⟩, 25, [], 25⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32972050 301989888 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 3621 (mod 32768): B = 33377554 (mod 301989888), clock 25, endpoint 14273273 + 129140163 z. -/
def route19 : Chain :=
  ⟨⟨33377554, 301989888⟩, 25, [], 25⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33377554 301989888 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 4114 (mod 32768): B = 37921042 (mod 301989888), clock 25, endpoint 5405402 + 43046721 z. -/
def route20 : Chain :=
  ⟨⟨37921042, 301989888⟩, 25, [], 25⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37921042 301989888 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 4389 (mod 32768): B = 40455442 (mod 301989888), clock 25, endpoint 1922222 + 14348907 z. -/
def route21 : Chain :=
  ⟨⟨40455442, 301989888⟩, 25, [], 25⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40455442 301989888 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 4638 (mod 32768): B = 42750226 (mod 301989888), clock 25, endpoint 18281315 + 129140163 z. -/
def route22 : Chain :=
  ⟨⟨42750226, 301989888⟩, 25, [], 25⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42750226 301989888 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 4680 (mod 32768): B = 43137298 (mod 301989888), clock 25, endpoint 6148946 + 43046721 z. -/
def route23 : Chain :=
  ⟨⟨43137298, 301989888⟩, 25, [], 25⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43137298 301989888 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 5009 (mod 32768): B = 46169362 (mod 301989888), clock 25, endpoint 2193716 + 14348907 z. -/
def route24 : Chain :=
  ⟨⟨46169362, 301989888⟩, 25, [], 25⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46169362 301989888 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 5274 (mod 32768): B = 48611602 (mod 301989888), clock 25, endpoint 6929273 + 43046721 z. -/
def route25 : Chain :=
  ⟨⟨48611602, 301989888⟩, 25, [], 25⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48611602 301989888 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 5330 (mod 32768): B = 49127698 (mod 301989888), clock 25, endpoint 7002839 + 43046721 z. -/
def route26 : Chain :=
  ⟨⟨49127698, 301989888⟩, 25, [], 25⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49127698 301989888 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 5406 (mod 32768): B = 49828114 (mod 301989888), clock 25, endpoint 2367560 + 14348907 z. -/
def route27 : Chain :=
  ⟨⟨49828114, 301989888⟩, 25, [], 25⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49828114 301989888 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 5813 (mod 32768): B = 53579026 (mod 301989888), clock 25, endpoint 7637348 + 43046721 z. -/
def route28 : Chain :=
  ⟨⟨53579026, 301989888⟩, 25, [], 25⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53579026 301989888 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 5824 (mod 32768): B = 53680402 (mod 301989888), clock 25, endpoint 22955393 + 129140163 z. -/
def route29 : Chain :=
  ⟨⟨53680402, 301989888⟩, 25, [], 25⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53680402 301989888 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 6272 (mod 32768): B = 57809170 (mod 301989888), clock 25, endpoint 8240327 + 43046721 z. -/
def route30 : Chain :=
  ⟨⟨57809170, 301989888⟩, 25, [], 25⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57809170 301989888 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 6633 (mod 32768): B = 61136146 (mod 301989888), clock 25, endpoint 8714567 + 43046721 z. -/
def route31 : Chain :=
  ⟨⟨61136146, 301989888⟩, 25, [], 25⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61136146 301989888 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 6724 (mod 32768): B = 61974802 (mod 301989888), clock 25, endpoint 8834111 + 43046721 z. -/
def route32 : Chain :=
  ⟨⟨61974802, 301989888⟩, 25, [], 25⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61974802 301989888 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 6801 (mod 32768): B = 62684434 (mod 301989888), clock 25, endpoint 8935265 + 43046721 z. -/
def route33 : Chain :=
  ⟨⟨62684434, 301989888⟩, 25, [], 25⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62684434 301989888 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 6809 (mod 32768): B = 62758162 (mod 301989888), clock 25, endpoint 8945774 + 43046721 z. -/
def route34 : Chain :=
  ⟨⟨62758162, 301989888⟩, 25, [], 25⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62758162 301989888 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 6885 (mod 32768): B = 63458578 (mod 301989888), clock 25, endpoint 81410528 + 387420489 z. -/
def route35 : Chain :=
  ⟨⟨63458578, 301989888⟩, 25, [], 25⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63458578 301989888 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 6914 (mod 32768): B = 63725842 (mod 301989888), clock 25, endpoint 9083711 + 43046721 z. -/
def route36 : Chain :=
  ⟨⟨63725842, 301989888⟩, 25, [], 25⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63725842 301989888 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 6965 (mod 32768): B = 64195858 (mod 301989888), clock 25, endpoint 3050237 + 14348907 z. -/
def route37 : Chain :=
  ⟨⟨64195858, 301989888⟩, 25, [], 25⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64195858 301989888 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 7040 (mod 32768): B = 64887058 (mod 301989888), clock 25, endpoint 27747704 + 129140163 z. -/
def route38 : Chain :=
  ⟨⟨64887058, 301989888⟩, 25, [], 25⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64887058 301989888 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 7410 (mod 32768): B = 68296978 (mod 301989888), clock 25, endpoint 29205890 + 129140163 z. -/
def route39 : Chain :=
  ⟨⟨68296978, 301989888⟩, 25, [], 25⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68296978 301989888 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 7453 (mod 32768): B = 68693266 (mod 301989888), clock 25, endpoint 9791786 + 43046721 z. -/
def route40 : Chain :=
  ⟨⟨68693266, 301989888⟩, 25, [], 25⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68693266 301989888 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 7469 (mod 32768): B = 68840722 (mod 301989888), clock 25, endpoint 3270935 + 14348907 z. -/
def route41 : Chain :=
  ⟨⟨68840722, 301989888⟩, 25, [], 25⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68840722 301989888 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 7582 (mod 32768): B = 69882130 (mod 301989888), clock 25, endpoint 3320417 + 14348907 z. -/
def route42 : Chain :=
  ⟨⟨69882130, 301989888⟩, 25, [], 25⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69882130 301989888 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 7613 (mod 32768): B = 70167826 (mod 301989888), clock 25, endpoint 1111331 + 4782969 z. -/
def route43 : Chain :=
  ⟨⟨70167826, 301989888⟩, 25, [], 25⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70167826 301989888 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 7634 (mod 32768): B = 70361362 (mod 301989888), clock 25, endpoint 30088685 + 129140163 z. -/
def route44 : Chain :=
  ⟨⟨70361362, 301989888⟩, 25, [], 25⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70361362 301989888 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 7753 (mod 32768): B = 71458066 (mod 301989888), clock 25, endpoint 3395297 + 14348907 z. -/
def route45 : Chain :=
  ⟨⟨71458066, 301989888⟩, 25, [], 25⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71458066 301989888 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 8129 (mod 32768): B = 74923282 (mod 301989888), clock 25, endpoint 10679834 + 43046721 z. -/
def route46 : Chain :=
  ⟨⟨74923282, 301989888⟩, 25, [], 25⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74923282 301989888 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 8463 (mod 32768): B = 78001426 (mod 301989888), clock 25, endpoint 3706202 + 14348907 z. -/
def route47 : Chain :=
  ⟨⟨78001426, 301989888⟩, 25, [], 25⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78001426 301989888 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 8610 (mod 32768): B = 79356178 (mod 301989888), clock 25, endpoint 11311715 + 43046721 z. -/
def route48 : Chain :=
  ⟨⟨79356178, 301989888⟩, 25, [], 25⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79356178 301989888 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 8637 (mod 32768): B = 79605010 (mod 301989888), clock 25, endpoint 3782396 + 14348907 z. -/
def route49 : Chain :=
  ⟨⟨79605010, 301989888⟩, 25, [], 25⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79605010 301989888 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 9093 (mod 32768): B = 83807506 (mod 301989888), clock 25, endpoint 11946224 + 43046721 z. -/
def route50 : Chain :=
  ⟨⟨83807506, 301989888⟩, 25, [], 25⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83807506 301989888 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 9261 (mod 32768): B = 85355794 (mod 301989888), clock 25, endpoint 12166922 + 43046721 z. -/
def route51 : Chain :=
  ⟨⟨85355794, 301989888⟩, 25, [], 25⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85355794 301989888 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 9374 (mod 32768): B = 86397202 (mod 301989888), clock 25, endpoint 12315368 + 43046721 z. -/
def route52 : Chain :=
  ⟨⟨86397202, 301989888⟩, 25, [], 25⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 86397202 301989888 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 9647 (mod 32768): B = 88913170 (mod 301989888), clock 25, endpoint 1408223 + 4782969 z. -/
def route53 : Chain :=
  ⟨⟨88913170, 301989888⟩, 25, [], 25⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88913170 301989888 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 9769 (mod 32768): B = 90037522 (mod 301989888), clock 25, endpoint 12834272 + 43046721 z. -/
def route54 : Chain :=
  ⟨⟨90037522, 301989888⟩, 25, [], 25⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90037522 301989888 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 10194 (mod 32768): B = 93954322 (mod 301989888), clock 25, endpoint 13392587 + 43046721 z. -/
def route55 : Chain :=
  ⟨⟨93954322, 301989888⟩, 25, [], 25⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93954322 301989888 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 10197 (mod 32768): B = 93981970 (mod 301989888), clock 25, endpoint 13396529 + 43046721 z. -/
def route56 : Chain :=
  ⟨⟨93981970, 301989888⟩, 25, [], 25⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93981970 301989888 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 10259 (mod 32768): B = 94553362 (mod 301989888), clock 25, endpoint 13477976 + 43046721 z. -/
def route57 : Chain :=
  ⟨⟨94553362, 301989888⟩, 25, [], 25⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94553362 301989888 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 10381 (mod 32768): B = 95677714 (mod 301989888), clock 25, endpoint 4546082 + 14348907 z. -/
def route58 : Chain :=
  ⟨⟨95677714, 301989888⟩, 25, [], 25⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95677714 301989888 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 10489 (mod 32768): B = 96673042 (mod 301989888), clock 25, endpoint 41340368 + 129140163 z. -/
def route59 : Chain :=
  ⟨⟨96673042, 301989888⟩, 25, [], 25⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96673042 301989888 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 10720 (mod 32768): B = 98801938 (mod 301989888), clock 25, endpoint 4694528 + 14348907 z. -/
def route60 : Chain :=
  ⟨⟨98801938, 301989888⟩, 25, [], 25⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98801938 301989888 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 10733 (mod 32768): B = 98921746 (mod 301989888), clock 25, endpoint 14100662 + 43046721 z. -/
def route61 : Chain :=
  ⟨⟨98921746, 301989888⟩, 25, [], 25⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98921746 301989888 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 11154 (mod 32768): B = 102801682 (mod 301989888), clock 25, endpoint 14653721 + 43046721 z. -/
def route62 : Chain :=
  ⟨⟨102801682, 301989888⟩, 25, [], 25⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102801682 301989888 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 11700 (mod 32768): B = 107833618 (mod 301989888), clock 25, endpoint 15370991 + 43046721 z. -/
def route63 : Chain :=
  ⟨⟨107833618, 301989888⟩, 25, [], 25⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107833618 301989888 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 11965 (mod 32768): B = 110275858 (mod 301989888), clock 25, endpoint 1746569 + 4782969 z. -/
def route64 : Chain :=
  ⟨⟨110275858, 301989888⟩, 25, [], 25⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110275858 301989888 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 12073 (mod 32768): B = 111271186 (mod 301989888), clock 25, endpoint 47582984 + 129140163 z. -/
def route65 : Chain :=
  ⟨⟨111271186, 301989888⟩, 25, [], 25⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111271186 301989888 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 12229 (mod 32768): B = 112708882 (mod 301989888), clock 25, endpoint 16065929 + 43046721 z. -/
def route66 : Chain :=
  ⟨⟨112708882, 301989888⟩, 25, [], 25⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112708882 301989888 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 12455 (mod 32768): B = 114791698 (mod 301989888), clock 25, endpoint 1818092 + 4782969 z. -/
def route67 : Chain :=
  ⟨⟨114791698, 301989888⟩, 25, [], 25⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114791698 301989888 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 12512 (mod 32768): B = 115317010 (mod 301989888), clock 25, endpoint 16437701 + 43046721 z. -/
def route68 : Chain :=
  ⟨⟨115317010, 301989888⟩, 25, [], 25⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115317010 301989888 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 12586 (mod 32768): B = 115998994 (mod 301989888), clock 25, endpoint 5511638 + 14348907 z. -/
def route69 : Chain :=
  ⟨⟨115998994, 301989888⟩, 25, [], 25⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115998994 301989888 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 13401 (mod 32768): B = 123510034 (mod 301989888), clock 25, endpoint 52816691 + 129140163 z. -/
def route70 : Chain :=
  ⟨⟨123510034, 301989888⟩, 25, [], 25⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123510034 301989888 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 13406 (mod 32768): B = 123556114 (mod 301989888), clock 25, endpoint 5870711 + 14348907 z. -/
def route71 : Chain :=
  ⟨⟨123556114, 301989888⟩, 25, [], 25⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123556114 301989888 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 13661 (mod 32768): B = 125906194 (mod 301989888), clock 25, endpoint 5982374 + 14348907 z. -/
def route72 : Chain :=
  ⟨⟨125906194, 301989888⟩, 25, [], 25⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125906194 301989888 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 13699 (mod 32768): B = 126256402 (mod 301989888), clock 25, endpoint 17997041 + 43046721 z. -/
def route73 : Chain :=
  ⟨⟨126256402, 301989888⟩, 25, [], 25⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126256402 301989888 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 13803 (mod 32768): B = 127214866 (mod 301989888), clock 25, endpoint 6044555 + 14348907 z. -/
def route74 : Chain :=
  ⟨⟨127214866, 301989888⟩, 25, [], 25⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127214866 301989888 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 13813 (mod 32768): B = 127307026 (mod 301989888), clock 25, endpoint 18146801 + 43046721 z. -/
def route75 : Chain :=
  ⟨⟨127307026, 301989888⟩, 25, [], 25⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127307026 301989888 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 13849 (mod 32768): B = 127638802 (mod 301989888), clock 25, endpoint 18194093 + 43046721 z. -/
def route76 : Chain :=
  ⟨⟨127638802, 301989888⟩, 25, [], 25⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127638802 301989888 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 14127 (mod 32768): B = 130200850 (mod 301989888), clock 25, endpoint 2062145 + 4782969 z. -/
def route77 : Chain :=
  ⟨⟨130200850, 301989888⟩, 25, [], 25⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 130200850 301989888 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 14210 (mod 32768): B = 130965778 (mod 301989888), clock 25, endpoint 18668333 + 43046721 z. -/
def route78 : Chain :=
  ⟨⟨130965778, 301989888⟩, 25, [], 25⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 130965778 301989888 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 14378 (mod 32768): B = 132514066 (mod 301989888), clock 25, endpoint 18889031 + 43046721 z. -/
def route79 : Chain :=
  ⟨⟨132514066, 301989888⟩, 25, [], 25⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132514066 301989888 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 14386 (mod 32768): B = 132587794 (mod 301989888), clock 25, endpoint 18899540 + 43046721 z. -/
def route80 : Chain :=
  ⟨⟨132587794, 301989888⟩, 25, [], 25⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132587794 301989888 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 14406 (mod 32768): B = 132772114 (mod 301989888), clock 25, endpoint 18925814 + 43046721 z. -/
def route81 : Chain :=
  ⟨⟨132772114, 301989888⟩, 25, [], 25⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132772114 301989888 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 14533 (mod 32768): B = 133942546 (mod 301989888), clock 25, endpoint 57277955 + 129140163 z. -/
def route82 : Chain :=
  ⟨⟨133942546, 301989888⟩, 25, [], 25⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133942546 301989888 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 14633 (mod 32768): B = 134864146 (mod 301989888), clock 25, endpoint 19224020 + 43046721 z. -/
def route83 : Chain :=
  ⟨⟨134864146, 301989888⟩, 25, [], 25⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 134864146 301989888 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 15041 (mod 32768): B = 138624274 (mod 301989888), clock 25, endpoint 59280005 + 129140163 z. -/
def route84 : Chain :=
  ⟨⟨138624274, 301989888⟩, 25, [], 25⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138624274 301989888 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 15101 (mod 32768): B = 139177234 (mod 301989888), clock 25, endpoint 59516471 + 129140163 z. -/
def route85 : Chain :=
  ⟨⟨139177234, 301989888⟩, 25, [], 25⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139177234 301989888 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 15198 (mod 32768): B = 140071186 (mod 301989888), clock 25, endpoint 19966250 + 43046721 z. -/
def route86 : Chain :=
  ⟨⟨140071186, 301989888⟩, 25, [], 25⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140071186 301989888 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 15330 (mod 32768): B = 141287698 (mod 301989888), clock 25, endpoint 6713219 + 14348907 z. -/
def route87 : Chain :=
  ⟨⟨141287698, 301989888⟩, 25, [], 25⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141287698 301989888 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 15376 (mod 32768): B = 141711634 (mod 301989888), clock 25, endpoint 20200085 + 43046721 z. -/
def route88 : Chain :=
  ⟨⟨141711634, 301989888⟩, 25, [], 25⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141711634 301989888 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 15489 (mod 32768): B = 142753042 (mod 301989888), clock 25, endpoint 20348531 + 43046721 z. -/
def route89 : Chain :=
  ⟨⟨142753042, 301989888⟩, 25, [], 25⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142753042 301989888 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 15653 (mod 32768): B = 144264466 (mod 301989888), clock 25, endpoint 20563976 + 43046721 z. -/
def route90 : Chain :=
  ⟨⟨144264466, 301989888⟩, 25, [], 25⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144264466 301989888 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 15706 (mod 32768): B = 144752914 (mod 301989888), clock 25, endpoint 20633600 + 43046721 z. -/
def route91 : Chain :=
  ⟨⟨144752914, 301989888⟩, 25, [], 25⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144752914 301989888 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 15828 (mod 32768): B = 145877266 (mod 301989888), clock 25, endpoint 20793869 + 43046721 z. -/
def route92 : Chain :=
  ⟨⟨145877266, 301989888⟩, 25, [], 25⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145877266 301989888 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 15979 (mod 32768): B = 147268882 (mod 301989888), clock 25, endpoint 6997412 + 14348907 z. -/
def route93 : Chain :=
  ⟨⟨147268882, 301989888⟩, 25, [], 25⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147268882 301989888 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 16257 (mod 32768): B = 149830930 (mod 301989888), clock 25, endpoint 64072316 + 129140163 z. -/
def route94 : Chain :=
  ⟨⟨149830930, 301989888⟩, 25, [], 25⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149830930 301989888 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 16318 (mod 32768): B = 150393106 (mod 301989888), clock 25, endpoint 7145858 + 14348907 z. -/
def route95 : Chain :=
  ⟨⟨150393106, 301989888⟩, 25, [], 25⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150393106 301989888 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 16544 (mod 32768): B = 152475922 (mod 301989888), clock 25, endpoint 7244822 + 14348907 z. -/
def route96 : Chain :=
  ⟨⟨152475922, 301989888⟩, 25, [], 25⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 152475922 301989888 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 16596 (mod 32768): B = 152955154 (mod 301989888), clock 25, endpoint 65408330 + 129140163 z. -/
def route97 : Chain :=
  ⟨⟨152955154, 301989888⟩, 25, [], 25⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 152955154 301989888 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 16670 (mod 32768): B = 153637138 (mod 301989888), clock 25, endpoint 21899990 + 43046721 z. -/
def route98 : Chain :=
  ⟨⟨153637138, 301989888⟩, 25, [], 25⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 153637138 301989888 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 17093 (mod 32768): B = 157535506 (mod 301989888), clock 25, endpoint 22455677 + 43046721 z. -/
def route99 : Chain :=
  ⟨⟨157535506, 301989888⟩, 25, [], 25⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 157535506 301989888 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 17346 (mod 32768): B = 159867154 (mod 301989888), clock 25, endpoint 22788038 + 43046721 z. -/
def route100 : Chain :=
  ⟨⟨159867154, 301989888⟩, 25, [], 25⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 159867154 301989888 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 17590 (mod 32768): B = 162115858 (mod 301989888), clock 25, endpoint 7702859 + 14348907 z. -/
def route101 : Chain :=
  ⟨⟨162115858, 301989888⟩, 25, [], 25⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 162115858 301989888 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 18066 (mod 32768): B = 166502674 (mod 301989888), clock 25, endpoint 71201666 + 129140163 z. -/
def route102 : Chain :=
  ⟨⟨166502674, 301989888⟩, 25, [], 25⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 166502674 301989888 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 18397 (mod 32768): B = 169553170 (mod 301989888), clock 25, endpoint 24168719 + 43046721 z. -/
def route103 : Chain :=
  ⟨⟨169553170, 301989888⟩, 25, [], 25⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 169553170 301989888 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 18665 (mod 32768): B = 172023058 (mod 301989888), clock 25, endpoint 8173595 + 14348907 z. -/
def route104 : Chain :=
  ⟨⟨172023058, 301989888⟩, 25, [], 25⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 172023058 301989888 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 18816 (mod 32768): B = 173414674 (mod 301989888), clock 25, endpoint 24719150 + 43046721 z. -/
def route105 : Chain :=
  ⟨⟨173414674, 301989888⟩, 25, [], 25⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 173414674 301989888 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 18919 (mod 32768): B = 174363922 (mod 301989888), clock 25, endpoint 2761607 + 4782969 z. -/
def route106 : Chain :=
  ⟨⟨174363922, 301989888⟩, 25, [], 25⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 174363922 301989888 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 19093 (mod 32768): B = 175967506 (mod 301989888), clock 25, endpoint 2787005 + 4782969 z. -/
def route107 : Chain :=
  ⟨⟨175967506, 301989888⟩, 25, [], 25⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 175967506 301989888 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 19259 (mod 32768): B = 177497362 (mod 301989888), clock 25, endpoint 8433704 + 14348907 z. -/
def route108 : Chain :=
  ⟨⟨177497362, 301989888⟩, 25, [], 25⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 177497362 301989888 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 19487 (mod 32768): B = 179598610 (mod 301989888), clock 25, endpoint 2844515 + 4782969 z. -/
def route109 : Chain :=
  ⟨⟨179598610, 301989888⟩, 25, [], 25⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 179598610 301989888 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 19650 (mod 32768): B = 181100818 (mod 301989888), clock 25, endpoint 77444282 + 129140163 z. -/
def route110 : Chain :=
  ⟨⟨181100818, 301989888⟩, 25, [], 25⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 181100818 301989888 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 19937 (mod 32768): B = 183745810 (mod 301989888), clock 25, endpoint 8730596 + 14348907 z. -/
def route111 : Chain :=
  ⟨⟨183745810, 301989888⟩, 25, [], 25⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 183745810 301989888 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 20117 (mod 32768): B = 185404690 (mod 301989888), clock 25, endpoint 8809418 + 14348907 z. -/
def route112 : Chain :=
  ⟨⟨185404690, 301989888⟩, 25, [], 25⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 185404690 301989888 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 20511 (mod 32768): B = 189035794 (mod 301989888), clock 25, endpoint 8981948 + 14348907 z. -/
def route113 : Chain :=
  ⟨⟨189035794, 301989888⟩, 25, [], 25⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 189035794 301989888 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 20655 (mod 32768): B = 190362898 (mod 301989888), clock 25, endpoint 3015002 + 4782969 z. -/
def route114 : Chain :=
  ⟨⟨190362898, 301989888⟩, 25, [], 25⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 190362898 301989888 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 20701 (mod 32768): B = 190786834 (mod 301989888), clock 25, endpoint 3021716 + 4782969 z. -/
def route115 : Chain :=
  ⟨⟨190786834, 301989888⟩, 25, [], 25⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 190786834 301989888 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 20974 (mod 32768): B = 193302802 (mod 301989888), clock 25, endpoint 27554075 + 43046721 z. -/
def route116 : Chain :=
  ⟨⟨193302802, 301989888⟩, 25, [], 25⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193302802 301989888 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 20978 (mod 32768): B = 193339666 (mod 301989888), clock 25, endpoint 82677989 + 129140163 z. -/
def route117 : Chain :=
  ⟨⟨193339666, 301989888⟩, 25, [], 25⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193339666 301989888 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 21096 (mod 32768): B = 194427154 (mod 301989888), clock 25, endpoint 9238115 + 14348907 z. -/
def route118 : Chain :=
  ⟨⟨194427154, 301989888⟩, 25, [], 25⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 194427154 301989888 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 21125 (mod 32768): B = 194694418 (mod 301989888), clock 25, endpoint 9250814 + 14348907 z. -/
def route119 : Chain :=
  ⟨⟨194694418, 301989888⟩, 25, [], 25⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 194694418 301989888 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 21157 (mod 32768): B = 194989330 (mod 301989888), clock 25, endpoint 9264827 + 14348907 z. -/
def route120 : Chain :=
  ⟨⟨194989330, 301989888⟩, 25, [], 25⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 194989330 301989888 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 21248 (mod 32768): B = 195827986 (mod 301989888), clock 25, endpoint 27914024 + 43046721 z. -/
def route121 : Chain :=
  ⟨⟨195827986, 301989888⟩, 25, [], 25⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 195827986 301989888 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 21426 (mod 32768): B = 197468434 (mod 301989888), clock 25, endpoint 28147859 + 43046721 z. -/
def route122 : Chain :=
  ⟨⟨197468434, 301989888⟩, 25, [], 25⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 197468434 301989888 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 21652 (mod 32768): B = 199551250 (mod 301989888), clock 25, endpoint 28444751 + 43046721 z. -/
def route123 : Chain :=
  ⟨⟨199551250, 301989888⟩, 25, [], 25⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 199551250 301989888 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 21729 (mod 32768): B = 200260882 (mod 301989888), clock 25, endpoint 28545905 + 43046721 z. -/
def route124 : Chain :=
  ⟨⟨200260882, 301989888⟩, 25, [], 25⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 200260882 301989888 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 21897 (mod 32768): B = 201809170 (mod 301989888), clock 25, endpoint 258899429 + 387420489 z. -/
def route125 : Chain :=
  ⟨⟨201809170, 301989888⟩, 25, [], 25⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 201809170 301989888 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 22210 (mod 32768): B = 204693778 (mod 301989888), clock 25, endpoint 29177786 + 43046721 z. -/
def route126 : Chain :=
  ⟨⟨204693778, 301989888⟩, 25, [], 25⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 204693778 301989888 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 22618 (mod 32768): B = 208453906 (mod 301989888), clock 25, endpoint 89141303 + 129140163 z. -/
def route127 : Chain :=
  ⟨⟨208453906, 301989888⟩, 25, [], 25⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 208453906 301989888 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 22803 (mod 32768): B = 210158866 (mod 301989888), clock 25, endpoint 29956799 + 43046721 z. -/
def route128 : Chain :=
  ⟨⟨210158866, 301989888⟩, 25, [], 25⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 210158866 301989888 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 22888 (mod 32768): B = 210942226 (mod 301989888), clock 25, endpoint 30068462 + 43046721 z. -/
def route129 : Chain :=
  ⟨⟨210942226, 301989888⟩, 25, [], 25⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 210942226 301989888 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 23066 (mod 32768): B = 212582674 (mod 301989888), clock 25, endpoint 30302297 + 43046721 z. -/
def route130 : Chain :=
  ⟨⟨212582674, 301989888⟩, 25, [], 25⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 212582674 301989888 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 23369 (mod 32768): B = 215375122 (mod 301989888), clock 25, endpoint 30700343 + 43046721 z. -/
def route131 : Chain :=
  ⟨⟨215375122, 301989888⟩, 25, [], 25⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 215375122 301989888 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 23834 (mod 32768): B = 219660562 (mod 301989888), clock 25, endpoint 93933614 + 129140163 z. -/
def route132 : Chain :=
  ⟨⟨219660562, 301989888⟩, 25, [], 25⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 219660562 301989888 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 23839 (mod 32768): B = 219706642 (mod 301989888), clock 25, endpoint 3479753 + 4782969 z. -/
def route133 : Chain :=
  ⟨⟨219706642, 301989888⟩, 25, [], 25⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 219706642 301989888 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 23855 (mod 32768): B = 219854098 (mod 301989888), clock 25, endpoint 10446266 + 14348907 z. -/
def route134 : Chain :=
  ⟨⟨219854098, 301989888⟩, 25, [], 25⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 219854098 301989888 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 23886 (mod 32768): B = 220139794 (mod 301989888), clock 25, endpoint 31379516 + 43046721 z. -/
def route135 : Chain :=
  ⟨⟨220139794, 301989888⟩, 25, [], 25⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 220139794 301989888 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 24593 (mod 32768): B = 226655506 (mod 301989888), clock 25, endpoint 32308289 + 43046721 z. -/
def route136 : Chain :=
  ⟨⟨226655506, 301989888⟩, 25, [], 25⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 226655506 301989888 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 24957 (mod 32768): B = 230010130 (mod 301989888), clock 25, endpoint 32786471 + 43046721 z. -/
def route137 : Chain :=
  ⟨⟨230010130, 301989888⟩, 25, [], 25⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 230010130 301989888 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 24973 (mod 32768): B = 230157586 (mod 301989888), clock 25, endpoint 10935830 + 14348907 z. -/
def route138 : Chain :=
  ⟨⟨230157586, 301989888⟩, 25, [], 25⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 230157586 301989888 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 25067 (mod 32768): B = 231023890 (mod 301989888), clock 25, endpoint 32930975 + 43046721 z. -/
def route139 : Chain :=
  ⟨⟨231023890, 301989888⟩, 25, [], 25⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 231023890 301989888 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 25141 (mod 32768): B = 231705874 (mod 301989888), clock 25, endpoint 11009396 + 14348907 z. -/
def route140 : Chain :=
  ⟨⟨231705874, 301989888⟩, 25, [], 25⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 231705874 301989888 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 25761 (mod 32768): B = 237419794 (mod 301989888), clock 25, endpoint 11280890 + 14348907 z. -/
def route141 : Chain :=
  ⟨⟨237419794, 301989888⟩, 25, [], 25⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 237419794 301989888 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 26077 (mod 32768): B = 240332050 (mod 301989888), clock 25, endpoint 11419265 + 14348907 z. -/
def route142 : Chain :=
  ⟨⟨240332050, 301989888⟩, 25, [], 25⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 240332050 301989888 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 26242 (mod 32768): B = 241852690 (mod 301989888), clock 25, endpoint 11491517 + 14348907 z. -/
def route143 : Chain :=
  ⟨⟨241852690, 301989888⟩, 25, [], 25⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 241852690 301989888 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 26252 (mod 32768): B = 241944850 (mod 301989888), clock 25, endpoint 34487687 + 43046721 z. -/
def route144 : Chain :=
  ⟨⟨241944850, 301989888⟩, 25, [], 25⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 241944850 301989888 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 26633 (mod 32768): B = 245456146 (mod 301989888), clock 25, endpoint 104964599 + 129140163 z. -/
def route145 : Chain :=
  ⟨⟨245456146, 301989888⟩, 25, [], 25⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 245456146 301989888 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 26725 (mod 32768): B = 246304018 (mod 301989888), clock 25, endpoint 3901007 + 4782969 z. -/
def route146 : Chain :=
  ⟨⟨246304018, 301989888⟩, 25, [], 25⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 246304018 301989888 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 26807 (mod 32768): B = 247059730 (mod 301989888), clock 25, endpoint 11738927 + 14348907 z. -/
def route147 : Chain :=
  ⟨⟨247059730, 301989888⟩, 25, [], 25⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 247059730 301989888 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 26920 (mod 32768): B = 248101138 (mod 301989888), clock 25, endpoint 11788409 + 14348907 z. -/
def route148 : Chain :=
  ⟨⟨248101138, 301989888⟩, 25, [], 25⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 248101138 301989888 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 27053 (mod 32768): B = 249326866 (mod 301989888), clock 25, endpoint 35539946 + 43046721 z. -/
def route149 : Chain :=
  ⟨⟨249326866, 301989888⟩, 25, [], 25⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 249326866 301989888 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 27261 (mod 32768): B = 251243794 (mod 301989888), clock 25, endpoint 3979244 + 4782969 z. -/
def route150 : Chain :=
  ⟨⟨251243794, 301989888⟩, 25, [], 25⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 251243794 301989888 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 27514 (mod 32768): B = 253575442 (mod 301989888), clock 25, endpoint 12048518 + 14348907 z. -/
def route151 : Chain :=
  ⟨⟨253575442, 301989888⟩, 25, [], 25⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 253575442 301989888 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 28033 (mod 32768): B = 258358546 (mod 301989888), clock 25, endpoint 36827354 + 43046721 z. -/
def route152 : Chain :=
  ⟨⟨258358546, 301989888⟩, 25, [], 25⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 258358546 301989888 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 28137 (mod 32768): B = 259317010 (mod 301989888), clock 25, endpoint 12321326 + 14348907 z. -/
def route153 : Chain :=
  ⟨⟨259317010, 301989888⟩, 25, [], 25⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 259317010 301989888 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 28253 (mod 32768): B = 260386066 (mod 301989888), clock 25, endpoint 12372122 + 14348907 z. -/
def route154 : Chain :=
  ⟨⟨260386066, 301989888⟩, 25, [], 25⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 260386066 301989888 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 28372 (mod 32768): B = 261482770 (mod 301989888), clock 25, endpoint 37272692 + 43046721 z. -/
def route155 : Chain :=
  ⟨⟨261482770, 301989888⟩, 25, [], 25⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 261482770 301989888 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 28560 (mod 32768): B = 263215378 (mod 301989888), clock 25, endpoint 12506555 + 14348907 z. -/
def route156 : Chain :=
  ⟨⟨263215378, 301989888⟩, 25, [], 25⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 263215378 301989888 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 28957 (mod 32768): B = 266874130 (mod 301989888), clock 25, endpoint 12680399 + 14348907 z. -/
def route157 : Chain :=
  ⟨⟨266874130, 301989888⟩, 25, [], 25⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 266874130 301989888 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 29305 (mod 32768): B = 270081298 (mod 301989888), clock 25, endpoint 38498357 + 43046721 z. -/
def route158 : Chain :=
  ⟨⟨270081298, 301989888⟩, 25, [], 25⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 270081298 301989888 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 29306 (mod 32768): B = 270090514 (mod 301989888), clock 25, endpoint 38499671 + 43046721 z. -/
def route159 : Chain :=
  ⟨⟨270090514, 301989888⟩, 25, [], 25⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 270090514 301989888 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 29474 (mod 32768): B = 271638802 (mod 301989888), clock 25, endpoint 348483323 + 387420489 z. -/
def route160 : Chain :=
  ⟨⟨271638802, 301989888⟩, 25, [], 25⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 271638802 301989888 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 30352 (mod 32768): B = 279730450 (mod 301989888), clock 25, endpoint 39873782 + 43046721 z. -/
def route161 : Chain :=
  ⟨⟨279730450, 301989888⟩, 25, [], 25⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 279730450 301989888 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 30455 (mod 32768): B = 280679698 (mod 301989888), clock 25, endpoint 13336364 + 14348907 z. -/
def route162 : Chain :=
  ⟨⟨280679698, 301989888⟩, 25, [], 25⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 280679698 301989888 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 30465 (mod 32768): B = 280771858 (mod 301989888), clock 25, endpoint 40022228 + 43046721 z. -/
def route163 : Chain :=
  ⟨⟨280771858, 301989888⟩, 25, [], 25⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 280771858 301989888 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 30521 (mod 32768): B = 281287954 (mod 301989888), clock 25, endpoint 40095794 + 43046721 z. -/
def route164 : Chain :=
  ⟨⟨281287954, 301989888⟩, 25, [], 25⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 281287954 301989888 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 30523 (mod 32768): B = 281306386 (mod 301989888), clock 25, endpoint 40098422 + 43046721 z. -/
def route165 : Chain :=
  ⟨⟨281306386, 301989888⟩, 25, [], 25⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 281306386 301989888 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 30571 (mod 32768): B = 281748754 (mod 301989888), clock 25, endpoint 13387160 + 14348907 z. -/
def route166 : Chain :=
  ⟨⟨281748754, 301989888⟩, 25, [], 25⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 281748754 301989888 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 30597 (mod 32768): B = 281988370 (mod 301989888), clock 25, endpoint 13398545 + 14348907 z. -/
def route167 : Chain :=
  ⟨⟨281988370, 301989888⟩, 25, [], 25⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 281988370 301989888 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 30767 (mod 32768): B = 283555090 (mod 301989888), clock 25, endpoint 1496999 + 1594323 z. -/
def route168 : Chain :=
  ⟨⟨283555090, 301989888⟩, 25, [], 25⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 283555090 301989888 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 30804 (mod 32768): B = 283896082 (mod 301989888), clock 25, endpoint 40467566 + 43046721 z. -/
def route169 : Chain :=
  ⟨⟨283896082, 301989888⟩, 25, [], 25⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 283896082 301989888 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 30910 (mod 32768): B = 284872978 (mod 301989888), clock 25, endpoint 13535606 + 14348907 z. -/
def route170 : Chain :=
  ⟨⟨284872978, 301989888⟩, 25, [], 25⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 284872978 301989888 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 30946 (mod 32768): B = 285204754 (mod 301989888), clock 25, endpoint 40654109 + 43046721 z. -/
def route171 : Chain :=
  ⟨⟨285204754, 301989888⟩, 25, [], 25⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 285204754 301989888 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 30965 (mod 32768): B = 285379858 (mod 301989888), clock 25, endpoint 13559690 + 14348907 z. -/
def route172 : Chain :=
  ⟨⟨285379858, 301989888⟩, 25, [], 25⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 285379858 301989888 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 30997 (mod 32768): B = 285674770 (mod 301989888), clock 25, endpoint 13573703 + 14348907 z. -/
def route173 : Chain :=
  ⟨⟨285674770, 301989888⟩, 25, [], 25⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 285674770 301989888 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 31275 (mod 32768): B = 288236818 (mod 301989888), clock 25, endpoint 13695437 + 14348907 z. -/
def route174 : Chain :=
  ⟨⟨288236818, 301989888⟩, 25, [], 25⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 288236818 301989888 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 31391 (mod 32768): B = 289305874 (mod 301989888), clock 25, endpoint 13746233 + 14348907 z. -/
def route175 : Chain :=
  ⟨⟨289305874, 301989888⟩, 25, [], 25⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 289305874 301989888 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 31469 (mod 32768): B = 290024722 (mod 301989888), clock 25, endpoint 124023494 + 129140163 z. -/
def route176 : Chain :=
  ⟨⟨290024722, 301989888⟩, 25, [], 25⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 290024722 301989888 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 31680 (mod 32768): B = 291969298 (mod 301989888), clock 25, endpoint 41618351 + 43046721 z. -/
def route177 : Chain :=
  ⟨⟨291969298, 301989888⟩, 25, [], 25⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 291969298 301989888 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 31701 (mod 32768): B = 292162834 (mod 301989888), clock 25, endpoint 13881980 + 14348907 z. -/
def route178 : Chain :=
  ⟨⟨292162834, 301989888⟩, 25, [], 25⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 292162834 301989888 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 32105 (mod 32768): B = 295886098 (mod 301989888), clock 25, endpoint 42176666 + 43046721 z. -/
def route179 : Chain :=
  ⟨⟨295886098, 301989888⟩, 25, [], 25⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 295886098 301989888 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 32170 (mod 32768): B = 296485138 (mod 301989888), clock 25, endpoint 42262055 + 43046721 z. -/
def route180 : Chain :=
  ⟨⟨296485138, 301989888⟩, 25, [], 25⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 296485138 301989888 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 32237 (mod 32768): B = 297102610 (mod 301989888), clock 25, endpoint 14116691 + 14348907 z. -/
def route181 : Chain :=
  ⟨⟨297102610, 301989888⟩, 25, [], 25⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 297102610 301989888 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 32601 (mod 32768): B = 300457234 (mod 301989888), clock 25, endpoint 128484755 + 129140163 z. -/
def route182 : Chain :=
  ⟨⟨300457234, 301989888⟩, 25, [], 25⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 300457234 301989888 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 32637 (mod 32768): B = 300789010 (mod 301989888), clock 25, endpoint 14291849 + 14348907 z. -/
def route183 : Chain :=
  ⟨⟨300789010, 301989888⟩, 25, [], 25⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 300789010 301989888 :=
  path (face J) hinv route183 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow4Depth15
