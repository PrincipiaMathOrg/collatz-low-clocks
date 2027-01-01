import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,2) depth 13: forty-two merged classes

Row (2,2) is `B = 658 + 2304 n` (mali's V J map n-70e7a5cbda).
Depth <= 12 merged classes were formalized separately
(UnifiedMergedRow2, UnifiedMergedRow2Depth12, plus vadymshvydun's
landed depth-8 class); these are the minimal equal-clock merged
classes at depth 13, excluding the one further depth-13 minimal
class `n = 6900 (mod 8192)`, a subclass of mali's largest paid
row-2 class `n = 20 (mod 32)`:
n = 104, 200, 642, 995, 1238, 1274, 1346, 1586, 1727, 2106, 2170, 2768, 2918, 2982, 3186, 3299, 3738, 3794, 3890, 4022, 4152, 4243, 4606, 4810, 4984, 5026, 5048, 5694, 6088, 6214, 6530, 6672, 6982, 7030, 7342, 7491, 7534, 7683, 7688, 7886, 7926, 7950 (mod 8192).
Arms `B` and `9B-1` meet at equal clock 21, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 42/8192 of row parameter,
pairwise disjoint, disjoint from depth <= 12 classes and from mali's
largest paid row-2 class `n = 20 (mod 32)` (none is a largest
subclass). Ternary overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow2Depth13
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 104 (mod 8192): B = 240274 (mod 18874368), clock 21, endpoint 20297 + 1594323 z. -/
def route0 : Chain :=
  ⟨⟨240274, 18874368⟩, 21, [], 21⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 240274 18874368 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 200 (mod 8192): B = 461458 (mod 18874368), clock 21, endpoint 38981 + 1594323 z. -/
def route1 : Chain :=
  ⟨⟨461458, 18874368⟩, 21, [], 21⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 461458 18874368 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 642 (mod 8192): B = 1479826 (mod 18874368), clock 21, endpoint 125003 + 1594323 z. -/
def route2 : Chain :=
  ⟨⟨1479826, 18874368⟩, 21, [], 21⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1479826 18874368 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 995 (mod 8192): B = 2293138 (mod 18874368), clock 21, endpoint 64568 + 531441 z. -/
def route3 : Chain :=
  ⟨⟨2293138, 18874368⟩, 21, [], 21⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2293138 18874368 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 1238 (mod 8192): B = 2853010 (mod 18874368), clock 21, endpoint 2168957 + 14348907 z. -/
def route4 : Chain :=
  ⟨⟨2853010, 18874368⟩, 21, [], 21⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2853010 18874368 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1274 (mod 8192): B = 2935954 (mod 18874368), clock 21, endpoint 744005 + 4782969 z. -/
def route5 : Chain :=
  ⟨⟨2935954, 18874368⟩, 21, [], 21⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2935954 18874368 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1346 (mod 8192): B = 3101842 (mod 18874368), clock 21, endpoint 786044 + 4782969 z. -/
def route6 : Chain :=
  ⟨⟨3101842, 18874368⟩, 21, [], 21⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3101842 18874368 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1586 (mod 8192): B = 3654802 (mod 18874368), clock 21, endpoint 102908 + 531441 z. -/
def route7 : Chain :=
  ⟨⟨3654802, 18874368⟩, 21, [], 21⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3654802 18874368 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1727 (mod 8192): B = 3979666 (mod 18874368), clock 21, endpoint 37352 + 177147 z. -/
def route8 : Chain :=
  ⟨⟨3979666, 18874368⟩, 21, [], 21⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3979666 18874368 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 2106 (mod 8192): B = 4852882 (mod 18874368), clock 21, endpoint 409925 + 1594323 z. -/
def route9 : Chain :=
  ⟨⟨4852882, 18874368⟩, 21, [], 21⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4852882 18874368 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 2170 (mod 8192): B = 5000338 (mod 18874368), clock 21, endpoint 422381 + 1594323 z. -/
def route10 : Chain :=
  ⟨⟨5000338, 18874368⟩, 21, [], 21⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5000338 18874368 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 2768 (mod 8192): B = 6378130 (mod 18874368), clock 21, endpoint 179588 + 531441 z. -/
def route11 : Chain :=
  ⟨⟨6378130, 18874368⟩, 21, [], 21⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6378130 18874368 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 2918 (mod 8192): B = 6723730 (mod 18874368), clock 21, endpoint 567956 + 1594323 z. -/
def route12 : Chain :=
  ⟨⟨6723730, 18874368⟩, 21, [], 21⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6723730 18874368 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 2982 (mod 8192): B = 6871186 (mod 18874368), clock 21, endpoint 580412 + 1594323 z. -/
def route13 : Chain :=
  ⟨⟨6871186, 18874368⟩, 21, [], 21⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6871186 18874368 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 3186 (mod 8192): B = 7341202 (mod 18874368), clock 21, endpoint 206705 + 531441 z. -/
def route14 : Chain :=
  ⟨⟨7341202, 18874368⟩, 21, [], 21⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7341202 18874368 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 3299 (mod 8192): B = 7601554 (mod 18874368), clock 21, endpoint 642107 + 1594323 z. -/
def route15 : Chain :=
  ⟨⟨7601554, 18874368⟩, 21, [], 21⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7601554 18874368 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 3738 (mod 8192): B = 8613010 (mod 18874368), clock 21, endpoint 727544 + 1594323 z. -/
def route16 : Chain :=
  ⟨⟨8613010, 18874368⟩, 21, [], 21⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8613010 18874368 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 3794 (mod 8192): B = 8742034 (mod 18874368), clock 21, endpoint 738443 + 1594323 z. -/
def route17 : Chain :=
  ⟨⟨8742034, 18874368⟩, 21, [], 21⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8742034 18874368 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 3890 (mod 8192): B = 8963218 (mod 18874368), clock 21, endpoint 757127 + 1594323 z. -/
def route18 : Chain :=
  ⟨⟨8963218, 18874368⟩, 21, [], 21⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8963218 18874368 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 4022 (mod 8192): B = 9267346 (mod 18874368), clock 21, endpoint 260939 + 531441 z. -/
def route19 : Chain :=
  ⟨⟨9267346, 18874368⟩, 21, [], 21⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9267346 18874368 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 4152 (mod 8192): B = 9566866 (mod 18874368), clock 21, endpoint 2424350 + 4782969 z. -/
def route20 : Chain :=
  ⟨⟨9566866, 18874368⟩, 21, [], 21⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9566866 18874368 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 4243 (mod 8192): B = 9776530 (mod 18874368), clock 21, endpoint 275276 + 531441 z. -/
def route21 : Chain :=
  ⟨⟨9776530, 18874368⟩, 21, [], 21⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9776530 18874368 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 4606 (mod 8192): B = 10612882 (mod 18874368), clock 21, endpoint 896474 + 1594323 z. -/
def route22 : Chain :=
  ⟨⟨10612882, 18874368⟩, 21, [], 21⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10612882 18874368 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 4810 (mod 8192): B = 11082898 (mod 18874368), clock 21, endpoint 312059 + 531441 z. -/
def route23 : Chain :=
  ⟨⟨11082898, 18874368⟩, 21, [], 21⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11082898 18874368 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 4984 (mod 8192): B = 11483794 (mod 18874368), clock 21, endpoint 970040 + 1594323 z. -/
def route24 : Chain :=
  ⟨⟨11483794, 18874368⟩, 21, [], 21⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11483794 18874368 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 5026 (mod 8192): B = 11580562 (mod 18874368), clock 21, endpoint 326072 + 531441 z. -/
def route25 : Chain :=
  ⟨⟨11580562, 18874368⟩, 21, [], 21⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11580562 18874368 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 5048 (mod 8192): B = 11631250 (mod 18874368), clock 21, endpoint 982496 + 1594323 z. -/
def route26 : Chain :=
  ⟨⟨11631250, 18874368⟩, 21, [], 21⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11631250 18874368 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 5694 (mod 8192): B = 13119634 (mod 18874368), clock 21, endpoint 369407 + 531441 z. -/
def route27 : Chain :=
  ⟨⟨13119634, 18874368⟩, 21, [], 21⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13119634 18874368 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 6088 (mod 8192): B = 14027410 (mod 18874368), clock 21, endpoint 394967 + 531441 z. -/
def route28 : Chain :=
  ⟨⟨14027410, 18874368⟩, 21, [], 21⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14027410 18874368 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 6214 (mod 8192): B = 14317714 (mod 18874368), clock 21, endpoint 1209422 + 1594323 z. -/
def route29 : Chain :=
  ⟨⟨14317714, 18874368⟩, 21, [], 21⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14317714 18874368 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 6530 (mod 8192): B = 15045778 (mod 18874368), clock 21, endpoint 423641 + 531441 z. -/
def route30 : Chain :=
  ⟨⟨15045778, 18874368⟩, 21, [], 21⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15045778 18874368 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 6672 (mod 8192): B = 15372946 (mod 18874368), clock 21, endpoint 1298558 + 1594323 z. -/
def route31 : Chain :=
  ⟨⟨15372946, 18874368⟩, 21, [], 21⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15372946 18874368 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 6982 (mod 8192): B = 16087186 (mod 18874368), clock 21, endpoint 4076669 + 4782969 z. -/
def route32 : Chain :=
  ⟨⟨16087186, 18874368⟩, 21, [], 21⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16087186 18874368 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 7030 (mod 8192): B = 16197778 (mod 18874368), clock 21, endpoint 4104695 + 4782969 z. -/
def route33 : Chain :=
  ⟨⟨16197778, 18874368⟩, 21, [], 21⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16197778 18874368 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 7342 (mod 8192): B = 16916626 (mod 18874368), clock 21, endpoint 476318 + 531441 z. -/
def route34 : Chain :=
  ⟨⟨16916626, 18874368⟩, 21, [], 21⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16916626 18874368 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 7491 (mod 8192): B = 17259922 (mod 18874368), clock 21, endpoint 485984 + 531441 z. -/
def route35 : Chain :=
  ⟨⟨17259922, 18874368⟩, 21, [], 21⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17259922 18874368 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 7534 (mod 8192): B = 17358994 (mod 18874368), clock 21, endpoint 488774 + 531441 z. -/
def route36 : Chain :=
  ⟨⟨17358994, 18874368⟩, 21, [], 21⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17358994 18874368 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 7683 (mod 8192): B = 17702290 (mod 18874368), clock 21, endpoint 498440 + 531441 z. -/
def route37 : Chain :=
  ⟨⟨17702290, 18874368⟩, 21, [], 21⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17702290 18874368 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 7688 (mod 8192): B = 17713810 (mod 18874368), clock 21, endpoint 498764 + 531441 z. -/
def route38 : Chain :=
  ⟨⟨17713810, 18874368⟩, 21, [], 21⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17713810 18874368 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 7886 (mod 8192): B = 18170002 (mod 18874368), clock 21, endpoint 1534826 + 1594323 z. -/
def route39 : Chain :=
  ⟨⟨18170002, 18874368⟩, 21, [], 21⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18170002 18874368 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 7926 (mod 8192): B = 18262162 (mod 18874368), clock 21, endpoint 1542611 + 1594323 z. -/
def route40 : Chain :=
  ⟨⟨18262162, 18874368⟩, 21, [], 21⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18262162 18874368 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 7950 (mod 8192): B = 18317458 (mod 18874368), clock 21, endpoint 1547282 + 1594323 z. -/
def route41 : Chain :=
  ⟨⟨18317458, 18874368⟩, 21, [], 21⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18317458 18874368 :=
  path (face J) hinv route41 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow2Depth13
