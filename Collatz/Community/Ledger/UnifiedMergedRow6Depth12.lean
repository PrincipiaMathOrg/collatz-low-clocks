import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,6) depth 12: forty-two merged classes

Row (2,6) is `B = 1810 + 36864 n` (mali's V J map n-70e7a5cbda).
Depth <= 11 merged classes were formalized separately
(UnifiedMergedRow6, UnifiedMergedRow6Deep); these are the minimal
equal-clock merged classes at depth 12: n = 46 mod 4096, n = 198 mod 4096, n = 199 mod 4096, n = 245 mod 4096, n = 326 mod 4096, n = 456 mod 4096, n = 498 mod 4096, n = 732 mod 4096, n = 866 mod 4096, n = 1136 mod 4096, n = 1164 mod 4096, n = 1424 mod 4096, n = 1703 mod 4096, n = 1841 mod 4096, n = 1972 mod 4096, n = 2096 mod 4096, n = 2113 mod 4096, n = 2378 mod 4096, n = 2390 mod 4096, n = 2456 mod 4096, n = 2654 mod 4096, n = 2728 mod 4096, n = 2782 mod 4096, n = 2793 mod 4096, n = 2853 mod 4096, n = 2933 mod 4096, n = 3004 mod 4096, n = 3138 mod 4096, n = 3198 mod 4096, n = 3249 mod 4096, n = 3581 mod 4096, n = 3615 mod 4096, n = 3657 mod 4096, n = 3732 mod 4096, n = 3864 mod 4096, n = 3884 mod 4096, n = 3937 mod 4096, n = 3979 mod 4096, n = 3991 mod 4096, n = 4000 mod 4096, n = 4002 mod 4096, n = 4006 mod 4096.
Arms `B` and `9B-1` meet at equal clock 24, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 42/4096 of row parameter,
pairwise disjoint, disjoint from depth <= 11 classes and from mali's
largest paid row-6 class `n = 106 (mod 128)`. No completeness claim
vs mali splitting; ternary overlap not computed. Rest of row, both
callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow6Depth12
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 46 (mod 4096): B = 1697554 (mod 150994944), clock 24, endpoint 161318 + 14348907 z. -/
def route0 : Chain :=
  ⟨⟨1697554, 150994944⟩, 24, [], 24⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1697554 150994944 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 198 (mod 4096): B = 7300882 (mod 150994944), clock 24, endpoint 231266 + 4782969 z. -/
def route1 : Chain :=
  ⟨⟨7300882, 150994944⟩, 24, [], 24⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7300882 150994944 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 199 (mod 4096): B = 7337746 (mod 150994944), clock 24, endpoint 2091899 + 43046721 z. -/
def route2 : Chain :=
  ⟨⟨7337746, 150994944⟩, 24, [], 24⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7337746 150994944 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 245 (mod 4096): B = 9033490 (mod 150994944), clock 24, endpoint 2575334 + 43046721 z. -/
def route3 : Chain :=
  ⟨⟨9033490, 150994944⟩, 24, [], 24⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9033490 150994944 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 326 (mod 4096): B = 12019474 (mod 150994944), clock 24, endpoint 1142201 + 14348907 z. -/
def route4 : Chain :=
  ⟨⟨12019474, 150994944⟩, 24, [], 24⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12019474 150994944 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 456 (mod 4096): B = 16811794 (mod 150994944), clock 24, endpoint 1597610 + 14348907 z. -/
def route5 : Chain :=
  ⟨⟨16811794, 150994944⟩, 24, [], 24⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16811794 150994944 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 498 (mod 4096): B = 18360082 (mod 150994944), clock 24, endpoint 1744742 + 14348907 z. -/
def route6 : Chain :=
  ⟨⟨18360082, 150994944⟩, 24, [], 24⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18360082 150994944 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 732 (mod 4096): B = 26986258 (mod 150994944), clock 24, endpoint 2564480 + 14348907 z. -/
def route7 : Chain :=
  ⟨⟨26986258, 150994944⟩, 24, [], 24⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26986258 150994944 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 866 (mod 4096): B = 31926034 (mod 150994944), clock 24, endpoint 3033902 + 14348907 z. -/
def route8 : Chain :=
  ⟨⟨31926034, 150994944⟩, 24, [], 24⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31926034 150994944 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1136 (mod 4096): B = 41879314 (mod 150994944), clock 24, endpoint 11939258 + 43046721 z. -/
def route9 : Chain :=
  ⟨⟨41879314, 150994944⟩, 24, [], 24⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41879314 150994944 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 1164 (mod 4096): B = 42911506 (mod 150994944), clock 24, endpoint 1359281 + 4782969 z. -/
def route10 : Chain :=
  ⟨⟨42911506, 150994944⟩, 24, [], 24⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42911506 150994944 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 1424 (mod 4096): B = 52496146 (mod 150994944), clock 24, endpoint 1662887 + 4782969 z. -/
def route11 : Chain :=
  ⟨⟨52496146, 150994944⟩, 24, [], 24⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52496146 150994944 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 1703 (mod 4096): B = 62781202 (mod 150994944), clock 24, endpoint 5966039 + 14348907 z. -/
def route12 : Chain :=
  ⟨⟨62781202, 150994944⟩, 24, [], 24⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62781202 150994944 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 1841 (mod 4096): B = 67868434 (mod 150994944), clock 24, endpoint 6449474 + 14348907 z. -/
def route13 : Chain :=
  ⟨⟨67868434, 150994944⟩, 24, [], 24⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67868434 150994944 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 1972 (mod 4096): B = 72697618 (mod 150994944), clock 24, endpoint 2302796 + 4782969 z. -/
def route14 : Chain :=
  ⟨⟨72697618, 150994944⟩, 24, [], 24⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72697618 150994944 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 2096 (mod 4096): B = 77268754 (mod 150994944), clock 24, endpoint 7342778 + 14348907 z. -/
def route15 : Chain :=
  ⟨⟨77268754, 150994944⟩, 24, [], 24⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77268754 150994944 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 2113 (mod 4096): B = 77895442 (mod 150994944), clock 24, endpoint 7402331 + 14348907 z. -/
def route16 : Chain :=
  ⟨⟨77895442, 150994944⟩, 24, [], 24⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77895442 150994944 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 2378 (mod 4096): B = 87664402 (mod 150994944), clock 24, endpoint 2776889 + 4782969 z. -/
def route17 : Chain :=
  ⟨⟨87664402, 150994944⟩, 24, [], 24⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87664402 150994944 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 2390 (mod 4096): B = 88106770 (mod 150994944), clock 24, endpoint 2790902 + 4782969 z. -/
def route18 : Chain :=
  ⟨⟨88106770, 150994944⟩, 24, [], 24⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88106770 150994944 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 2456 (mod 4096): B = 90539794 (mod 150994944), clock 24, endpoint 8603912 + 14348907 z. -/
def route19 : Chain :=
  ⟨⟨90539794, 150994944⟩, 24, [], 24⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90539794 150994944 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 2654 (mod 4096): B = 97838866 (mod 150994944), clock 24, endpoint 3099179 + 4782969 z. -/
def route20 : Chain :=
  ⟨⟨97838866, 150994944⟩, 24, [], 24⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97838866 150994944 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 2728 (mod 4096): B = 100566802 (mod 150994944), clock 24, endpoint 9556769 + 14348907 z. -/
def route21 : Chain :=
  ⟨⟨100566802, 150994944⟩, 24, [], 24⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100566802 150994944 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 2782 (mod 4096): B = 102557458 (mod 150994944), clock 24, endpoint 9745940 + 14348907 z. -/
def route22 : Chain :=
  ⟨⟨102557458, 150994944⟩, 24, [], 24⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102557458 150994944 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 2793 (mod 4096): B = 102962962 (mod 150994944), clock 24, endpoint 29353421 + 43046721 z. -/
def route23 : Chain :=
  ⟨⟨102962962, 150994944⟩, 24, [], 24⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102962962 150994944 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 2853 (mod 4096): B = 105174802 (mod 150994944), clock 24, endpoint 29983988 + 43046721 z. -/
def route24 : Chain :=
  ⟨⟨105174802, 150994944⟩, 24, [], 24⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105174802 150994944 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 2933 (mod 4096): B = 108123922 (mod 150994944), clock 24, endpoint 10274915 + 14348907 z. -/
def route25 : Chain :=
  ⟨⟨108123922, 150994944⟩, 24, [], 24⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108123922 150994944 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 3004 (mod 4096): B = 110741266 (mod 150994944), clock 24, endpoint 10523639 + 14348907 z. -/
def route26 : Chain :=
  ⟨⟨110741266, 150994944⟩, 24, [], 24⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110741266 150994944 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 3138 (mod 4096): B = 115681042 (mod 150994944), clock 24, endpoint 10993061 + 14348907 z. -/
def route27 : Chain :=
  ⟨⟨115681042, 150994944⟩, 24, [], 24⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115681042 150994944 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 3198 (mod 4096): B = 117892882 (mod 150994944), clock 24, endpoint 3734417 + 4782969 z. -/
def route28 : Chain :=
  ⟨⟨117892882, 150994944⟩, 24, [], 24⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117892882 150994944 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 3249 (mod 4096): B = 119772946 (mod 150994944), clock 24, endpoint 34145732 + 43046721 z. -/
def route29 : Chain :=
  ⟨⟨119772946, 150994944⟩, 24, [], 24⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119772946 150994944 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 3581 (mod 4096): B = 132011794 (mod 150994944), clock 24, endpoint 37634870 + 43046721 z. -/
def route30 : Chain :=
  ⟨⟨132011794, 150994944⟩, 24, [], 24⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132011794 150994944 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 3615 (mod 4096): B = 133265170 (mod 150994944), clock 24, endpoint 12664064 + 14348907 z. -/
def route31 : Chain :=
  ⟨⟨133265170, 150994944⟩, 24, [], 24⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133265170 150994944 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 3657 (mod 4096): B = 134813458 (mod 150994944), clock 24, endpoint 115300766 + 129140163 z. -/
def route32 : Chain :=
  ⟨⟨134813458, 150994944⟩, 24, [], 24⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 134813458 150994944 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 3732 (mod 4096): B = 137578258 (mod 150994944), clock 24, endpoint 13073933 + 14348907 z. -/
def route33 : Chain :=
  ⟨⟨137578258, 150994944⟩, 24, [], 24⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137578258 150994944 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 3864 (mod 4096): B = 142444306 (mod 150994944), clock 24, endpoint 40609046 + 43046721 z. -/
def route34 : Chain :=
  ⟨⟨142444306, 150994944⟩, 24, [], 24⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142444306 150994944 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 3884 (mod 4096): B = 143181586 (mod 150994944), clock 24, endpoint 4535471 + 4782969 z. -/
def route35 : Chain :=
  ⟨⟨143181586, 150994944⟩, 24, [], 24⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143181586 150994944 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 3937 (mod 4096): B = 145135378 (mod 150994944), clock 24, endpoint 13792079 + 14348907 z. -/
def route36 : Chain :=
  ⟨⟨145135378, 150994944⟩, 24, [], 24⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145135378 150994944 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 3979 (mod 4096): B = 146683666 (mod 150994944), clock 24, endpoint 13939211 + 14348907 z. -/
def route37 : Chain :=
  ⟨⟨146683666, 150994944⟩, 24, [], 24⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146683666 150994944 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 3991 (mod 4096): B = 147126034 (mod 150994944), clock 24, endpoint 41943746 + 43046721 z. -/
def route38 : Chain :=
  ⟨⟨147126034, 150994944⟩, 24, [], 24⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147126034 150994944 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 4000 (mod 4096): B = 147457810 (mod 150994944), clock 24, endpoint 126114995 + 129140163 z. -/
def route39 : Chain :=
  ⟨⟨147457810, 150994944⟩, 24, [], 24⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147457810 150994944 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 4002 (mod 4096): B = 147531538 (mod 150994944), clock 24, endpoint 42059351 + 43046721 z. -/
def route40 : Chain :=
  ⟨⟨147531538, 150994944⟩, 24, [], 24⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147531538 150994944 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 4006 (mod 4096): B = 147678994 (mod 150994944), clock 24, endpoint 42101390 + 43046721 z. -/
def route41 : Chain :=
  ⟨⟨147678994, 150994944⟩, 24, [], 24⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147678994 150994944 :=
  path (face J) hinv route41 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow6Depth12
