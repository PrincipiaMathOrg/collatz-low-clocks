import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,12): 23 merged classes at depths 8-10

Row (2,12) is `B = 683794 + 2359296 n` (mali's V J map
n-70e7a5cbda). Depth at most 7 merged classes were formalized
separately (UnifiedMergedRow12); this file adds the minimal
equal-clock merged classes at depths 8, 9, 10 outside those and
outside the largest paid row-12 class `n = 5 (mod 8)`: 4 + 7 + 12
= 23 whole residue classes, together 42/1024 of the row
parameter, pairwise disjoint. Each class's two arms `B` and
`9B - 1` meet at equal clock `d + 18` with no helpers, so the
empty-hop chain pays it at every Unified rank
`WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Identification is by exact
recomputation (verify.py, including the depth 8-10 minimality
scan); overlap with ternary row-12 classes is not computed, so
no net new coverage is claimed. Twenty-three residue classes
only: the rest of row (2,12), both callbacks, and Collatz itself
remain open. -/

namespace CollatzConjecture.UnifiedMergedRow12Deep
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 60 (mod 256): B = 142241554 (mod 603979776), arms meet at
clock 26, endpoint 1126424 + 4782969 z, no helpers. -/
def route0 : Chain :=
  ⟨⟨142241554, 603979776⟩, 26, [], 26⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142241554 603979776 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 68 (mod 256): B = 161115922 (mod 603979776), arms meet at
clock 26, endpoint 3827675 + 14348907 z, no helpers. -/
def route1 : Chain :=
  ⟨⟨161115922, 603979776⟩, 26, [], 26⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 161115922 603979776 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 94 (mod 256): B = 222457618 (mod 603979776), arms meet at
clock 26, endpoint 1761662 + 4782969 z, no helpers. -/
def route2 : Chain :=
  ⟨⟨222457618, 603979776⟩, 26, [], 26⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 222457618 603979776 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 153 (mod 256): B = 361656082 (mod 603979776), arms meet at
clock 26, endpoint 8591960 + 14348907 z, no helpers. -/
def route3 : Chain :=
  ⟨⟨361656082, 603979776⟩, 26, [], 26⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 361656082 603979776 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 89 (mod 512): B = 210661138 (mod 1207959552), arms meet at
clock 27, endpoint 7507100 + 43046721 z, no helpers. -/
def route4 : Chain :=
  ⟨⟨210661138, 1207959552⟩, 27, [], 27⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 210661138 1207959552 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 186 (mod 512): B = 439512850 (mod 1207959552), arms meet at
clock 27, endpoint 5220812 + 14348907 z, no helpers. -/
def route5 : Chain :=
  ⟨⟨439512850, 1207959552⟩, 27, [], 27⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 439512850 1207959552 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 260 (mod 512): B = 614100754 (mod 1207959552), arms meet at
clock 27, endpoint 21884033 + 43046721 z, no helpers. -/
def route6 : Chain :=
  ⟨⟨614100754, 1207959552⟩, 27, [], 27⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 614100754 1207959552 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 296 (mod 512): B = 699035410 (mod 1207959552), arms meet at
clock 27, endpoint 2767862 + 4782969 z, no helpers. -/
def route7 : Chain :=
  ⟨⟨699035410, 1207959552⟩, 27, [], 27⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 699035410 1207959552 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 380 (mod 512): B = 897216274 (mod 1207959552), arms meet at
clock 27, endpoint 10657703 + 14348907 z, no helpers. -/
def route8 : Chain :=
  ⟨⟨897216274, 1207959552⟩, 27, [], 27⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 897216274 1207959552 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 414 (mod 512): B = 977432338 (mod 1207959552), arms meet at
clock 27, endpoint 11610560 + 14348907 z, no helpers. -/
def route9 : Chain :=
  ⟨⟨977432338, 1207959552⟩, 27, [], 27⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 977432338 1207959552 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 425 (mod 512): B = 1003384594 (mod 1207959552), arms meet at
clock 27, endpoint 11918837 + 14348907 z, no helpers. -/
def route10 : Chain :=
  ⟨⟨1003384594, 1207959552⟩, 27, [], 27⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1003384594 1207959552 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 58 (mod 1024): B = 137522962 (mod 2415919104), arms meet at
clock 28, endpoint 2450378 + 43046721 z, no helpers. -/
def route11 : Chain :=
  ⟨⟨137522962, 2415919104⟩, 28, [], 28⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137522962 2415919104 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 286 (mod 1024): B = 675442450 (mod 2415919104), arms meet at
clock 28, endpoint 12035000 + 43046721 z, no helpers. -/
def route12 : Chain :=
  ⟨⟨675442450, 2415919104⟩, 28, [], 28⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 675442450 2415919104 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 388 (mod 1024): B = 916090642 (mod 2415919104), arms meet at
clock 28, endpoint 48968570 + 129140163 z, no helpers. -/
def route13 : Chain :=
  ⟨⟨916090642, 2415919104⟩, 28, [], 28⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 916090642 2415919104 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 412 (mod 1024): B = 972713746 (mod 2415919104), arms meet at
clock 28, endpoint 5777255 + 14348907 z, no helpers. -/
def route14 : Chain :=
  ⟨⟨972713746, 2415919104⟩, 28, [], 28⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 972713746 2415919104 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 657 (mod 1024): B = 1550741266 (mod 2415919104), arms meet at
clock 28, endpoint 27631028 + 43046721 z, no helpers. -/
def route15 : Chain :=
  ⟨⟨1550741266, 2415919104⟩, 28, [], 28⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1550741266 2415919104 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 662 (mod 1024): B = 1562537746 (mod 2415919104), arms meet at
clock 28, endpoint 9280406 + 14348907 z, no helpers. -/
def route16 : Chain :=
  ⟨⟨1562537746, 2415919104⟩, 28, [], 28⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1562537746 2415919104 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 729 (mod 1024): B = 1720610578 (mod 2415919104), arms meet at
clock 28, endpoint 91973252 + 129140163 z, no helpers. -/
def route17 : Chain :=
  ⟨⟨1720610578, 2415919104⟩, 28, [], 28⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1720610578 2415919104 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 764 (mod 1024): B = 1803185938 (mod 2415919104), arms meet at
clock 28, endpoint 32129075 + 43046721 z, no helpers. -/
def route18 : Chain :=
  ⟨⟨1803185938, 2415919104⟩, 28, [], 28⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1803185938 2415919104 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 809 (mod 1024): B = 1909354258 (mod 2415919104), arms meet at
clock 28, endpoint 34020776 + 43046721 z, no helpers. -/
def route19 : Chain :=
  ⟨⟨1909354258, 2415919104⟩, 28, [], 28⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1909354258 2415919104 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 935 (mod 1024): B = 2206625554 (mod 2415919104), arms meet at
clock 28, endpoint 13105847 + 14348907 z, no helpers. -/
def route20 : Chain :=
  ⟨⟨2206625554, 2415919104⟩, 28, [], 28⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2206625554 2415919104 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 936 (mod 1024): B = 2208984850 (mod 2415919104), arms meet at
clock 28, endpoint 13119860 + 14348907 z, no helpers. -/
def route21 : Chain :=
  ⟨⟨2208984850, 2415919104⟩, 28, [], 28⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2208984850 2415919104 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 958 (mod 1024): B = 2260889362 (mod 2415919104), arms meet at
clock 28, endpoint 13428137 + 14348907 z, no helpers. -/
def route22 : Chain :=
  ⟨⟨2260889362, 2415919104⟩, 28, [], 28⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2260889362 2415919104 :=
  path (face J) hinv route22 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow12Deep
