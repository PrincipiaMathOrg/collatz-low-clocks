import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,9): twenty-four deeper merged classes, depths 10-11

Row (2,9) is `B = 241426 + 294912 n` (mali's V J map
n-70e7a5cbda). The depth at most 9 merged classes were formalized
separately (UnifiedMergedRow9, 170/512 of the row parameter).
Each class below is a whole residue class `n = r (mod 2^d)`,
`d = 10` or `11`, disjoint from those and from mali's largest
paid row-9 class `n = 2 (mod 4)` (six further minimal classes
at these depths are subclasses of it and are excluded), whose
two arms `B` and `9B - 1` meet at equal clock `d + 15` with no
helpers, so the empty-hop chain pays it at every Unified rank
`WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together they are 33/2048 of
the row parameter. Identification is by exact recomputation
here; overlap with ternary row-9 classes is not computed.
Twenty-four residue classes only: the rest of row (2,9), both
callbacks, and Collatz itself remain open. -/

namespace CollatzConjecture.UnifiedMergedRow9Deep
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 181 (mod 1024): B = 53620498 (mod 301989888), arms meet at
clock 25, endpoint 7643261 + 43046721 z, no helpers. -/
def route0 : Chain :=
  ⟨⟨53620498, 301989888⟩, 25, [], 25⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53620498 301989888 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 188 (mod 1024): B = 55684882 (mod 301989888), arms meet at
clock 25, endpoint 881948 + 4782969 z, no helpers. -/
def route1 : Chain :=
  ⟨⟨55684882, 301989888⟩, 25, [], 25⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55684882 301989888 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 253 (mod 1024): B = 74854162 (mod 301989888), arms meet at
clock 25, endpoint 1185554 + 4782969 z, no helpers. -/
def route2 : Chain :=
  ⟨⟨74854162, 301989888⟩, 25, [], 25⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74854162 301989888 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 421 (mod 1024): B = 124399378 (mod 301989888), arms meet at
clock 25, endpoint 5910779 + 14348907 z, no helpers. -/
def route3 : Chain :=
  ⟨⟨124399378, 301989888⟩, 25, [], 25⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 124399378 301989888 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 663 (mod 1024): B = 195768082 (mod 301989888), arms meet at
clock 25, endpoint 3100610 + 4782969 z, no helpers. -/
def route4 : Chain :=
  ⟨⟨195768082, 301989888⟩, 25, [], 25⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 195768082 301989888 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 695 (mod 1024): B = 205205266 (mod 301989888), arms meet at
clock 25, endpoint 9750233 + 14348907 z, no helpers. -/
def route5 : Chain :=
  ⟨⟨205205266, 301989888⟩, 25, [], 25⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205205266 301989888 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 799 (mod 1024): B = 235876114 (mod 301989888), arms meet at
clock 25, endpoint 3735848 + 4782969 z, no helpers. -/
def route6 : Chain :=
  ⟨⟨235876114, 301989888⟩, 25, [], 25⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 235876114 301989888 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 868 (mod 1024): B = 256225042 (mod 301989888), arms meet at
clock 25, endpoint 4058138 + 4782969 z, no helpers. -/
def route7 : Chain :=
  ⟨⟨256225042, 301989888⟩, 25, [], 25⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 256225042 301989888 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 897 (mod 1024): B = 264777490 (mod 301989888), arms meet at
clock 25, endpoint 113227004 + 129140163 z, no helpers. -/
def route8 : Chain :=
  ⟨⟨264777490, 301989888⟩, 25, [], 25⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 264777490 301989888 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 31 (mod 2048): B = 9383698 (mod 603979776), arms meet at
clock 26, endpoint 222932 + 14348907 z, no helpers. -/
def route9 : Chain :=
  ⟨⟨9383698, 603979776⟩, 26, [], 26⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9383698 603979776 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 100 (mod 2048): B = 29732626 (mod 603979776), arms meet at
clock 26, endpoint 706367 + 14348907 z, no helpers. -/
def route10 : Chain :=
  ⟨⟨29732626, 603979776⟩, 26, [], 26⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29732626 603979776 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 437 (mod 2048): B = 129117970 (mod 603979776), arms meet at
clock 26, endpoint 27607412 + 129140163 z, no helpers. -/
def route11 : Chain :=
  ⟨⟨129117970, 603979776⟩, 26, [], 26⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129117970 603979776 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 485 (mod 2048): B = 143273746 (mod 603979776), arms meet at
clock 26, endpoint 3403793 + 14348907 z, no helpers. -/
def route12 : Chain :=
  ⟨⟨143273746, 603979776⟩, 26, [], 26⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143273746 603979776 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 641 (mod 2048): B = 189280018 (mod 603979776), arms meet at
clock 26, endpoint 121412945 + 387420489 z, no helpers. -/
def route13 : Chain :=
  ⟨⟨189280018, 603979776⟩, 26, [], 26⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 189280018 603979776 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 651 (mod 2048): B = 192229138 (mod 603979776), arms meet at
clock 26, endpoint 1522280 + 4782969 z, no helpers. -/
def route14 : Chain :=
  ⟨⟨192229138, 603979776⟩, 26, [], 26⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 192229138 603979776 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 1167 (mod 2048): B = 344403730 (mod 603979776), arms meet at
clock 26, endpoint 8182091 + 14348907 z, no helpers. -/
def route15 : Chain :=
  ⟨⟨344403730, 603979776⟩, 26, [], 26⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 344403730 603979776 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 1189 (mod 2048): B = 350891794 (mod 603979776), arms meet at
clock 26, endpoint 25008689 + 43046721 z, no helpers. -/
def route16 : Chain :=
  ⟨⟨350891794, 603979776⟩, 26, [], 26⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 350891794 603979776 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 1404 (mod 2048): B = 414297874 (mod 603979776), arms meet at
clock 26, endpoint 3280862 + 4782969 z, no helpers. -/
def route17 : Chain :=
  ⟨⟨414297874, 603979776⟩, 26, [], 26⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 414297874 603979776 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 1463 (mod 2048): B = 431697682 (mod 603979776), arms meet at
clock 26, endpoint 30767870 + 43046721 z, no helpers. -/
def route18 : Chain :=
  ⟨⟨431697682, 603979776⟩, 26, [], 26⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 431697682 603979776 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 1468 (mod 2048): B = 433172242 (mod 603979776), arms meet at
clock 26, endpoint 10290989 + 14348907 z, no helpers. -/
def route19 : Chain :=
  ⟨⟨433172242, 603979776⟩, 26, [], 26⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 433172242 603979776 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 1533 (mod 2048): B = 452341522 (mod 603979776), arms meet at
clock 26, endpoint 10746398 + 14348907 z, no helpers. -/
def route20 : Chain :=
  ⟨⟨452341522, 603979776⟩, 26, [], 26⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 452341522 603979776 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 1607 (mod 2048): B = 474165010 (mod 603979776), arms meet at
clock 26, endpoint 3754955 + 4782969 z, no helpers. -/
def route21 : Chain :=
  ⟨⟨474165010, 603979776⟩, 26, [], 26⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 474165010 603979776 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 1881 (mod 2048): B = 554970898 (mod 603979776), arms meet at
clock 26, endpoint 4394864 + 4782969 z, no helpers. -/
def route22 : Chain :=
  ⟨⟨554970898, 603979776⟩, 26, [], 26⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 554970898 603979776 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 1943 (mod 2048): B = 573255442 (mod 603979776), arms meet at
clock 26, endpoint 13618982 + 14348907 z, no helpers. -/
def route23 : Chain :=
  ⟨⟨573255442, 603979776⟩, 26, [], 26⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 573255442 603979776 :=
  path (face J) hinv route23 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow9Deep
