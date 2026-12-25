import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,1): all 14 merged classes at depth at most 12

Row (2,1) is `B = 82 + 1152 n`.  Mali's computed V J map
n-70e7a5cbda counts exactly 14 merged classes on this row at
depth D = 12; several of the equal-clock exits below also appear
(as lifts to modulus 4718592) in kolpakovalexander's ordinary-exit
list n-b37e1c7423.  Each class below is a whole residue class
`n = r (mod 2^d)`, `d <= 12`, whose two arms `B` and `9B - 1`
meet at equal clock `d + 7` with no helpers, so the empty-hop
chain pays it at every Unified rank `WalletUnifiedResidual.V J`
via anton's `WalletBottomFork.path`/`face`.  Together they are
23/4096 of the row parameter.  They are disjoint from mali's
largest paid row-(2,1) class `139474 mod 589824` (formalized
separately).  Fourteen residue classes only: the rest of
row (2,1), both callbacks, and Collatz itself remain open. -/

namespace CollatzConjecture.UnifiedMergedRow1
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 990 (mod 1024): B = 1140562 (mod 1179648), arms meet at
clock 17, endpoint 171278 + 177147 z, no helpers. -/
def route0 : Chain :=
  ⟨⟨1140562, 1179648⟩, 17, [], 17⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1140562 1179648 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 999 (mod 1024): B = 1150930 (mod 1179648), arms meet at
clock 17, endpoint 172835 + 177147 z, no helpers. -/
def route1 : Chain :=
  ⟨⟨1150930, 1179648⟩, 17, [], 17⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1150930 1179648 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 734 (mod 2048): B = 845650 (mod 2359296), arms meet at
clock 18, endpoint 190487 + 531441 z, no helpers. -/
def route2 : Chain :=
  ⟨⟨845650, 2359296⟩, 18, [], 18⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 845650 2359296 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 1751 (mod 2048): B = 2017234 (mod 2359296), arms meet at
clock 18, endpoint 454391 + 531441 z, no helpers. -/
def route3 : Chain :=
  ⟨⟨2017234, 2359296⟩, 18, [], 18⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2017234 2359296 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 1767 (mod 2048): B = 2035666 (mod 2359296), arms meet at
clock 18, endpoint 458543 + 531441 z, no helpers. -/
def route4 : Chain :=
  ⟨⟨2035666, 2359296⟩, 18, [], 18⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2035666 2359296 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 303 (mod 4096): B = 349138 (mod 4718592), arms meet at
clock 19, endpoint 39323 + 531441 z, no helpers. -/
def route5 : Chain :=
  ⟨⟨349138, 4718592⟩, 19, [], 19⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 349138 4718592 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 894 (mod 4096): B = 1029970 (mod 4718592), arms meet at
clock 19, endpoint 116003 + 531441 z, no helpers. -/
def route6 : Chain :=
  ⟨⟨1029970, 4718592⟩, 19, [], 19⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1029970 4718592 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1246 (mod 4096): B = 1435474 (mod 4718592), arms meet at
clock 19, endpoint 485021 + 1594323 z, no helpers. -/
def route7 : Chain :=
  ⟨⟨1435474, 4718592⟩, 19, [], 19⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1435474 4718592 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1927 (mod 4096): B = 2219986 (mod 4718592), arms meet at
clock 19, endpoint 250031 + 531441 z, no helpers. -/
def route8 : Chain :=
  ⟨⟨2219986, 4718592⟩, 19, [], 19⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2219986 4718592 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1939 (mod 4096): B = 2233810 (mod 4718592), arms meet at
clock 19, endpoint 251588 + 531441 z, no helpers. -/
def route9 : Chain :=
  ⟨⟨2233810, 4718592⟩, 19, [], 19⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2233810 4718592 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 2263 (mod 4096): B = 2607058 (mod 4718592), arms meet at
clock 19, endpoint 880877 + 1594323 z, no helpers. -/
def route10 : Chain :=
  ⟨⟨2607058, 4718592⟩, 19, [], 19⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2607058 4718592 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 2279 (mod 4096): B = 2625490 (mod 4718592), arms meet at
clock 19, endpoint 887105 + 1594323 z, no helpers. -/
def route11 : Chain :=
  ⟨⟨2625490, 4718592⟩, 19, [], 19⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2625490 4718592 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 2936 (mod 4096): B = 3382354 (mod 4718592), arms meet at
clock 19, endpoint 380945 + 531441 z, no helpers. -/
def route12 : Chain :=
  ⟨⟨3382354, 4718592⟩, 19, [], 19⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3382354 4718592 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 3141 (mod 4096): B = 3618514 (mod 4718592), arms meet at
clock 19, endpoint 135848 + 177147 z, no helpers. -/
def route13 : Chain :=
  ⟨⟨3618514, 4718592⟩, 19, [], 19⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3618514 4718592 :=
  path (face J) hinv route13 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow1
