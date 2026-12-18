import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,1) depth 13: twenty-one merged classes

Row (2,1) is `B = 82 + 1152 n` (mali's V J map n-70e7a5cbda).
Depth <= 12 merged classes were formalized separately
(UnifiedMergedRow1); these are the minimal equal-clock merged
classes at depth 13: n = 167 mod 8192, n = 1327 mod 8192, n = 1886 mod 8192, n = 1918 mod 8192, n = 1925 mod 8192, n = 2117 mod 8192, n = 2919 mod 8192, n = 2951 mod 8192, n = 3155 mod 8192, n = 3218 mod 8192, n = 3960 mod 8192, n = 3967 mod 8192, n = 4275 mod 8192, n = 4318 mod 8192, n = 5335 mod 8192, n = 5351 mod 8192, n = 5615 mod 8192, n = 5678 mod 8192, n = 7059 mod 8192, n = 7326 mod 8192, n = 7831 mod 8192.
Arms `B` and `9B-1` meet at equal clock 20, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 21/8192 of row parameter,
pairwise disjoint, disjoint from depth <= 12 classes and from mali's
largest paid row-1 class `n = 121 (mod 512)`. Ternary overlap not
computed, no net coverage claimed. Rest of row, both callbacks,
Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow1Depth13
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 167 (mod 8192): B = 192466 (mod 9437184), clock 20, endpoint 32516 + 1594323 z. -/
def route0 : Chain :=
  ⟨⟨192466, 9437184⟩, 20, [], 20⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 192466 9437184 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 1327 (mod 8192): B = 1528786 (mod 9437184), clock 20, endpoint 258275 + 1594323 z. -/
def route1 : Chain :=
  ⟨⟨1528786, 9437184⟩, 20, [], 20⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1528786 9437184 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 1886 (mod 8192): B = 2172754 (mod 9437184), clock 20, endpoint 367067 + 1594323 z. -/
def route2 : Chain :=
  ⟨⟨2172754, 9437184⟩, 20, [], 20⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2172754 9437184 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 1918 (mod 8192): B = 2209618 (mod 9437184), clock 20, endpoint 373295 + 1594323 z. -/
def route3 : Chain :=
  ⟨⟨2209618, 9437184⟩, 20, [], 20⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2209618 9437184 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 1925 (mod 8192): B = 2217682 (mod 9437184), clock 20, endpoint 124886 + 531441 z. -/
def route4 : Chain :=
  ⟨⟨2217682, 9437184⟩, 20, [], 20⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2217682 9437184 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 2117 (mod 8192): B = 2438866 (mod 9437184), clock 20, endpoint 137342 + 531441 z. -/
def route5 : Chain :=
  ⟨⟨2438866, 9437184⟩, 20, [], 20⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2438866 9437184 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 2919 (mod 8192): B = 3362770 (mod 9437184), clock 20, endpoint 568109 + 1594323 z. -/
def route6 : Chain :=
  ⟨⟨3362770, 9437184⟩, 20, [], 20⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3362770 9437184 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 2951 (mod 8192): B = 3399634 (mod 9437184), clock 20, endpoint 574337 + 1594323 z. -/
def route7 : Chain :=
  ⟨⟨3399634, 9437184⟩, 20, [], 20⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3399634 9437184 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 3155 (mod 8192): B = 3634642 (mod 9437184), clock 20, endpoint 204680 + 531441 z. -/
def route8 : Chain :=
  ⟨⟨3634642, 9437184⟩, 20, [], 20⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3634642 9437184 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 3218 (mod 8192): B = 3707218 (mod 9437184), clock 20, endpoint 626300 + 1594323 z. -/
def route9 : Chain :=
  ⟨⟨3707218, 9437184⟩, 20, [], 20⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3707218 9437184 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 3960 (mod 8192): B = 4562002 (mod 9437184), clock 20, endpoint 770708 + 1594323 z. -/
def route10 : Chain :=
  ⟨⟨4562002, 9437184⟩, 20, [], 20⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4562002 9437184 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 3967 (mod 8192): B = 4570066 (mod 9437184), clock 20, endpoint 257357 + 531441 z. -/
def route11 : Chain :=
  ⟨⟨4570066, 9437184⟩, 20, [], 20⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4570066 9437184 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 4275 (mod 8192): B = 4924882 (mod 9437184), clock 20, endpoint 832013 + 1594323 z. -/
def route12 : Chain :=
  ⟨⟨4924882, 9437184⟩, 20, [], 20⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4924882 9437184 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 4318 (mod 8192): B = 4974418 (mod 9437184), clock 20, endpoint 2521145 + 4782969 z. -/
def route13 : Chain :=
  ⟨⟨4974418, 9437184⟩, 20, [], 20⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4974418 9437184 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 5335 (mod 8192): B = 6146002 (mod 9437184), clock 20, endpoint 3114929 + 4782969 z. -/
def route14 : Chain :=
  ⟨⟨6146002, 9437184⟩, 20, [], 20⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6146002 9437184 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 5351 (mod 8192): B = 6164434 (mod 9437184), clock 20, endpoint 3124271 + 4782969 z. -/
def route15 : Chain :=
  ⟨⟨6164434, 9437184⟩, 20, [], 20⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6164434 9437184 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 5615 (mod 8192): B = 6468562 (mod 9437184), clock 20, endpoint 364268 + 531441 z. -/
def route16 : Chain :=
  ⟨⟨6468562, 9437184⟩, 20, [], 20⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6468562 9437184 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 5678 (mod 8192): B = 6541138 (mod 9437184), clock 20, endpoint 1105064 + 1594323 z. -/
def route17 : Chain :=
  ⟨⟨6541138, 9437184⟩, 20, [], 20⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6541138 9437184 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 7059 (mod 8192): B = 8132050 (mod 9437184), clock 20, endpoint 1373834 + 1594323 z. -/
def route18 : Chain :=
  ⟨⟨8132050, 9437184⟩, 20, [], 20⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8132050 9437184 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 7326 (mod 8192): B = 8439634 (mod 9437184), clock 20, endpoint 1425797 + 1594323 z. -/
def route19 : Chain :=
  ⟨⟨8439634, 9437184⟩, 20, [], 20⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8439634 9437184 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 7831 (mod 8192): B = 9021394 (mod 9437184), clock 20, endpoint 1524080 + 1594323 z. -/
def route20 : Chain :=
  ⟨⟨9021394, 9437184⟩, 20, [], 20⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9021394 9437184 :=
  path (face J) hinv route20 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow1Depth13
