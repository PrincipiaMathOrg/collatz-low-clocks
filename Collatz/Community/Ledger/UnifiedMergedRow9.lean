import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,9): nineteen merged classes at depth at most 9

Row (2,9) is `B = 241426 + 294912 n` (mali's V J map n-70e7a5cbda).
Each class below is a whole residue class `n = r (mod 2^d)`,
`3 <= d <= 9`, whose two arms `B` and `9B - 1` meet at equal clock
`d + 15` with no helpers, so the empty-hop chain pays it at every
Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together they are 170/512 of the
row parameter, pairwise disjoint. Identification is by exact
recomputation here; no completeness claim is made (mali's table
counts 8 merged leaves on this row at D = 9 under his splitting,
not reproduced). Nineteen residue classes only: the rest of row
(2,9), both callbacks, and Collatz itself remain open. -/

namespace CollatzConjecture.UnifiedMergedRow9
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 0 (mod 8): B = 241426 (mod 2359296), arms meet at
clock 18, endpoint 18128 + 177147 z, no helpers. -/
def route0 : Chain :=
  ⟨⟨241426, 2359296⟩, 18, [], 18⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 241426 2359296 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 14 (mod 16): B = 4370194 (mod 4718592), arms meet at
clock 19, endpoint 492203 + 531441 z, no helpers. -/
def route1 : Chain :=
  ⟨⟨4370194, 4718592⟩, 19, [], 19⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4370194 4718592 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 9 (mod 32): B = 2895634 (mod 9437184), arms meet at
clock 20, endpoint 163064 + 531441 z, no helpers. -/
def route2 : Chain :=
  ⟨⟨2895634, 9437184⟩, 20, [], 20⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2895634 9437184 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 18 (mod 32): B = 5549842 (mod 9437184), arms meet at
clock 20, endpoint 937595 + 1594323 z, no helpers. -/
def route3 : Chain :=
  ⟨⟨5549842, 9437184⟩, 20, [], 20⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5549842 9437184 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 42 (mod 64): B = 12627730 (mod 18874368), arms meet at
clock 21, endpoint 3200006 + 4782969 z, no helpers. -/
def route4 : Chain :=
  ⟨⟨12627730, 18874368⟩, 21, [], 21⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12627730 18874368 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 49 (mod 64): B = 14692114 (mod 18874368), arms meet at
clock 21, endpoint 1241048 + 1594323 z, no helpers. -/
def route5 : Chain :=
  ⟨⟨14692114, 18874368⟩, 21, [], 21⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14692114 18874368 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 21 (mod 128): B = 6434578 (mod 37748736), arms meet at
clock 22, endpoint 271766 + 1594323 z, no helpers. -/
def route6 : Chain :=
  ⟨⟨6434578, 37748736⟩, 22, [], 22⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6434578 37748736 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 33 (mod 128): B = 9973522 (mod 37748736), arms meet at
clock 22, endpoint 1263701 + 4782969 z, no helpers. -/
def route7 : Chain :=
  ⟨⟨9973522, 37748736⟩, 22, [], 22⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9973522 37748736 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 122 (mod 128): B = 36220690 (mod 37748736), arms meet at
clock 22, endpoint 13768076 + 14348907 z, no helpers. -/
def route8 : Chain :=
  ⟨⟨36220690, 37748736⟩, 22, [], 22⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36220690 37748736 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 65 (mod 256): B = 19410706 (mod 75497472), arms meet at
clock 23, endpoint 3689165 + 14348907 z, no helpers. -/
def route9 : Chain :=
  ⟨⟨19410706, 75497472⟩, 23, [], 23⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19410706 75497472 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 90 (mod 256): B = 26783506 (mod 75497472), arms meet at
clock 23, endpoint 15271274 + 43046721 z, no helpers. -/
def route10 : Chain :=
  ⟨⟨26783506, 75497472⟩, 23, [], 23⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26783506 75497472 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 119 (mod 256): B = 35335954 (mod 75497472), arms meet at
clock 23, endpoint 746210 + 1594323 z, no helpers. -/
def route11 : Chain :=
  ⟨⟨35335954, 75497472⟩, 23, [], 23⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35335954 75497472 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 245 (mod 256): B = 72494866 (mod 75497472), arms meet at
clock 23, endpoint 4592747 + 4782969 z, no helpers. -/
def route12 : Chain :=
  ⟨⟨72494866, 75497472⟩, 23, [], 23⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72494866 75497472 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 55 (mod 512): B = 16461586 (mod 150994944), arms meet at
clock 24, endpoint 521444 + 4782969 z, no helpers. -/
def route13 : Chain :=
  ⟨⟨16461586, 150994944⟩, 24, [], 24⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16461586 150994944 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 257 (mod 512): B = 76033810 (mod 150994944), arms meet at
clock 24, endpoint 21676268 + 43046721 z, no helpers. -/
def route14 : Chain :=
  ⟨⟨76033810, 150994944⟩, 24, [], 24⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76033810 150994944 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 293 (mod 512): B = 86650642 (mod 150994944), arms meet at
clock 24, endpoint 2744777 + 4782969 z, no helpers. -/
def route15 : Chain :=
  ⟨⟨86650642, 150994944⟩, 24, [], 24⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 86650642 150994944 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 309 (mod 512): B = 91369234 (mod 150994944), arms meet at
clock 24, endpoint 8682734 + 14348907 z, no helpers. -/
def route16 : Chain :=
  ⟨⟨91369234, 150994944⟩, 24, [], 24⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91369234 150994944 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 316 (mod 512): B = 93433618 (mod 150994944), arms meet at
clock 24, endpoint 986546 + 1594323 z, no helpers. -/
def route17 : Chain :=
  ⟨⟨93433618, 150994944⟩, 24, [], 24⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93433618 150994944 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 410 (mod 512): B = 121155346 (mod 150994944), arms meet at
clock 24, endpoint 103619513 + 129140163 z, no helpers. -/
def route18 : Chain :=
  ⟨⟨121155346, 150994944⟩, 24, [], 24⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121155346 150994944 :=
  path (face J) hinv route18 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow9
