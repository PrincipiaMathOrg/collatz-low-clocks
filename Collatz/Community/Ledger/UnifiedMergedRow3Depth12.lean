import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,3) depth 12: seven merged classes

Row (2,3) is `B = 4114 + 4608 n` (mali's V J map n-70e7a5cbda).
Depth <= 11 merged classes were formalized separately
(UnifiedMergedRow3); these are the minimal equal-clock merged
classes at depth 12: n = 167 mod 4096, n = 171 mod 4096, n = 279 mod 4096, n = 991 mod 4096, n = 1220 mod 4096, n = 1937 mod 4096, n = 3015 mod 4096.
Arms `B` and `9B-1` meet at equal clock 21, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 7/4096 of row parameter,
pairwise disjoint, disjoint from depth <= 11 classes and from mali's
largest paid row-3 class `n = 499 (mod 512)` (none is a largest
subclass). Ternary overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow3Depth12
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 167 (mod 4096): B = 773650 (mod 18874368), clock 21, endpoint 65351 + 1594323 z. -/
def route0 : Chain :=
  ⟨⟨773650, 18874368⟩, 21, [], 21⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 773650 18874368 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 171 (mod 4096): B = 792082 (mod 18874368), clock 21, endpoint 66908 + 1594323 z. -/
def route1 : Chain :=
  ⟨⟨792082, 18874368⟩, 21, [], 21⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 792082 18874368 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 279 (mod 4096): B = 1289746 (mod 18874368), clock 21, endpoint 326837 + 4782969 z. -/
def route2 : Chain :=
  ⟨⟨1289746, 18874368⟩, 21, [], 21⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1289746 18874368 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 991 (mod 4096): B = 4570642 (mod 18874368), clock 21, endpoint 386084 + 1594323 z. -/
def route3 : Chain :=
  ⟨⟨4570642, 18874368⟩, 21, [], 21⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4570642 18874368 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 1220 (mod 4096): B = 5625874 (mod 18874368), clock 21, endpoint 475220 + 1594323 z. -/
def route4 : Chain :=
  ⟨⟨5625874, 18874368⟩, 21, [], 21⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5625874 18874368 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1937 (mod 4096): B = 8929810 (mod 18874368), clock 21, endpoint 251435 + 531441 z. -/
def route5 : Chain :=
  ⟨⟨8929810, 18874368⟩, 21, [], 21⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8929810 18874368 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 3015 (mod 4096): B = 13897234 (mod 18874368), clock 21, endpoint 3521711 + 4782969 z. -/
def route6 : Chain :=
  ⟨⟨13897234, 18874368⟩, 21, [], 21⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13897234 18874368 :=
  path (face J) hinv route6 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow3Depth12
