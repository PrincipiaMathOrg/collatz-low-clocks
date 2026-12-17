import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,5): eight merged classes at depth at most 10

Row (2,5) is `B = 11026 + 18432 n` (mali's V J map n-70e7a5cbda).
Each class below is a whole residue class `n = r (mod 2^d)`,
`d <= 10`, whose two arms `B` and `9B - 1` meet at equal clock
`d + 11` with no helpers, so the empty-hop chain pays it at every
Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together they are 13/1024 of the
row parameter. Identification is by exact recomputation here; no
completeness claim is made (mali's table counts 15 merged leaves
on this row at D = 10 under his splitting, not reproduced).
Eight residue classes only: the rest of row (2,5), both callbacks,
and Collatz itself remain open. -/

namespace CollatzConjecture.UnifiedMergedRow5
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 228 (mod 256): B = 4213522 (mod 4718592), arms meet at
clock 19, endpoint 158186 + 177147 z, no helpers. -/
def route0 : Chain :=
  ⟨⟨4213522, 4718592⟩, 19, [], 19⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4213522 4718592 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 152 (mod 512): B = 2812690 (mod 9437184), arms meet at
clock 20, endpoint 158393 + 531441 z, no helpers. -/
def route1 : Chain :=
  ⟨⟨2812690, 9437184⟩, 20, [], 20⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2812690 9437184 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 164 (mod 512): B = 3033874 (mod 9437184), arms meet at
clock 20, endpoint 170849 + 531441 z, no helpers. -/
def route2 : Chain :=
  ⟨⟨3033874, 9437184⟩, 20, [], 20⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3033874 9437184 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 4 (mod 1024): B = 84754 (mod 18874368), arms meet at
clock 21, endpoint 2387 + 531441 z, no helpers. -/
def route3 : Chain :=
  ⟨⟨84754, 18874368⟩, 21, [], 21⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84754 18874368 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 204 (mod 1024): B = 3771154 (mod 18874368), arms meet at
clock 21, endpoint 106184 + 531441 z, no helpers. -/
def route4 : Chain :=
  ⟨⟨3771154, 18874368⟩, 21, [], 21⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3771154 18874368 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 273 (mod 1024): B = 5042962 (mod 18874368), arms meet at
clock 21, endpoint 425981 + 1594323 z, no helpers. -/
def route5 : Chain :=
  ⟨⟨5042962, 18874368⟩, 21, [], 21⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5042962 18874368 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 280 (mod 1024): B = 5171986 (mod 18874368), arms meet at
clock 21, endpoint 436880 + 1594323 z, no helpers. -/
def route6 : Chain :=
  ⟨⟨5171986, 18874368⟩, 21, [], 21⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5171986 18874368 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 292 (mod 1024): B = 5393170 (mod 18874368), arms meet at
clock 21, endpoint 455564 + 1594323 z, no helpers. -/
def route7 : Chain :=
  ⟨⟨5393170, 18874368⟩, 21, [], 21⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5393170 18874368 :=
  path (face J) hinv route7 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow5
