import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,4): twelve merged classes at depth at most 11

Row (2,4) is `B = 6418 + 9216 n` (mali's V J map n-70e7a5cbda).
Each class below is a whole residue class `n = r (mod 2^d)`,
`d <= 11`, whose two arms `B` and `9B - 1` meet at equal clock
`d + 10` with no helpers, so the empty-hop chain pays it at every
Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together they are 19/2048 of the
row parameter. Identification is by exact recomputation here; no
completeness claim is made (mali's table counts 13 merged leaves
on this row at D = 11 under his splitting, not reproduced).
Twelve residue classes only: the rest of row (2,4), both callbacks,
and Collatz itself remain open. -/

namespace CollatzConjecture.UnifiedMergedRow4
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 357 (mod 512): B = 3296530 (mod 4718592), arms meet at
clock 19, endpoint 371279 + 531441 z, no helpers. -/
def route0 : Chain :=
  ⟨⟨3296530, 4718592⟩, 19, [], 19⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3296530 4718592 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 137 (mod 1024): B = 1269010 (mod 9437184), arms meet at
clock 20, endpoint 214388 + 1594323 z, no helpers. -/
def route1 : Chain :=
  ⟨⟨1269010, 9437184⟩, 20, [], 20⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1269010 9437184 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 485 (mod 1024): B = 4476178 (mod 9437184), arms meet at
clock 20, endpoint 756209 + 1594323 z, no helpers. -/
def route2 : Chain :=
  ⟨⟨4476178, 9437184⟩, 20, [], 20⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4476178 9437184 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 546 (mod 1024): B = 5038354 (mod 9437184), arms meet at
clock 20, endpoint 851183 + 1594323 z, no helpers. -/
def route3 : Chain :=
  ⟨⟨5038354, 9437184⟩, 20, [], 20⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5038354 9437184 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 1021 (mod 1024): B = 9415954 (mod 9437184), arms meet at
clock 20, endpoint 530246 + 531441 z, no helpers. -/
def route4 : Chain :=
  ⟨⟨9415954, 9437184⟩, 20, [], 20⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9415954 9437184 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 30 (mod 2048): B = 282898 (mod 18874368), arms meet at
clock 21, endpoint 23897 + 1594323 z, no helpers. -/
def route5 : Chain :=
  ⟨⟨282898, 18874368⟩, 21, [], 21⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 282898 18874368 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 237 (mod 2048): B = 2190610 (mod 18874368), arms meet at
clock 21, endpoint 185042 + 1594323 z, no helpers. -/
def route6 : Chain :=
  ⟨⟨2190610, 18874368⟩, 21, [], 21⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2190610 18874368 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 253 (mod 2048): B = 2338066 (mod 18874368), arms meet at
clock 21, endpoint 197498 + 1594323 z, no helpers. -/
def route7 : Chain :=
  ⟨⟨2338066, 18874368⟩, 21, [], 21⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2338066 18874368 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1061 (mod 2048): B = 9784594 (mod 18874368), arms meet at
clock 21, endpoint 826508 + 1594323 z, no helpers. -/
def route8 : Chain :=
  ⟨⟨9784594, 18874368⟩, 21, [], 21⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9784594 18874368 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1253 (mod 2048): B = 11554066 (mod 18874368), arms meet at
clock 21, endpoint 2927927 + 4782969 z, no helpers. -/
def route9 : Chain :=
  ⟨⟨11554066, 18874368⟩, 21, [], 21⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11554066 18874368 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 1314 (mod 2048): B = 12116242 (mod 18874368), arms meet at
clock 21, endpoint 3070388 + 4782969 z, no helpers. -/
def route10 : Chain :=
  ⟨⟨12116242, 18874368⟩, 21, [], 21⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12116242 18874368 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 1929 (mod 2048): B = 17784082 (mod 18874368), arms meet at
clock 21, endpoint 4506680 + 4782969 z, no helpers. -/
def route11 : Chain :=
  ⟨⟨17784082, 18874368⟩, 21, [], 21⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17784082 18874368 :=
  path (face J) hinv route11 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow4
