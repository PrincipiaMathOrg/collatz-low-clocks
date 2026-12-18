import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,11): five merged classes at depth at most 13

Row (2,11) is `B = 93970 + 1179648 n` (mali's V J map n-70e7a5cbda,
which counts no merged leaf at depth 7). Each class below is a whole
residue class `n = r (mod 2^d)`, `d = 12` or `13`, whose two arms
`B` and `9B - 1` meet at equal clock `d + 17` with no helpers, so the
empty-hop chain pays it at every Unified rank
`WalletUnifiedResidual.V J` via anton's `WalletBottomFork.path`/`face`.
Together they are 3/4096 of the row parameter, pairwise disjoint.
Identification is by exact recomputation here; no completeness claim
is made against mali's splitting, and overlap with ternary row-11
classes is not computed. Two further minimal classes at this depth,
`n = 2299 (mod 4096)` and `n = 3323 (mod 8192)`, are excluded: both
are subclasses of mali's largest paid row-(2,11) class
`B = 69693202 (mod 75497472)`, already formalized separately.
Five residue classes only: the rest of row (2,11), both callbacks,
and Collatz itself remain open. -/

namespace CollatzConjecture.UnifiedMergedRow11
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 2921 (mod 4096): B = 3445845778 (mod 4831838208), arms meet at
clock 29, endpoint 10232984 + 14348907 z, no helpers. -/
def route0 : Chain :=
  ⟨⟨3445845778, 4831838208⟩, 29, [], 29⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3445845778 4831838208 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 681 (mod 8192): B = 803434258 (mod 9663676416), arms meet at
clock 30, endpoint 3578888 + 43046721 z, no helpers. -/
def route1 : Chain :=
  ⟨⟨803434258, 9663676416⟩, 30, [], 30⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 803434258 9663676416 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 1131 (mod 8192): B = 1334275858 (mod 9663676416), arms meet at
clock 30, endpoint 1981172 + 14348907 z, no helpers. -/
def route2 : Chain :=
  ⟨⟨1334275858, 9663676416⟩, 30, [], 30⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1334275858 9663676416 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 1897 (mod 8192): B = 2237886226 (mod 9663676416), arms meet at
clock 30, endpoint 9968636 + 43046721 z, no helpers. -/
def route3 : Chain :=
  ⟨⟨2237886226, 9663676416⟩, 30, [], 30⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2237886226 9663676416 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 4658 (mod 8192): B = 5494894354 (mod 9663676416), arms meet at
clock 30, endpoint 8158979 + 14348907 z, no helpers. -/
def route4 : Chain :=
  ⟨⟨5494894354, 9663676416⟩, 30, [], 30⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5494894354 9663676416 :=
  path (face J) hinv route4 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow11
