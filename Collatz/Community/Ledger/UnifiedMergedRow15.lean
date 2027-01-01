import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,15): eight merged classes at depth at most 10

Row (2,15) is `B = 6582034 + 18874368 n` (mali's V J map
n-70e7a5cbda, which counts 0 merged leaves at depth 7 under his
splitting). Each class below is a whole residue class
`n = r (mod 2^d)`, `8 <= d <= 10`, whose two arms `B` and `9B - 1`
meet at equal clock `d + 21` with no helpers, so the empty-hop
chain pays it at every Unified rank `WalletUnifiedResidual.V J`
via anton's `WalletBottomFork.path`/`face`. Together they are
13/1024 of the row parameter, pairwise disjoint, and disjoint
from mali's largest paid row-(2,15) class `n = 2 (mod 4)`
(formalized separately). Identification is by exact recomputation
here; the minimality scan in verify.py finds exactly these eight
minimal equal-clock classes at depth at most 10, and no
completeness claim is made beyond that scan. Eight residue
classes only: the rest of row (2,15), both callbacks, and Collatz
itself remain open. -/

namespace CollatzConjecture.UnifiedMergedRow15
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 72 (mod 256): B = 1365536530 (mod 4831838208), arms meet at
clock 29, endpoint 4055177 + 14348907 z, no helpers. -/
def route0 : Chain :=
  ⟨⟨1365536530, 4831838208⟩, 29, [], 29⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1365536530 4831838208 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 188 (mod 512): B = 3554963218 (mod 9663676416), arms meet at
clock 30, endpoint 15835538 + 43046721 z, no helpers. -/
def route1 : Chain :=
  ⟨⟨3554963218, 9663676416⟩, 30, [], 30⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3554963218 9663676416 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 264 (mod 512): B = 4989415186 (mod 9663676416), arms meet at
clock 30, endpoint 22225286 + 43046721 z, no helpers. -/
def route2 : Chain :=
  ⟨⟨4989415186, 9663676416⟩, 30, [], 30⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4989415186 9663676416 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 104 (mod 1024): B = 1969516306 (mod 19327352832), arms meet at
clock 31, endpoint 4386593 + 43046721 z, no helpers. -/
def route3 : Chain :=
  ⟨⟨1969516306, 19327352832⟩, 31, [], 31⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1969516306 19327352832 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 613 (mod 1024): B = 11576569618 (mod 19327352832), arms meet at
clock 31, endpoint 77351519 + 129140163 z, no helpers. -/
def route4 : Chain :=
  ⟨⟨11576569618, 19327352832⟩, 31, [], 31⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11576569618 19327352832 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 688 (mod 1024): B = 12992147218 (mod 19327352832), arms meet at
clock 31, endpoint 28936676 + 43046721 z, no helpers. -/
def route5 : Chain :=
  ⟨⟨12992147218, 19327352832⟩, 31, [], 31⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12992147218 19327352832 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 828 (mod 1024): B = 15634558738 (mod 19327352832), arms meet at
clock 31, endpoint 104465909 + 129140163 z, no helpers. -/
def route6 : Chain :=
  ⟨⟨15634558738, 19327352832⟩, 31, [], 31⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15634558738 19327352832 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 904 (mod 1024): B = 17069010706 (mod 19327352832), arms meet at
clock 31, endpoint 114050531 + 129140163 z, no helpers. -/
def route7 : Chain :=
  ⟨⟨17069010706, 19327352832⟩, 31, [], 31⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17069010706 19327352832 :=
  path (face J) hinv route7 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow15
