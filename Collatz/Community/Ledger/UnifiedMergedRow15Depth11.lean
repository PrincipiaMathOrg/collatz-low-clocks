import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,15): ten merged classes at depth 11

Row (2,15) is `B = 6582034 + 18874368 n` (mali's V J map
n-70e7a5cbda). Depth at most 10 merged classes were formalized
separately (UnifiedMergedRow15). Each class below is a whole
residue class `n = r (mod 2048)` whose two arms `B` and `9B - 1`
meet at equal clock 32 with no helpers, so the empty-hop chain
pays it at every Unified rank `WalletUnifiedResidual.V J` via
anton's `WalletBottomFork.path`/`face`. Together they are
10/2048 of the row parameter, pairwise disjoint, and disjoint
from mali's largest paid row-(2,15) class `n = 2 (mod 4)`
(formalized separately). Identification is by exact
recomputation here; the scan in verify.py finds exactly these
ten minimal equal-clock classes at depth 11 outside the depth
at most 10 classes, and no completeness claim is made beyond
that scan. Ternary overlap is not computed, so no net new
coverage is claimed. Ten residue classes only: the rest of row
(2,15), both callbacks, and Collatz itself remain open. -/

namespace CollatzConjecture.UnifiedMergedRow15Depth11
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 360 (mod 2048): B = 6801354514 (mod 38654705664), arms meet at
clock 32, endpoint 22722410 + 129140163 z, no helpers. -/
def route0 : Chain :=
  ⟨⟨6801354514, 38654705664⟩, 32, [], 32⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6801354514 38654705664 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 380 (mod 2048): B = 7178841874 (mod 38654705664), arms meet at
clock 32, endpoint 23983544 + 129140163 z, no helpers. -/
def route1 : Chain :=
  ⟨⟨7178841874, 38654705664⟩, 32, [], 32⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7178841874 38654705664 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 1141 (mod 2048): B = 21542235922 (mod 38654705664), arms meet at
clock 32, endpoint 71969708 + 129140163 z, no helpers. -/
def route2 : Chain :=
  ⟨⟨21542235922, 38654705664⟩, 32, [], 32⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21542235922 38654705664 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 1184 (mod 2048): B = 22353833746 (mod 38654705664), arms meet at
clock 32, endpoint 74681147 + 129140163 z, no helpers. -/
def route3 : Chain :=
  ⟨⟨22353833746, 38654705664⟩, 32, [], 32⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22353833746 38654705664 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 1277 (mod 2048): B = 24109149970 (mod 38654705664), arms meet at
clock 32, endpoint 241636265 + 387420489 z, no helpers. -/
def route4 : Chain :=
  ⟨⟨24109149970, 38654705664⟩, 32, [], 32⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24109149970 38654705664 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1381 (mod 2048): B = 26072084242 (mod 38654705664), arms meet at
clock 32, endpoint 261309962 + 387420489 z, no helpers. -/
def route5 : Chain :=
  ⟨⟨26072084242, 38654705664⟩, 32, [], 32⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26072084242 38654705664 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1596 (mod 2048): B = 30130073362 (mod 38654705664), arms meet at
clock 32, endpoint 301981547 + 387420489 z, no helpers. -/
def route6 : Chain :=
  ⟨⟨30130073362, 38654705664⟩, 32, [], 32⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30130073362 38654705664 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1672 (mod 2048): B = 31564525330 (mod 38654705664), arms meet at
clock 32, endpoint 316358480 + 387420489 z, no helpers. -/
def route7 : Chain :=
  ⟨⟨31564525330, 38654705664⟩, 32, [], 32⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31564525330 38654705664 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1688 (mod 2048): B = 31866515218 (mod 38654705664), arms meet at
clock 32, endpoint 35487245 + 43046721 z, no helpers. -/
def route8 : Chain :=
  ⟨⟨31866515218, 38654705664⟩, 32, [], 32⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31866515218 38654705664 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1968 (mod 2048): B = 37151338258 (mod 38654705664), arms meet at
clock 32, endpoint 124117616 + 129140163 z, no helpers. -/
def route9 : Chain :=
  ⟨⟨37151338258, 38654705664⟩, 32, [], 32⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37151338258 38654705664 :=
  path (face J) hinv route9 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow15Depth11
