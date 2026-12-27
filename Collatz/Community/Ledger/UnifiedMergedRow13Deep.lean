import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified row (2,13): sixteen merged classes at depths 12-14

Row (2,13) is `B = 4222738 + 4718592 n` (mali's V J map
n-70e7a5cbda). The sixteen whole residue classes below (one at
depth 12, three at depth 13, twelve at depth 14) have arms
`B` and `9B - 1` meeting at equal clock `d + 19` with no
helpers, so the empty-hop chain pays each at every Unified
rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together they are 22/16384 of
the row parameter, pairwise disjoint, disjoint from the
depth-11 class `n = 779 (mod 2048)` formalized separately and
from mali's largest paid row-(2,13) class `n = 23 (mod 32)`.
Identification is by exact recomputation here; the minimality
scan in verify.py finds exactly these sixteen minimal
equal-clock classes at depths 12-14 outside the depth-11
class, and no completeness claim is made beyond that scan.
Ternary overlap is not computed, so no net new coverage is
claimed beyond these classes. The rest of row (2,13), both
callbacks, and Collatz itself remain open. -/

namespace CollatzConjecture.UnifiedMergedRow13Deep
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 1291 (mod 4096): B = 6095925010 (mod 19327352832), arms meet at
clock 31, endpoint 40731329 + 129140163 z, no helpers. -/
def route0 : Chain :=
  ⟨⟨6095925010, 19327352832⟩, 31, [], 31⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6095925010 19327352832 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 4363 (mod 8192): B = 20591439634 (mod 38654705664), arms meet at
clock 32, endpoint 206379677 + 387420489 z, no helpers. -/
def route1 : Chain :=
  ⟨⟨20591439634, 38654705664⟩, 32, [], 32⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20591439634 38654705664 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 7691 (mod 8192): B = 36294913810 (mod 38654705664), arms meet at
clock 32, endpoint 121256417 + 129140163 z, no helpers. -/
def route2 : Chain :=
  ⟨⟨36294913810, 38654705664⟩, 32, [], 32⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36294913810 38654705664 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 8130 (mod 8192): B = 38366375698 (mod 38654705664), arms meet at
clock 32, endpoint 128176892 + 129140163 z, no helpers. -/
def route3 : Chain :=
  ⟨⟨38366375698, 38654705664⟩, 32, [], 32⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38366375698 38654705664 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 2251 (mod 16384): B = 10625773330 (mod 77309411328), arms meet at
clock 33, endpoint 53248916 + 387420489 z, no helpers. -/
def route4 : Chain :=
  ⟨⟨10625773330, 77309411328⟩, 33, [], 33⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10625773330 77309411328 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 2618 (mod 16384): B = 12357496594 (mod 77309411328), arms meet at
clock 33, endpoint 20642366 + 129140163 z, no helpers. -/
def route5 : Chain :=
  ⟨⟨12357496594, 77309411328⟩, 33, [], 33⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12357496594 77309411328 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 6082 (mod 16384): B = 28702699282 (mod 77309411328), arms meet at
clock 33, endpoint 143837777 + 387420489 z, no helpers. -/
def route6 : Chain :=
  ⟨⟨28702699282, 77309411328⟩, 33, [], 33⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28702699282 77309411328 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 6283 (mod 16384): B = 29651136274 (mod 77309411328), arms meet at
clock 33, endpoint 148590677 + 387420489 z, no helpers. -/
def route7 : Chain :=
  ⟨⟨29651136274, 77309411328⟩, 33, [], 33⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29651136274 77309411328 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 6411 (mod 16384): B = 30255116050 (mod 77309411328), arms meet at
clock 33, endpoint 454852199 + 1162261467 z, no helpers. -/
def route8 : Chain :=
  ⟨⟨30255116050, 77309411328⟩, 33, [], 33⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30255116050 77309411328 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 7683 (mod 16384): B = 36257165074 (mod 77309411328), arms meet at
clock 33, endpoint 181695455 + 387420489 z, no helpers. -/
def route9 : Chain :=
  ⟨⟨36257165074, 77309411328⟩, 33, [], 33⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36257165074 77309411328 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 9026 (mod 16384): B = 42594234130 (mod 77309411328), arms meet at
clock 33, endpoint 213452396 + 387420489 z, no helpers. -/
def route10 : Chain :=
  ⟨⟨42594234130, 77309411328⟩, 33, [], 33⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42594234130 77309411328 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 9526 (mod 16384): B = 44953530130 (mod 77309411328), arms meet at
clock 33, endpoint 75091844 + 129140163 z, no helpers. -/
def route11 : Chain :=
  ⟨⟨44953530130, 77309411328⟩, 33, [], 33⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44953530130 77309411328 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 11515 (mod 16384): B = 54338809618 (mod 77309411328), arms meet at
clock 33, endpoint 272307962 + 387420489 z, no helpers. -/
def route12 : Chain :=
  ⟨⟨54338809618, 77309411328⟩, 33, [], 33⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54338809618 77309411328 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 13835 (mod 16384): B = 65285943058 (mod 77309411328), arms meet at
clock 33, endpoint 327167309 + 387420489 z, no helpers. -/
def route13 : Chain :=
  ⟨⟨65285943058, 77309411328⟩, 33, [], 33⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65285943058 77309411328 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 14059 (mod 16384): B = 66342907666 (mod 77309411328), arms meet at
clock 33, endpoint 110821358 + 129140163 z, no helpers. -/
def route14 : Chain :=
  ⟨⟨66342907666, 77309411328⟩, 33, [], 33⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66342907666 77309411328 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 14670 (mod 16384): B = 69225967378 (mod 77309411328), arms meet at
clock 33, endpoint 12848591 + 14348907 z, no helpers. -/
def route15 : Chain :=
  ⟨⟨69225967378, 77309411328⟩, 33, [], 33⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69225967378 77309411328 :=
  path (face J) hinv route15 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow13Deep
