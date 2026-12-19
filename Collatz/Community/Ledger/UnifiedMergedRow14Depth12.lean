import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified row (2,14): nine depth-12 merged classes
Row (2,14) is `B = 1863442 + 9437184 n` (mali n-70e7a5cbda).
Depth at most 11 merged classes were formalized separately
(UnifiedMergedRow14, three classes, largest subclasses excluded).
These nine whole classes `n = r (mod 4096)` meet at equal clock 32
with no helpers, paid at every Unified rank via anton's
`WalletBottomFork.path`/`face`; together 9/4096 of the row
parameter, pairwise disjoint, none a subclass of mali's largest
paid row-14 class. Three further depth-12 minimal classes are
largest subclasses and excluded. No completeness claim beyond the
depth-12 minimality scan; ternary overlap not computed. Rest of
row, both callbacks, and Collatz remain open. -/
namespace CollatzConjecture.UnifiedMergedRow14Depth12
open WalletBottomFork
open AffineHelperChain (Chain Hop)
variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 111 (mod 4096): B = 1049390866 (mod 38654705664), arms meet at
clock 32, endpoint 1168625 + 43046721 z, no helpers. -/
def route0 : Chain := ⟨⟨1049390866, 38654705664⟩, 32, [], 32⟩
theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1049390866 38654705664 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 430 (mod 4096): B = 4059852562 (mod 38654705664), arms meet at
clock 32, endpoint 40690262 + 387420489 z, no helpers. -/
def route1 : Chain := ⟨⟨4059852562, 38654705664⟩, 32, [], 32⟩
theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4059852562 38654705664 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 605 (mod 4096): B = 5711359762 (mod 38654705664), arms meet at
clock 32, endpoint 19080884 + 129140163 z, no helpers. -/
def route2 : Chain := ⟨⟨5711359762, 38654705664⟩, 32, [], 32⟩
theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5711359762 38654705664 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 658 (mod 4096): B = 6211530514 (mod 38654705664), arms meet at
clock 32, endpoint 20751887 + 129140163 z, no helpers. -/
def route3 : Chain := ⟨⟨6211530514, 38654705664⟩, 32, [], 32⟩
theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6211530514 38654705664 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 969 (mod 4096): B = 9146494738 (mod 38654705664), arms meet at
clock 32, endpoint 30557207 + 129140163 z, no helpers. -/
def route4 : Chain := ⟨⟨9146494738, 38654705664⟩, 32, [], 32⟩
theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9146494738 38654705664 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1138 (mod 4096): B = 10741378834 (mod 38654705664), arms meet at
clock 32, endpoint 107656499 + 387420489 z, no helpers. -/
def route5 : Chain := ⟨⟨10741378834, 38654705664⟩, 32, [], 32⟩
theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10741378834 38654705664 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 2537 (mod 4096): B = 23943999250 (mod 38654705664), arms meet at
clock 32, endpoint 79993676 + 129140163 z, no helpers. -/
def route6 : Chain := ⟨⟨23943999250, 38654705664⟩, 32, [], 32⟩
theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23943999250 38654705664 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 3460 (mod 4096): B = 32654520082 (mod 38654705664), arms meet at
clock 32, endpoint 327283055 + 387420489 z, no helpers. -/
def route7 : Chain := ⟨⟨32654520082, 38654705664⟩, 32, [], 32⟩
theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32654520082 38654705664 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 3696 (mod 4096): B = 34881695506 (mod 38654705664), arms meet at
clock 32, endpoint 349605134 + 387420489 z, no helpers. -/
def route8 : Chain := ⟨⟨34881695506, 38654705664⟩, 32, [], 32⟩
theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34881695506 38654705664 :=
  path (face J) hinv route8 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow14Depth12
