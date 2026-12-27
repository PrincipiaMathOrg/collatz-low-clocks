import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,10): twenty-five merged classes at depth 11

Row (2,10) is `B = 388882 + 589824 n` (mali's V J map n-70e7a5cbda).
Each class below is a whole residue class `n = r (mod 2048)` whose
two arms `B` and `9B - 1` meet at equal clock 27 with no helpers,
so the empty-hop chain pays it at every Unified rank
`WalletUnifiedResidual.V J` via anton's `WalletBottomFork.path`/`face`.
Together they are 25/2048 of the row parameter, pairwise disjoint,
and disjoint from the depth<=8 classes, the depth 9-10 classes
(n-b8f4be7c1c), and mali's largest paid row-(2,10) class.
Identification is by exact recomputation here; no completeness claim
is made against mali's splitting, and overlap with ternary row-10
classes is not computed. Twenty-five residue classes only: the rest
of row (2,10), both callbacks, and Collatz itself remain open. -/

namespace CollatzConjecture.UnifiedMergedRow10Depth11
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 10 (mod 2048): B = 6287122 (mod 1207959552), arms meet at
clock 27, endpoint 224048 + 43046721 z, no helpers. -/
def route0 : Chain :=
  ⟨⟨6287122, 1207959552⟩, 27, [], 27⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6287122 1207959552 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 117 (mod 2048): B = 69398290 (mod 1207959552), arms meet at
clock 27, endpoint 7419215 + 129140163 z, no helpers. -/
def route1 : Chain :=
  ⟨⟨69398290, 1207959552⟩, 27, [], 27⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69398290 1207959552 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 165 (mod 2048): B = 97709842 (mod 1207959552), arms meet at
clock 27, endpoint 1160660 + 14348907 z, no helpers. -/
def route2 : Chain :=
  ⟨⟨97709842, 1207959552⟩, 27, [], 27⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97709842 1207959552 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 321 (mod 2048): B = 189722386 (mod 1207959552), arms meet at
clock 27, endpoint 60848354 + 387420489 z, no helpers. -/
def route3 : Chain :=
  ⟨⟨189722386, 1207959552⟩, 27, [], 27⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 189722386 1207959552 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 331 (mod 2048): B = 195620626 (mod 1207959552), arms meet at
clock 27, endpoint 774569 + 4782969 z, no helpers. -/
def route4 : Chain :=
  ⟨⟨195620626, 1207959552⟩, 27, [], 27⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 195620626 1207959552 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 450 (mod 2048): B = 265809682 (mod 1207959552), arms meet at
clock 27, endpoint 9472367 + 43046721 z, no helpers. -/
def route5 : Chain :=
  ⟨⟨265809682, 1207959552⟩, 27, [], 27⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 265809682 1207959552 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 460 (mod 2048): B = 271707922 (mod 1207959552), arms meet at
clock 27, endpoint 3227519 + 14348907 z, no helpers. -/
def route6 : Chain :=
  ⟨⟨271707922, 1207959552⟩, 27, [], 27⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 271707922 1207959552 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 594 (mod 2048): B = 350744338 (mod 1207959552), arms meet at
clock 27, endpoint 37497269 + 129140163 z, no helpers. -/
def route7 : Chain :=
  ⟨⟨350744338, 1207959552⟩, 27, [], 27⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 350744338 1207959552 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 664 (mod 2048): B = 392032018 (mod 1207959552), arms meet at
clock 27, endpoint 13970414 + 43046721 z, no helpers. -/
def route8 : Chain :=
  ⟨⟨392032018, 1207959552⟩, 27, [], 27⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 392032018 1207959552 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 754 (mod 2048): B = 445116178 (mod 1207959552), arms meet at
clock 27, endpoint 15862115 + 43046721 z, no helpers. -/
def route9 : Chain :=
  ⟨⟨445116178, 1207959552⟩, 27, [], 27⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 445116178 1207959552 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 847 (mod 2048): B = 499969810 (mod 1207959552), arms meet at
clock 27, endpoint 5938958 + 14348907 z, no helpers. -/
def route10 : Chain :=
  ⟨⟨499969810, 1207959552⟩, 27, [], 27⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 499969810 1207959552 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 869 (mod 2048): B = 512945938 (mod 1207959552), arms meet at
clock 27, endpoint 18279290 + 43046721 z, no helpers. -/
def route11 : Chain :=
  ⟨⟨512945938, 1207959552⟩, 27, [], 27⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 512945938 1207959552 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 1006 (mod 2048): B = 593751826 (mod 1207959552), arms meet at
clock 27, endpoint 7052960 + 14348907 z, no helpers. -/
def route12 : Chain :=
  ⟨⟨593751826, 1207959552⟩, 27, [], 27⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 593751826 1207959552 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 1008 (mod 2048): B = 594931474 (mod 1207959552), arms meet at
clock 27, endpoint 7066973 + 14348907 z, no helpers. -/
def route13 : Chain :=
  ⟨⟨594931474, 1207959552⟩, 27, [], 27⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 594931474 1207959552 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 1052 (mod 2048): B = 620883730 (mod 1207959552), arms meet at
clock 27, endpoint 7375250 + 14348907 z, no helpers. -/
def route14 : Chain :=
  ⟨⟨620883730, 1207959552⟩, 27, [], 27⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 620883730 1207959552 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 1143 (mod 2048): B = 674557714 (mod 1207959552), arms meet at
clock 27, endpoint 24038471 + 43046721 z, no helpers. -/
def route15 : Chain :=
  ⟨⟨674557714, 1207959552⟩, 27, [], 27⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 674557714 1207959552 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 1213 (mod 2048): B = 715845394 (mod 1207959552), arms meet at
clock 27, endpoint 8503265 + 14348907 z, no helpers. -/
def route16 : Chain :=
  ⟨⟨715845394, 1207959552⟩, 27, [], 27⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 715845394 1207959552 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 1287 (mod 2048): B = 759492370 (mod 1207959552), arms meet at
clock 27, endpoint 3007244 + 4782969 z, no helpers. -/
def route17 : Chain :=
  ⟨⟨759492370, 1207959552⟩, 27, [], 27⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 759492370 1207959552 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 1300 (mod 2048): B = 767160082 (mod 1207959552), arms meet at
clock 27, endpoint 27338438 + 43046721 z, no helpers. -/
def route18 : Chain :=
  ⟨⟨767160082, 1207959552⟩, 27, [], 27⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 767160082 1207959552 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 1561 (mod 2048): B = 921104146 (mod 1207959552), arms meet at
clock 27, endpoint 3647153 + 4782969 z, no helpers. -/
def route19 : Chain :=
  ⟨⟨921104146, 1207959552⟩, 27, [], 27⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 921104146 1207959552 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 1623 (mod 2048): B = 957673234 (mod 1207959552), arms meet at
clock 27, endpoint 11375849 + 14348907 z, no helpers. -/
def route20 : Chain :=
  ⟨⟨957673234, 1207959552⟩, 27, [], 27⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 957673234 1207959552 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 1756 (mod 2048): B = 1036119826 (mod 1207959552), arms meet at
clock 27, endpoint 36923060 + 43046721 z, no helpers. -/
def route21 : Chain :=
  ⟨⟨1036119826, 1207959552⟩, 27, [], 27⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1036119826 1207959552 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 1759 (mod 2048): B = 1037889298 (mod 1207959552), arms meet at
clock 27, endpoint 12328706 + 14348907 z, no helpers. -/
def route22 : Chain :=
  ⟨⟨1037889298, 1207959552⟩, 27, [], 27⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1037889298 1207959552 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 1960 (mod 2048): B = 1156443922 (mod 1207959552), arms meet at
clock 27, endpoint 123632750 + 129140163 z, no helpers. -/
def route23 : Chain :=
  ⟨⟨1156443922, 1207959552⟩, 27, [], 27⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1156443922 1207959552 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 2008 (mod 2048): B = 1184755474 (mod 1207959552), arms meet at
clock 27, endpoint 14073275 + 14348907 z, no helpers. -/
def route24 : Chain :=
  ⟨⟨1184755474, 1207959552⟩, 27, [], 27⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1184755474 1207959552 :=
  path (face J) hinv route24 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow10Depth11
