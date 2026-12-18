import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified row (2,14): twenty-one depth-13 merged classes
Row (2,14) is `B = 1863442 + 9437184 n` (mali n-70e7a5cbda).
Depth at most 12 merged classes were formalized separately
(UnifiedMergedRow14, UnifiedMergedRow14Depth12, largest subclasses
excluded). These twenty-one whole classes `n = r (mod 8192)`,
r in {624, 737, 937, 1135, 1198, 1513, 2162, 3730, 4041, 4484, 4841, 5550, 5819, 6002, 6576, 6763, 6813, 7074, 7263, 7773, 8146}, meet at equal clock 33
with no helpers, paid at every Unified rank via anton's
`WalletBottomFork.path`/`face`; together 21/8192 of the row
parameter, pairwise disjoint, none a subclass of mali's largest
paid row-14 class `n = 5 (mod 16)`. Six further depth-13 minimal
classes are largest subclasses and excluded. No completeness claim
beyond the depth-13 minimality scan; ternary overlap not computed.
Rest of row, both callbacks, and Collatz remain open. -/
namespace CollatzConjecture.UnifiedMergedRow14Depth13
open WalletBottomFork
open AffineHelperChain (Chain Hop)
variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 624 (mod 8192): B = 5890666258 (mod 77309411328), arms meet at
clock 33, endpoint 88559651 + 1162261467 z, no helpers. -/
def route0 : Chain := ⟨⟨5890666258, 77309411328⟩, 33, [], 33⟩
theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5890666258 77309411328 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 737 (mod 8192): B = 6957068050 (mod 77309411328), arms meet at
clock 33, endpoint 34863941 + 387420489 z, no helpers. -/
def route1 : Chain := ⟨⟨6957068050, 77309411328⟩, 33, [], 33⟩
theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6957068050 77309411328 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 937 (mod 8192): B = 8844504850 (mod 77309411328), arms meet at
clock 33, endpoint 14774150 + 129140163 z, no helpers. -/
def route2 : Chain := ⟨⟨8844504850, 77309411328⟩, 33, [], 33⟩
theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8844504850 77309411328 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 1135 (mod 8192): B = 10713067282 (mod 77309411328), arms meet at
clock 33, endpoint 17895458 + 129140163 z, no helpers. -/
def route3 : Chain := ⟨⟨10713067282, 77309411328⟩, 33, [], 33⟩
theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10713067282 77309411328 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 1198 (mod 8192): B = 11307609874 (mod 77309411328), arms meet at
clock 33, endpoint 56665802 + 387420489 z, no helpers. -/
def route4 : Chain := ⟨⟨11307609874, 77309411328⟩, 33, [], 33⟩
theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11307609874 77309411328 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1513 (mod 8192): B = 14280322834 (mod 77309411328), arms meet at
clock 33, endpoint 71562953 + 387420489 z, no helpers. -/
def route5 : Chain := ⟨⟨14280322834, 77309411328⟩, 33, [], 33⟩
theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14280322834 77309411328 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 2162 (mod 8192): B = 20405055250 (mod 77309411328), arms meet at
clock 33, endpoint 306767432 + 1162261467 z, no helpers. -/
def route6 : Chain := ⟨⟨20405055250, 77309411328⟩, 33, [], 33⟩
theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20405055250 77309411328 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 3730 (mod 8192): B = 35202559762 (mod 77309411328), arms meet at
clock 33, endpoint 176410514 + 387420489 z, no helpers. -/
def route7 : Chain := ⟨⟨35202559762, 77309411328⟩, 33, [], 33⟩
theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35202559762 77309411328 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 4041 (mod 8192): B = 38137523986 (mod 77309411328), arms meet at
clock 33, endpoint 191118494 + 387420489 z, no helpers. -/
def route8 : Chain := ⟨⟨38137523986, 77309411328⟩, 33, [], 33⟩
theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38137523986 77309411328 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 4484 (mod 8192): B = 42318196498 (mod 77309411328), arms meet at
clock 33, endpoint 636207266 + 1162261467 z, no helpers. -/
def route9 : Chain := ⟨⟨42318196498, 77309411328⟩, 33, [], 33⟩
theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42318196498 77309411328 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 4841 (mod 8192): B = 45687271186 (mod 77309411328), arms meet at
clock 33, endpoint 76317509 + 129140163 z, no helpers. -/
def route10 : Chain := ⟨⟨45687271186, 77309411328⟩, 33, [], 33⟩
theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45687271186 77309411328 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 5550 (mod 8192): B = 52378234642 (mod 77309411328), arms meet at
clock 33, endpoint 787448810 + 1162261467 z, no helpers. -/
def route11 : Chain := ⟨⟨52378234642, 77309411328⟩, 33, [], 33⟩
theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52378234642 77309411328 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 5819 (mod 8192): B = 54916837138 (mod 77309411328), arms meet at
clock 33, endpoint 275204630 + 387420489 z, no helpers. -/
def route12 : Chain := ⟨⟨54916837138, 77309411328⟩, 33, [], 33⟩
theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54916837138 77309411328 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 6002 (mod 8192): B = 56643841810 (mod 77309411328), arms meet at
clock 33, endpoint 283859165 + 387420489 z, no helpers. -/
def route13 : Chain := ⟨⟨56643841810, 77309411328⟩, 33, [], 33⟩
theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56643841810 77309411328 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 6576 (mod 8192): B = 62060785426 (mod 77309411328), arms meet at
clock 33, endpoint 933015248 + 1162261467 z, no helpers. -/
def route14 : Chain := ⟨⟨62060785426, 77309411328⟩, 33, [], 33⟩
theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62060785426 77309411328 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 6763 (mod 8192): B = 63825538834 (mod 77309411328), arms meet at
clock 33, endpoint 319848788 + 387420489 z, no helpers. -/
def route15 : Chain := ⟨⟨63825538834, 77309411328⟩, 33, [], 33⟩
theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63825538834 77309411328 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 6813 (mod 8192): B = 64297398034 (mod 77309411328), arms meet at
clock 33, endpoint 107404472 + 129140163 z, no helpers. -/
def route16 : Chain := ⟨⟨64297398034, 77309411328⟩, 33, [], 33⟩
theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64297398034 77309411328 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 7074 (mod 8192): B = 66760503058 (mod 77309411328), arms meet at
clock 33, endpoint 334556768 + 387420489 z, no helpers. -/
def route17 : Chain := ⟨⟨66760503058, 77309411328⟩, 33, [], 33⟩
theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66760503058 77309411328 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 7263 (mod 8192): B = 68544130834 (mod 77309411328), arms meet at
clock 33, endpoint 114498353 + 129140163 z, no helpers. -/
def route18 : Chain := ⟨⟨68544130834, 77309411328⟩, 33, [], 33⟩
theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68544130834 77309411328 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 7773 (mod 8192): B = 73357094674 (mod 77309411328), arms meet at
clock 33, endpoint 367614254 + 387420489 z, no helpers. -/
def route19 : Chain := ⟨⟨73357094674, 77309411328⟩, 33, [], 33⟩
theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73357094674 77309411328 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 8146 (mod 8192): B = 76877164306 (mod 77309411328), arms meet at
clock 33, endpoint 385254371 + 387420489 z, no helpers. -/
def route20 : Chain := ⟨⟨76877164306, 77309411328⟩, 33, [], 33⟩
theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76877164306 77309411328 :=
  path (face J) hinv route20 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow14Depth13
