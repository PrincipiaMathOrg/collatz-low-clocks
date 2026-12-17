import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,11): fifteen merged classes at depth 14

Row (2,11) is `B = 93970 + 1179648 n` (mali's V J map n-70e7a5cbda).
Each class below is a whole residue class `n = r (mod 16384)` whose
two arms `B` and `9B - 1` meet at equal clock 31 with no helpers,
so the empty-hop chain pays it at every Unified rank
`WalletUnifiedResidual.V J` via anton's `WalletBottomFork.path`/`face`.
Together they are 15/16384 of the row parameter, pairwise disjoint,
and disjoint from the depth<=13 classes (n-a850c2a13b) and mali's
largest paid row-(2,11) class `n = 59 (mod 64)`, both formalized
separately. Identification is by exact recomputation here; no
completeness claim is made against mali's splitting, and overlap
with ternary row-11 classes is not computed. Fifteen residue
classes only: the rest of row (2,11), both callbacks, and Collatz
itself remain open. -/

namespace CollatzConjecture.UnifiedMergedRow11Depth14
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 2739 (mod 16384): B = 3231149842 (mod 19327352832), arms meet at
clock 31, endpoint 2398853 + 14348907 z, no helpers. -/
def route0 : Chain :=
  ⟨⟨3231149842, 19327352832⟩, 31, [], 31⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3231149842 19327352832 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 3661 (mod 16384): B = 4318785298 (mod 19327352832), arms meet at
clock 31, endpoint 28856960 + 129140163 z, no helpers. -/
def route1 : Chain :=
  ⟨⟨4318785298, 19327352832⟩, 31, [], 31⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4318785298 19327352832 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 5205 (mod 16384): B = 6140161810 (mod 19327352832), arms meet at
clock 31, endpoint 41026907 + 129140163 z, no helpers. -/
def route2 : Chain :=
  ⟨⟨6140161810, 19327352832⟩, 31, [], 31⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6140161810 19327352832 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 8370 (mod 16384): B = 9873747730 (mod 19327352832), arms meet at
clock 31, endpoint 21991241 + 43046721 z, no helpers. -/
def route3 : Chain :=
  ⟨⟨9873747730, 19327352832⟩, 31, [], 31⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9873747730 19327352832 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 8667 (mod 16384): B = 10224103186 (mod 19327352832), arms meet at
clock 31, endpoint 22771568 + 43046721 z, no helpers. -/
def route4 : Chain :=
  ⟨⟨10224103186, 19327352832⟩, 31, [], 31⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10224103186 19327352832 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 8681 (mod 16384): B = 10240618258 (mod 19327352832), arms meet at
clock 31, endpoint 22808351 + 43046721 z, no helpers. -/
def route5 : Chain :=
  ⟨⟨10240618258, 19327352832⟩, 31, [], 31⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10240618258 19327352832 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 10802 (mod 16384): B = 12742651666 (mod 19327352832), arms meet at
clock 31, endpoint 28380989 + 43046721 z, no helpers. -/
def route6 : Chain :=
  ⟨⟨12742651666, 19327352832⟩, 31, [], 31⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12742651666 19327352832 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 10921 (mod 16384): B = 12883029778 (mod 19327352832), arms meet at
clock 31, endpoint 86080934 + 129140163 z, no helpers. -/
def route7 : Chain :=
  ⟨⟨12883029778, 19327352832⟩, 31, [], 31⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12883029778 19327352832 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 12137 (mod 16384): B = 14317481746 (mod 19327352832), arms meet at
clock 31, endpoint 95665556 + 129140163 z, no helpers. -/
def route8 : Chain :=
  ⟨⟨14317481746, 19327352832⟩, 31, [], 31⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14317481746 19327352832 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 12625 (mod 16384): B = 14893149970 (mod 19327352832), arms meet at
clock 31, endpoint 33170672 + 43046721 z, no helpers. -/
def route9 : Chain :=
  ⟨⟨14893149970, 19327352832⟩, 31, [], 31⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14893149970 19327352832 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 13035 (mod 16384): B = 15376805650 (mod 19327352832), arms meet at
clock 31, endpoint 34247891 + 43046721 z, no helpers. -/
def route10 : Chain :=
  ⟨⟨15376805650, 19327352832⟩, 31, [], 31⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15376805650 19327352832 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 13247 (mod 16384): B = 15626891026 (mod 19327352832), arms meet at
clock 31, endpoint 34804892 + 43046721 z, no helpers. -/
def route11 : Chain :=
  ⟨⟨15626891026, 19327352832⟩, 31, [], 31⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15626891026 19327352832 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 14857 (mod 16384): B = 17526124306 (mod 19327352832), arms meet at
clock 31, endpoint 117104840 + 129140163 z, no helpers. -/
def route12 : Chain :=
  ⟨⟨17526124306, 19327352832⟩, 31, [], 31⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17526124306 19327352832 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 15467 (mod 16384): B = 18245709586 (mod 19327352832), arms meet at
clock 31, endpoint 40637639 + 43046721 z, no helpers. -/
def route13 : Chain :=
  ⟨⟨18245709586, 19327352832⟩, 31, [], 31⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18245709586 19327352832 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 15721 (mod 16384): B = 18545340178 (mod 19327352832), arms meet at
clock 31, endpoint 41304989 + 43046721 z, no helpers. -/
def route14 : Chain :=
  ⟨⟨18545340178, 19327352832⟩, 31, [], 31⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18545340178 19327352832 :=
  path (face J) hinv route14 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow11Depth14
