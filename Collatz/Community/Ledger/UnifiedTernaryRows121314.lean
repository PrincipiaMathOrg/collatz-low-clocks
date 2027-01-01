import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified ternary lines on rows (2,12), (2,13), (2,14)

Formalizes the three exact face-price helper paths of n-fd85004d58:
row (2,12) at `t ≡ 24 (mod 27)`, row (2,13) at `t ≡ 18 (mod 27)`,
and row (2,14) at `t ≡ 7 (mod 9)`, each at every Unified rank
`WalletUnifiedResidual.V J`.  These are three whole ternary
progressions only: no whole row is closed, neither callback is
discharged, and Collatz itself remains open. -/

namespace CollatzConjecture.UnifiedTernaryRows121314
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,12), `t = 24 + 27z`: buyer `57306898 + 63700992z`. -/
def route12 : Chain :=
  ⟨⟨57306898, 63700992⟩, 18,
    [⟨⟨1591858, 1769472⟩, true, 16, 16⟩,
     ⟨⟨9551179, 10616832⟩, false, 17, 17⟩,
     ⟨⟨33959755, 37748736⟩, true, 22, 22⟩,
     ⟨⟨16979860, 18874368⟩, false, 21, 21⟩,
     ⟨⟨4533076, 5038848⟩, true, 8, 8⟩,
     ⟨⟨4244914, 4718592⟩, true, 19, 19⟩,
     ⟨⟨12734866, 14155776⟩, false, 19, 19⟩], 18⟩

theorem row12_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57306898 63700992 :=
  path (face J) hinv route12 (by decide +kernel)

/-- Row (2,13), `t = 18 + 27z`: buyer `89157394 + 127401984z`. -/
def route13 : Chain :=
  ⟨⟨89157394, 127401984⟩, 19,
    [⟨⟨2476594, 3538944⟩, true, 17, 17⟩,
     ⟨⟨14859595, 21233664⟩, false, 18, 18⟩,
     ⟨⟨52834123, 75497472⟩, true, 23, 23⟩,
     ⟨⟨26417044, 37748736⟩, false, 22, 22⟩,
     ⟨⟨7052500, 10077696⟩, true, 9, 9⟩,
     ⟨⟨6604210, 9437184⟩, true, 20, 20⟩,
     ⟨⟨19812754, 28311552⟩, false, 20, 20⟩], 19⟩

theorem row13_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89157394 127401984 :=
  path (face J) hinv route13 (by decide +kernel)

/-- Row (2,14), `t = 7 + 9z`: buyer `67923730 + 84934656z`. -/
def route14 : Chain :=
  ⟨⟨67923730, 84934656⟩, 20,
    [⟨⟨1886770, 2359296⟩, true, 18, 18⟩,
     ⟨⟨38207188, 47775744⟩, false, 16, 16⟩,
     ⟨⟨28655380, 35831808⟩, true, 14, 14⟩,
     ⟨⟨596980, 746496⟩, false, 10, 10⟩,
     ⟨⟨33961492, 42467328⟩, false, 19, 19⟩,
     ⟨⟨2830123, 3538944⟩, true, 17, 17⟩,
     ⟨⟨66331, 82944⟩, true, 10, 10⟩,
     ⟨⟨15094162, 18874368⟩, false, 21, 21⟩], 20⟩

theorem row14_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67923730 84934656 :=
  path (face J) hinv route14 (by decide +kernel)

end CollatzConjecture.UnifiedTernaryRows121314
