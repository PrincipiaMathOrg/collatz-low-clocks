import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified rows (2,2)–(2,7): largest paid classes from mali's V J map

Formalizes the largest paid class of each of rows (2,2)–(2,7) in
mali's computed V J map n-70e7a5cbda, each paid by a single Bottom
helper entered on its lower arm and left on its upper arm, at every
Unified rank `WalletUnifiedResidual.V J`.  Row (2,1)'s largest class
was formalized separately; rows (2,12)–(2,14) ternary lines are in
progress elsewhere and are not duplicated here.  Six residue classes
only: the rest of these rows, both callbacks, and Collatz itself
remain open. -/

namespace CollatzConjecture.UnifiedLargestRows27
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,2): `B ≡ 46738 (mod 73728)`, helper `26290 + 41472z`. -/
def route2 : Chain :=
  ⟨⟨46738, 73728⟩, 10, [⟨⟨26290, 41472⟩, false, 6, 9⟩], 13⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46738 73728 :=
  path (face J) hinv route2 (by decide +kernel)

/-- Row (2,3): `B ≡ 2303506 (mod 2359296)`, helper `614962 + 629856z`. -/
def route3 : Chain :=
  ⟨⟨2303506, 2359296⟩, 18, [⟨⟨614962, 629856⟩, false, 5, 4⟩], 17⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2303506 2359296 :=
  path (face J) hinv route3 (by decide +kernel)

/-- Row (2,4): `B ≡ 2209042 (mod 2359296)`, helper `155323 + 165888z`. -/
def route4 : Chain :=
  ⟨⟨2209042, 2359296⟩, 18, [⟨⟨155323, 165888⟩, false, 11, 10⟩], 17⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2209042 2359296 :=
  path (face J) hinv route4 (by decide +kernel)

/-- Row (2,5): `B ≡ 545554 (mod 589824)`, helper `194194 + 209952z`. -/
def route5 : Chain :=
  ⟨⟨545554, 589824⟩, 15, [⟨⟨194194, 209952⟩, false, 4, 3⟩], 14⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 545554 589824 :=
  path (face J) hinv route5 (by decide +kernel)

/-- Row (2,6): `B ≡ 3909394 (mod 4718592)`, helper `1565524 + 1889568z`. -/
def route6 : Chain :=
  ⟨⟨3909394, 4718592⟩, 18, [⟨⟨1565524, 1889568⟩, false, 4, 5⟩], 19⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3909394 4718592 :=
  path (face J) hinv route6 (by decide +kernel)

/-- Row (2,7): `B ≡ 2121490 (mod 4718592)`, helper `1790011 + 3981312z`. -/
def route7 : Chain :=
  ⟨⟨2121490, 4718592⟩, 18, [⟨⟨1790011, 3981312⟩, false, 13, 14⟩], 19⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2121490 4718592 :=
  path (face J) hinv route7 (by decide +kernel)

end CollatzConjecture.UnifiedLargestRows27
