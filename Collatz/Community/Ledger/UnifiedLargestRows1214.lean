import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified rows (2,12)–(2,14): largest paid classes from mali's V J map

Formalizes the largest paid class of each of rows (2,12), (2,13) and
(2,14) in mali's computed V J map n-70e7a5cbda, paid by Bottom
helper chains at every Unified rank `WalletUnifiedResidual.V J`.
Rows (2,1)–(2,11) largest classes were formalized separately (row
(2,8)'s is merged); row (2,15)'s largest class overlaps the B15
ternary-line work and is not duplicated here, nor are the ternary
mod-27/mod-81 classes of rows 12–14.  Three residue classes only:
the rest of these rows, both callbacks, and Collatz itself remain
open. -/

namespace CollatzConjecture.UnifiedLargestRows1214
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,12): `B ≡ 12480274 (mod 18874368)`, helpers
`10530226 + 15925248z` then `10530235 + 15925248z`. -/
def route12 : Chain :=
  ⟨⟨12480274, 18874368⟩, 21,
    [⟨⟨10530226, 15925248⟩, false, 16, 16⟩,
     ⟨⟨10530235, 15925248⟩, false, 16, 16⟩], 21⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12480274 18874368 :=
  path (face J) hinv route12 (by decide +kernel)

/-- Row (2,13): `B ≡ 112750354 (mod 150994944)`, helpers
`95133106 + 127401984z`, `5643883 + 7558272z`, then
`80268562 + 107495424z` backwards. -/
def route13 : Chain :=
  ⟨⟨112750354, 150994944⟩, 24,
    [⟨⟨95133106, 127401984⟩, false, 19, 19⟩,
     ⟨⟨5643883, 7558272⟩, false, 7, 7⟩,
     ⟨⟨80268562, 107495424⟩, true, 14, 14⟩], 24⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112750354 150994944 :=
  path (face J) hinv route13 (by decide +kernel)

/-- Row (2,14): `B ≡ 49049362 (mod 150994944)`, helper
`10346347 + 31850496z`. -/
def route14 : Chain :=
  ⟨⟨49049362, 150994944⟩, 24,
    [⟨⟨10346347, 31850496⟩, false, 17, 17⟩], 24⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49049362 150994944 :=
  path (face J) hinv route14 (by decide +kernel)

end CollatzConjecture.UnifiedLargestRows1214
