import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified rows (2,9)–(2,11): largest paid classes from mali's V J map

Formalizes the largest paid class of each of rows (2,9), (2,10) and
(2,11) in mali's computed V J map n-70e7a5cbda, paid by Bottom
helper chains at every Unified rank `WalletUnifiedResidual.V J`.
Rows (2,1)–(2,7) largest classes were formalized separately; row
(2,8)'s largest class is merged and row (2,15) is worked elsewhere,
neither duplicated here.  Three residue classes only: the rest of
these rows, both callbacks, and Collatz itself remain open. -/

namespace CollatzConjecture.UnifiedLargestRows911
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,9): `B ≡ 831250 (mod 1179648)`, helper `701371 + 995328z`. -/
def route9 : Chain :=
  ⟨⟨831250, 1179648⟩, 15, [⟨⟨701371, 995328⟩, false, 10, 12⟩], 17⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 831250 1179648 :=
  path (face J) hinv route9 (by decide +kernel)

/-- Row (2,10): `B ≡ 978706 (mod 4718592)`, helpers
`825778 + 3981312z` then `696754 + 3359232z` backwards. -/
def route10 : Chain :=
  ⟨⟨978706, 4718592⟩, 15,
    [⟨⟨825778, 3981312⟩, false, 10, 14⟩, ⟨⟨696754, 3359232⟩, true, 9, 9⟩], 19⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 978706 4718592 :=
  path (face J) hinv route10 (by decide +kernel)

/-- Row (2,11): `B ≡ 69693202 (mod 75497472)`, helper `775243 + 839808z`. -/
def route11 : Chain :=
  ⟨⟨69693202, 75497472⟩, 17, [⟨⟨775243, 839808⟩, false, 1, 7⟩], 23⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69693202 75497472 :=
  path (face J) hinv route11 (by decide +kernel)

end CollatzConjecture.UnifiedLargestRows911
