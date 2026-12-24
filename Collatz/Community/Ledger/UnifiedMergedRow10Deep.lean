import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,10) deep: twenty-two merged classes at depths 9-10

Row (2,10) is `B = 388882 + 589824 n` (mali's V J map n-70e7a5cbda).
Each class is `n = r (mod 2^d)`, d=9 or 10, arms `B` and `9B-1` meet
at equal clock d+16, no helpers, empty-hop chain pays at Unified rank
`WalletUnifiedResidual.V J` via anton's `WalletBottomFork.path`/`face`.
Together 30/1024 of row parameter, pairwise disjoint, disjoint from
depth<=8 classes and excluded largest subclass n=1 mod256 formalized
separately. No completeness claim vs mali splitting. Rest of row,
both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow10Deep
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 247 (mod 512): B = 146075410 (mod 301989888), clock 25, endpoint 2313569 + 4782969 z. -/
def route0 : Chain :=
  ⟨⟨146075410, 301989888⟩, 25, [], 25⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146075410 301989888 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 280 (mod 512): B = 165539602 (mod 301989888), clock 25, endpoint 2621846 + 4782969 z. -/
def route1 : Chain :=
  ⟨⟨165539602, 301989888⟩, 25, [], 25⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 165539602 301989888 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 296 (mod 512): B = 174976786 (mod 301989888), clock 25, endpoint 8313941 + 14348907 z. -/
def route2 : Chain :=
  ⟨⟨174976786, 301989888⟩, 25, [], 25⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 174976786 301989888 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 348 (mod 512): B = 205647634 (mod 301989888), clock 25, endpoint 3257084 + 4782969 z. -/
def route3 : Chain :=
  ⟨⟨205647634, 301989888⟩, 25, [], 25⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205647634 301989888 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 449 (mod 512): B = 265219858 (mod 301989888), clock 25, endpoint 37805393 + 43046721 z. -/
def route4 : Chain :=
  ⟨⟨265219858, 301989888⟩, 25, [], 25⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 265219858 301989888 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 466 (mod 512): B = 275246866 (mod 301989888), clock 25, endpoint 13078226 + 14348907 z. -/
def route5 : Chain :=
  ⟨⟨275246866, 301989888⟩, 25, [], 25⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 275246866 301989888 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 485 (mod 512): B = 286453522 (mod 301989888), clock 25, endpoint 4536902 + 4782969 z. -/
def route6 : Chain :=
  ⟨⟨286453522, 301989888⟩, 25, [], 25⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 286453522 301989888 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 501 (mod 512): B = 295890706 (mod 301989888), clock 25, endpoint 14059109 + 14348907 z. -/
def route7 : Chain :=
  ⟨⟨295890706, 301989888⟩, 25, [], 25⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 295890706 301989888 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 101 (mod 1024): B = 59961106 (mod 603979776), clock 26, endpoint 1424513 + 14348907 z. -/
def route8 : Chain :=
  ⟨⟨59961106, 603979776⟩, 26, [], 26⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59961106 603979776 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 338 (mod 1024): B = 199749394 (mod 603979776), clock 26, endpoint 14236499 + 43046721 z. -/
def route9 : Chain :=
  ⟨⟨199749394, 603979776⟩, 26, [], 26⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 199749394 603979776 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 343 (mod 1024): B = 202698514 (mod 603979776), clock 26, endpoint 1605188 + 4782969 z. -/
def route10 : Chain :=
  ⟨⟨202698514, 603979776⟩, 26, [], 26⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 202698514 603979776 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 375 (mod 1024): B = 221572882 (mod 603979776), clock 26, endpoint 5263967 + 14348907 z. -/
def route11 : Chain :=
  ⟨⟨221572882, 603979776⟩, 26, [], 26⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 221572882 603979776 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 479 (mod 1024): B = 282914578 (mod 603979776), clock 26, endpoint 2240426 + 4782969 z. -/
def route12 : Chain :=
  ⟨⟨282914578, 603979776⟩, 26, [], 26⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 282914578 603979776 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 532 (mod 1024): B = 314175250 (mod 603979776), clock 26, endpoint 7463945 + 14348907 z. -/
def route13 : Chain :=
  ⟨⟨314175250, 603979776⟩, 26, [], 26⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 314175250 603979776 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 577 (mod 1024): B = 340717330 (mod 603979776), clock 26, endpoint 72850610 + 129140163 z. -/
def route14 : Chain :=
  ⟨⟨340717330, 603979776⟩, 26, [], 26⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 340717330 603979776 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 680 (mod 1024): B = 401469202 (mod 603979776), clock 26, endpoint 28613432 + 43046721 z. -/
def route15 : Chain :=
  ⟨⟨401469202, 603979776⟩, 26, [], 26⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 401469202 603979776 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 752 (mod 1024): B = 443936530 (mod 603979776), clock 26, endpoint 3515573 + 4782969 z. -/
def route16 : Chain :=
  ⟨⟨443936530, 603979776⟩, 26, [], 26⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 443936530 603979776 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 885 (mod 1024): B = 522383122 (mod 603979776), clock 26, endpoint 37231184 + 43046721 z. -/
def route17 : Chain :=
  ⟨⟨522383122, 603979776⟩, 26, [], 26⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 522383122 603979776 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 920 (mod 1024): B = 543026962 (mod 603979776), clock 26, endpoint 12900836 + 14348907 z. -/
def route18 : Chain :=
  ⟨⟨543026962, 603979776⟩, 26, [], 26⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 543026962 603979776 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 957 (mod 1024): B = 564850450 (mod 603979776), clock 26, endpoint 4473101 + 4782969 z. -/
def route19 : Chain :=
  ⟨⟨564850450, 603979776⟩, 26, [], 26⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 564850450 603979776 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 988 (mod 1024): B = 583134994 (mod 603979776), clock 26, endpoint 13853693 + 14348907 z. -/
def route20 : Chain :=
  ⟨⟨583134994, 603979776⟩, 26, [], 26⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 583134994 603979776 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 1010 (mod 1024): B = 596111122 (mod 603979776), clock 26, endpoint 14161970 + 14348907 z. -/
def route21 : Chain :=
  ⟨⟨596111122, 603979776⟩, 26, [], 26⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 596111122 603979776 :=
  path (face J) hinv route21 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow10Deep
