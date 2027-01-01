import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,8): eleven merged classes at depth at most 9

Row (2,8) is `B = 20242 + 147456 n` (mali's V J map n-70e7a5cbda).
Each class below is a whole residue class `n = r (mod 2^d)`,
`3 <= d <= 9`, whose two arms `B` and `9B - 1` meet at equal clock
`d + 14` with no helpers, so the empty-hop chain pays it at every
Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together they are 132/512 of the
row parameter. Identification is by exact recomputation here; no
completeness claim is made (mali's table counts 11 merged leaves
on this row at D = 9 under his splitting, not reproduced).
The twelfth minimal class, `B = 20242 (mod 589824)` at clock 16,
is excluded: vadymshvydun already landed it in
`Row314ClockSixteenMeetings` (n-e9c1867919), credited here.
Eleven residue classes only: the rest of row (2,8), both
callbacks, and Collatz itself remain open. -/

namespace CollatzConjecture.UnifiedMergedRow8
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 1 (mod 8): B = 167698 (mod 1179648), arms meet at
clock 17, endpoint 25184 + 177147 z, no helpers. -/
def route0 : Chain :=
  ⟨⟨167698, 1179648⟩, 17, [], 17⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 167698 1179648 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 15 (mod 16): B = 2232082 (mod 2359296), arms meet at
clock 18, endpoint 502787 + 531441 z, no helpers. -/
def route1 : Chain :=
  ⟨⟨2232082, 2359296⟩, 18, [], 18⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2232082 2359296 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 19 (mod 32): B = 2821906 (mod 4718592), arms meet at
clock 19, endpoint 953471 + 1594323 z, no helpers. -/
def route2 : Chain :=
  ⟨⟨2821906, 4718592⟩, 19, [], 19⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2821906 4718592 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 43 (mod 64): B = 6360850 (mod 9437184), arms meet at
clock 20, endpoint 3223820 + 4782969 z, no helpers. -/
def route3 : Chain :=
  ⟨⟨6360850, 9437184⟩, 20, [], 20⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6360850 9437184 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 123 (mod 128): B = 18157330 (mod 18874368), arms meet at
clock 21, endpoint 13803797 + 14348907 z, no helpers. -/
def route4 : Chain :=
  ⟨⟨18157330, 18874368⟩, 21, [], 21⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18157330 18874368 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 78 (mod 256): B = 11521810 (mod 37748736), arms meet at
clock 22, endpoint 162209 + 531441 z, no helpers. -/
def route5 : Chain :=
  ⟨⟨11521810, 37748736⟩, 22, [], 22⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11521810 37748736 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 219 (mod 256): B = 32313106 (mod 37748736), arms meet at
clock 22, endpoint 36848216 + 43046721 z, no helpers. -/
def route6 : Chain :=
  ⟨⟨32313106, 37748736⟩, 22, [], 22⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32313106 37748736 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 27 (mod 512): B = 4001554 (mod 75497472), arms meet at
clock 23, endpoint 6844763 + 129140163 z, no helpers. -/
def route7 : Chain :=
  ⟨⟨4001554, 75497472⟩, 23, [], 23⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4001554 75497472 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 138 (mod 512): B = 20369170 (mod 75497472), arms meet at
clock 23, endpoint 430148 + 1594323 z, no helpers. -/
def route8 : Chain :=
  ⟨⟨20369170, 75497472⟩, 23, [], 23⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20369170 75497472 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 142 (mod 512): B = 20958994 (mod 75497472), arms meet at
clock 23, endpoint 442604 + 1594323 z, no helpers. -/
def route9 : Chain :=
  ⟨⟨20958994, 75497472⟩, 23, [], 23⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20958994 75497472 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 445 (mod 512): B = 65638162 (mod 75497472), arms meet at
clock 23, endpoint 1386119 + 1594323 z, no helpers. -/
def route10 : Chain :=
  ⟨⟨65638162, 75497472⟩, 23, [], 23⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65638162 75497472 :=
  path (face J) hinv route10 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow8
