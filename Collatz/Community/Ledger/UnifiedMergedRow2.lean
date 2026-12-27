import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,2): seventeen merged classes at depth at most 11

Row (2,2) is `B = 658 + 2304 n` (mali's V J map n-70e7a5cbda).
Exact recomputation finds 18 minimal equal-clock merged classes at
depth at most 11; the shallowest, `B = 51346 (mod 589824)` at
clock 16, is already landed by vadymshvydun
(`Row314ClockSixteenMeetings`, n-e9c1867919) and is excluded here.
Each class below is a whole residue class `n = r (mod 2^d)`,
`9 <= d <= 11`, whose two arms `B` and `9B - 1` meet at equal
clock `d + 8` with no helpers, so the empty-hop chain pays it at
every Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together they are 28/2048 of the
row parameter. No completeness claim is made (mali's table counts
33 merged leaves on this row at D = 11 under his splitting, not
reproduced). Seventeen residue classes only: the rest of
row (2,2), both callbacks, and Collatz itself remain open. -/

namespace CollatzConjecture.UnifiedMergedRow2
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 86 (mod 512): B = 198802 (mod 1179648), arms meet at
clock 17, endpoint 29855 + 177147 z, no helpers. -/
def route0 : Chain :=
  ⟨⟨198802, 1179648⟩, 17, [], 17⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 198802 1179648 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 450 (mod 512): B = 1037458 (mod 1179648), arms meet at
clock 17, endpoint 51932 + 59049 z, no helpers. -/
def route1 : Chain :=
  ⟨⟨1037458, 1179648⟩, 17, [], 17⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1037458 1179648 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 66 (mod 1024): B = 152722 (mod 2359296), arms meet at
clock 18, endpoint 11468 + 177147 z, no helpers. -/
def route2 : Chain :=
  ⟨⟨152722, 2359296⟩, 18, [], 18⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 152722 2359296 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 470 (mod 1024): B = 1083538 (mod 2359296), arms meet at
clock 18, endpoint 244073 + 531441 z, no helpers. -/
def route3 : Chain :=
  ⟨⟨1083538, 2359296⟩, 18, [], 18⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1083538 2359296 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 630 (mod 1024): B = 1452178 (mod 2359296), arms meet at
clock 18, endpoint 109037 + 177147 z, no helpers. -/
def route4 : Chain :=
  ⟨⟨1452178, 2359296⟩, 18, [], 18⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1452178 2359296 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 824 (mod 1024): B = 1899154 (mod 2359296), arms meet at
clock 18, endpoint 142598 + 177147 z, no helpers. -/
def route5 : Chain :=
  ⟨⟨1899154, 2359296⟩, 18, [], 18⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1899154 2359296 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1018 (mod 1024): B = 2346130 (mod 2359296), arms meet at
clock 18, endpoint 176159 + 177147 z, no helpers. -/
def route6 : Chain :=
  ⟨⟨2346130, 2359296⟩, 18, [], 18⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2346130 2359296 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 130 (mod 2048): B = 300178 (mod 4718592), arms meet at
clock 19, endpoint 11270 + 177147 z, no helpers. -/
def route7 : Chain :=
  ⟨⟨300178, 4718592⟩, 19, [], 19⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 300178 4718592 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 568 (mod 2048): B = 1309330 (mod 4718592), arms meet at
clock 19, endpoint 147467 + 531441 z, no helpers. -/
def route8 : Chain :=
  ⟨⟨1309330, 4718592⟩, 19, [], 19⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1309330 4718592 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 726 (mod 2048): B = 1673362 (mod 4718592), arms meet at
clock 19, endpoint 565400 + 1594323 z, no helpers. -/
def route9 : Chain :=
  ⟨⟨1673362, 4718592⟩, 19, [], 19⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1673362 4718592 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 739 (mod 2048): B = 1703314 (mod 4718592), arms meet at
clock 19, endpoint 63947 + 177147 z, no helpers. -/
def route10 : Chain :=
  ⟨⟨1703314, 4718592⟩, 19, [], 19⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1703314 4718592 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 1330 (mod 2048): B = 3064978 (mod 4718592), arms meet at
clock 19, endpoint 115067 + 177147 z, no helpers. -/
def route11 : Chain :=
  ⟨⟨3064978, 4718592⟩, 19, [], 19⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3064978 4718592 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 1350 (mod 2048): B = 3111058 (mod 4718592), arms meet at
clock 19, endpoint 350390 + 531441 z, no helpers. -/
def route12 : Chain :=
  ⟨⟨3111058, 4718592⟩, 19, [], 19⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3111058 4718592 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 1398 (mod 2048): B = 3221650 (mod 4718592), arms meet at
clock 19, endpoint 362846 + 531441 z, no helpers. -/
def route13 : Chain :=
  ⟨⟨3221650, 4718592⟩, 19, [], 19⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3221650 4718592 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 1736 (mod 2048): B = 4000402 (mod 4718592), arms meet at
clock 19, endpoint 150185 + 177147 z, no helpers. -/
def route14 : Chain :=
  ⟨⟨4000402, 4718592⟩, 19, [], 19⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4000402 4718592 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 1786 (mod 2048): B = 4115602 (mod 4718592), arms meet at
clock 19, endpoint 463529 + 531441 z, no helpers. -/
def route15 : Chain :=
  ⟨⟨4115602, 4718592⟩, 19, [], 19⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4115602 4718592 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 1858 (mod 2048): B = 4281490 (mod 4718592), arms meet at
clock 19, endpoint 482213 + 531441 z, no helpers. -/
def route16 : Chain :=
  ⟨⟨4281490, 4718592⟩, 19, [], 19⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4281490 4718592 :=
  path (face J) hinv route16 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow2
