import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,2) depth 12: twenty-one merged classes

Row (2,2) is `B = 658 + 2304 n` (mali's V J map n-70e7a5cbda).
Depth <= 11 merged classes were formalized separately
(UnifiedMergedRow2, plus vadymshvydun's landed depth-8 class);
these are the minimal equal-clock merged classes at depth 12:
n = 214 mod 4096, n = 366 mod 4096, n = 515 mod 4096, n = 1080 mod 4096, n = 1146 mod 4096, n = 1552 mod 4096, n = 1954 mod 4096, n = 1958 mod 4096, n = 2275 mod 4096, n = 2298 mod 4096, n = 2370 mod 4096, n = 2770 mod 4096, n = 2806 mod 4096, n = 2830 mod 4096, n = 2866 mod 4096, n = 3176 mod 4096, n = 3272 mod 4096, n = 3714 mod 4096, n = 3910 mod 4096, n = 3958 mod 4096, n = 4024 mod 4096.
Arms `B` and `9B-1` meet at equal clock 20, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 21/4096 of row parameter,
pairwise disjoint, disjoint from depth <= 11 classes and from mali's
largest paid row-2 class `n = 20 (mod 32)` (none is a largest
subclass). Ternary overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow2Depth12
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 214 (mod 4096): B = 493714 (mod 9437184), clock 20, endpoint 250229 + 4782969 z. -/
def route0 : Chain :=
  ⟨⟨493714, 9437184⟩, 20, [], 20⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 493714 9437184 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 366 (mod 4096): B = 843922 (mod 9437184), clock 20, endpoint 15842 + 177147 z. -/
def route1 : Chain :=
  ⟨⟨843922, 9437184⟩, 20, [], 20⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 843922 9437184 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 515 (mod 4096): B = 1187218 (mod 9437184), clock 20, endpoint 22286 + 177147 z. -/
def route2 : Chain :=
  ⟨⟨1187218, 9437184⟩, 20, [], 20⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1187218 9437184 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 1080 (mod 4096): B = 2488978 (mod 9437184), clock 20, endpoint 420491 + 1594323 z. -/
def route3 : Chain :=
  ⟨⟨2488978, 9437184⟩, 20, [], 20⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2488978 9437184 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 1146 (mod 4096): B = 2641042 (mod 9437184), clock 20, endpoint 148727 + 531441 z. -/
def route4 : Chain :=
  ⟨⟨2641042, 9437184⟩, 20, [], 20⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2641042 9437184 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1552 (mod 4096): B = 3576466 (mod 9437184), clock 20, endpoint 201404 + 531441 z. -/
def route5 : Chain :=
  ⟨⟨3576466, 9437184⟩, 20, [], 20⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3576466 9437184 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1954 (mod 4096): B = 4502674 (mod 9437184), clock 20, endpoint 84521 + 177147 z. -/
def route6 : Chain :=
  ⟨⟨4502674, 9437184⟩, 20, [], 20⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4502674 9437184 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1958 (mod 4096): B = 4511890 (mod 9437184), clock 20, endpoint 254081 + 531441 z. -/
def route7 : Chain :=
  ⟨⟨4511890, 9437184⟩, 20, [], 20⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4511890 9437184 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 2275 (mod 4096): B = 5242258 (mod 9437184), clock 20, endpoint 295211 + 531441 z. -/
def route8 : Chain :=
  ⟨⟨5242258, 9437184⟩, 20, [], 20⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5242258 9437184 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 2298 (mod 4096): B = 5295250 (mod 9437184), clock 20, endpoint 894584 + 1594323 z. -/
def route9 : Chain :=
  ⟨⟨5295250, 9437184⟩, 20, [], 20⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5295250 9437184 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 2370 (mod 4096): B = 5461138 (mod 9437184), clock 20, endpoint 922610 + 1594323 z. -/
def route10 : Chain :=
  ⟨⟨5461138, 9437184⟩, 20, [], 20⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5461138 9437184 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 2770 (mod 4096): B = 6382738 (mod 9437184), clock 20, endpoint 359435 + 531441 z. -/
def route11 : Chain :=
  ⟨⟨6382738, 9437184⟩, 20, [], 20⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6382738 9437184 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 2806 (mod 4096): B = 6465682 (mod 9437184), clock 20, endpoint 364106 + 531441 z. -/
def route12 : Chain :=
  ⟨⟨6465682, 9437184⟩, 20, [], 20⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6465682 9437184 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 2830 (mod 4096): B = 6520978 (mod 9437184), clock 20, endpoint 367220 + 531441 z. -/
def route13 : Chain :=
  ⟨⟨6520978, 9437184⟩, 20, [], 20⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6520978 9437184 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 2866 (mod 4096): B = 6603922 (mod 9437184), clock 20, endpoint 371891 + 531441 z. -/
def route14 : Chain :=
  ⟨⟨6603922, 9437184⟩, 20, [], 20⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6603922 9437184 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 3176 (mod 4096): B = 7318162 (mod 9437184), clock 20, endpoint 412112 + 531441 z. -/
def route15 : Chain :=
  ⟨⟨7318162, 9437184⟩, 20, [], 20⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7318162 9437184 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 3272 (mod 4096): B = 7539346 (mod 9437184), clock 20, endpoint 424568 + 531441 z. -/
def route16 : Chain :=
  ⟨⟨7539346, 9437184⟩, 20, [], 20⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7539346 9437184 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 3714 (mod 4096): B = 8557714 (mod 9437184), clock 20, endpoint 481916 + 531441 z. -/
def route17 : Chain :=
  ⟨⟨8557714, 9437184⟩, 20, [], 20⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8557714 9437184 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 3910 (mod 4096): B = 9009298 (mod 9437184), clock 20, endpoint 1522037 + 1594323 z. -/
def route18 : Chain :=
  ⟨⟨9009298, 9437184⟩, 20, [], 20⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9009298 9437184 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 3958 (mod 4096): B = 9119890 (mod 9437184), clock 20, endpoint 1540721 + 1594323 z. -/
def route19 : Chain :=
  ⟨⟨9119890, 9437184⟩, 20, [], 20⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9119890 9437184 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 4024 (mod 4096): B = 9271954 (mod 9437184), clock 20, endpoint 522137 + 531441 z. -/
def route20 : Chain :=
  ⟨⟨9271954, 9437184⟩, 20, [], 20⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9271954 9437184 :=
  path (face J) hinv route20 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow2Depth12
