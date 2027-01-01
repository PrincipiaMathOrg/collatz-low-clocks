import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,5) depths 11-12: twenty-nine merged classes

Row (2,5) is `B = 11026 + 18432 n` (mali's V J map n-70e7a5cbda).
The depth<=10 merged classes were formalized separately
(UnifiedMergedRow5); these are the minimal equal-clock merged classes
at depths 11-12: n = 24 mod 2048, n = 33 mod 2048, n = 36 mod 2048, n = 260 mod 2048, n = 809 mod 2048, n = 1041 mod 2048, n = 1332 mod 2048, n = 1468 mod 2048, n = 1484 mod 2048, n = 1880 mod 2048, n = 536 mod 4096, n = 548 mod 4096, n = 588 mod 4096, n = 956 mod 4096, n = 972 mod 4096, n = 1412 mod 4096, n = 1425 mod 4096, n = 1534 mod 4096, n = 1553 mod 4096, n = 1796 mod 4096, n = 2040 mod 4096, n = 2220 mod 4096, n = 2241 mod 4096, n = 2312 mod 4096, n = 3369 mod 4096, n = 3416 mod 4096, n = 3617 mod 4096, n = 3856 mod 4096, n = 3892 mod 4096. Arms `B` and `9B-1` meet at equal clock
`d+11`, no helpers, empty-hop chain pays at Unified rank
`WalletUnifiedResidual.V J` via anton's `WalletBottomFork.path`/`face`.
Together 39/4096 of row parameter, pairwise disjoint, disjoint from
the depth<=10 classes and from mali's largest paid row-5 class
`n = 29 (mod 32)` (B = 545554 mod 589824). No completeness claim vs
mali splitting; ternary overlap not computed. Rest of row, both
callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow5Deep
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 24 (mod 2048): B = 453394 (mod 37748736), arms meet at
clock 22, endpoint 57449 + 4782969 z, no helpers. -/
def route0 : Chain :=
  ⟨⟨453394, 37748736⟩, 22, [], 22⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 453394 37748736 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 33 (mod 2048): B = 619282 (mod 37748736), arms meet at
clock 22, endpoint 26156 + 1594323 z, no helpers. -/
def route1 : Chain :=
  ⟨⟨619282, 37748736⟩, 22, [], 22⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 619282 37748736 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 36 (mod 2048): B = 674578 (mod 37748736), arms meet at
clock 22, endpoint 85475 + 4782969 z, no helpers. -/
def route2 : Chain :=
  ⟨⟨674578, 37748736⟩, 22, [], 22⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 674578 37748736 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 260 (mod 2048): B = 4803346 (mod 37748736), arms meet at
clock 22, endpoint 202871 + 1594323 z, no helpers. -/
def route3 : Chain :=
  ⟨⟨4803346, 37748736⟩, 22, [], 22⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4803346 37748736 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 809 (mod 2048): B = 14922514 (mod 37748736), arms meet at
clock 22, endpoint 1890764 + 4782969 z, no helpers. -/
def route4 : Chain :=
  ⟨⟨14922514, 37748736⟩, 22, [], 22⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14922514 37748736 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1041 (mod 2048): B = 19198738 (mod 37748736), arms meet at
clock 22, endpoint 2432585 + 4782969 z, no helpers. -/
def route5 : Chain :=
  ⟨⟨19198738, 37748736⟩, 22, [], 22⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19198738 37748736 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1332 (mod 2048): B = 24562450 (mod 37748736), arms meet at
clock 22, endpoint 345800 + 531441 z, no helpers. -/
def route6 : Chain :=
  ⟨⟨24562450, 37748736⟩, 22, [], 22⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24562450 37748736 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1468 (mod 2048): B = 27069202 (mod 37748736), arms meet at
clock 22, endpoint 1143272 + 1594323 z, no helpers. -/
def route7 : Chain :=
  ⟨⟨27069202, 37748736⟩, 22, [], 22⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27069202 37748736 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1484 (mod 2048): B = 27364114 (mod 37748736), arms meet at
clock 22, endpoint 1155728 + 1594323 z, no helpers. -/
def route8 : Chain :=
  ⟨⟨27364114, 37748736⟩, 22, [], 22⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27364114 37748736 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1880 (mod 2048): B = 34663186 (mod 37748736), arms meet at
clock 22, endpoint 1464005 + 1594323 z, no helpers. -/
def route9 : Chain :=
  ⟨⟨34663186, 37748736⟩, 22, [], 22⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34663186 37748736 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 536 (mod 4096): B = 9890578 (mod 75497472), arms meet at
clock 23, endpoint 1879787 + 14348907 z, no helpers. -/
def route10 : Chain :=
  ⟨⟨9890578, 75497472⟩, 23, [], 23⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9890578 75497472 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 548 (mod 4096): B = 10111762 (mod 75497472), arms meet at
clock 23, endpoint 1921826 + 14348907 z, no helpers. -/
def route11 : Chain :=
  ⟨⟨10111762, 75497472⟩, 23, [], 23⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10111762 75497472 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 588 (mod 4096): B = 10849042 (mod 75497472), arms meet at
clock 23, endpoint 229106 + 1594323 z, no helpers. -/
def route12 : Chain :=
  ⟨⟨10849042, 75497472⟩, 23, [], 23⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10849042 75497472 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 956 (mod 4096): B = 17632018 (mod 75497472), arms meet at
clock 23, endpoint 1117037 + 4782969 z, no helpers. -/
def route13 : Chain :=
  ⟨⟨17632018, 75497472⟩, 23, [], 23⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17632018 75497472 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 972 (mod 4096): B = 17926930 (mod 75497472), arms meet at
clock 23, endpoint 1135721 + 4782969 z, no helpers. -/
def route14 : Chain :=
  ⟨⟨17926930, 75497472⟩, 23, [], 23⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17926930 75497472 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 1412 (mod 4096): B = 26037010 (mod 75497472), arms meet at
clock 23, endpoint 549839 + 1594323 z, no helpers. -/
def route15 : Chain :=
  ⟨⟨26037010, 75497472⟩, 23, [], 23⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26037010 75497472 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 1425 (mod 4096): B = 26276626 (mod 75497472), arms meet at
clock 23, endpoint 1664696 + 4782969 z, no helpers. -/
def route16 : Chain :=
  ⟨⟨26276626, 75497472⟩, 23, [], 23⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26276626 75497472 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 1534 (mod 4096): B = 28285714 (mod 75497472), arms meet at
clock 23, endpoint 199109 + 531441 z, no helpers. -/
def route17 : Chain :=
  ⟨⟨28285714, 75497472⟩, 23, [], 23⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28285714 75497472 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 1553 (mod 4096): B = 28635922 (mod 75497472), arms meet at
clock 23, endpoint 5442491 + 14348907 z, no helpers. -/
def route18 : Chain :=
  ⟨⟨28635922, 75497472⟩, 23, [], 23⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28635922 75497472 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 1796 (mod 4096): B = 33114898 (mod 75497472), arms meet at
clock 23, endpoint 2097920 + 4782969 z, no helpers. -/
def route19 : Chain :=
  ⟨⟨33114898, 75497472⟩, 23, [], 23⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33114898 75497472 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 2040 (mod 4096): B = 37612306 (mod 75497472), arms meet at
clock 23, endpoint 2382842 + 4782969 z, no helpers. -/
def route20 : Chain :=
  ⟨⟨37612306, 75497472⟩, 23, [], 23⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37612306 75497472 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 2220 (mod 4096): B = 40930066 (mod 75497472), arms meet at
clock 23, endpoint 864344 + 1594323 z, no helpers. -/
def route21 : Chain :=
  ⟨⟨40930066, 75497472⟩, 23, [], 23⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40930066 75497472 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 2241 (mod 4096): B = 41317138 (mod 75497472), arms meet at
clock 23, endpoint 2617553 + 4782969 z, no helpers. -/
def route22 : Chain :=
  ⟨⟨41317138, 75497472⟩, 23, [], 23⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41317138 75497472 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 2312 (mod 4096): B = 42625810 (mod 75497472), arms meet at
clock 23, endpoint 2700461 + 4782969 z, no helpers. -/
def route23 : Chain :=
  ⟨⟨42625810, 75497472⟩, 23, [], 23⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42625810 75497472 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 3369 (mod 4096): B = 62108434 (mod 75497472), arms meet at
clock 23, endpoint 11804213 + 14348907 z, no helpers. -/
def route24 : Chain :=
  ⟨⟨62108434, 75497472⟩, 23, [], 23⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62108434 75497472 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 3416 (mod 4096): B = 62974738 (mod 75497472), arms meet at
clock 23, endpoint 3989621 + 4782969 z, no helpers. -/
def route25 : Chain :=
  ⟨⟨62974738, 75497472⟩, 23, [], 23⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62974738 75497472 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 3617 (mod 4096): B = 66679570 (mod 75497472), arms meet at
clock 23, endpoint 4224332 + 4782969 z, no helpers. -/
def route26 : Chain :=
  ⟨⟨66679570, 75497472⟩, 23, [], 23⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66679570 75497472 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 3856 (mod 4096): B = 71084818 (mod 75497472), arms meet at
clock 23, endpoint 1501139 + 1594323 z, no helpers. -/
def route27 : Chain :=
  ⟨⟨71084818, 75497472⟩, 23, [], 23⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71084818 75497472 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 3892 (mod 4096): B = 71748370 (mod 75497472), arms meet at
clock 23, endpoint 1515152 + 1594323 z, no helpers. -/
def route28 : Chain :=
  ⟨⟨71748370, 75497472⟩, 23, [], 23⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71748370 75497472 :=
  path (face J) hinv route28 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow5Deep
