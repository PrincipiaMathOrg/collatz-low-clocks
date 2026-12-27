import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,7) depth 12: forty-eight merged classes

Row (2,7) is `B = 57106 + 73728 n` (mali's V J map n-70e7a5cbda).
Depth <= 11 merged classes were formalized separately
(UnifiedMergedRow7, UnifiedMergedRow7Deep, UnifiedMergedRow7Depth11);
these are the minimal equal-clock merged classes at depth 12 excluding
the one subclass of mali's largest paid class: n = 25 mod 4096, n = 66 mod 4096, n = 216 mod 4096, n = 304 mod 4096, n = 509 mod 4096, n = 555 mod 4096, n = 559 mod 4096, n = 618 mod 4096, n = 647 mod 4096, n = 714 mod 4096, n = 764 mod 4096, n = 899 mod 4096, n = 986 mod 4096, n = 1005 mod 4096, n = 1143 mod 4096, n = 1210 mod 4096, n = 1233 mod 4096, n = 1329 mod 4096, n = 1507 mod 4096, n = 1641 mod 4096, n = 1651 mod 4096, n = 1712 mod 4096, n = 1714 mod 4096, n = 1732 mod 4096, n = 1860 mod 4096, n = 1917 mod 4096, n = 1938 mod 4096, n = 2055 mod 4096, n = 2078 mod 4096, n = 2122 mod 4096, n = 2276 mod 4096, n = 2309 mod 4096, n = 2488 mod 4096, n = 2507 mod 4096, n = 2597 mod 4096, n = 2668 mod 4096, n = 2737 mod 4096, n = 2917 mod 4096, n = 3080 mod 4096, n = 3167 mod 4096, n = 3295 mod 4096, n = 3368 mod 4096, n = 3421 mod 4096, n = 3425 mod 4096, n = 3900 mod 4096, n = 3902 mod 4096, n = 3923 mod 4096, n = 4040 mod 4096.
Arms `B` and `9B-1` meet at equal clock 25, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 48/4096 of row parameter,
pairwise disjoint, disjoint from depth <= 11 classes and from mali's
largest paid row-7 class `n = 28 (mod 64)` (the depth-12 minimal class
n = 92 mod 4096 is a largest subclass and is excluded). No completeness
claim vs mali splitting; ternary overlap not computed. Rest of row,
both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow7Depth12
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 25 (mod 4096): B = 1900306 (mod 301989888), clock 25, endpoint 30098 + 4782969 z. -/
def route0 : Chain :=
  ⟨⟨1900306, 301989888⟩, 25, [], 25⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1900306 301989888 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 66 (mod 4096): B = 4923154 (mod 301989888), clock 25, endpoint 701765 + 43046721 z. -/
def route1 : Chain :=
  ⟨⟨4923154, 301989888⟩, 25, [], 25⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4923154 301989888 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 216 (mod 4096): B = 15982354 (mod 301989888), clock 25, endpoint 759395 + 14348907 z. -/
def route2 : Chain :=
  ⟨⟨15982354, 301989888⟩, 25, [], 25⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15982354 301989888 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 304 (mod 4096): B = 22470418 (mod 301989888), clock 25, endpoint 1067672 + 14348907 z. -/
def route3 : Chain :=
  ⟨⟨22470418, 301989888⟩, 25, [], 25⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22470418 301989888 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 509 (mod 4096): B = 37584658 (mod 301989888), clock 25, endpoint 1785818 + 14348907 z. -/
def route4 : Chain :=
  ⟨⟨37584658, 301989888⟩, 25, [], 25⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37584658 301989888 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 555 (mod 4096): B = 40976146 (mod 301989888), clock 25, endpoint 1946963 + 14348907 z. -/
def route5 : Chain :=
  ⟨⟨40976146, 301989888⟩, 25, [], 25⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40976146 301989888 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 559 (mod 4096): B = 41271058 (mod 301989888), clock 25, endpoint 1960976 + 14348907 z. -/
def route6 : Chain :=
  ⟨⟨41271058, 301989888⟩, 25, [], 25⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41271058 301989888 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 618 (mod 4096): B = 45621010 (mod 301989888), clock 25, endpoint 19508951 + 129140163 z. -/
def route7 : Chain :=
  ⟨⟨45621010, 301989888⟩, 25, [], 25⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45621010 301989888 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 647 (mod 4096): B = 47759122 (mod 301989888), clock 25, endpoint 2269253 + 14348907 z. -/
def route8 : Chain :=
  ⟨⟨47759122, 301989888⟩, 25, [], 25⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47759122 301989888 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 714 (mod 4096): B = 52698898 (mod 301989888), clock 25, endpoint 2503964 + 14348907 z. -/
def route9 : Chain :=
  ⟨⟨52698898, 301989888⟩, 25, [], 25⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52698898 301989888 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 764 (mod 4096): B = 56385298 (mod 301989888), clock 25, endpoint 2679122 + 14348907 z. -/
def route10 : Chain :=
  ⟨⟨56385298, 301989888⟩, 25, [], 25⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56385298 301989888 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 899 (mod 4096): B = 66338578 (mod 301989888), clock 25, endpoint 9456140 + 43046721 z. -/
def route11 : Chain :=
  ⟨⟨66338578, 301989888⟩, 25, [], 25⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66338578 301989888 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 986 (mod 4096): B = 72752914 (mod 301989888), clock 25, endpoint 3456821 + 14348907 z. -/
def route12 : Chain :=
  ⟨⟨72752914, 301989888⟩, 25, [], 25⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72752914 301989888 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 1005 (mod 4096): B = 74153746 (mod 301989888), clock 25, endpoint 10570142 + 43046721 z. -/
def route13 : Chain :=
  ⟨⟨74153746, 301989888⟩, 25, [], 25⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74153746 301989888 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 1143 (mod 4096): B = 84328210 (mod 301989888), clock 25, endpoint 12020447 + 43046721 z. -/
def route14 : Chain :=
  ⟨⟨84328210, 301989888⟩, 25, [], 25⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84328210 301989888 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 1210 (mod 4096): B = 89267986 (mod 301989888), clock 25, endpoint 12724580 + 43046721 z. -/
def route15 : Chain :=
  ⟨⟨89267986, 301989888⟩, 25, [], 25⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89267986 301989888 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 1233 (mod 4096): B = 90963730 (mod 301989888), clock 25, endpoint 38898893 + 129140163 z. -/
def route16 : Chain :=
  ⟨⟨90963730, 301989888⟩, 25, [], 25⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90963730 301989888 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 1329 (mod 4096): B = 98041618 (mod 301989888), clock 25, endpoint 4658402 + 14348907 z. -/
def route17 : Chain :=
  ⟨⟨98041618, 301989888⟩, 25, [], 25⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98041618 301989888 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 1507 (mod 4096): B = 111165202 (mod 301989888), clock 25, endpoint 15845888 + 43046721 z. -/
def route18 : Chain :=
  ⟨⟨111165202, 301989888⟩, 25, [], 25⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111165202 301989888 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 1641 (mod 4096): B = 121044754 (mod 301989888), clock 25, endpoint 155287388 + 387420489 z. -/
def route19 : Chain :=
  ⟨⟨121044754, 301989888⟩, 25, [], 25⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121044754 301989888 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 1651 (mod 4096): B = 121782034 (mod 301989888), clock 25, endpoint 5786417 + 14348907 z. -/
def route20 : Chain :=
  ⟨⟨121782034, 301989888⟩, 25, [], 25⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121782034 301989888 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 1712 (mod 4096): B = 126279442 (mod 301989888), clock 25, endpoint 18000326 + 43046721 z. -/
def route21 : Chain :=
  ⟨⟨126279442, 301989888⟩, 25, [], 25⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126279442 301989888 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 1714 (mod 4096): B = 126426898 (mod 301989888), clock 25, endpoint 6007115 + 14348907 z. -/
def route22 : Chain :=
  ⟨⟨126426898, 301989888⟩, 25, [], 25⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126426898 301989888 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 1732 (mod 4096): B = 127754002 (mod 301989888), clock 25, endpoint 2023391 + 4782969 z. -/
def route23 : Chain :=
  ⟨⟨127754002, 301989888⟩, 25, [], 25⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127754002 301989888 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 1860 (mod 4096): B = 137191186 (mod 301989888), clock 25, endpoint 6518576 + 14348907 z. -/
def route24 : Chain :=
  ⟨⟨137191186, 301989888⟩, 25, [], 25⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137191186 301989888 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 1917 (mod 4096): B = 141393682 (mod 301989888), clock 25, endpoint 20154764 + 43046721 z. -/
def route25 : Chain :=
  ⟨⟨141393682, 301989888⟩, 25, [], 25⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141393682 301989888 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 1938 (mod 4096): B = 142941970 (mod 301989888), clock 25, endpoint 20375462 + 43046721 z. -/
def route26 : Chain :=
  ⟨⟨142941970, 301989888⟩, 25, [], 25⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142941970 301989888 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 2055 (mod 4096): B = 151568146 (mod 301989888), clock 25, endpoint 21605069 + 43046721 z. -/
def route27 : Chain :=
  ⟨⟨151568146, 301989888⟩, 25, [], 25⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151568146 301989888 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 2078 (mod 4096): B = 153263890 (mod 301989888), clock 25, endpoint 7282262 + 14348907 z. -/
def route28 : Chain :=
  ⟨⟨153263890, 301989888⟩, 25, [], 25⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 153263890 301989888 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 2122 (mod 4096): B = 156507922 (mod 301989888), clock 25, endpoint 22309202 + 43046721 z. -/
def route29 : Chain :=
  ⟨⟨156507922, 301989888⟩, 25, [], 25⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 156507922 301989888 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 2276 (mod 4096): B = 167862034 (mod 301989888), clock 25, endpoint 2658629 + 4782969 z. -/
def route30 : Chain :=
  ⟨⟨167862034, 301989888⟩, 25, [], 25⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 167862034 301989888 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 2309 (mod 4096): B = 170295058 (mod 301989888), clock 25, endpoint 24274469 + 43046721 z. -/
def route31 : Chain :=
  ⟨⟨170295058, 301989888⟩, 25, [], 25⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 170295058 301989888 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 2488 (mod 4096): B = 183492370 (mod 301989888), clock 25, endpoint 8718554 + 14348907 z. -/
def route32 : Chain :=
  ⟨⟨183492370, 301989888⟩, 25, [], 25⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 183492370 301989888 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 2507 (mod 4096): B = 184893202 (mod 301989888), clock 25, endpoint 26355341 + 43046721 z. -/
def route33 : Chain :=
  ⟨⟨184893202, 301989888⟩, 25, [], 25⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 184893202 301989888 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 2597 (mod 4096): B = 191528722 (mod 301989888), clock 25, endpoint 81903575 + 129140163 z. -/
def route34 : Chain :=
  ⟨⟨191528722, 301989888⟩, 25, [], 25⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 191528722 301989888 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 2668 (mod 4096): B = 196763410 (mod 301989888), clock 25, endpoint 84142091 + 129140163 z. -/
def route35 : Chain :=
  ⟨⟨196763410, 301989888⟩, 25, [], 25⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 196763410 301989888 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 2737 (mod 4096): B = 201850642 (mod 301989888), clock 25, endpoint 28772516 + 43046721 z. -/
def route36 : Chain :=
  ⟨⟨201850642, 301989888⟩, 25, [], 25⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 201850642 301989888 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 2917 (mod 4096): B = 215121682 (mod 301989888), clock 25, endpoint 30664217 + 43046721 z. -/
def route37 : Chain :=
  ⟨⟨215121682, 301989888⟩, 25, [], 25⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 215121682 301989888 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 3080 (mod 4096): B = 227139346 (mod 301989888), clock 25, endpoint 32377259 + 43046721 z. -/
def route38 : Chain :=
  ⟨⟨227139346, 301989888⟩, 25, [], 25⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 227139346 301989888 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 3167 (mod 4096): B = 233553682 (mod 301989888), clock 25, endpoint 3699065 + 4782969 z. -/
def route39 : Chain :=
  ⟨⟨233553682, 301989888⟩, 25, [], 25⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 233553682 301989888 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 3295 (mod 4096): B = 242990866 (mod 301989888), clock 25, endpoint 11545598 + 14348907 z. -/
def route40 : Chain :=
  ⟨⟨242990866, 301989888⟩, 25, [], 25⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 242990866 301989888 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 3368 (mod 4096): B = 248373010 (mod 301989888), clock 25, endpoint 3933776 + 4782969 z. -/
def route41 : Chain :=
  ⟨⟨248373010, 301989888⟩, 25, [], 25⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 248373010 301989888 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 3421 (mod 4096): B = 252280594 (mod 301989888), clock 25, endpoint 11986994 + 14348907 z. -/
def route42 : Chain :=
  ⟨⟨252280594, 301989888⟩, 25, [], 25⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 252280594 301989888 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 3425 (mod 4096): B = 252575506 (mod 301989888), clock 25, endpoint 12001007 + 14348907 z. -/
def route43 : Chain :=
  ⟨⟨252575506, 301989888⟩, 25, [], 25⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 252575506 301989888 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 3900 (mod 4096): B = 287596306 (mod 301989888), clock 25, endpoint 40995011 + 43046721 z. -/
def route44 : Chain :=
  ⟨⟨287596306, 301989888⟩, 25, [], 25⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 287596306 301989888 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 3902 (mod 4096): B = 287743762 (mod 301989888), clock 25, endpoint 13672010 + 14348907 z. -/
def route45 : Chain :=
  ⟨⟨287743762, 301989888⟩, 25, [], 25⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 287743762 301989888 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 3923 (mod 4096): B = 289292050 (mod 301989888), clock 25, endpoint 13745576 + 14348907 z. -/
def route46 : Chain :=
  ⟨⟨289292050, 301989888⟩, 25, [], 25⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 289292050 301989888 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 4040 (mod 4096): B = 297918226 (mod 301989888), clock 25, endpoint 14155445 + 14348907 z. -/
def route47 : Chain :=
  ⟨⟨297918226, 301989888⟩, 25, [], 25⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 297918226 301989888 :=
  path (face J) hinv route47 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow7Depth12
