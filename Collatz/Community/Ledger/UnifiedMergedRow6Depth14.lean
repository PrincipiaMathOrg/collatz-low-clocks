import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,6) depth 14: one hundred sixty merged classes

Row (2,6) is `B = 1810 + 36864 n` (mali's V J map n-70e7a5cbda).
Depth <= 13 merged classes were formalized separately
(UnifiedMergedRow6, UnifiedMergedRow6Deep, UnifiedMergedRow6Depth12,
UnifiedMergedRow6Depth13); these are the minimal equal-clock merged
classes at depth 14:
n = 31 mod 16384, n = 66 mod 16384, n = 400 mod 16384, n = 477 mod 16384, n = 660 mod 16384, n = 909 mod 16384, n = 928 mod 16384, n = 1070 mod 16384, n = 1077 mod 16384, n = 1239 mod 16384, n = 1385 mod 16384, n = 1480 mod 16384, n = 1522 mod 16384, n = 1630 mod 16384, n = 1649 mod 16384, n = 1769 mod 16384, n = 1864 mod 16384, n = 1890 mod 16384, n = 2123 mod 16384, n = 2274 mod 16384, n = 2350 mod 16384, n = 2533 mod 16384, n = 2760 mod 16384, n = 2860 mod 16384, n = 2865 mod 16384, n = 2943 mod 16384, n = 3094 mod 16384, n = 3120 mod 16384, n = 3170 mod 16384, n = 3240 mod 16384, n = 3270 mod 16384, n = 3309 mod 16384, n = 3504 mod 16384, n = 3650 mod 16384, n = 3719 mod 16384, n = 3914 mod 16384, n = 4244 mod 16384, n = 4366 mod 16384, n = 4382 mod 16384, n = 4400 mod 16384, n = 4437 mod 16384, n = 4555 mod 16384, n = 4580 mod 16384, n = 4668 mod 16384, n = 4696 mod 16384, n = 4734 mod 16384, n = 5106 mod 16384, n = 5257 mod 16384, n = 5462 mod 16384, n = 5855 mod 16384, n = 5885 mod 16384, n = 5898 mod 16384, n = 5925 mod 16384, n = 5970 mod 16384, n = 6022 mod 16384, n = 6152 mod 16384, n = 6215 mod 16384, n = 6295 mod 16384, n = 6321 mod 16384, n = 6416 mod 16384, n = 6449 mod 16384, n = 6614 mod 16384, n = 6647 mod 16384, n = 6718 mod 16384, n = 6724 mod 16384, n = 6784 mod 16384, n = 6823 mod 16384, n = 6837 mod 16384, n = 6969 mod 16384, n = 7057 mod 16384, n = 7233 mod 16384, n = 7311 mod 16384, n = 7367 mod 16384, n = 7604 mod 16384, n = 7657 mod 16384, n = 7941 mod 16384, n = 8053 mod 16384, n = 8056 mod 16384, n = 8124 mod 16384, n = 8287 mod 16384, n = 8293 mod 16384, n = 8332 mod 16384, n = 8584 mod 16384, n = 8612 mod 16384, n = 8797 mod 16384, n = 8806 mod 16384, n = 8876 mod 16384, n = 9057 mod 16384, n = 9099 mod 16384, n = 9302 mod 16384, n = 9441 mod 16384, n = 9474 mod 16384, n = 9484 mod 16384, n = 9546 mod 16384, n = 9588 mod 16384, n = 9696 mod 16384, n = 9743 mod 16384, n = 9948 mod 16384, n = 10332 mod 16384, n = 10337 mod 16384, n = 10366 mod 16384, n = 10390 mod 16384, n = 10407 mod 16384, n = 10456 mod 16384, n = 10817 mod 16384, n = 10852 mod 16384, n = 10861 mod 16384, n = 10930 mod 16384, n = 11001 mod 16384, n = 11044 mod 16384, n = 11152 mod 16384, n = 11170 mod 16384, n = 11228 mod 16384, n = 11271 mod 16384, n = 11509 mod 16384, n = 11637 mod 16384, n = 11672 mod 16384, n = 11708 mod 16384, n = 11863 mod 16384, n = 11906 mod 16384, n = 11962 mod 16384, n = 11998 mod 16384, n = 12172 mod 16384, n = 12229 mod 16384, n = 12245 mod 16384, n = 12273 mod 16384, n = 12381 mod 16384, n = 12382 mod 16384, n = 12400 mod 16384, n = 12683 mod 16384, n = 12782 mod 16384, n = 12831 mod 16384, n = 12873 mod 16384, n = 13236 mod 16384, n = 13241 mod 16384, n = 13349 mod 16384, n = 13362 mod 16384, n = 13433 mod 16384, n = 13547 mod 16384, n = 13612 mod 16384, n = 13638 mod 16384, n = 13729 mod 16384, n = 14022 mod 16384, n = 14080 mod 16384, n = 14725 mod 16384, n = 14845 mod 16384, n = 15044 mod 16384, n = 15128 mod 16384, n = 15255 mod 16384, n = 15256 mod 16384, n = 15270 mod 16384, n = 15350 mod 16384, n = 15562 mod 16384, n = 15633 mod 16384, n = 15828 mod 16384, n = 15864 mod 16384, n = 16040 mod 16384, n = 16161 mod 16384, n = 16302 mod 16384, n = 16382 mod 16384.
Arms `B` and `9B-1` meet at equal clock 26, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 160/16384 of row parameter,
pairwise disjoint, disjoint from depth <= 13 classes and from mali's
largest paid row-6 class `n = 106 (mod 128)` (none of the 160 is a
largest subclass). No completeness claim vs mali splitting; ternary
overlap not computed, so no net coverage claimed. Rest of row, both
callbacks, Collatz remain open; Unified Height-1 alone would not
prove Collatz. -/

namespace CollatzConjecture.UnifiedMergedRow6Depth14
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 31 (mod 16384): B = 1144594 (mod 603979776), clock 26, endpoint 81578 + 43046721 z. -/
def route0 : Chain :=
  ⟨⟨1144594, 603979776⟩, 26, [], 26⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1144594 603979776 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 66 (mod 16384): B = 2434834 (mod 603979776), clock 26, endpoint 520607 + 129140163 z. -/
def route1 : Chain :=
  ⟨⟨2434834, 603979776⟩, 26, [], 26⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2434834 603979776 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 400 (mod 16384): B = 14747410 (mod 603979776), clock 26, endpoint 1051076 + 43046721 z. -/
def route2 : Chain :=
  ⟨⟨14747410, 603979776⟩, 26, [], 26⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14747410 603979776 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 477 (mod 16384): B = 17585938 (mod 603979776), clock 26, endpoint 3760145 + 129140163 z. -/
def route3 : Chain :=
  ⟨⟨17585938, 603979776⟩, 26, [], 26⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17585938 603979776 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 660 (mod 16384): B = 24332050 (mod 603979776), clock 26, endpoint 5202569 + 129140163 z. -/
def route4 : Chain :=
  ⟨⟨24332050, 603979776⟩, 26, [], 26⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24332050 603979776 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 909 (mod 16384): B = 33511186 (mod 603979776), clock 26, endpoint 7165208 + 129140163 z. -/
def route5 : Chain :=
  ⟨⟨33511186, 603979776⟩, 26, [], 26⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33511186 603979776 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 928 (mod 16384): B = 34211602 (mod 603979776), clock 26, endpoint 65834714 + 1162261467 z. -/
def route6 : Chain :=
  ⟨⟨34211602, 603979776⟩, 26, [], 26⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34211602 603979776 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1070 (mod 16384): B = 39446290 (mod 603979776), clock 26, endpoint 8434226 + 129140163 z. -/
def route7 : Chain :=
  ⟨⟨39446290, 603979776⟩, 26, [], 26⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39446290 603979776 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1077 (mod 16384): B = 39704338 (mod 603979776), clock 26, endpoint 2829800 + 43046721 z. -/
def route8 : Chain :=
  ⟨⟨39704338, 603979776⟩, 26, [], 26⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39704338 603979776 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1239 (mod 16384): B = 45676306 (mod 603979776), clock 26, endpoint 9766298 + 129140163 z. -/
def route9 : Chain :=
  ⟨⟨45676306, 603979776⟩, 26, [], 26⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45676306 603979776 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 1385 (mod 16384): B = 51058450 (mod 603979776), clock 26, endpoint 10917083 + 129140163 z. -/
def route10 : Chain :=
  ⟨⟨51058450, 603979776⟩, 26, [], 26⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51058450 603979776 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 1480 (mod 16384): B = 54560530 (mod 603979776), clock 26, endpoint 11665883 + 129140163 z. -/
def route11 : Chain :=
  ⟨⟨54560530, 603979776⟩, 26, [], 26⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54560530 603979776 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 1522 (mod 16384): B = 56108818 (mod 603979776), clock 26, endpoint 11996930 + 129140163 z. -/
def route12 : Chain :=
  ⟨⟨56108818, 603979776⟩, 26, [], 26⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56108818 603979776 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 1630 (mod 16384): B = 60090130 (mod 603979776), clock 26, endpoint 4282733 + 43046721 z. -/
def route13 : Chain :=
  ⟨⟨60090130, 603979776⟩, 26, [], 26⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60090130 603979776 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 1649 (mod 16384): B = 60790546 (mod 603979776), clock 26, endpoint 12997955 + 129140163 z. -/
def route14 : Chain :=
  ⟨⟨60790546, 603979776⟩, 26, [], 26⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60790546 603979776 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 1769 (mod 16384): B = 65214226 (mod 603979776), clock 26, endpoint 41831417 + 387420489 z. -/
def route15 : Chain :=
  ⟨⟨65214226, 603979776⟩, 26, [], 26⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65214226 603979776 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 1864 (mod 16384): B = 68716306 (mod 603979776), clock 26, endpoint 1632512 + 14348907 z. -/
def route16 : Chain :=
  ⟨⟨68716306, 603979776⟩, 26, [], 26⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68716306 603979776 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 1890 (mod 16384): B = 69674770 (mod 603979776), clock 26, endpoint 14897540 + 129140163 z. -/
def route17 : Chain :=
  ⟨⟨69674770, 603979776⟩, 26, [], 26⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69674770 603979776 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 2123 (mod 16384): B = 78264082 (mod 603979776), clock 26, endpoint 5578022 + 43046721 z. -/
def route18 : Chain :=
  ⟨⟨78264082, 603979776⟩, 26, [], 26⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78264082 603979776 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 2274 (mod 16384): B = 83830546 (mod 603979776), clock 26, endpoint 1991585 + 14348907 z. -/
def route19 : Chain :=
  ⟨⟨83830546, 603979776⟩, 26, [], 26⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83830546 603979776 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 2350 (mod 16384): B = 86632210 (mod 603979776), clock 26, endpoint 6174434 + 43046721 z. -/
def route20 : Chain :=
  ⟨⟨86632210, 603979776⟩, 26, [], 26⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 86632210 603979776 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 2533 (mod 16384): B = 93378322 (mod 603979776), clock 26, endpoint 6655241 + 43046721 z. -/
def route21 : Chain :=
  ⟨⟨93378322, 603979776⟩, 26, [], 26⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93378322 603979776 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 2760 (mod 16384): B = 101746450 (mod 603979776), clock 26, endpoint 7251653 + 43046721 z. -/
def route22 : Chain :=
  ⟨⟨101746450, 603979776⟩, 26, [], 26⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101746450 603979776 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 2860 (mod 16384): B = 105432850 (mod 603979776), clock 26, endpoint 7514390 + 43046721 z. -/
def route23 : Chain :=
  ⟨⟨105432850, 603979776⟩, 26, [], 26⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105432850 603979776 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 2865 (mod 16384): B = 105617170 (mod 603979776), clock 26, endpoint 22582577 + 129140163 z. -/
def route24 : Chain :=
  ⟨⟨105617170, 603979776⟩, 26, [], 26⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105617170 603979776 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 2943 (mod 16384): B = 108492562 (mod 603979776), clock 26, endpoint 7732460 + 43046721 z. -/
def route25 : Chain :=
  ⟨⟨108492562, 603979776⟩, 26, [], 26⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108492562 603979776 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 3094 (mod 16384): B = 114059026 (mod 603979776), clock 26, endpoint 2709731 + 14348907 z. -/
def route26 : Chain :=
  ⟨⟨114059026, 603979776⟩, 26, [], 26⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114059026 603979776 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 3120 (mod 16384): B = 115017490 (mod 603979776), clock 26, endpoint 24592511 + 129140163 z. -/
def route27 : Chain :=
  ⟨⟨115017490, 603979776⟩, 26, [], 26⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115017490 603979776 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 3170 (mod 16384): B = 116860690 (mod 603979776), clock 26, endpoint 8328872 + 43046721 z. -/
def route28 : Chain :=
  ⟨⟨116860690, 603979776⟩, 26, [], 26⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116860690 603979776 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 3240 (mod 16384): B = 119441170 (mod 603979776), clock 26, endpoint 8512787 + 43046721 z. -/
def route29 : Chain :=
  ⟨⟨119441170, 603979776⟩, 26, [], 26⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119441170 603979776 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 3270 (mod 16384): B = 120547090 (mod 603979776), clock 26, endpoint 8591609 + 43046721 z. -/
def route30 : Chain :=
  ⟨⟨120547090, 603979776⟩, 26, [], 26⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 120547090 603979776 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 3309 (mod 16384): B = 121984786 (mod 603979776), clock 26, endpoint 26082224 + 129140163 z. -/
def route31 : Chain :=
  ⟨⟨121984786, 603979776⟩, 26, [], 26⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121984786 603979776 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 3504 (mod 16384): B = 129173266 (mod 603979776), clock 26, endpoint 3068804 + 14348907 z. -/
def route32 : Chain :=
  ⟨⟨129173266, 603979776⟩, 26, [], 26⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129173266 603979776 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 3650 (mod 16384): B = 134555410 (mod 603979776), clock 26, endpoint 9590006 + 43046721 z. -/
def route33 : Chain :=
  ⟨⟨134555410, 603979776⟩, 26, [], 26⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 134555410 603979776 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 3719 (mod 16384): B = 137099026 (mod 603979776), clock 26, endpoint 29313881 + 129140163 z. -/
def route34 : Chain :=
  ⟨⟨137099026, 603979776⟩, 26, [], 26⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137099026 603979776 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 3914 (mod 16384): B = 144287506 (mod 603979776), clock 26, endpoint 3427877 + 14348907 z. -/
def route35 : Chain :=
  ⟨⟨144287506, 603979776⟩, 26, [], 26⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144287506 603979776 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 4244 (mod 16384): B = 156452626 (mod 603979776), clock 26, endpoint 11150660 + 43046721 z. -/
def route36 : Chain :=
  ⟨⟨156452626, 603979776⟩, 26, [], 26⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 156452626 603979776 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 4366 (mod 16384): B = 160950034 (mod 603979776), clock 26, endpoint 3823733 + 14348907 z. -/
def route37 : Chain :=
  ⟨⟨160950034, 603979776⟩, 26, [], 26⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 160950034 603979776 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 4382 (mod 16384): B = 161539858 (mod 603979776), clock 26, endpoint 3837746 + 14348907 z. -/
def route38 : Chain :=
  ⟨⟨161539858, 603979776⟩, 26, [], 26⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 161539858 603979776 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 4400 (mod 16384): B = 162203410 (mod 603979776), clock 26, endpoint 11560529 + 43046721 z. -/
def route39 : Chain :=
  ⟨⟨162203410, 603979776⟩, 26, [], 26⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 162203410 603979776 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 4437 (mod 16384): B = 163567378 (mod 603979776), clock 26, endpoint 3885914 + 14348907 z. -/
def route40 : Chain :=
  ⟨⟨163567378, 603979776⟩, 26, [], 26⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 163567378 603979776 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 4555 (mod 16384): B = 167917330 (mod 603979776), clock 26, endpoint 11967770 + 43046721 z. -/
def route41 : Chain :=
  ⟨⟨167917330, 603979776⟩, 26, [], 26⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 167917330 603979776 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 4580 (mod 16384): B = 168838930 (mod 603979776), clock 26, endpoint 36100361 + 129140163 z. -/
def route42 : Chain :=
  ⟨⟨168838930, 603979776⟩, 26, [], 26⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 168838930 603979776 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 4668 (mod 16384): B = 172082962 (mod 603979776), clock 26, endpoint 12264662 + 43046721 z. -/
def route43 : Chain :=
  ⟨⟨172082962, 603979776⟩, 26, [], 26⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 172082962 603979776 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 4696 (mod 16384): B = 173115154 (mod 603979776), clock 26, endpoint 12338228 + 43046721 z. -/
def route44 : Chain :=
  ⟨⟨173115154, 603979776⟩, 26, [], 26⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 173115154 603979776 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 4734 (mod 16384): B = 174515986 (mod 603979776), clock 26, endpoint 4146023 + 14348907 z. -/
def route45 : Chain :=
  ⟨⟨174515986, 603979776⟩, 26, [], 26⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 174515986 603979776 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 5106 (mod 16384): B = 188229394 (mod 603979776), clock 26, endpoint 13415447 + 43046721 z. -/
def route46 : Chain :=
  ⟨⟨188229394, 603979776⟩, 26, [], 26⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 188229394 603979776 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 5257 (mod 16384): B = 193795858 (mod 603979776), clock 26, endpoint 4604060 + 14348907 z. -/
def route47 : Chain :=
  ⟨⟨193795858, 603979776⟩, 26, [], 26⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193795858 603979776 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 5462 (mod 16384): B = 201352978 (mod 603979776), clock 26, endpoint 14350790 + 43046721 z. -/
def route48 : Chain :=
  ⟨⟨201352978, 603979776⟩, 26, [], 26⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 201352978 603979776 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 5855 (mod 16384): B = 215840530 (mod 603979776), clock 26, endpoint 15383342 + 43046721 z. -/
def route49 : Chain :=
  ⟨⟨215840530, 603979776⟩, 26, [], 26⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 215840530 603979776 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 5885 (mod 16384): B = 216946450 (mod 603979776), clock 26, endpoint 46386488 + 129140163 z. -/
def route50 : Chain :=
  ⟨⟨216946450, 603979776⟩, 26, [], 26⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 216946450 603979776 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 5898 (mod 16384): B = 217425682 (mod 603979776), clock 26, endpoint 15496319 + 43046721 z. -/
def route51 : Chain :=
  ⟨⟨217425682, 603979776⟩, 26, [], 26⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 217425682 603979776 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 5925 (mod 16384): B = 218421010 (mod 603979776), clock 26, endpoint 140105315 + 387420489 z. -/
def route52 : Chain :=
  ⟨⟨218421010, 603979776⟩, 26, [], 26⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 218421010 603979776 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 5970 (mod 16384): B = 220079890 (mod 603979776), clock 26, endpoint 47056466 + 129140163 z. -/
def route53 : Chain :=
  ⟨⟨220079890, 603979776⟩, 26, [], 26⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 220079890 603979776 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 6022 (mod 16384): B = 221996818 (mod 603979776), clock 26, endpoint 5274038 + 14348907 z. -/
def route54 : Chain :=
  ⟨⟨221996818, 603979776⟩, 26, [], 26⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 221996818 603979776 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 6152 (mod 16384): B = 226789138 (mod 603979776), clock 26, endpoint 16163669 + 43046721 z. -/
def route55 : Chain :=
  ⟨⟨226789138, 603979776⟩, 26, [], 26⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 226789138 603979776 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 6215 (mod 16384): B = 229111570 (mod 603979776), clock 26, endpoint 48987578 + 129140163 z. -/
def route56 : Chain :=
  ⟨⟨229111570, 603979776⟩, 26, [], 26⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 229111570 603979776 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 6295 (mod 16384): B = 232060690 (mod 603979776), clock 26, endpoint 49618145 + 129140163 z. -/
def route57 : Chain :=
  ⟨⟨232060690, 603979776⟩, 26, [], 26⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 232060690 603979776 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 6321 (mod 16384): B = 233019154 (mod 603979776), clock 26, endpoint 149469239 + 387420489 z. -/
def route58 : Chain :=
  ⟨⟨233019154, 603979776⟩, 26, [], 26⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 233019154 603979776 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 6416 (mod 16384): B = 236521234 (mod 603979776), clock 26, endpoint 5619098 + 14348907 z. -/
def route59 : Chain :=
  ⟨⟨236521234, 603979776⟩, 26, [], 26⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 236521234 603979776 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 6449 (mod 16384): B = 237737746 (mod 603979776), clock 26, endpoint 16943996 + 43046721 z. -/
def route60 : Chain :=
  ⟨⟨237737746, 603979776⟩, 26, [], 26⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 237737746 603979776 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 6614 (mod 16384): B = 243820306 (mod 603979776), clock 26, endpoint 1930835 + 4782969 z. -/
def route61 : Chain :=
  ⟨⟨243820306, 603979776⟩, 26, [], 26⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 243820306 603979776 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 6647 (mod 16384): B = 245036818 (mod 603979776), clock 26, endpoint 17464214 + 43046721 z. -/
def route62 : Chain :=
  ⟨⟨245036818, 603979776⟩, 26, [], 26⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 245036818 603979776 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 6718 (mod 16384): B = 247654162 (mod 603979776), clock 26, endpoint 17650757 + 43046721 z. -/
def route63 : Chain :=
  ⟨⟨247654162, 603979776⟩, 26, [], 26⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 247654162 603979776 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 6724 (mod 16384): B = 247875346 (mod 603979776), clock 26, endpoint 52999562 + 129140163 z. -/
def route64 : Chain :=
  ⟨⟨247875346, 603979776⟩, 26, [], 26⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 247875346 603979776 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 6784 (mod 16384): B = 250087186 (mod 603979776), clock 26, endpoint 5941388 + 14348907 z. -/
def route65 : Chain :=
  ⟨⟨250087186, 603979776⟩, 26, [], 26⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250087186 603979776 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 6823 (mod 16384): B = 251524882 (mod 603979776), clock 26, endpoint 53779889 + 129140163 z. -/
def route66 : Chain :=
  ⟨⟨251524882, 603979776⟩, 26, [], 26⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 251524882 603979776 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 6837 (mod 16384): B = 252040978 (mod 603979776), clock 26, endpoint 53890238 + 129140163 z. -/
def route67 : Chain :=
  ⟨⟨252040978, 603979776⟩, 26, [], 26⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 252040978 603979776 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 6969 (mod 16384): B = 256907026 (mod 603979776), clock 26, endpoint 54930674 + 129140163 z. -/
def route68 : Chain :=
  ⟨⟨256907026, 603979776⟩, 26, [], 26⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 256907026 603979776 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 7057 (mod 16384): B = 260151058 (mod 603979776), clock 26, endpoint 18541433 + 43046721 z. -/
def route69 : Chain :=
  ⟨⟨260151058, 603979776⟩, 26, [], 26⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 260151058 603979776 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 7233 (mod 16384): B = 266639122 (mod 603979776), clock 26, endpoint 57011546 + 129140163 z. -/
def route70 : Chain :=
  ⟨⟨266639122, 603979776⟩, 26, [], 26⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 266639122 603979776 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 7311 (mod 16384): B = 269514514 (mod 603979776), clock 26, endpoint 19208783 + 43046721 z. -/
def route71 : Chain :=
  ⟨⟨269514514, 603979776⟩, 26, [], 26⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 269514514 603979776 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 7367 (mod 16384): B = 271578898 (mod 603979776), clock 26, endpoint 174203237 + 387420489 z. -/
def route72 : Chain :=
  ⟨⟨271578898, 603979776⟩, 26, [], 26⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 271578898 603979776 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 7604 (mod 16384): B = 280315666 (mod 603979776), clock 26, endpoint 6659534 + 14348907 z. -/
def route73 : Chain :=
  ⟨⟨280315666, 603979776⟩, 26, [], 26⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 280315666 603979776 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 7657 (mod 16384): B = 282269458 (mod 603979776), clock 26, endpoint 60353552 + 129140163 z. -/
def route74 : Chain :=
  ⟨⟨282269458, 603979776⟩, 26, [], 26⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 282269458 603979776 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 7941 (mod 16384): B = 292738834 (mod 603979776), clock 26, endpoint 62592065 + 129140163 z. -/
def route75 : Chain :=
  ⟨⟨292738834, 603979776⟩, 26, [], 26⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 292738834 603979776 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 8053 (mod 16384): B = 296867602 (mod 603979776), clock 26, endpoint 63474860 + 129140163 z. -/
def route76 : Chain :=
  ⟨⟨296867602, 603979776⟩, 26, [], 26⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 296867602 603979776 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 8056 (mod 16384): B = 296978194 (mod 603979776), clock 26, endpoint 7055390 + 14348907 z. -/
def route77 : Chain :=
  ⟨⟨296978194, 603979776⟩, 26, [], 26⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 296978194 603979776 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 8124 (mod 16384): B = 299484946 (mod 603979776), clock 26, endpoint 64034489 + 129140163 z. -/
def route78 : Chain :=
  ⟨⟨299484946, 603979776⟩, 26, [], 26⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 299484946 603979776 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 8287 (mod 16384): B = 305493778 (mod 603979776), clock 26, endpoint 21773090 + 43046721 z. -/
def route79 : Chain :=
  ⟨⟨305493778, 603979776⟩, 26, [], 26⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 305493778 603979776 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 8293 (mod 16384): B = 305714962 (mod 603979776), clock 26, endpoint 65366561 + 129140163 z. -/
def route80 : Chain :=
  ⟨⟨305714962, 603979776⟩, 26, [], 26⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 305714962 603979776 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 8332 (mod 16384): B = 307152658 (mod 603979776), clock 26, endpoint 21891323 + 43046721 z. -/
def route81 : Chain :=
  ⟨⟨307152658, 603979776⟩, 26, [], 26⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 307152658 603979776 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 8584 (mod 16384): B = 316442386 (mod 603979776), clock 26, endpoint 22553417 + 43046721 z. -/
def route82 : Chain :=
  ⟨⟨316442386, 603979776⟩, 26, [], 26⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 316442386 603979776 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 8612 (mod 16384): B = 317474578 (mod 603979776), clock 26, endpoint 22626983 + 43046721 z. -/
def route83 : Chain :=
  ⟨⟨317474578, 603979776⟩, 26, [], 26⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 317474578 603979776 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 8797 (mod 16384): B = 324294418 (mod 603979776), clock 26, endpoint 69339134 + 129140163 z. -/
def route84 : Chain :=
  ⟨⟨324294418, 603979776⟩, 26, [], 26⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 324294418 603979776 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 8806 (mod 16384): B = 324626194 (mod 603979776), clock 26, endpoint 2570744 + 4782969 z. -/
def route85 : Chain :=
  ⟨⟨324626194, 603979776⟩, 26, [], 26⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 324626194 603979776 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 8876 (mod 16384): B = 327206674 (mod 603979776), clock 26, endpoint 7773536 + 14348907 z. -/
def route86 : Chain :=
  ⟨⟨327206674, 603979776⟩, 26, [], 26⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 327206674 603979776 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 9057 (mod 16384): B = 333879058 (mod 603979776), clock 26, endpoint 71388479 + 129140163 z. -/
def route87 : Chain :=
  ⟨⟨333879058, 603979776⟩, 26, [], 26⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 333879058 603979776 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 9099 (mod 16384): B = 335427346 (mod 603979776), clock 26, endpoint 71719526 + 129140163 z. -/
def route88 : Chain :=
  ⟨⟨335427346, 603979776⟩, 26, [], 26⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 335427346 603979776 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 9302 (mod 16384): B = 342910738 (mod 603979776), clock 26, endpoint 8146622 + 14348907 z. -/
def route89 : Chain :=
  ⟨⟨342910738, 603979776⟩, 26, [], 26⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 342910738 603979776 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 9441 (mod 16384): B = 348034834 (mod 603979776), clock 26, endpoint 8268356 + 14348907 z. -/
def route90 : Chain :=
  ⟨⟨348034834, 603979776⟩, 26, [], 26⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 348034834 603979776 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 9474 (mod 16384): B = 349251346 (mod 603979776), clock 26, endpoint 24891770 + 43046721 z. -/
def route91 : Chain :=
  ⟨⟨349251346, 603979776⟩, 26, [], 26⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 349251346 603979776 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 9484 (mod 16384): B = 349619986 (mod 603979776), clock 26, endpoint 2768672 + 4782969 z. -/
def route92 : Chain :=
  ⟨⟨349619986, 603979776⟩, 26, [], 26⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 349619986 603979776 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 9546 (mod 16384): B = 351905554 (mod 603979776), clock 26, endpoint 25080941 + 43046721 z. -/
def route93 : Chain :=
  ⟨⟨351905554, 603979776⟩, 26, [], 26⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 351905554 603979776 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 9588 (mod 16384): B = 353453842 (mod 603979776), clock 26, endpoint 25191290 + 43046721 z. -/
def route94 : Chain :=
  ⟨⟨353453842, 603979776⟩, 26, [], 26⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 353453842 603979776 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 9696 (mod 16384): B = 357435154 (mod 603979776), clock 26, endpoint 8491682 + 14348907 z. -/
def route95 : Chain :=
  ⟨⟨357435154, 603979776⟩, 26, [], 26⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 357435154 603979776 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 9743 (mod 16384): B = 359167762 (mod 603979776), clock 26, endpoint 25598531 + 43046721 z. -/
def route96 : Chain :=
  ⟨⟨359167762, 603979776⟩, 26, [], 26⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 359167762 603979776 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 9948 (mod 16384): B = 366724882 (mod 603979776), clock 26, endpoint 78411422 + 129140163 z. -/
def route97 : Chain :=
  ⟨⟨366724882, 603979776⟩, 26, [], 26⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 366724882 603979776 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 10332 (mod 16384): B = 380880658 (mod 603979776), clock 26, endpoint 9048683 + 14348907 z. -/
def route98 : Chain :=
  ⟨⟨380880658, 603979776⟩, 26, [], 26⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 380880658 603979776 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 10337 (mod 16384): B = 381064978 (mod 603979776), clock 26, endpoint 27159185 + 43046721 z. -/
def route99 : Chain :=
  ⟨⟨381064978, 603979776⟩, 26, [], 26⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 381064978 603979776 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 10366 (mod 16384): B = 382134034 (mod 603979776), clock 26, endpoint 27235379 + 43046721 z. -/
def route100 : Chain :=
  ⟨⟨382134034, 603979776⟩, 26, [], 26⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 382134034 603979776 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 10390 (mod 16384): B = 383018770 (mod 603979776), clock 26, endpoint 9099479 + 14348907 z. -/
def route101 : Chain :=
  ⟨⟨383018770, 603979776⟩, 26, [], 26⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 383018770 603979776 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 10407 (mod 16384): B = 383645458 (mod 603979776), clock 26, endpoint 27343100 + 43046721 z. -/
def route102 : Chain :=
  ⟨⟨383645458, 603979776⟩, 26, [], 26⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 383645458 603979776 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 10456 (mod 16384): B = 385451794 (mod 603979776), clock 26, endpoint 82415522 + 129140163 z. -/
def route103 : Chain :=
  ⟨⟨385451794, 603979776⟩, 26, [], 26⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 385451794 603979776 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 10817 (mod 16384): B = 398759698 (mod 603979776), clock 26, endpoint 28420319 + 43046721 z. -/
def route104 : Chain :=
  ⟨⟨398759698, 603979776⟩, 26, [], 26⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 398759698 603979776 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 10852 (mod 16384): B = 400049938 (mod 603979776), clock 26, endpoint 85536830 + 129140163 z. -/
def route105 : Chain :=
  ⟨⟨400049938, 603979776⟩, 26, [], 26⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 400049938 603979776 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 10861 (mod 16384): B = 400381714 (mod 603979776), clock 26, endpoint 85607768 + 129140163 z. -/
def route106 : Chain :=
  ⟨⟨400381714, 603979776⟩, 26, [], 26⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 400381714 603979776 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 10930 (mod 16384): B = 402925330 (mod 603979776), clock 26, endpoint 28717211 + 43046721 z. -/
def route107 : Chain :=
  ⟨⟨402925330, 603979776⟩, 26, [], 26⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 402925330 603979776 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 11001 (mod 16384): B = 405542674 (mod 603979776), clock 26, endpoint 28903754 + 43046721 z. -/
def route108 : Chain :=
  ⟨⟨405542674, 603979776⟩, 26, [], 26⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 405542674 603979776 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 11044 (mod 16384): B = 407127826 (mod 603979776), clock 26, endpoint 29016731 + 43046721 z. -/
def route109 : Chain :=
  ⟨⟨407127826, 603979776⟩, 26, [], 26⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 407127826 603979776 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 11152 (mod 16384): B = 411109138 (mod 603979776), clock 26, endpoint 9766829 + 14348907 z. -/
def route110 : Chain :=
  ⟨⟨411109138, 603979776⟩, 26, [], 26⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 411109138 603979776 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 11170 (mod 16384): B = 411772690 (mod 603979776), clock 26, endpoint 264130004 + 387420489 z. -/
def route111 : Chain :=
  ⟨⟨411772690, 603979776⟩, 26, [], 26⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 411772690 603979776 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 11228 (mod 16384): B = 413910802 (mod 603979776), clock 26, endpoint 29500166 + 43046721 z. -/
def route112 : Chain :=
  ⟨⟨413910802, 603979776⟩, 26, [], 26⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 413910802 603979776 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 11271 (mod 16384): B = 415495954 (mod 603979776), clock 26, endpoint 88839425 + 129140163 z. -/
def route113 : Chain :=
  ⟨⟨415495954, 603979776⟩, 26, [], 26⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 415495954 603979776 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 11509 (mod 16384): B = 424269586 (mod 603979776), clock 26, endpoint 272146088 + 387420489 z. -/
def route114 : Chain :=
  ⟨⟨424269586, 603979776⟩, 26, [], 26⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 424269586 603979776 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 11637 (mod 16384): B = 428988178 (mod 603979776), clock 26, endpoint 30574757 + 43046721 z. -/
def route115 : Chain :=
  ⟨⟨428988178, 603979776⟩, 26, [], 26⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 428988178 603979776 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 11672 (mod 16384): B = 430278418 (mod 603979776), clock 26, endpoint 92000144 + 129140163 z. -/
def route116 : Chain :=
  ⟨⟨430278418, 603979776⟩, 26, [], 26⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 430278418 603979776 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 11708 (mod 16384): B = 431605522 (mod 603979776), clock 26, endpoint 30761300 + 43046721 z. -/
def route117 : Chain :=
  ⟨⟨431605522, 603979776⟩, 26, [], 26⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 431605522 603979776 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 11863 (mod 16384): B = 437319442 (mod 603979776), clock 26, endpoint 31168541 + 43046721 z. -/
def route118 : Chain :=
  ⟨⟨437319442, 603979776⟩, 26, [], 26⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 437319442 603979776 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 11906 (mod 16384): B = 438904594 (mod 603979776), clock 26, endpoint 31281518 + 43046721 z. -/
def route119 : Chain :=
  ⟨⟨438904594, 603979776⟩, 26, [], 26⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 438904594 603979776 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 11962 (mod 16384): B = 440968978 (mod 603979776), clock 26, endpoint 31428650 + 43046721 z. -/
def route120 : Chain :=
  ⟨⟨440968978, 603979776⟩, 26, [], 26⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 440968978 603979776 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 11998 (mod 16384): B = 442296082 (mod 603979776), clock 26, endpoint 94569707 + 129140163 z. -/
def route121 : Chain :=
  ⟨⟨442296082, 603979776⟩, 26, [], 26⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 442296082 603979776 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 12172 (mod 16384): B = 448710418 (mod 603979776), clock 26, endpoint 10660133 + 14348907 z. -/
def route122 : Chain :=
  ⟨⟨448710418, 603979776⟩, 26, [], 26⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 448710418 603979776 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 12229 (mod 16384): B = 450811666 (mod 603979776), clock 26, endpoint 96390467 + 129140163 z. -/
def route123 : Chain :=
  ⟨⟨450811666, 603979776⟩, 26, [], 26⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 450811666 603979776 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 12245 (mod 16384): B = 451401490 (mod 603979776), clock 26, endpoint 32172194 + 43046721 z. -/
def route124 : Chain :=
  ⟨⟨451401490, 603979776⟩, 26, [], 26⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 451401490 603979776 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 12273 (mod 16384): B = 452433682 (mod 603979776), clock 26, endpoint 32245760 + 43046721 z. -/
def route125 : Chain :=
  ⟨⟨452433682, 603979776⟩, 26, [], 26⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 452433682 603979776 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 12381 (mod 16384): B = 456414994 (mod 603979776), clock 26, endpoint 292765634 + 387420489 z. -/
def route126 : Chain :=
  ⟨⟨456414994, 603979776⟩, 26, [], 26⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 456414994 603979776 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 12382 (mod 16384): B = 456451858 (mod 603979776), clock 26, endpoint 10844048 + 14348907 z. -/
def route127 : Chain :=
  ⟨⟨456451858, 603979776⟩, 26, [], 26⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 456451858 603979776 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 12400 (mod 16384): B = 457115410 (mod 603979776), clock 26, endpoint 293214917 + 387420489 z. -/
def route128 : Chain :=
  ⟨⟨457115410, 603979776⟩, 26, [], 26⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 457115410 603979776 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 12683 (mod 16384): B = 467547922 (mod 603979776), clock 26, endpoint 33322979 + 43046721 z. -/
def route129 : Chain :=
  ⟨⟨467547922, 603979776⟩, 26, [], 26⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 467547922 603979776 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 12782 (mod 16384): B = 471197458 (mod 603979776), clock 26, endpoint 33583088 + 43046721 z. -/
def route130 : Chain :=
  ⟨⟨471197458, 603979776⟩, 26, [], 26⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 471197458 603979776 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 12831 (mod 16384): B = 473003794 (mod 603979776), clock 26, endpoint 101135486 + 129140163 z. -/
def route131 : Chain :=
  ⟨⟨473003794, 603979776⟩, 26, [], 26⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 473003794 603979776 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 12873 (mod 16384): B = 474552082 (mod 603979776), clock 26, endpoint 913198799 + 1162261467 z. -/
def route132 : Chain :=
  ⟨⟨474552082, 603979776⟩, 26, [], 26⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 474552082 603979776 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 13236 (mod 16384): B = 487933714 (mod 603979776), clock 26, endpoint 34775912 + 43046721 z. -/
def route133 : Chain :=
  ⟨⟨487933714, 603979776⟩, 26, [], 26⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 487933714 603979776 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 13241 (mod 16384): B = 488118034 (mod 603979776), clock 26, endpoint 104367143 + 129140163 z. -/
def route134 : Chain :=
  ⟨⟨488118034, 603979776⟩, 26, [], 26⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 488118034 603979776 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 13349 (mod 16384): B = 492099346 (mod 603979776), clock 26, endpoint 105218408 + 129140163 z. -/
def route135 : Chain :=
  ⟨⟨492099346, 603979776⟩, 26, [], 26⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 492099346 603979776 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 13362 (mod 16384): B = 492578578 (mod 603979776), clock 26, endpoint 35106959 + 43046721 z. -/
def route136 : Chain :=
  ⟨⟨492578578, 603979776⟩, 26, [], 26⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 492578578 603979776 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 13433 (mod 16384): B = 495195922 (mod 603979776), clock 26, endpoint 35293502 + 43046721 z. -/
def route137 : Chain :=
  ⟨⟨495195922, 603979776⟩, 26, [], 26⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 495195922 603979776 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 13547 (mod 16384): B = 499398418 (mod 603979776), clock 26, endpoint 106779062 + 129140163 z. -/
def route138 : Chain :=
  ⟨⟨499398418, 603979776⟩, 26, [], 26⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 499398418 603979776 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 13612 (mod 16384): B = 501794578 (mod 603979776), clock 26, endpoint 11921267 + 14348907 z. -/
def route139 : Chain :=
  ⟨⟨501794578, 603979776⟩, 26, [], 26⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 501794578 603979776 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 13638 (mod 16384): B = 502753042 (mod 603979776), clock 26, endpoint 107496335 + 129140163 z. -/
def route140 : Chain :=
  ⟨⟨502753042, 603979776⟩, 26, [], 26⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 502753042 603979776 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 13729 (mod 16384): B = 506107666 (mod 603979776), clock 26, endpoint 36071201 + 43046721 z. -/
def route141 : Chain :=
  ⟨⟨506107666, 603979776⟩, 26, [], 26⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 506107666 603979776 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 14022 (mod 16384): B = 516908818 (mod 603979776), clock 26, endpoint 12280340 + 14348907 z. -/
def route142 : Chain :=
  ⟨⟨516908818, 603979776⟩, 26, [], 26⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 516908818 603979776 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 14080 (mod 16384): B = 519046930 (mod 603979776), clock 26, endpoint 12331136 + 14348907 z. -/
def route143 : Chain :=
  ⟨⟨519046930, 603979776⟩, 26, [], 26⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 519046930 603979776 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 14725 (mod 16384): B = 542824210 (mod 603979776), clock 26, endpoint 116064164 + 129140163 z. -/
def route144 : Chain :=
  ⟨⟨542824210, 603979776⟩, 26, [], 26⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 542824210 603979776 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 14845 (mod 16384): B = 547247890 (mod 603979776), clock 26, endpoint 351030044 + 387420489 z. -/
def route145 : Chain :=
  ⟨⟨547247890, 603979776⟩, 26, [], 26⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 547247890 603979776 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 15044 (mod 16384): B = 554583826 (mod 603979776), clock 26, endpoint 39526184 + 43046721 z. -/
def route146 : Chain :=
  ⟨⟨554583826, 603979776⟩, 26, [], 26⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 554583826 603979776 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 15128 (mod 16384): B = 557680402 (mod 603979776), clock 26, endpoint 357721940 + 387420489 z. -/
def route147 : Chain :=
  ⟨⟨557680402, 603979776⟩, 26, [], 26⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 557680402 603979776 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 15255 (mod 16384): B = 562362130 (mod 603979776), clock 26, endpoint 360725015 + 387420489 z. -/
def route148 : Chain :=
  ⟨⟨562362130, 603979776⟩, 26, [], 26⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 562362130 603979776 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 15256 (mod 16384): B = 562398994 (mod 603979776), clock 26, endpoint 40083185 + 43046721 z. -/
def route149 : Chain :=
  ⟨⟨562398994, 603979776⟩, 26, [], 26⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 562398994 603979776 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 15270 (mod 16384): B = 562915090 (mod 603979776), clock 26, endpoint 361079714 + 387420489 z. -/
def route150 : Chain :=
  ⟨⟨562915090, 603979776⟩, 26, [], 26⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 562915090 603979776 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 15350 (mod 16384): B = 565864210 (mod 603979776), clock 26, endpoint 4481129 + 4782969 z. -/
def route151 : Chain :=
  ⟨⟨565864210, 603979776⟩, 26, [], 26⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 565864210 603979776 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 15562 (mod 16384): B = 573679378 (mod 603979776), clock 26, endpoint 13629053 + 14348907 z. -/
def route152 : Chain :=
  ⟨⟨573679378, 603979776⟩, 26, [], 26⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 573679378 603979776 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 15633 (mod 16384): B = 576296722 (mod 603979776), clock 26, endpoint 13691234 + 14348907 z. -/
def route153 : Chain :=
  ⟨⟨576296722, 603979776⟩, 26, [], 26⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 576296722 603979776 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 15828 (mod 16384): B = 583485202 (mod 603979776), clock 26, endpoint 124758110 + 129140163 z. -/
def route154 : Chain :=
  ⟨⟨583485202, 603979776⟩, 26, [], 26⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 583485202 603979776 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 15864 (mod 16384): B = 584812306 (mod 603979776), clock 26, endpoint 41680622 + 43046721 z. -/
def route155 : Chain :=
  ⟨⟨584812306, 603979776⟩, 26, [], 26⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 584812306 603979776 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 16040 (mod 16384): B = 591300370 (mod 603979776), clock 26, endpoint 126429113 + 129140163 z. -/
def route156 : Chain :=
  ⟨⟨591300370, 603979776⟩, 26, [], 26⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 591300370 603979776 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 16161 (mod 16384): B = 595760914 (mod 603979776), clock 26, endpoint 42460949 + 43046721 z. -/
def route157 : Chain :=
  ⟨⟨595760914, 603979776⟩, 26, [], 26⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 595760914 603979776 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 16302 (mod 16384): B = 600958738 (mod 603979776), clock 26, endpoint 42831407 + 43046721 z. -/
def route158 : Chain :=
  ⟨⟨600958738, 603979776⟩, 26, [], 26⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 600958738 603979776 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 16382 (mod 16384): B = 603907858 (mod 603979776), clock 26, endpoint 14347199 + 14348907 z. -/
def route159 : Chain :=
  ⟨⟨603907858, 603979776⟩, 26, [], 26⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 603907858 603979776 :=
  path (face J) hinv route159 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow6Depth14
