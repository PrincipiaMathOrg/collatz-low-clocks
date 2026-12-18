import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,5) depth 14: eighty merged classes

Row (2,5) is `B = 11026 + 18432 n` (mali's V J map n-70e7a5cbda).
The depth<=13 merged classes were formalized separately
(UnifiedMergedRow5, UnifiedMergedRow5Deep, UnifiedMergedRow5Depth14);
these are the minimal equal-clock merged classes at depth 14: n = 52 mod 16384, n = 272 mod 16384, n = 297 mod 16384, n = 510 mod 16384, n = 568 mod 16384, n = 784 mod 16384, n = 1502 mod 16384, n = 1572 mod 16384, n = 1628 mod 16384, n = 1676 mod 16384, n = 1812 mod 16384, n = 1841 mod 16384, n = 2337 mod 16384, n = 2448 mod 16384, n = 2732 mod 16384, n = 2825 mod 16384, n = 3244 mod 16384, n = 3316 mod 16384, n = 3425 mod 16384, n = 3777 mod 16384, n = 3848 mod 16384, n = 4333 mod 16384, n = 4668 mod 16384, n = 4729 mod 16384, n = 4879 mod 16384, n = 4908 mod 16384, n = 4916 mod 16384, n = 4936 mod 16384, n = 5112 mod 16384, n = 5502 mod 16384, n = 5656 mod 16384, n = 6185 mod 16384, n = 6224 mod 16384, n = 6345 mod 16384, n = 6440 mod 16384, n = 6505 mod 16384, n = 6596 mod 16384, n = 6673 mod 16384, n = 7057 mod 16384, n = 7401 mod 16384, n = 7565 mod 16384, n = 7864 mod 16384, n = 8032 mod 16384, n = 8046 mod 16384, n = 8124 mod 16384, n = 8140 mod 16384, n = 8145 mod 16384, n = 8372 mod 16384, n = 8684 mod 16384, n = 8881 mod 16384, n = 9041 mod 16384, n = 9292 mod 16384, n = 9409 mod 16384, n = 9480 mod 16384, n = 9804 mod 16384, n = 9954 mod 16384, n = 10313 mod 16384, n = 10492 mod 16384, n = 10584 mod 16384, n = 11509 mod 16384, n = 11736 mod 16384, n = 11964 mod 16384, n = 12232 mod 16384, n = 12343 mod 16384, n = 12513 mod 16384, n = 12689 mod 16384, n = 13060 mod 16384, n = 13333 mod 16384, n = 13550 mod 16384, n = 13686 mod 16384, n = 14196 mod 16384, n = 14212 mod 16384, n = 14424 mod 16384, n = 14724 mod 16384, n = 14841 mod 16384, n = 14881 mod 16384, n = 14948 mod 16384, n = 15358 mod 16384, n = 15864 mod 16384, n = 16033 mod 16384. Arms `B` and `9B-1`
meet at equal clock 25, no helpers, empty-hop chain pays at Unified
rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 80/16384 of row parameter,
pairwise disjoint, disjoint from the depth<=13 classes and from
mali's largest paid row-5 class `n = 29 (mod 32)`
(B = 545554 mod 589824); none of the 80 is a largest subclass.
No completeness claim vs mali splitting; ternary overlap not
computed. Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow5Depth14
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 52 (mod 16384): B = 969490 (mod 301989888), arms meet at
clock 25, endpoint 15356 + 4782969 z, no helpers. -/
def route0 : Chain :=
  ⟨⟨969490, 301989888⟩, 25, [], 25⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 969490 301989888 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 272 (mod 16384): B = 5024530 (mod 301989888), arms meet at
clock 25, endpoint 79580 + 4782969 z, no helpers. -/
def route1 : Chain :=
  ⟨⟨5024530, 301989888⟩, 25, [], 25⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5024530 301989888 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 297 (mod 16384): B = 5485330 (mod 301989888), arms meet at
clock 25, endpoint 2345699 + 129140163 z, no helpers. -/
def route2 : Chain :=
  ⟨⟨5485330, 301989888⟩, 25, [], 25⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5485330 301989888 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 510 (mod 16384): B = 9411346 (mod 301989888), arms meet at
clock 25, endpoint 149060 + 4782969 z, no helpers. -/
def route3 : Chain :=
  ⟨⟨9411346, 301989888⟩, 25, [], 25⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9411346 301989888 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 568 (mod 16384): B = 10480402 (mod 301989888), arms meet at
clock 25, endpoint 497972 + 14348907 z, no helpers. -/
def route4 : Chain :=
  ⟨⟨10480402, 301989888⟩, 25, [], 25⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10480402 301989888 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 784 (mod 16384): B = 14461714 (mod 301989888), arms meet at
clock 25, endpoint 687143 + 14348907 z, no helpers. -/
def route5 : Chain :=
  ⟨⟨14461714, 301989888⟩, 25, [], 25⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14461714 301989888 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1502 (mod 16384): B = 27695890 (mod 301989888), arms meet at
clock 25, endpoint 438653 + 4782969 z, no helpers. -/
def route6 : Chain :=
  ⟨⟨27695890, 301989888⟩, 25, [], 25⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27695890 301989888 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1572 (mod 16384): B = 28986130 (mod 301989888), arms meet at
clock 25, endpoint 12395369 + 129140163 z, no helpers. -/
def route7 : Chain :=
  ⟨⟨28986130, 301989888⟩, 25, [], 25⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28986130 301989888 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1628 (mod 16384): B = 30018322 (mod 301989888), arms meet at
clock 25, endpoint 475436 + 4782969 z, no helpers. -/
def route8 : Chain :=
  ⟨⟨30018322, 301989888⟩, 25, [], 25⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30018322 301989888 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1676 (mod 16384): B = 30903058 (mod 301989888), arms meet at
clock 25, endpoint 489449 + 4782969 z, no helpers. -/
def route9 : Chain :=
  ⟨⟨30903058, 301989888⟩, 25, [], 25⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30903058 301989888 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 1812 (mod 16384): B = 33409810 (mod 301989888), arms meet at
clock 25, endpoint 176384 + 1594323 z, no helpers. -/
def route10 : Chain :=
  ⟨⟨33409810, 301989888⟩, 25, [], 25⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33409810 301989888 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 1841 (mod 16384): B = 33944338 (mod 301989888), arms meet at
clock 25, endpoint 537617 + 4782969 z, no helpers. -/
def route11 : Chain :=
  ⟨⟨33944338, 301989888⟩, 25, [], 25⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33944338 301989888 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 2337 (mod 16384): B = 43086610 (mod 301989888), arms meet at
clock 25, endpoint 2047241 + 14348907 z, no helpers. -/
def route12 : Chain :=
  ⟨⟨43086610, 301989888⟩, 25, [], 25⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43086610 301989888 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 2448 (mod 16384): B = 45132562 (mod 301989888), arms meet at
clock 25, endpoint 714818 + 4782969 z, no helpers. -/
def route13 : Chain :=
  ⟨⟨45132562, 301989888⟩, 25, [], 25⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45132562 301989888 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 2732 (mod 16384): B = 50367250 (mod 301989888), arms meet at
clock 25, endpoint 797726 + 4782969 z, no helpers. -/
def route14 : Chain :=
  ⟨⟨50367250, 301989888⟩, 25, [], 25⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50367250 301989888 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 2825 (mod 16384): B = 52081426 (mod 301989888), arms meet at
clock 25, endpoint 7423874 + 43046721 z, no helpers. -/
def route15 : Chain :=
  ⟨⟨52081426, 301989888⟩, 25, [], 25⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52081426 301989888 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 3244 (mod 16384): B = 59804434 (mod 301989888), arms meet at
clock 25, endpoint 2841581 + 14348907 z, no helpers. -/
def route16 : Chain :=
  ⟨⟨59804434, 301989888⟩, 25, [], 25⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59804434 301989888 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 3316 (mod 16384): B = 61131538 (mod 301989888), arms meet at
clock 25, endpoint 968213 + 4782969 z, no helpers. -/
def route17 : Chain :=
  ⟨⟨61131538, 301989888⟩, 25, [], 25⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61131538 301989888 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 3425 (mod 16384): B = 63140626 (mod 301989888), arms meet at
clock 25, endpoint 3000098 + 14348907 z, no helpers. -/
def route18 : Chain :=
  ⟨⟨63140626, 301989888⟩, 25, [], 25⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63140626 301989888 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 3777 (mod 16384): B = 69628690 (mod 301989888), arms meet at
clock 25, endpoint 3308375 + 14348907 z, no helpers. -/
def route19 : Chain :=
  ⟨⟨69628690, 301989888⟩, 25, [], 25⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69628690 301989888 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 3848 (mod 16384): B = 70937362 (mod 301989888), arms meet at
clock 25, endpoint 3370556 + 14348907 z, no helpers. -/
def route20 : Chain :=
  ⟨⟨70937362, 301989888⟩, 25, [], 25⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70937362 301989888 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 4333 (mod 16384): B = 79876882 (mod 301989888), arms meet at
clock 25, endpoint 1265105 + 4782969 z, no helpers. -/
def route21 : Chain :=
  ⟨⟨79876882, 301989888⟩, 25, [], 25⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79876882 301989888 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 4668 (mod 16384): B = 86051602 (mod 301989888), arms meet at
clock 25, endpoint 4088702 + 14348907 z, no helpers. -/
def route22 : Chain :=
  ⟨⟨86051602, 301989888⟩, 25, [], 25⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 86051602 301989888 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 4729 (mod 16384): B = 87175954 (mod 301989888), arms meet at
clock 25, endpoint 12426374 + 43046721 z, no helpers. -/
def route23 : Chain :=
  ⟨⟨87175954, 301989888⟩, 25, [], 25⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87175954 301989888 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 4879 (mod 16384): B = 89940754 (mod 301989888), arms meet at
clock 25, endpoint 474833 + 1594323 z, no helpers. -/
def route24 : Chain :=
  ⟨⟨89940754, 301989888⟩, 25, [], 25⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89940754 301989888 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 4908 (mod 16384): B = 90475282 (mod 301989888), arms meet at
clock 25, endpoint 1432964 + 4782969 z, no helpers. -/
def route25 : Chain :=
  ⟨⟨90475282, 301989888⟩, 25, [], 25⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90475282 301989888 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 4916 (mod 16384): B = 90622738 (mod 301989888), arms meet at
clock 25, endpoint 4305899 + 14348907 z, no helpers. -/
def route26 : Chain :=
  ⟨⟨90622738, 301989888⟩, 25, [], 25⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90622738 301989888 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 4936 (mod 16384): B = 90991378 (mod 301989888), arms meet at
clock 25, endpoint 4323413 + 14348907 z, no helpers. -/
def route27 : Chain :=
  ⟨⟨90991378, 301989888⟩, 25, [], 25⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90991378 301989888 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 5112 (mod 16384): B = 94235410 (mod 301989888), arms meet at
clock 25, endpoint 13432655 + 43046721 z, no helpers. -/
def route28 : Chain :=
  ⟨⟨94235410, 301989888⟩, 25, [], 25⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94235410 301989888 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 5502 (mod 16384): B = 101423890 (mod 301989888), arms meet at
clock 25, endpoint 535457 + 1594323 z, no helpers. -/
def route29 : Chain :=
  ⟨⟨101423890, 301989888⟩, 25, [], 25⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101423890 301989888 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 5656 (mod 16384): B = 104262418 (mod 301989888), arms meet at
clock 25, endpoint 44585822 + 129140163 z, no helpers. -/
def route30 : Chain :=
  ⟨⟨104262418, 301989888⟩, 25, [], 25⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104262418 301989888 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 6185 (mod 16384): B = 114012946 (mod 301989888), arms meet at
clock 25, endpoint 16251815 + 43046721 z, no helpers. -/
def route31 : Chain :=
  ⟨⟨114012946, 301989888⟩, 25, [], 25⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114012946 301989888 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 6224 (mod 16384): B = 114731794 (mod 301989888), arms meet at
clock 25, endpoint 5451428 + 14348907 z, no helpers. -/
def route32 : Chain :=
  ⟨⟨114731794, 301989888⟩, 25, [], 25⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114731794 301989888 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 6345 (mod 16384): B = 116962066 (mod 301989888), arms meet at
clock 25, endpoint 16672193 + 43046721 z, no helpers. -/
def route33 : Chain :=
  ⟨⟨116962066, 301989888⟩, 25, [], 25⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116962066 301989888 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 6440 (mod 16384): B = 118713106 (mod 301989888), arms meet at
clock 25, endpoint 16921793 + 43046721 z, no helpers. -/
def route34 : Chain :=
  ⟨⟨118713106, 301989888⟩, 25, [], 25⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118713106 301989888 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 6505 (mod 16384): B = 119911186 (mod 301989888), arms meet at
clock 25, endpoint 5697524 + 14348907 z, no helpers. -/
def route35 : Chain :=
  ⟨⟨119911186, 301989888⟩, 25, [], 25⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119911186 301989888 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 6596 (mod 16384): B = 121588498 (mod 301989888), arms meet at
clock 25, endpoint 1925741 + 4782969 z, no helpers. -/
def route36 : Chain :=
  ⟨⟨121588498, 301989888⟩, 25, [], 25⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121588498 301989888 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 6673 (mod 16384): B = 123007762 (mod 301989888), arms meet at
clock 25, endpoint 52601906 + 129140163 z, no helpers. -/
def route37 : Chain :=
  ⟨⟨123007762, 301989888⟩, 25, [], 25⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123007762 301989888 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 7057 (mod 16384): B = 130085650 (mod 301989888), arms meet at
clock 25, endpoint 6180959 + 14348907 z, no helpers. -/
def route38 : Chain :=
  ⟨⟨130085650, 301989888⟩, 25, [], 25⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 130085650 301989888 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 7401 (mod 16384): B = 136426258 (mod 301989888), arms meet at
clock 25, endpoint 19446689 + 43046721 z, no helpers. -/
def route39 : Chain :=
  ⟨⟨136426258, 301989888⟩, 25, [], 25⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136426258 301989888 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 7565 (mod 16384): B = 139449106 (mod 301989888), arms meet at
clock 25, endpoint 2208620 + 4782969 z, no helpers. -/
def route40 : Chain :=
  ⟨⟨139449106, 301989888⟩, 25, [], 25⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139449106 301989888 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 7864 (mod 16384): B = 144960274 (mod 301989888), arms meet at
clock 25, endpoint 6887720 + 14348907 z, no helpers. -/
def route41 : Chain :=
  ⟨⟨144960274, 301989888⟩, 25, [], 25⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144960274 301989888 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 8032 (mod 16384): B = 148056850 (mod 301989888), arms meet at
clock 25, endpoint 7034852 + 14348907 z, no helpers. -/
def route42 : Chain :=
  ⟨⟨148056850, 301989888⟩, 25, [], 25⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148056850 301989888 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 8046 (mod 16384): B = 148314898 (mod 301989888), arms meet at
clock 25, endpoint 2349038 + 4782969 z, no helpers. -/
def route43 : Chain :=
  ⟨⟨148314898, 301989888⟩, 25, [], 25⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148314898 301989888 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 8124 (mod 16384): B = 149752594 (mod 301989888), arms meet at
clock 25, endpoint 21346274 + 43046721 z, no helpers. -/
def route44 : Chain :=
  ⟨⟨149752594, 301989888⟩, 25, [], 25⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149752594 301989888 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 8140 (mod 16384): B = 150047506 (mod 301989888), arms meet at
clock 25, endpoint 21388313 + 43046721 z, no helpers. -/
def route45 : Chain :=
  ⟨⟨150047506, 301989888⟩, 25, [], 25⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150047506 301989888 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 8145 (mod 16384): B = 150139666 (mod 301989888), arms meet at
clock 25, endpoint 7133816 + 14348907 z, no helpers. -/
def route46 : Chain :=
  ⟨⟨150139666, 301989888⟩, 25, [], 25⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150139666 301989888 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 8372 (mod 16384): B = 154323730 (mod 301989888), arms meet at
clock 25, endpoint 814736 + 1594323 z, no helpers. -/
def route47 : Chain :=
  ⟨⟨154323730, 301989888⟩, 25, [], 25⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 154323730 301989888 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 8684 (mod 16384): B = 160074514 (mod 301989888), arms meet at
clock 25, endpoint 7605866 + 14348907 z, no helpers. -/
def route48 : Chain :=
  ⟨⟨160074514, 301989888⟩, 25, [], 25⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 160074514 301989888 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 8881 (mod 16384): B = 163705618 (mod 301989888), arms meet at
clock 25, endpoint 7778396 + 14348907 z, no helpers. -/
def route49 : Chain :=
  ⟨⟨163705618, 301989888⟩, 25, [], 25⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 163705618 301989888 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 9041 (mod 16384): B = 166654738 (mod 301989888), arms meet at
clock 25, endpoint 23755565 + 43046721 z, no helpers. -/
def route50 : Chain :=
  ⟨⟨166654738, 301989888⟩, 25, [], 25⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 166654738 301989888 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 9292 (mod 16384): B = 171281170 (mod 301989888), arms meet at
clock 25, endpoint 2712782 + 4782969 z, no helpers. -/
def route51 : Chain :=
  ⟨⟨171281170, 301989888⟩, 25, [], 25⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 171281170 301989888 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 9409 (mod 16384): B = 173437714 (mod 301989888), arms meet at
clock 25, endpoint 24722435 + 43046721 z, no helpers. -/
def route52 : Chain :=
  ⟨⟨173437714, 301989888⟩, 25, [], 25⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 173437714 301989888 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 9480 (mod 16384): B = 174746386 (mod 301989888), arms meet at
clock 25, endpoint 24908978 + 43046721 z, no helpers. -/
def route53 : Chain :=
  ⟨⟨174746386, 301989888⟩, 25, [], 25⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 174746386 301989888 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 9804 (mod 16384): B = 180718354 (mod 301989888), arms meet at
clock 25, endpoint 8586749 + 14348907 z, no helpers. -/
def route54 : Chain :=
  ⟨⟨180718354, 301989888⟩, 25, [], 25⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 180718354 301989888 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 9954 (mod 16384): B = 183483154 (mod 301989888), arms meet at
clock 25, endpoint 2906039 + 4782969 z, no helpers. -/
def route55 : Chain :=
  ⟨⟨183483154, 301989888⟩, 25, [], 25⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 183483154 301989888 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 10313 (mod 16384): B = 190100242 (mod 301989888), arms meet at
clock 25, endpoint 27097571 + 43046721 z, no helpers. -/
def route56 : Chain :=
  ⟨⟨190100242, 301989888⟩, 25, [], 25⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 190100242 301989888 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 10492 (mod 16384): B = 193399570 (mod 301989888), arms meet at
clock 25, endpoint 9189290 + 14348907 z, no helpers. -/
def route57 : Chain :=
  ⟨⟨193399570, 301989888⟩, 25, [], 25⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193399570 301989888 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 10584 (mod 16384): B = 195095314 (mod 301989888), arms meet at
clock 25, endpoint 27809588 + 43046721 z, no helpers. -/
def route58 : Chain :=
  ⟨⟨195095314, 301989888⟩, 25, [], 25⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 195095314 301989888 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 11509 (mod 16384): B = 212144914 (mod 301989888), arms meet at
clock 25, endpoint 10079966 + 14348907 z, no helpers. -/
def route59 : Chain :=
  ⟨⟨212144914, 301989888⟩, 25, [], 25⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 212144914 301989888 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 11736 (mod 16384): B = 216328978 (mod 301989888), arms meet at
clock 25, endpoint 3426257 + 4782969 z, no helpers. -/
def route60 : Chain :=
  ⟨⟨216328978, 301989888⟩, 25, [], 25⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 216328978 301989888 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 11964 (mod 16384): B = 220531474 (mod 301989888), arms meet at
clock 25, endpoint 10478450 + 14348907 z, no helpers. -/
def route61 : Chain :=
  ⟨⟨220531474, 301989888⟩, 25, [], 25⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 220531474 301989888 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 12232 (mod 16384): B = 225471250 (mod 301989888), arms meet at
clock 25, endpoint 10713161 + 14348907 z, no helpers. -/
def route62 : Chain :=
  ⟨⟨225471250, 301989888⟩, 25, [], 25⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 225471250 301989888 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 12343 (mod 16384): B = 227517202 (mod 301989888), arms meet at
clock 25, endpoint 3603458 + 4782969 z, no helpers. -/
def route63 : Chain :=
  ⟨⟨227517202, 301989888⟩, 25, [], 25⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 227517202 301989888 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 12513 (mod 16384): B = 230650642 (mod 301989888), arms meet at
clock 25, endpoint 10959257 + 14348907 z, no helpers. -/
def route64 : Chain :=
  ⟨⟨230650642, 301989888⟩, 25, [], 25⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 230650642 301989888 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 12689 (mod 16384): B = 233894674 (mod 301989888), arms meet at
clock 25, endpoint 33340187 + 43046721 z, no helpers. -/
def route65 : Chain :=
  ⟨⟨233894674, 301989888⟩, 25, [], 25⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 233894674 301989888 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 13060 (mod 16384): B = 240732946 (mod 301989888), arms meet at
clock 25, endpoint 34314941 + 43046721 z, no helpers. -/
def route66 : Chain :=
  ⟨⟨240732946, 301989888⟩, 25, [], 25⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 240732946 301989888 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 13333 (mod 16384): B = 245764882 (mod 301989888), arms meet at
clock 25, endpoint 11677403 + 14348907 z, no helpers. -/
def route67 : Chain :=
  ⟨⟨245764882, 301989888⟩, 25, [], 25⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 245764882 301989888 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 13550 (mod 16384): B = 249764626 (mod 301989888), arms meet at
clock 25, endpoint 3955817 + 4782969 z, no helpers. -/
def route68 : Chain :=
  ⟨⟨249764626, 301989888⟩, 25, [], 25⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 249764626 301989888 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 13686 (mod 16384): B = 252271378 (mod 301989888), arms meet at
clock 25, endpoint 1331840 + 1594323 z, no helpers. -/
def route69 : Chain :=
  ⟨⟨252271378, 301989888⟩, 25, [], 25⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 252271378 301989888 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 14196 (mod 16384): B = 261671698 (mod 301989888), arms meet at
clock 25, endpoint 4144403 + 4782969 z, no helpers. -/
def route70 : Chain :=
  ⟨⟨261671698, 301989888⟩, 25, [], 25⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 261671698 301989888 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 14212 (mod 16384): B = 261966610 (mod 301989888), arms meet at
clock 25, endpoint 4149074 + 4782969 z, no helpers. -/
def route71 : Chain :=
  ⟨⟨261966610, 301989888⟩, 25, [], 25⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 261966610 301989888 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 14424 (mod 16384): B = 265874194 (mod 301989888), arms meet at
clock 25, endpoint 12632888 + 14348907 z, no helpers. -/
def route72 : Chain :=
  ⟨⟨265874194, 301989888⟩, 25, [], 25⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 265874194 301989888 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 14724 (mod 16384): B = 271403794 (mod 301989888), arms meet at
clock 25, endpoint 12895625 + 14348907 z, no helpers. -/
def route73 : Chain :=
  ⟨⟨271403794, 301989888⟩, 25, [], 25⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 271403794 301989888 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 14841 (mod 16384): B = 273560338 (mod 301989888), arms meet at
clock 25, endpoint 38994272 + 43046721 z, no helpers. -/
def route74 : Chain :=
  ⟨⟨273560338, 301989888⟩, 25, [], 25⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 273560338 301989888 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 14881 (mod 16384): B = 274297618 (mod 301989888), arms meet at
clock 25, endpoint 39099368 + 43046721 z, no helpers. -/
def route75 : Chain :=
  ⟨⟨274297618, 301989888⟩, 25, [], 25⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 274297618 301989888 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 14948 (mod 16384): B = 275532562 (mod 301989888), arms meet at
clock 25, endpoint 1454645 + 1594323 z, no helpers. -/
def route76 : Chain :=
  ⟨⟨275532562, 301989888⟩, 25, [], 25⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 275532562 301989888 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 15358 (mod 16384): B = 283089682 (mod 301989888), arms meet at
clock 25, endpoint 1494542 + 1594323 z, no helpers. -/
def route77 : Chain :=
  ⟨⟨283089682, 301989888⟩, 25, [], 25⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 283089682 301989888 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 15864 (mod 16384): B = 292416274 (mod 301989888), arms meet at
clock 25, endpoint 13894022 + 14348907 z, no helpers. -/
def route78 : Chain :=
  ⟨⟨292416274, 301989888⟩, 25, [], 25⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 292416274 301989888 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 16033 (mod 16384): B = 295531282 (mod 301989888), arms meet at
clock 25, endpoint 4680677 + 4782969 z, no helpers. -/
def route79 : Chain :=
  ⟨⟨295531282, 301989888⟩, 25, [], 25⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 295531282 301989888 :=
  path (face J) hinv route79 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow5Depth14
