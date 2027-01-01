import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,3) depth 14: thirty-eight merged classes

Row (2,3) is `B = 4114 + 4608 n` (mali's V J map n-70e7a5cbda).
Depth <= 13 merged classes were formalized separately
(UnifiedMergedRow3, UnifiedMergedRow3Depth12, UnifiedMergedRow3Depth13);
these are the minimal equal-clock merged classes at depth 14: n = 625 mod 16384, n = 683 mod 16384, n = 1195 mod 16384, n = 1487 mod 16384, n = 1503 mod 16384, n = 1927 mod 16384, n = 1991 mod 16384, n = 2015 mod 16384, n = 2165 mod 16384, n = 2244 mod 16384, n = 3947 mod 16384, n = 4359 mod 16384, n = 4767 mod 16384, n = 5897 mod 16384, n = 6068 mod 16384, n = 6972 mod 16384, n = 6991 mod 16384, n = 7447 mod 16384, n = 7569 mod 16384, n = 8007 mod 16384, n = 8260 mod 16384, n = 8459 mod 16384, n = 8727 mod 16384, n = 9041 mod 16384, n = 9105 mod 16384, n = 9348 mod 16384, n = 9451 mod 16384, n = 9629 mod 16384, n = 9687 mod 16384, n = 10271 mod 16384, n = 11327 mod 16384, n = 11895 mod 16384, n = 12375 mod 16384, n = 12967 mod 16384, n = 13479 mod 16384, n = 13764 mod 16384, n = 14097 mod 16384, n = 15524 mod 16384.
Arms `B` and `9B-1` meet at equal clock 23, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 38/16384 of row parameter,
pairwise disjoint, disjoint from depth <= 13 classes and from mali's
largest paid row-3 class `n = 499 (mod 512)` (none is a largest
subclass). Ternary overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow3Depth14
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 625 (mod 16384): B = 2884114 (mod 75497472), clock 23, endpoint 182717 + 4782969 z. -/
def route0 : Chain :=
  ⟨⟨2884114, 75497472⟩, 23, [], 23⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2884114 75497472 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 683 (mod 16384): B = 3151378 (mod 75497472), clock 23, endpoint 199649 + 4782969 z. -/
def route1 : Chain :=
  ⟨⟨3151378, 75497472⟩, 23, [], 23⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3151378 75497472 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 1195 (mod 16384): B = 5510674 (mod 75497472), clock 23, endpoint 1047350 + 14348907 z. -/
def route2 : Chain :=
  ⟨⟨5510674, 75497472⟩, 23, [], 23⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5510674 75497472 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 1487 (mod 16384): B = 6856210 (mod 75497472), clock 23, endpoint 434360 + 4782969 z. -/
def route3 : Chain :=
  ⟨⟨6856210, 75497472⟩, 23, [], 23⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6856210 75497472 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 1503 (mod 16384): B = 6929938 (mod 75497472), clock 23, endpoint 439031 + 4782969 z. -/
def route4 : Chain :=
  ⟨⟨6929938, 75497472⟩, 23, [], 23⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6929938 75497472 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1927 (mod 16384): B = 8883730 (mod 75497472), clock 23, endpoint 1688426 + 14348907 z. -/
def route5 : Chain :=
  ⟨⟨8883730, 75497472⟩, 23, [], 23⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8883730 75497472 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1991 (mod 16384): B = 9178642 (mod 75497472), clock 23, endpoint 5233430 + 43046721 z. -/
def route6 : Chain :=
  ⟨⟨9178642, 75497472⟩, 23, [], 23⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9178642 75497472 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 2015 (mod 16384): B = 9289234 (mod 75497472), clock 23, endpoint 1765496 + 14348907 z. -/
def route7 : Chain :=
  ⟨⟨9289234, 75497472⟩, 23, [], 23⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9289234 75497472 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 2165 (mod 16384): B = 9980434 (mod 75497472), clock 23, endpoint 632288 + 4782969 z. -/
def route8 : Chain :=
  ⟨⟨9980434, 75497472⟩, 23, [], 23⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9980434 75497472 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 2244 (mod 16384): B = 10344466 (mod 75497472), clock 23, endpoint 1966052 + 14348907 z. -/
def route9 : Chain :=
  ⟨⟨10344466, 75497472⟩, 23, [], 23⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10344466 75497472 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 3947 (mod 16384): B = 18191890 (mod 75497472), clock 23, endpoint 1152506 + 4782969 z. -/
def route10 : Chain :=
  ⟨⟨18191890, 75497472⟩, 23, [], 23⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18191890 75497472 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 4359 (mod 16384): B = 20090386 (mod 75497472), clock 23, endpoint 3818342 + 14348907 z. -/
def route11 : Chain :=
  ⟨⟨20090386, 75497472⟩, 23, [], 23⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20090386 75497472 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 4767 (mod 16384): B = 21970450 (mod 75497472), clock 23, endpoint 1391888 + 4782969 z. -/
def route12 : Chain :=
  ⟨⟨21970450, 75497472⟩, 23, [], 23⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21970450 75497472 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 5897 (mod 16384): B = 27177490 (mod 75497472), clock 23, endpoint 573923 + 1594323 z. -/
def route13 : Chain :=
  ⟨⟨27177490, 75497472⟩, 23, [], 23⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27177490 75497472 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 6068 (mod 16384): B = 27965458 (mod 75497472), clock 23, endpoint 1771688 + 4782969 z. -/
def route14 : Chain :=
  ⟨⟨27965458, 75497472⟩, 23, [], 23⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27965458 75497472 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 6972 (mod 16384): B = 32131090 (mod 75497472), clock 23, endpoint 2035592 + 4782969 z. -/
def route15 : Chain :=
  ⟨⟨32131090, 75497472⟩, 23, [], 23⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32131090 75497472 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 6991 (mod 16384): B = 32218642 (mod 75497472), clock 23, endpoint 2041139 + 4782969 z. -/
def route16 : Chain :=
  ⟨⟨32218642, 75497472⟩, 23, [], 23⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32218642 75497472 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 7447 (mod 16384): B = 34319890 (mod 75497472), clock 23, endpoint 19568324 + 43046721 z. -/
def route17 : Chain :=
  ⟨⟨34319890, 75497472⟩, 23, [], 23⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34319890 75497472 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 7569 (mod 16384): B = 34882066 (mod 75497472), clock 23, endpoint 736625 + 1594323 z. -/
def route18 : Chain :=
  ⟨⟨34882066, 75497472⟩, 23, [], 23⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34882066 75497472 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 8007 (mod 16384): B = 36900370 (mod 75497472), clock 23, endpoint 7013216 + 14348907 z. -/
def route19 : Chain :=
  ⟨⟨36900370, 75497472⟩, 23, [], 23⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36900370 75497472 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 8260 (mod 16384): B = 38066194 (mod 75497472), clock 23, endpoint 2411597 + 4782969 z. -/
def route20 : Chain :=
  ⟨⟨38066194, 75497472⟩, 23, [], 23⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38066194 75497472 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 8459 (mod 16384): B = 38983186 (mod 75497472), clock 23, endpoint 7409072 + 14348907 z. -/
def route21 : Chain :=
  ⟨⟨38983186, 75497472⟩, 23, [], 23⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38983186 75497472 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 8727 (mod 16384): B = 40218130 (mod 75497472), clock 23, endpoint 7643783 + 14348907 z. -/
def route22 : Chain :=
  ⟨⟨40218130, 75497472⟩, 23, [], 23⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40218130 75497472 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 9041 (mod 16384): B = 41665042 (mod 75497472), clock 23, endpoint 2639594 + 4782969 z. -/
def route23 : Chain :=
  ⟨⟨41665042, 75497472⟩, 23, [], 23⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41665042 75497472 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 9105 (mod 16384): B = 41959954 (mod 75497472), clock 23, endpoint 2658278 + 4782969 z. -/
def route24 : Chain :=
  ⟨⟨41959954, 75497472⟩, 23, [], 23⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41959954 75497472 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 9348 (mod 16384): B = 43079698 (mod 75497472), clock 23, endpoint 2729216 + 4782969 z. -/
def route25 : Chain :=
  ⟨⟨43079698, 75497472⟩, 23, [], 23⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43079698 75497472 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 9451 (mod 16384): B = 43554322 (mod 75497472), clock 23, endpoint 2759285 + 4782969 z. -/
def route26 : Chain :=
  ⟨⟨43554322, 75497472⟩, 23, [], 23⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43554322 75497472 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 9629 (mod 16384): B = 44374546 (mod 75497472), clock 23, endpoint 2811248 + 4782969 z. -/
def route27 : Chain :=
  ⟨⟨44374546, 75497472⟩, 23, [], 23⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44374546 75497472 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 9687 (mod 16384): B = 44641810 (mod 75497472), clock 23, endpoint 2828180 + 4782969 z. -/
def route28 : Chain :=
  ⟨⟨44641810, 75497472⟩, 23, [], 23⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44641810 75497472 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 10271 (mod 16384): B = 47332882 (mod 75497472), clock 23, endpoint 2998667 + 4782969 z. -/
def route29 : Chain :=
  ⟨⟨47332882, 75497472⟩, 23, [], 23⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47332882 75497472 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 11327 (mod 16384): B = 52198930 (mod 75497472), clock 23, endpoint 3306944 + 4782969 z. -/
def route30 : Chain :=
  ⟨⟨52198930, 75497472⟩, 23, [], 23⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52198930 75497472 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 11895 (mod 16384): B = 54816274 (mod 75497472), clock 23, endpoint 3472760 + 4782969 z. -/
def route31 : Chain :=
  ⟨⟨54816274, 75497472⟩, 23, [], 23⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54816274 75497472 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 12375 (mod 16384): B = 57028114 (mod 75497472), clock 23, endpoint 10838657 + 14348907 z. -/
def route32 : Chain :=
  ⟨⟨57028114, 75497472⟩, 23, [], 23⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57028114 75497472 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 12967 (mod 16384): B = 59756050 (mod 75497472), clock 23, endpoint 3785708 + 4782969 z. -/
def route33 : Chain :=
  ⟨⟨59756050, 75497472⟩, 23, [], 23⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59756050 75497472 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 13479 (mod 16384): B = 62115346 (mod 75497472), clock 23, endpoint 11805527 + 14348907 z. -/
def route34 : Chain :=
  ⟨⟨62115346, 75497472⟩, 23, [], 23⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62115346 75497472 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 13764 (mod 16384): B = 63428626 (mod 75497472), clock 23, endpoint 4018376 + 4782969 z. -/
def route35 : Chain :=
  ⟨⟨63428626, 75497472⟩, 23, [], 23⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63428626 75497472 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 14097 (mod 16384): B = 64963090 (mod 75497472), clock 23, endpoint 1371863 + 1594323 z. -/
def route36 : Chain :=
  ⟨⟨64963090, 75497472⟩, 23, [], 23⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64963090 75497472 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 15524 (mod 16384): B = 71538706 (mod 75497472), clock 23, endpoint 1510724 + 1594323 z. -/
def route37 : Chain :=
  ⟨⟨71538706, 75497472⟩, 23, [], 23⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71538706 75497472 :=
  path (face J) hinv route37 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow3Depth14
