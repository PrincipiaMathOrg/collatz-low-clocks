import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,7) depth 14: one hundred sixty-six merged classes

Row (2,7) is `B = 57106 + 73728 n` (mali's V J map n-70e7a5cbda).
Depth <= 13 merged classes were formalized separately
(UnifiedMergedRow7, UnifiedMergedRow7Deep, UnifiedMergedRow7Depth11,
UnifiedMergedRow7Depth12, UnifiedMergedRow7Depth13); these are the
minimal equal-clock merged classes at depth 14, excluding the three
subclasses of mali's largest paid class:
n = 85 mod 16384, n = 339 mod 16384, n = 495 mod 16384, n = 532 mod 16384, n = 708 mod 16384, n = 905 mod 16384, n = 968 mod 16384, n = 989 mod 16384, n = 1031 mod 16384, n = 1159 mod 16384, n = 1285 mod 16384, n = 1352 mod 16384, n = 1483 mod 16384, n = 1498 mod 16384, n = 1533 mod 16384, n = 1773 mod 16384, n = 1788 mod 16384, n = 1893 mod 16384, n = 2021 mod 16384, n = 2172 mod 16384, n = 2178 mod 16384, n = 2248 mod 16384, n = 2353 mod 16384, n = 2445 mod 16384, n = 2544 mod 16384, n = 2706 mod 16384, n = 2819 mod 16384, n = 3068 mod 16384, n = 3097 mod 16384, n = 3102 mod 16384, n = 3229 mod 16384, n = 3378 mod 16384, n = 3460 mod 16384, n = 3512 mod 16384, n = 3812 mod 16384, n = 3898 mod 16384, n = 3971 mod 16384, n = 4000 mod 16384, n = 4085 mod 16384, n = 4264 mod 16384, n = 4282 mod 16384, n = 4319 mod 16384, n = 4407 mod 16384, n = 4421 mod 16384, n = 4445 mod 16384, n = 4459 mod 16384, n = 4578 mod 16384, n = 4579 mod 16384, n = 4703 mod 16384, n = 4707 mod 16384, n = 4905 mod 16384, n = 4926 mod 16384, n = 4989 mod 16384, n = 5117 mod 16384, n = 5310 mod 16384, n = 5336 mod 16384, n = 5386 mod 16384, n = 5452 mod 16384, n = 5618 mod 16384, n = 5675 mod 16384, n = 5720 mod 16384, n = 5796 mod 16384, n = 5809 mod 16384, n = 5937 mod 16384, n = 6206 mod 16384, n = 6314 mod 16384, n = 6353 mod 16384, n = 6432 mod 16384, n = 6539 mod 16384, n = 6616 mod 16384, n = 6686 mod 16384, n = 6834 mod 16384, n = 7096 mod 16384, n = 7781 mod 16384, n = 7828 mod 16384, n = 7941 mod 16384, n = 8029 mod 16384, n = 8139 mod 16384, n = 8251 mod 16384, n = 8304 mod 16384, n = 8311 mod 16384, n = 8364 mod 16384, n = 8439 mod 16384, n = 8545 mod 16384, n = 8566 mod 16384, n = 8929 mod 16384, n = 8976 mod 16384, n = 9000 mod 16384, n = 9259 mod 16384, n = 9415 mod 16384, n = 9444 mod 16384, n = 9520 mod 16384, n = 9595 mod 16384, n = 9598 mod 16384, n = 9683 mod 16384, n = 9775 mod 16384, n = 9825 mod 16384, n = 9930 mod 16384, n = 10005 mod 16384, n = 10008 mod 16384, n = 10159 mod 16384, n = 10170 mod 16384, n = 10248 mod 16384, n = 10335 mod 16384, n = 10418 mod 16384, n = 10467 mod 16384, n = 10627 mod 16384, n = 10679 mod 16384, n = 10693 mod 16384, n = 10842 mod 16384, n = 11055 mod 16384, n = 11068 mod 16384, n = 11076 mod 16384, n = 11460 mod 16384, n = 11739 mod 16384, n = 11830 mod 16384, n = 11841 mod 16384, n = 11885 mod 16384, n = 12030 mod 16384, n = 12149 mod 16384, n = 12240 mod 16384, n = 12269 mod 16384, n = 12440 mod 16384, n = 12748 mod 16384, n = 12818 mod 16384, n = 12905 mod 16384, n = 12976 mod 16384, n = 13071 mod 16384, n = 13082 mod 16384, n = 13087 mod 16384, n = 13104 mod 16384, n = 13139 mod 16384, n = 13202 mod 16384, n = 13217 mod 16384, n = 13373 mod 16384, n = 13386 mod 16384, n = 13514 mod 16384, n = 13849 mod 16384, n = 13930 mod 16384, n = 13959 mod 16384, n = 14037 mod 16384, n = 14193 mod 16384, n = 14199 mod 16384, n = 14274 mod 16384, n = 14298 mod 16384, n = 14326 mod 16384, n = 14427 mod 16384, n = 14447 mod 16384, n = 14632 mod 16384, n = 14736 mod 16384, n = 14857 mod 16384, n = 14871 mod 16384, n = 14963 mod 16384, n = 15121 mod 16384, n = 15347 mod 16384, n = 15426 mod 16384, n = 15460 mod 16384, n = 15649 mod 16384, n = 15803 mod 16384, n = 15833 mod 16384, n = 15867 mod 16384, n = 15909 mod 16384, n = 15980 mod 16384, n = 16173 mod 16384, n = 16243 mod 16384, n = 16277 mod 16384.
Arms `B` and `9B-1` meet at equal clock 27, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 166/16384 of row parameter,
pairwise disjoint, disjoint from depth <= 13 classes and from mali's
largest paid row-7 class `n = 28 (mod 64)` (the three further
depth-14 minimal classes n = 5084, 9820, 15452 mod 16384 are largest
subclasses and are excluded). Ternary overlap not computed, so no net
coverage claimed. Rest of row, both callbacks, Collatz remain open;
Unified Height-1 alone would not prove Collatz. -/

namespace CollatzConjecture.UnifiedMergedRow7Depth14
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 85 (mod 16384): B = 6323986 (mod 1207959552), clock 27, endpoint 225362 + 43046721 z. -/
def route0 : Chain :=
  ⟨⟨6323986, 1207959552⟩, 27, [], 27⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6323986 1207959552 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 339 (mod 16384): B = 25050898 (mod 1207959552), clock 27, endpoint 892712 + 43046721 z. -/
def route1 : Chain :=
  ⟨⟨25050898, 1207959552⟩, 27, [], 27⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25050898 1207959552 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 495 (mod 16384): B = 36552466 (mod 1207959552), clock 27, endpoint 1302581 + 43046721 z. -/
def route2 : Chain :=
  ⟨⟨36552466, 1207959552⟩, 27, [], 27⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36552466 1207959552 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 532 (mod 16384): B = 39280402 (mod 1207959552), clock 27, endpoint 466598 + 14348907 z. -/
def route3 : Chain :=
  ⟨⟨39280402, 1207959552⟩, 27, [], 27⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39280402 1207959552 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 708 (mod 16384): B = 52256530 (mod 1207959552), clock 27, endpoint 1862210 + 43046721 z. -/
def route4 : Chain :=
  ⟨⟨52256530, 1207959552⟩, 27, [], 27⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52256530 1207959552 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 905 (mod 16384): B = 66780946 (mod 1207959552), clock 27, endpoint 2379800 + 43046721 z. -/
def route5 : Chain :=
  ⟨⟨66780946, 1207959552⟩, 27, [], 27⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66780946 1207959552 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 968 (mod 16384): B = 71425810 (mod 1207959552), clock 27, endpoint 7635971 + 129140163 z. -/
def route6 : Chain :=
  ⟨⟨71425810, 1207959552⟩, 27, [], 27⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71425810 1207959552 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 989 (mod 16384): B = 72974098 (mod 1207959552), clock 27, endpoint 2600498 + 43046721 z. -/
def route7 : Chain :=
  ⟨⟨72974098, 1207959552⟩, 27, [], 27⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72974098 1207959552 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1031 (mod 16384): B = 76070674 (mod 1207959552), clock 27, endpoint 24397625 + 387420489 z. -/
def route8 : Chain :=
  ⟨⟨76070674, 1207959552⟩, 27, [], 27⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76070674 1207959552 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1159 (mod 16384): B = 85507858 (mod 1207959552), clock 27, endpoint 3047150 + 43046721 z. -/
def route9 : Chain :=
  ⟨⟨85507858, 1207959552⟩, 27, [], 27⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85507858 1207959552 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 1285 (mod 16384): B = 94797586 (mod 1207959552), clock 27, endpoint 30403775 + 387420489 z. -/
def route10 : Chain :=
  ⟨⟨94797586, 1207959552⟩, 27, [], 27⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94797586 1207959552 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 1352 (mod 16384): B = 99737362 (mod 1207959552), clock 27, endpoint 1184744 + 14348907 z. -/
def route11 : Chain :=
  ⟨⟨99737362, 1207959552⟩, 27, [], 27⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99737362 1207959552 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 1483 (mod 16384): B = 109395730 (mod 1207959552), clock 27, endpoint 35085737 + 387420489 z. -/
def route12 : Chain :=
  ⟨⟨109395730, 1207959552⟩, 27, [], 27⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109395730 1207959552 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 1498 (mod 16384): B = 110501650 (mod 1207959552), clock 27, endpoint 3937826 + 43046721 z. -/
def route13 : Chain :=
  ⟨⟨110501650, 1207959552⟩, 27, [], 27⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110501650 1207959552 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 1533 (mod 16384): B = 113082130 (mod 1207959552), clock 27, endpoint 12089351 + 129140163 z. -/
def route14 : Chain :=
  ⟨⟨113082130, 1207959552⟩, 27, [], 27⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113082130 1207959552 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 1773 (mod 16384): B = 130776850 (mod 1207959552), clock 27, endpoint 13981052 + 129140163 z. -/
def route15 : Chain :=
  ⟨⟨130776850, 1207959552⟩, 27, [], 27⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 130776850 1207959552 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 1788 (mod 16384): B = 131882770 (mod 1207959552), clock 27, endpoint 14099285 + 129140163 z. -/
def route16 : Chain :=
  ⟨⟨131882770, 1207959552⟩, 27, [], 27⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131882770 1207959552 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 1893 (mod 16384): B = 139624210 (mod 1207959552), clock 27, endpoint 44780708 + 387420489 z. -/
def route17 : Chain :=
  ⟨⟨139624210, 1207959552⟩, 27, [], 27⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139624210 1207959552 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 2021 (mod 16384): B = 149061394 (mod 1207959552), clock 27, endpoint 5311937 + 43046721 z. -/
def route18 : Chain :=
  ⟨⟨149061394, 1207959552⟩, 27, [], 27⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149061394 1207959552 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 2172 (mod 16384): B = 160194322 (mod 1207959552), clock 27, endpoint 1902890 + 14348907 z. -/
def route19 : Chain :=
  ⟨⟨160194322, 1207959552⟩, 27, [], 27⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 160194322 1207959552 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 2178 (mod 16384): B = 160636690 (mod 1207959552), clock 27, endpoint 17173298 + 129140163 z. -/
def route20 : Chain :=
  ⟨⟨160636690, 1207959552⟩, 27, [], 27⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 160636690 1207959552 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 2248 (mod 16384): B = 165797650 (mod 1207959552), clock 27, endpoint 5908349 + 43046721 z. -/
def route21 : Chain :=
  ⟨⟨165797650, 1207959552⟩, 27, [], 27⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 165797650 1207959552 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 2353 (mod 16384): B = 173539090 (mod 1207959552), clock 27, endpoint 18552665 + 129140163 z. -/
def route22 : Chain :=
  ⟨⟨173539090, 1207959552⟩, 27, [], 27⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 173539090 1207959552 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 2445 (mod 16384): B = 180322066 (mod 1207959552), clock 27, endpoint 6425939 + 43046721 z. -/
def route23 : Chain :=
  ⟨⟨180322066, 1207959552⟩, 27, [], 27⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 180322066 1207959552 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 2544 (mod 16384): B = 187621138 (mod 1207959552), clock 27, endpoint 6686048 + 43046721 z. -/
def route24 : Chain :=
  ⟨⟨187621138, 1207959552⟩, 27, [], 27⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 187621138 1207959552 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 2706 (mod 16384): B = 199565074 (mod 1207959552), clock 27, endpoint 21335042 + 129140163 z. -/
def route25 : Chain :=
  ⟨⟨199565074, 1207959552⟩, 27, [], 27⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 199565074 1207959552 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 2819 (mod 16384): B = 207896338 (mod 1207959552), clock 27, endpoint 22225718 + 129140163 z. -/
def route26 : Chain :=
  ⟨⟨207896338, 1207959552⟩, 27, [], 27⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 207896338 1207959552 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 3068 (mod 16384): B = 226254610 (mod 1207959552), clock 27, endpoint 8062787 + 43046721 z. -/
def route27 : Chain :=
  ⟨⟨226254610, 1207959552⟩, 27, [], 27⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 226254610 1207959552 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 3097 (mod 16384): B = 228392722 (mod 1207959552), clock 27, endpoint 8138981 + 43046721 z. -/
def route28 : Chain :=
  ⟨⟨228392722, 1207959552⟩, 27, [], 27⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 228392722 1207959552 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 3102 (mod 16384): B = 228761362 (mod 1207959552), clock 27, endpoint 24456350 + 129140163 z. -/
def route29 : Chain :=
  ⟨⟨228761362, 1207959552⟩, 27, [], 27⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 228761362 1207959552 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 3229 (mod 16384): B = 238124818 (mod 1207959552), clock 27, endpoint 25457375 + 129140163 z. -/
def route30 : Chain :=
  ⟨⟨238124818, 1207959552⟩, 27, [], 27⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 238124818 1207959552 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 3378 (mod 16384): B = 249110290 (mod 1207959552), clock 27, endpoint 8877269 + 43046721 z. -/
def route31 : Chain :=
  ⟨⟨249110290, 1207959552⟩, 27, [], 27⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 249110290 1207959552 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 3460 (mod 16384): B = 255155986 (mod 1207959552), clock 27, endpoint 3030905 + 14348907 z. -/
def route32 : Chain :=
  ⟨⟨255155986, 1207959552⟩, 27, [], 27⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 255155986 1207959552 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 3512 (mod 16384): B = 258989842 (mod 1207959552), clock 27, endpoint 27688007 + 129140163 z. -/
def route33 : Chain :=
  ⟨⟨258989842, 1207959552⟩, 27, [], 27⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 258989842 1207959552 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 3812 (mod 16384): B = 281108242 (mod 1207959552), clock 27, endpoint 3339182 + 14348907 z. -/
def route34 : Chain :=
  ⟨⟨281108242, 1207959552⟩, 27, [], 27⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 281108242 1207959552 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 3898 (mod 16384): B = 287448850 (mod 1207959552), clock 27, endpoint 30730493 + 129140163 z. -/
def route35 : Chain :=
  ⟨⟨287448850, 1207959552⟩, 27, [], 27⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 287448850 1207959552 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 3971 (mod 16384): B = 292830994 (mod 1207959552), clock 27, endpoint 93917657 + 387420489 z. -/
def route36 : Chain :=
  ⟨⟨292830994, 1207959552⟩, 27, [], 27⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 292830994 1207959552 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 4000 (mod 16384): B = 294969106 (mod 1207959552), clock 27, endpoint 10511489 + 43046721 z. -/
def route37 : Chain :=
  ⟨⟨294969106, 1207959552⟩, 27, [], 27⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 294969106 1207959552 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 4085 (mod 16384): B = 301235986 (mod 1207959552), clock 27, endpoint 10734815 + 43046721 z. -/
def route38 : Chain :=
  ⟨⟨301235986, 1207959552⟩, 27, [], 27⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 301235986 1207959552 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 4264 (mod 16384): B = 314433298 (mod 1207959552), clock 27, endpoint 3735038 + 14348907 z. -/
def route39 : Chain :=
  ⟨⟨314433298, 1207959552⟩, 27, [], 27⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 314433298 1207959552 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 4282 (mod 16384): B = 315760402 (mod 1207959552), clock 27, endpoint 101271647 + 387420489 z. -/
def route40 : Chain :=
  ⟨⟨315760402, 1207959552⟩, 27, [], 27⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 315760402 1207959552 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 4319 (mod 16384): B = 318488338 (mod 1207959552), clock 27, endpoint 34048856 + 129140163 z. -/
def route41 : Chain :=
  ⟨⟨318488338, 1207959552⟩, 27, [], 27⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 318488338 1207959552 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 4407 (mod 16384): B = 324976402 (mod 1207959552), clock 27, endpoint 34742477 + 129140163 z. -/
def route42 : Chain :=
  ⟨⟨324976402, 1207959552⟩, 27, [], 27⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 324976402 1207959552 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 4421 (mod 16384): B = 326008594 (mod 1207959552), clock 27, endpoint 34852826 + 129140163 z. -/
def route43 : Chain :=
  ⟨⟨326008594, 1207959552⟩, 27, [], 27⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 326008594 1207959552 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 4445 (mod 16384): B = 327778066 (mod 1207959552), clock 27, endpoint 35041997 + 129140163 z. -/
def route44 : Chain :=
  ⟨⟨327778066, 1207959552⟩, 27, [], 27⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 327778066 1207959552 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 4459 (mod 16384): B = 328810258 (mod 1207959552), clock 27, endpoint 35152346 + 129140163 z. -/
def route45 : Chain :=
  ⟨⟨328810258, 1207959552⟩, 27, [], 27⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 328810258 1207959552 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 4578 (mod 16384): B = 337583890 (mod 1207959552), clock 27, endpoint 36090314 + 129140163 z. -/
def route46 : Chain :=
  ⟨⟨337583890, 1207959552⟩, 27, [], 27⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 337583890 1207959552 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 4579 (mod 16384): B = 337657618 (mod 1207959552), clock 27, endpoint 108294590 + 387420489 z. -/
def route47 : Chain :=
  ⟨⟨337657618, 1207959552⟩, 27, [], 27⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 337657618 1207959552 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 4703 (mod 16384): B = 346799890 (mod 1207959552), clock 27, endpoint 4119509 + 14348907 z. -/
def route48 : Chain :=
  ⟨⟨346799890, 1207959552⟩, 27, [], 27⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 346799890 1207959552 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 4707 (mod 16384): B = 347094802 (mod 1207959552), clock 27, endpoint 12369035 + 43046721 z. -/
def route49 : Chain :=
  ⟨⟨347094802, 1207959552⟩, 27, [], 27⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 347094802 1207959552 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 4905 (mod 16384): B = 361692946 (mod 1207959552), clock 27, endpoint 12889253 + 43046721 z. -/
def route50 : Chain :=
  ⟨⟨361692946, 1207959552⟩, 27, [], 27⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 361692946 1207959552 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 4926 (mod 16384): B = 363241234 (mod 1207959552), clock 27, endpoint 38833283 + 129140163 z. -/
def route51 : Chain :=
  ⟨⟨363241234, 1207959552⟩, 27, [], 27⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 363241234 1207959552 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 4989 (mod 16384): B = 367886098 (mod 1207959552), clock 27, endpoint 117989561 + 387420489 z. -/
def route52 : Chain :=
  ⟨⟨367886098, 1207959552⟩, 27, [], 27⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 367886098 1207959552 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 5117 (mod 16384): B = 377323282 (mod 1207959552), clock 27, endpoint 13446254 + 43046721 z. -/
def route53 : Chain :=
  ⟨⟨377323282, 1207959552⟩, 27, [], 27⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 377323282 1207959552 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 5310 (mod 16384): B = 391552786 (mod 1207959552), clock 27, endpoint 4651112 + 14348907 z. -/
def route54 : Chain :=
  ⟨⟨391552786, 1207959552⟩, 27, [], 27⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 391552786 1207959552 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 5336 (mod 16384): B = 393469714 (mod 1207959552), clock 27, endpoint 42064940 + 129140163 z. -/
def route55 : Chain :=
  ⟨⟨393469714, 1207959552⟩, 27, [], 27⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 393469714 1207959552 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 5386 (mod 16384): B = 397156114 (mod 1207959552), clock 27, endpoint 14153015 + 43046721 z. -/
def route56 : Chain :=
  ⟨⟨397156114, 1207959552⟩, 27, [], 27⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 397156114 1207959552 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 5452 (mod 16384): B = 402022162 (mod 1207959552), clock 27, endpoint 4775474 + 14348907 z. -/
def route57 : Chain :=
  ⟨⟨402022162, 1207959552⟩, 27, [], 27⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 402022162 1207959552 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 5618 (mod 16384): B = 414261010 (mod 1207959552), clock 27, endpoint 44287688 + 129140163 z. -/
def route58 : Chain :=
  ⟨⟨414261010, 1207959552⟩, 27, [], 27⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 414261010 1207959552 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 5675 (mod 16384): B = 418463506 (mod 1207959552), clock 27, endpoint 44736968 + 129140163 z. -/
def route59 : Chain :=
  ⟨⟨418463506, 1207959552⟩, 27, [], 27⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 418463506 1207959552 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 5720 (mod 16384): B = 421781266 (mod 1207959552), clock 27, endpoint 5010185 + 14348907 z. -/
def route60 : Chain :=
  ⟨⟨421781266, 1207959552⟩, 27, [], 27⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 421781266 1207959552 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 5796 (mod 16384): B = 427384594 (mod 1207959552), clock 27, endpoint 15230234 + 43046721 z. -/
def route61 : Chain :=
  ⟨⟨427384594, 1207959552⟩, 27, [], 27⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 427384594 1207959552 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 5809 (mod 16384): B = 428343058 (mod 1207959552), clock 27, endpoint 137379503 + 387420489 z. -/
def route62 : Chain :=
  ⟨⟨428343058, 1207959552⟩, 27, [], 27⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 428343058 1207959552 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 5937 (mod 16384): B = 437780242 (mod 1207959552), clock 27, endpoint 15600692 + 43046721 z. -/
def route63 : Chain :=
  ⟨⟨437780242, 1207959552⟩, 27, [], 27⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 437780242 1207959552 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 6206 (mod 16384): B = 457613074 (mod 1207959552), clock 27, endpoint 16307453 + 43046721 z. -/
def route64 : Chain :=
  ⟨⟨457613074, 1207959552⟩, 27, [], 27⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 457613074 1207959552 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 6314 (mod 16384): B = 465575698 (mod 1207959552), clock 27, endpoint 5530403 + 14348907 z. -/
def route65 : Chain :=
  ⟨⟨465575698, 1207959552⟩, 27, [], 27⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 465575698 1207959552 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 6353 (mod 16384): B = 468451090 (mod 1207959552), clock 27, endpoint 450729218 + 1162261467 z. -/
def route66 : Chain :=
  ⟨⟨468451090, 1207959552⟩, 27, [], 27⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 468451090 1207959552 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 6432 (mod 16384): B = 474275602 (mod 1207959552), clock 27, endpoint 16901237 + 43046721 z. -/
def route67 : Chain :=
  ⟨⟨474275602, 1207959552⟩, 27, [], 27⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 474275602 1207959552 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 6539 (mod 16384): B = 482164498 (mod 1207959552), clock 27, endpoint 154641278 + 387420489 z. -/
def route68 : Chain :=
  ⟨⟨482164498, 1207959552⟩, 27, [], 27⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 482164498 1207959552 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 6616 (mod 16384): B = 487841554 (mod 1207959552), clock 27, endpoint 17384672 + 43046721 z. -/
def route69 : Chain :=
  ⟨⟨487841554, 1207959552⟩, 27, [], 27⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 487841554 1207959552 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 6686 (mod 16384): B = 493002514 (mod 1207959552), clock 27, endpoint 17568587 + 43046721 z. -/
def route70 : Chain :=
  ⟨⟨493002514, 1207959552⟩, 27, [], 27⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 493002514 1207959552 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 6834 (mod 16384): B = 503914258 (mod 1207959552), clock 27, endpoint 53872310 + 129140163 z. -/
def route71 : Chain :=
  ⟨⟨503914258, 1207959552⟩, 27, [], 27⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 503914258 1207959552 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 7096 (mod 16384): B = 523230994 (mod 1207959552), clock 27, endpoint 18645806 + 43046721 z. -/
def route72 : Chain :=
  ⟨⟨523230994, 1207959552⟩, 27, [], 27⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 523230994 1207959552 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 7781 (mod 16384): B = 573734674 (mod 1207959552), clock 27, endpoint 61336649 + 129140163 z. -/
def route73 : Chain :=
  ⟨⟨573734674, 1207959552⟩, 27, [], 27⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 573734674 1207959552 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 7828 (mod 16384): B = 577199890 (mod 1207959552), clock 27, endpoint 6856346 + 14348907 z. -/
def route74 : Chain :=
  ⟨⟨577199890, 1207959552⟩, 27, [], 27⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 577199890 1207959552 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 7941 (mod 16384): B = 585531154 (mod 1207959552), clock 27, endpoint 62597783 + 129140163 z. -/
def route75 : Chain :=
  ⟨⟨585531154, 1207959552⟩, 27, [], 27⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 585531154 1207959552 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 8029 (mod 16384): B = 592019218 (mod 1207959552), clock 27, endpoint 21097136 + 43046721 z. -/
def route76 : Chain :=
  ⟨⟨592019218, 1207959552⟩, 27, [], 27⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 592019218 1207959552 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 8139 (mod 16384): B = 600129298 (mod 1207959552), clock 27, endpoint 64158437 + 129140163 z. -/
def route77 : Chain :=
  ⟨⟨600129298, 1207959552⟩, 27, [], 27⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 600129298 1207959552 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 8251 (mod 16384): B = 608386834 (mod 1207959552), clock 27, endpoint 195123692 + 387420489 z. -/
def route78 : Chain :=
  ⟨⟨608386834, 1207959552⟩, 27, [], 27⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 608386834 1207959552 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 8304 (mod 16384): B = 612294418 (mod 1207959552), clock 27, endpoint 65458982 + 129140163 z. -/
def route79 : Chain :=
  ⟨⟨612294418, 1207959552⟩, 27, [], 27⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 612294418 1207959552 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 8311 (mod 16384): B = 612810514 (mod 1207959552), clock 27, endpoint 196542470 + 387420489 z. -/
def route80 : Chain :=
  ⟨⟨612810514, 1207959552⟩, 27, [], 27⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 612810514 1207959552 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 8364 (mod 16384): B = 616718098 (mod 1207959552), clock 27, endpoint 7325768 + 14348907 z. -/
def route81 : Chain :=
  ⟨⟨616718098, 1207959552⟩, 27, [], 27⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 616718098 1207959552 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 8439 (mod 16384): B = 622247698 (mod 1207959552), clock 27, endpoint 22174355 + 43046721 z. -/
def route82 : Chain :=
  ⟨⟨622247698, 1207959552⟩, 27, [], 27⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 622247698 1207959552 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 8545 (mod 16384): B = 630062866 (mod 1207959552), clock 27, endpoint 67358567 + 129140163 z. -/
def route83 : Chain :=
  ⟨⟨630062866, 1207959552⟩, 27, [], 27⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 630062866 1207959552 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 8566 (mod 16384): B = 631611154 (mod 1207959552), clock 27, endpoint 22508030 + 43046721 z. -/
def route84 : Chain :=
  ⟨⟨631611154, 1207959552⟩, 27, [], 27⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 631611154 1207959552 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 8929 (mod 16384): B = 658374418 (mod 1207959552), clock 27, endpoint 7820588 + 14348907 z. -/
def route85 : Chain :=
  ⟨⟨658374418, 1207959552⟩, 27, [], 27⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 658374418 1207959552 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 8976 (mod 16384): B = 661839634 (mod 1207959552), clock 27, endpoint 23585249 + 43046721 z. -/
def route86 : Chain :=
  ⟨⟨661839634, 1207959552⟩, 27, [], 27⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 661839634 1207959552 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 9000 (mod 16384): B = 663609106 (mod 1207959552), clock 27, endpoint 7882769 + 14348907 z. -/
def route87 : Chain :=
  ⟨⟨663609106, 1207959552⟩, 27, [], 27⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 663609106 1207959552 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 9259 (mod 16384): B = 682704658 (mod 1207959552), clock 27, endpoint 24328793 + 43046721 z. -/
def route88 : Chain :=
  ⟨⟨682704658, 1207959552⟩, 27, [], 27⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 682704658 1207959552 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 9415 (mod 16384): B = 694206226 (mod 1207959552), clock 27, endpoint 24738662 + 43046721 z. -/
def route89 : Chain :=
  ⟨⟨694206226, 1207959552⟩, 27, [], 27⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 694206226 1207959552 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 9444 (mod 16384): B = 696344338 (mod 1207959552), clock 27, endpoint 24814856 + 43046721 z. -/
def route90 : Chain :=
  ⟨⟨696344338, 1207959552⟩, 27, [], 27⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 696344338 1207959552 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 9520 (mod 16384): B = 701947666 (mod 1207959552), clock 27, endpoint 75043604 + 129140163 z. -/
def route91 : Chain :=
  ⟨⟨701947666, 1207959552⟩, 27, [], 27⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 701947666 1207959552 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 9595 (mod 16384): B = 707477266 (mod 1207959552), clock 27, endpoint 75634760 + 129140163 z. -/
def route92 : Chain :=
  ⟨⟨707477266, 1207959552⟩, 27, [], 27⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 707477266 1207959552 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 9598 (mod 16384): B = 707698450 (mod 1207959552), clock 27, endpoint 25219469 + 43046721 z. -/
def route93 : Chain :=
  ⟨⟨707698450, 1207959552⟩, 27, [], 27⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 707698450 1207959552 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 9683 (mod 16384): B = 713965330 (mod 1207959552), clock 27, endpoint 25442795 + 43046721 z. -/
def route94 : Chain :=
  ⟨⟨713965330, 1207959552⟩, 27, [], 27⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 713965330 1207959552 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 9775 (mod 16384): B = 720748306 (mod 1207959552), clock 27, endpoint 77053538 + 129140163 z. -/
def route95 : Chain :=
  ⟨⟨720748306, 1207959552⟩, 27, [], 27⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 720748306 1207959552 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 9825 (mod 16384): B = 724434706 (mod 1207959552), clock 27, endpoint 25815881 + 43046721 z. -/
def route96 : Chain :=
  ⟨⟨724434706, 1207959552⟩, 27, [], 27⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 724434706 1207959552 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 9930 (mod 16384): B = 732176146 (mod 1207959552), clock 27, endpoint 78275261 + 129140163 z. -/
def route97 : Chain :=
  ⟨⟨732176146, 1207959552⟩, 27, [], 27⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 732176146 1207959552 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 10005 (mod 16384): B = 737705746 (mod 1207959552), clock 27, endpoint 78866417 + 129140163 z. -/
def route98 : Chain :=
  ⟨⟨737705746, 1207959552⟩, 27, [], 27⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 737705746 1207959552 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 10008 (mod 16384): B = 737926930 (mod 1207959552), clock 27, endpoint 26296688 + 43046721 z. -/
def route99 : Chain :=
  ⟨⟨737926930, 1207959552⟩, 27, [], 27⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 737926930 1207959552 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 10159 (mod 16384): B = 749059858 (mod 1207959552), clock 27, endpoint 8897807 + 14348907 z. -/
def route100 : Chain :=
  ⟨⟨749059858, 1207959552⟩, 27, [], 27⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 749059858 1207959552 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 10170 (mod 16384): B = 749870866 (mod 1207959552), clock 27, endpoint 80166962 + 129140163 z. -/
def route101 : Chain :=
  ⟨⟨749870866, 1207959552⟩, 27, [], 27⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 749870866 1207959552 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 10248 (mod 16384): B = 755621650 (mod 1207959552), clock 27, endpoint 242345297 + 387420489 z. -/
def route102 : Chain :=
  ⟨⟨755621650, 1207959552⟩, 27, [], 27⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 755621650 1207959552 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 10335 (mod 16384): B = 762035986 (mod 1207959552), clock 27, endpoint 27155837 + 43046721 z. -/
def route103 : Chain :=
  ⟨⟨762035986, 1207959552⟩, 27, [], 27⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 762035986 1207959552 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 10418 (mod 16384): B = 768155410 (mod 1207959552), clock 27, endpoint 27373907 + 43046721 z. -/
def route104 : Chain :=
  ⟨⟨768155410, 1207959552⟩, 27, [], 27⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 768155410 1207959552 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 10467 (mod 16384): B = 771768082 (mod 1207959552), clock 27, endpoint 82507943 + 129140163 z. -/
def route105 : Chain :=
  ⟨⟨771768082, 1207959552⟩, 27, [], 27⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 771768082 1207959552 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 10627 (mod 16384): B = 783564562 (mod 1207959552), clock 27, endpoint 83769077 + 129140163 z. -/
def route106 : Chain :=
  ⟨⟨783564562, 1207959552⟩, 27, [], 27⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 783564562 1207959552 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 10679 (mod 16384): B = 787398418 (mod 1207959552), clock 27, endpoint 84178946 + 129140163 z. -/
def route107 : Chain :=
  ⟨⟨787398418, 1207959552⟩, 27, [], 27⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 787398418 1207959552 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 10693 (mod 16384): B = 788430610 (mod 1207959552), clock 27, endpoint 84289295 + 129140163 z. -/
def route108 : Chain :=
  ⟨⟨788430610, 1207959552⟩, 27, [], 27⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 788430610 1207959552 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 10842 (mod 16384): B = 799416082 (mod 1207959552), clock 27, endpoint 28487909 + 43046721 z. -/
def route109 : Chain :=
  ⟨⟨799416082, 1207959552⟩, 27, [], 27⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 799416082 1207959552 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 11055 (mod 16384): B = 815120146 (mod 1207959552), clock 27, endpoint 29047538 + 43046721 z. -/
def route110 : Chain :=
  ⟨⟨815120146, 1207959552⟩, 27, [], 27⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 815120146 1207959552 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 11068 (mod 16384): B = 816078610 (mod 1207959552), clock 27, endpoint 261735239 + 387420489 z. -/
def route111 : Chain :=
  ⟨⟨816078610, 1207959552⟩, 27, [], 27⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 816078610 1207959552 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 11076 (mod 16384): B = 816668434 (mod 1207959552), clock 27, endpoint 87308138 + 129140163 z. -/
def route112 : Chain :=
  ⟨⟨816668434, 1207959552⟩, 27, [], 27⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 816668434 1207959552 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 11460 (mod 16384): B = 844979986 (mod 1207959552), clock 27, endpoint 10037207 + 14348907 z. -/
def route113 : Chain :=
  ⟨⟨844979986, 1207959552⟩, 27, [], 27⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 844979986 1207959552 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 11739 (mod 16384): B = 865550098 (mod 1207959552), clock 27, endpoint 92533961 + 129140163 z. -/
def route114 : Chain :=
  ⟨⟨865550098, 1207959552⟩, 27, [], 27⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 865550098 1207959552 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 11830 (mod 16384): B = 872259346 (mod 1207959552), clock 27, endpoint 93251231 + 129140163 z. -/
def route115 : Chain :=
  ⟨⟨872259346, 1207959552⟩, 27, [], 27⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 872259346 1207959552 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 11841 (mod 16384): B = 873070354 (mod 1207959552), clock 27, endpoint 10370882 + 14348907 z. -/
def route116 : Chain :=
  ⟨⟨873070354, 1207959552⟩, 27, [], 27⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 873070354 1207959552 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 11885 (mod 16384): B = 876314386 (mod 1207959552), clock 27, endpoint 93684746 + 129140163 z. -/
def route117 : Chain :=
  ⟨⟨876314386, 1207959552⟩, 27, [], 27⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 876314386 1207959552 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 12030 (mod 16384): B = 887004946 (mod 1207959552), clock 27, endpoint 31609217 + 43046721 z. -/
def route118 : Chain :=
  ⟨⟨887004946, 1207959552⟩, 27, [], 27⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 887004946 1207959552 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 12149 (mod 16384): B = 895778578 (mod 1207959552), clock 27, endpoint 95765618 + 129140163 z. -/
def route119 : Chain :=
  ⟨⟨895778578, 1207959552⟩, 27, [], 27⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 895778578 1207959552 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 12240 (mod 16384): B = 902487826 (mod 1207959552), clock 27, endpoint 96482888 + 129140163 z. -/
def route120 : Chain :=
  ⟨⟨902487826, 1207959552⟩, 27, [], 27⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 902487826 1207959552 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 12269 (mod 16384): B = 904625938 (mod 1207959552), clock 27, endpoint 290134406 + 387420489 z. -/
def route121 : Chain :=
  ⟨⟨904625938, 1207959552⟩, 27, [], 27⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 904625938 1207959552 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 12440 (mod 16384): B = 917233426 (mod 1207959552), clock 27, endpoint 32686436 + 43046721 z. -/
def route122 : Chain :=
  ⟨⟨917233426, 1207959552⟩, 27, [], 27⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 917233426 1207959552 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 12748 (mod 16384): B = 939941650 (mod 1207959552), clock 27, endpoint 11165222 + 14348907 z. -/
def route123 : Chain :=
  ⟨⟨939941650, 1207959552⟩, 27, [], 27⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 939941650 1207959552 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 12818 (mod 16384): B = 945102610 (mod 1207959552), clock 27, endpoint 101038736 + 129140163 z. -/
def route124 : Chain :=
  ⟨⟨945102610, 1207959552⟩, 27, [], 27⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 945102610 1207959552 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 12905 (mod 16384): B = 951516946 (mod 1207959552), clock 27, endpoint 2746560899 + 3486784401 z. -/
def route125 : Chain :=
  ⟨⟨951516946, 1207959552⟩, 27, [], 27⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 951516946 1207959552 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 12976 (mod 16384): B = 956751634 (mod 1207959552), clock 27, endpoint 306852320 + 387420489 z. -/
def route126 : Chain :=
  ⟨⟨956751634, 1207959552⟩, 27, [], 27⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 956751634 1207959552 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 13071 (mod 16384): B = 963755794 (mod 1207959552), clock 27, endpoint 11448101 + 14348907 z. -/
def route127 : Chain :=
  ⟨⟨963755794, 1207959552⟩, 27, [], 27⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 963755794 1207959552 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 13082 (mod 16384): B = 964566802 (mod 1207959552), clock 27, endpoint 103119608 + 129140163 z. -/
def route128 : Chain :=
  ⟨⟨964566802, 1207959552⟩, 27, [], 27⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 964566802 1207959552 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 13087 (mod 16384): B = 964935442 (mod 1207959552), clock 27, endpoint 11462114 + 14348907 z. -/
def route129 : Chain :=
  ⟨⟨964935442, 1207959552⟩, 27, [], 27⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 964935442 1207959552 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 13104 (mod 16384): B = 966188818 (mod 1207959552), clock 27, endpoint 34431005 + 43046721 z. -/
def route130 : Chain :=
  ⟨⟨966188818, 1207959552⟩, 27, [], 27⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 966188818 1207959552 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 13139 (mod 16384): B = 968769298 (mod 1207959552), clock 27, endpoint 103568888 + 129140163 z. -/
def route131 : Chain :=
  ⟨⟨968769298, 1207959552⟩, 27, [], 27⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 968769298 1207959552 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 13202 (mod 16384): B = 973414162 (mod 1207959552), clock 27, endpoint 312196376 + 387420489 z. -/
def route132 : Chain :=
  ⟨⟨973414162, 1207959552⟩, 27, [], 27⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 973414162 1207959552 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 13217 (mod 16384): B = 974520082 (mod 1207959552), clock 27, endpoint 34727897 + 43046721 z. -/
def route133 : Chain :=
  ⟨⟨974520082, 1207959552⟩, 27, [], 27⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 974520082 1207959552 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 13373 (mod 16384): B = 986021650 (mod 1207959552), clock 27, endpoint 35137766 + 43046721 z. -/
def route134 : Chain :=
  ⟨⟨986021650, 1207959552⟩, 27, [], 27⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 986021650 1207959552 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 13386 (mod 16384): B = 986980114 (mod 1207959552), clock 27, endpoint 316547291 + 387420489 z. -/
def route135 : Chain :=
  ⟨⟨986980114, 1207959552⟩, 27, [], 27⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 986980114 1207959552 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 13514 (mod 16384): B = 996417298 (mod 1207959552), clock 27, endpoint 35508224 + 43046721 z. -/
def route136 : Chain :=
  ⟨⟨996417298, 1207959552⟩, 27, [], 27⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 996417298 1207959552 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 13849 (mod 16384): B = 1021116178 (mod 1207959552), clock 27, endpoint 12129464 + 14348907 z. -/
def route137 : Chain :=
  ⟨⟨1021116178, 1207959552⟩, 27, [], 27⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1021116178 1207959552 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 13930 (mod 16384): B = 1027088146 (mod 1207959552), clock 27, endpoint 988232582 + 1162261467 z. -/
def route138 : Chain :=
  ⟨⟨1027088146, 1207959552⟩, 27, [], 27⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1027088146 1207959552 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 13959 (mod 16384): B = 1029226258 (mod 1207959552), clock 27, endpoint 110032202 + 129140163 z. -/
def route139 : Chain :=
  ⟨⟨1029226258, 1207959552⟩, 27, [], 27⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1029226258 1207959552 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 14037 (mod 16384): B = 1034977042 (mod 1207959552), clock 27, endpoint 36882335 + 43046721 z. -/
def route140 : Chain :=
  ⟨⟨1034977042, 1207959552⟩, 27, [], 27⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1034977042 1207959552 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 14193 (mod 16384): B = 1046478610 (mod 1207959552), clock 27, endpoint 37292204 + 43046721 z. -/
def route141 : Chain :=
  ⟨⟨1046478610, 1207959552⟩, 27, [], 27⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1046478610 1207959552 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 14199 (mod 16384): B = 1046920978 (mod 1207959552), clock 27, endpoint 111923903 + 129140163 z. -/
def route142 : Chain :=
  ⟨⟨1046920978, 1207959552⟩, 27, [], 27⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1046920978 1207959552 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 14274 (mod 16384): B = 1052450578 (mod 1207959552), clock 27, endpoint 112515059 + 129140163 z. -/
def route143 : Chain :=
  ⟨⟨1052450578, 1207959552⟩, 27, [], 27⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1052450578 1207959552 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 14298 (mod 16384): B = 1054220050 (mod 1207959552), clock 27, endpoint 112704230 + 129140163 z. -/
def route144 : Chain :=
  ⟨⟨1054220050, 1207959552⟩, 27, [], 27⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1054220050 1207959552 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 14326 (mod 16384): B = 1056284434 (mod 1207959552), clock 27, endpoint 112924928 + 129140163 z. -/
def route145 : Chain :=
  ⟨⟨1056284434, 1207959552⟩, 27, [], 27⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1056284434 1207959552 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 14427 (mod 16384): B = 1063730962 (mod 1207959552), clock 27, endpoint 341163056 + 387420489 z. -/
def route146 : Chain :=
  ⟨⟨1063730962, 1207959552⟩, 27, [], 27⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1063730962 1207959552 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 14447 (mod 16384): B = 1065205522 (mod 1207959552), clock 27, endpoint 37959554 + 43046721 z. -/
def route147 : Chain :=
  ⟨⟨1065205522, 1207959552⟩, 27, [], 27⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1065205522 1207959552 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 14632 (mod 16384): B = 1078845202 (mod 1207959552), clock 27, endpoint 38445617 + 43046721 z. -/
def route148 : Chain :=
  ⟨⟨1078845202, 1207959552⟩, 27, [], 27⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1078845202 1207959552 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 14736 (mod 16384): B = 1086512914 (mod 1207959552), clock 27, endpoint 116156585 + 129140163 z. -/
def route149 : Chain :=
  ⟨⟨1086512914, 1207959552⟩, 27, [], 27⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1086512914 1207959552 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 14857 (mod 16384): B = 1095434002 (mod 1207959552), clock 27, endpoint 39036773 + 43046721 z. -/
def route150 : Chain :=
  ⟨⟨1095434002, 1207959552⟩, 27, [], 27⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1095434002 1207959552 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 14871 (mod 16384): B = 1096466194 (mod 1207959552), clock 27, endpoint 39073556 + 43046721 z. -/
def route151 : Chain :=
  ⟨⟨1096466194, 1207959552⟩, 27, [], 27⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1096466194 1207959552 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 14963 (mod 16384): B = 1103249170 (mod 1207959552), clock 27, endpoint 117945821 + 129140163 z. -/
def route152 : Chain :=
  ⟨⟨1103249170, 1207959552⟩, 27, [], 27⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1103249170 1207959552 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 15121 (mod 16384): B = 1114898194 (mod 1207959552), clock 27, endpoint 13243466 + 14348907 z. -/
def route153 : Chain :=
  ⟨⟨1114898194, 1207959552⟩, 27, [], 27⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1114898194 1207959552 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 15347 (mod 16384): B = 1131560722 (mod 1207959552), clock 27, endpoint 13441394 + 14348907 z. -/
def route154 : Chain :=
  ⟨⟨1131560722, 1207959552⟩, 27, [], 27⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1131560722 1207959552 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 15426 (mod 16384): B = 1137385234 (mod 1207959552), clock 27, endpoint 364785680 + 387420489 z. -/
def route155 : Chain :=
  ⟨⟨1137385234, 1207959552⟩, 27, [], 27⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1137385234 1207959552 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 15460 (mod 16384): B = 1139891986 (mod 1207959552), clock 27, endpoint 13540358 + 14348907 z. -/
def route156 : Chain :=
  ⟨⟨1139891986, 1207959552⟩, 27, [], 27⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1139891986 1207959552 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 15649 (mod 16384): B = 1153826578 (mod 1207959552), clock 27, endpoint 41117645 + 43046721 z. -/
def route157 : Chain :=
  ⟨⟨1153826578, 1207959552⟩, 27, [], 27⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1153826578 1207959552 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 15803 (mod 16384): B = 1165180690 (mod 1207959552), clock 27, endpoint 373700324 + 387420489 z. -/
def route158 : Chain :=
  ⟨⟨1165180690, 1207959552⟩, 27, [], 27⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1165180690 1207959552 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 15833 (mod 16384): B = 1167392530 (mod 1207959552), clock 27, endpoint 41601080 + 43046721 z. -/
def route159 : Chain :=
  ⟨⟨1167392530, 1207959552⟩, 27, [], 27⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1167392530 1207959552 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 15867 (mod 16384): B = 1169899282 (mod 1207959552), clock 27, endpoint 125071229 + 129140163 z. -/
def route160 : Chain :=
  ⟨⟨1169899282, 1207959552⟩, 27, [], 27⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1169899282 1207959552 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 15909 (mod 16384): B = 1172995858 (mod 1207959552), clock 27, endpoint 1128620486 + 1162261467 z. -/
def route161 : Chain :=
  ⟨⟨1172995858, 1207959552⟩, 27, [], 27⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1172995858 1207959552 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 15980 (mod 16384): B = 1178230546 (mod 1207959552), clock 27, endpoint 1133657147 + 1162261467 z. -/
def route162 : Chain :=
  ⟨⟨1178230546, 1207959552⟩, 27, [], 27⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1178230546 1207959552 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 16173 (mod 16384): B = 1192460050 (mod 1207959552), clock 27, endpoint 127483148 + 129140163 z. -/
def route163 : Chain :=
  ⟨⟨1192460050, 1207959552⟩, 27, [], 27⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1192460050 1207959552 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 16243 (mod 16384): B = 1197621010 (mod 1207959552), clock 27, endpoint 42678299 + 43046721 z. -/
def route164 : Chain :=
  ⟨⟨1197621010, 1207959552⟩, 27, [], 27⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1197621010 1207959552 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 16277 (mod 16384): B = 1200127762 (mod 1207959552), clock 27, endpoint 128302886 + 129140163 z. -/
def route165 : Chain :=
  ⟨⟨1200127762, 1207959552⟩, 27, [], 27⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1200127762 1207959552 :=
  path (face J) hinv route165 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow7Depth14
