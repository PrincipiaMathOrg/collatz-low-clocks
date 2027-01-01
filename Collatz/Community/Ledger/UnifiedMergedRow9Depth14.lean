import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,9) depth 14: 83 merged classes

Row (2,9) is `B = 241426 + 294912 n` (mali's V J map n-70e7a5cbda).
Depth <= 13 merged classes were formalized separately
(UnifiedMergedRow9, UnifiedMergedRow9Deep, UnifiedMergedRow9Depth12,
UnifiedMergedRow9Depth13, credited, not duplicated); these are the
minimal equal-clock merged classes at depth 14:
n = 92 mod 16384, n = 125 mod 16384, n = 273 mod 16384, n = 407 mod 16384, n = 535 mod 16384, n = 804 mod 16384, n = 951 mod 16384, n = 1295 mod 16384, n = 1679 mod 16384, n = 2260 mod 16384, n = 2783 mod 16384, n = 2789 mod 16384, n = 3037 mod 16384, n = 3143 mod 16384, n = 3461 mod 16384, n = 3527 mod 16384, n = 3857 mod 16384, n = 4193 mod 16384, n = 4281 mod 16384, n = 4423 mod 16384, n = 4804 mod 16384, n = 4828 mod 16384, n = 5348 mod 16384, n = 5583 mod 16384, n = 6076 mod 16384, n = 6337 mod 16384, n = 6439 mod 16384, n = 6507 mod 16384, n = 6783 mod 16384, n = 6917 mod 16384, n = 7044 mod 16384, n = 7093 mod 16384, n = 7327 mod 16384, n = 7405 mod 16384, n = 7567 mod 16384, n = 7737 mod 16384, n = 7815 mod 16384, n = 8239 mod 16384, n = 8260 mod 16384, n = 8331 mod 16384, n = 8381 mod 16384, n = 8715 mod 16384, n = 8791 mod 16384, n = 8804 mod 16384, n = 8932 mod 16384, n = 9023 mod 16384, n = 9045 mod 16384, n = 9561 mod 16384, n = 9611 mod 16384, n = 9719 mod 16384, n = 9837 mod 16384, n = 9945 mod 16384, n = 10091 mod 16384, n = 10239 mod 16384, n = 10247 mod 16384, n = 10460 mod 16384, n = 10465 mod 16384, n = 10501 mod 16384, n = 10783 mod 16384, n = 10841 mod 16384, n = 10911 mod 16384, n = 10917 mod 16384, n = 11321 mod 16384, n = 11477 mod 16384, n = 11844 mod 16384, n = 12381 mod 16384, n = 12925 mod 16384, n = 13003 mod 16384, n = 13180 mod 16384, n = 13285 mod 16384, n = 13335 mod 16384, n = 13413 mod 16384, n = 13564 mod 16384, n = 13823 mod 16384, n = 14460 mod 16384, n = 14465 mod 16384, n = 14621 mod 16384, n = 15435 mod 16384, n = 15441 mod 16384, n = 15477 mod 16384, n = 15837 mod 16384, n = 16212 mod 16384, n = 16381 mod 16384.
Arms `B` and `9B-1` meet at equal clock 29, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 83/16384 of row parameter,
pairwise disjoint, disjoint from depth <= 13 classes and from mali's
largest paid row-9 class `n = 2 (mod 4)` (23 further minimal
depth-14 classes are subclasses of it and excluded).
No completeness claim vs mali splitting; ternary overlap not computed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow9Depth14
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 92 (mod 16384): B = 27373330 (mod 4831838208), clock 29, endpoint 81290 + 14348907 z. -/
def route0 : Chain :=
  ⟨⟨27373330, 4831838208⟩, 29, [], 29⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27373330 4831838208 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 125 (mod 16384): B = 37105426 (mod 4831838208), clock 29, endpoint 330572 + 43046721 z. -/
def route1 : Chain :=
  ⟨⟨37105426, 4831838208⟩, 29, [], 29⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37105426 4831838208 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 273 (mod 16384): B = 80752402 (mod 4831838208), clock 29, endpoint 2158265 + 129140163 z. -/
def route2 : Chain :=
  ⟨⟨80752402, 4831838208⟩, 29, [], 29⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80752402 4831838208 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 407 (mod 16384): B = 120270610 (mod 4831838208), clock 29, endpoint 9643394 + 387420489 z. -/
def route3 : Chain :=
  ⟨⟨120270610, 4831838208⟩, 29, [], 29⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 120270610 4831838208 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 535 (mod 16384): B = 158019346 (mod 4831838208), clock 29, endpoint 1407791 + 43046721 z. -/
def route4 : Chain :=
  ⟨⟨158019346, 4831838208⟩, 29, [], 29⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 158019346 4831838208 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 804 (mod 16384): B = 237350674 (mod 4831838208), clock 29, endpoint 2114552 + 43046721 z. -/
def route5 : Chain :=
  ⟨⟨237350674, 4831838208⟩, 29, [], 29⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 237350674 4831838208 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 951 (mod 16384): B = 280702738 (mod 4831838208), clock 29, endpoint 67520891 + 1162261467 z. -/
def route6 : Chain :=
  ⟨⟨280702738, 4831838208⟩, 29, [], 29⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 280702738 4831838208 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1295 (mod 16384): B = 382152466 (mod 4831838208), clock 29, endpoint 10213760 + 129140163 z. -/
def route7 : Chain :=
  ⟨⟨382152466, 4831838208⟩, 29, [], 29⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 382152466 4831838208 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1679 (mod 16384): B = 495398674 (mod 4831838208), clock 29, endpoint 39721448 + 387420489 z. -/
def route8 : Chain :=
  ⟨⟨495398674, 4831838208⟩, 29, [], 29⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 495398674 4831838208 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 2260 (mod 16384): B = 666742546 (mod 4831838208), clock 29, endpoint 5939993 + 43046721 z. -/
def route9 : Chain :=
  ⟨⟨666742546, 4831838208⟩, 29, [], 29⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 666742546 4831838208 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 2783 (mod 16384): B = 820981522 (mod 4831838208), clock 29, endpoint 7314104 + 43046721 z. -/
def route10 : Chain :=
  ⟨⟨820981522, 4831838208⟩, 29, [], 29⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 820981522 4831838208 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 2789 (mod 16384): B = 822750994 (mod 4831838208), clock 29, endpoint 21989603 + 129140163 z. -/
def route11 : Chain :=
  ⟨⟨822750994, 4831838208⟩, 29, [], 29⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 822750994 4831838208 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 3037 (mod 16384): B = 895889170 (mod 4831838208), clock 29, endpoint 7981454 + 43046721 z. -/
def route12 : Chain :=
  ⟨⟨895889170, 4831838208⟩, 29, [], 29⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 895889170 4831838208 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 3143 (mod 16384): B = 927149842 (mod 4831838208), clock 29, endpoint 24779864 + 129140163 z. -/
def route13 : Chain :=
  ⟨⟨927149842, 4831838208⟩, 29, [], 29⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 927149842 4831838208 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 3461 (mod 16384): B = 1020931858 (mod 4831838208), clock 29, endpoint 9095456 + 43046721 z. -/
def route14 : Chain :=
  ⟨⟨1020931858, 4831838208⟩, 29, [], 29⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1020931858 4831838208 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 3527 (mod 16384): B = 1040396050 (mod 4831838208), clock 29, endpoint 3089621 + 14348907 z. -/
def route15 : Chain :=
  ⟨⟨1040396050, 4831838208⟩, 29, [], 29⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1040396050 4831838208 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 3857 (mod 16384): B = 1137717010 (mod 4831838208), clock 29, endpoint 10135892 + 43046721 z. -/
def route16 : Chain :=
  ⟨⟨1137717010, 4831838208⟩, 29, [], 29⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1137717010 4831838208 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 4193 (mod 16384): B = 1236807442 (mod 4831838208), clock 29, endpoint 33056057 + 129140163 z. -/
def route17 : Chain :=
  ⟨⟨1236807442, 4831838208⟩, 29, [], 29⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1236807442 4831838208 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 4281 (mod 16384): B = 1262759698 (mod 4831838208), clock 29, endpoint 11249894 + 43046721 z. -/
def route18 : Chain :=
  ⟨⟨1262759698, 4831838208⟩, 29, [], 29⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1262759698 4831838208 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 4423 (mod 16384): B = 1304637202 (mod 4831838208), clock 29, endpoint 11622980 + 43046721 z. -/
def route19 : Chain :=
  ⟨⟨1304637202, 4831838208⟩, 29, [], 29⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1304637202 4831838208 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 4804 (mod 16384): B = 1416998674 (mod 4831838208), clock 29, endpoint 12624005 + 43046721 z. -/
def route20 : Chain :=
  ⟨⟨1416998674, 4831838208⟩, 29, [], 29⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1416998674 4831838208 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 4828 (mod 16384): B = 1424076562 (mod 4831838208), clock 29, endpoint 4229021 + 14348907 z. -/
def route21 : Chain :=
  ⟨⟨1424076562, 4831838208⟩, 29, [], 29⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1424076562 4831838208 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 5348 (mod 16384): B = 1577430802 (mod 4831838208), clock 29, endpoint 42159872 + 129140163 z. -/
def route22 : Chain :=
  ⟨⟨1577430802, 4831838208⟩, 29, [], 29⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1577430802 4831838208 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 5583 (mod 16384): B = 1646735122 (mod 4831838208), clock 29, endpoint 44012162 + 129140163 z. -/
def route23 : Chain :=
  ⟨⟨1646735122, 4831838208⟩, 29, [], 29⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1646735122 4831838208 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 6076 (mod 16384): B = 1792126738 (mod 4831838208), clock 29, endpoint 143694101 + 387420489 z. -/
def route24 : Chain :=
  ⟨⟨1792126738, 4831838208⟩, 29, [], 29⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1792126738 4831838208 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 6337 (mod 16384): B = 1869098770 (mod 4831838208), clock 29, endpoint 49955258 + 129140163 z. -/
def route25 : Chain :=
  ⟨⟨1869098770, 4831838208⟩, 29, [], 29⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1869098770 4831838208 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 6439 (mod 16384): B = 1899179794 (mod 4831838208), clock 29, endpoint 5639915 + 14348907 z. -/
def route26 : Chain :=
  ⟨⟨1899179794, 4831838208⟩, 29, [], 29⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1899179794 4831838208 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 6507 (mod 16384): B = 1919233810 (mod 4831838208), clock 29, endpoint 51295214 + 129140163 z. -/
def route27 : Chain :=
  ⟨⟨1919233810, 4831838208⟩, 29, [], 29⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1919233810 4831838208 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 6783 (mod 16384): B = 2000629522 (mod 4831838208), clock 29, endpoint 17823557 + 43046721 z. -/
def route28 : Chain :=
  ⟨⟨2000629522, 4831838208⟩, 29, [], 29⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2000629522 4831838208 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 6917 (mod 16384): B = 2040147730 (mod 4831838208), clock 29, endpoint 54526871 + 129140163 z. -/
def route29 : Chain :=
  ⟨⟨2040147730, 4831838208⟩, 29, [], 29⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2040147730 4831838208 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 7044 (mod 16384): B = 2077601554 (mod 4831838208), clock 29, endpoint 55527896 + 129140163 z. -/
def route30 : Chain :=
  ⟨⟨2077601554, 4831838208⟩, 29, [], 29⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2077601554 4831838208 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 7093 (mod 16384): B = 2092052242 (mod 4831838208), clock 29, endpoint 1509681179 + 3486784401 z. -/
def route31 : Chain :=
  ⟨⟨2092052242, 4831838208⟩, 29, [], 29⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2092052242 4831838208 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 7327 (mod 16384): B = 2161061650 (mod 4831838208), clock 29, endpoint 57758528 + 129140163 z. -/
def route32 : Chain :=
  ⟨⟨2161061650, 4831838208⟩, 29, [], 29⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2161061650 4831838208 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 7405 (mod 16384): B = 2184064786 (mod 4831838208), clock 29, endpoint 19457777 + 43046721 z. -/
def route33 : Chain :=
  ⟨⟨2184064786, 4831838208⟩, 29, [], 29⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2184064786 4831838208 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 7567 (mod 16384): B = 2231840530 (mod 4831838208), clock 29, endpoint 59650229 + 129140163 z. -/
def route34 : Chain :=
  ⟨⟨2231840530, 4831838208⟩, 29, [], 29⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2231840530 4831838208 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 7737 (mod 16384): B = 2281975570 (mod 4831838208), clock 29, endpoint 60990185 + 129140163 z. -/
def route35 : Chain :=
  ⟨⟨2281975570, 4831838208⟩, 29, [], 29⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2281975570 4831838208 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 7815 (mod 16384): B = 2304978706 (mod 4831838208), clock 29, endpoint 20534996 + 43046721 z. -/
def route36 : Chain :=
  ⟨⟨2304978706, 4831838208⟩, 29, [], 29⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2304978706 4831838208 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 8239 (mod 16384): B = 2430021394 (mod 4831838208), clock 29, endpoint 21648998 + 43046721 z. -/
def route37 : Chain :=
  ⟨⟨2430021394, 4831838208⟩, 29, [], 29⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2430021394 4831838208 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 8260 (mod 16384): B = 2436214546 (mod 4831838208), clock 29, endpoint 65112518 + 129140163 z. -/
def route38 : Chain :=
  ⟨⟨2436214546, 4831838208⟩, 29, [], 29⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2436214546 4831838208 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 8331 (mod 16384): B = 2457153298 (mod 4831838208), clock 29, endpoint 65672147 + 129140163 z. -/
def route39 : Chain :=
  ⟨⟨2457153298, 4831838208⟩, 29, [], 29⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2457153298 4831838208 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 8381 (mod 16384): B = 2471898898 (mod 4831838208), clock 29, endpoint 22022084 + 43046721 z. -/
def route40 : Chain :=
  ⟨⟨2471898898, 4831838208⟩, 29, [], 29⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2471898898 4831838208 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 8715 (mod 16384): B = 2570399506 (mod 4831838208), clock 29, endpoint 7633208 + 14348907 z. -/
def route41 : Chain :=
  ⟨⟨2570399506, 4831838208⟩, 29, [], 29⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2570399506 4831838208 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 8791 (mod 16384): B = 2592812818 (mod 4831838208), clock 29, endpoint 23099303 + 43046721 z. -/
def route42 : Chain :=
  ⟨⟨2592812818, 4831838208⟩, 29, [], 29⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2592812818 4831838208 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 8804 (mod 16384): B = 2596646674 (mod 4831838208), clock 29, endpoint 208201124 + 387420489 z. -/
def route43 : Chain :=
  ⟨⟨2596646674, 4831838208⟩, 29, [], 29⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2596646674 4831838208 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 8932 (mod 16384): B = 2634395410 (mod 4831838208), clock 29, endpoint 23469761 + 43046721 z. -/
def route44 : Chain :=
  ⟨⟨2634395410, 4831838208⟩, 29, [], 29⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2634395410 4831838208 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 9023 (mod 16384): B = 2661232402 (mod 4831838208), clock 29, endpoint 71126552 + 129140163 z. -/
def route45 : Chain :=
  ⟨⟨2661232402, 4831838208⟩, 29, [], 29⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2661232402 4831838208 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 9045 (mod 16384): B = 2667720466 (mod 4831838208), clock 29, endpoint 23766653 + 43046721 z. -/
def route46 : Chain :=
  ⟨⟨2667720466, 4831838208⟩, 29, [], 29⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2667720466 4831838208 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 9561 (mod 16384): B = 2819895058 (mod 4831838208), clock 29, endpoint 75367118 + 129140163 z. -/
def route47 : Chain :=
  ⟨⟨2819895058, 4831838208⟩, 29, [], 29⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2819895058 4831838208 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 9611 (mod 16384): B = 2834640658 (mod 4831838208), clock 29, endpoint 25253741 + 43046721 z. -/
def route48 : Chain :=
  ⟨⟨2834640658, 4831838208⟩, 29, [], 29⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2834640658 4831838208 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 9719 (mod 16384): B = 2866491154 (mod 4831838208), clock 29, endpoint 8512499 + 14348907 z. -/
def route49 : Chain :=
  ⟨⟨2866491154, 4831838208⟩, 29, [], 29⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2866491154 4831838208 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 9837 (mod 16384): B = 2901290770 (mod 4831838208), clock 29, endpoint 25847525 + 43046721 z. -/
def route50 : Chain :=
  ⟨⟨2901290770, 4831838208⟩, 29, [], 29⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2901290770 4831838208 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 9945 (mod 16384): B = 2933141266 (mod 4831838208), clock 29, endpoint 8710427 + 14348907 z. -/
def route51 : Chain :=
  ⟨⟨2933141266, 4831838208⟩, 29, [], 29⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2933141266 4831838208 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 10091 (mod 16384): B = 2976198418 (mod 4831838208), clock 29, endpoint 26514875 + 43046721 z. -/
def route52 : Chain :=
  ⟨⟨2976198418, 4831838208⟩, 29, [], 29⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2976198418 4831838208 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 10239 (mod 16384): B = 3019845394 (mod 4831838208), clock 29, endpoint 80711174 + 129140163 z. -/
def route53 : Chain :=
  ⟨⟨3019845394, 4831838208⟩, 29, [], 29⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3019845394 4831838208 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 10247 (mod 16384): B = 3022204690 (mod 4831838208), clock 29, endpoint 26924744 + 43046721 z. -/
def route54 : Chain :=
  ⟨⟨3022204690, 4831838208⟩, 29, [], 29⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3022204690 4831838208 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 10460 (mod 16384): B = 3085020946 (mod 4831838208), clock 29, endpoint 27484373 + 43046721 z. -/
def route55 : Chain :=
  ⟨⟨3085020946, 4831838208⟩, 29, [], 29⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3085020946 4831838208 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 10465 (mod 16384): B = 3086495506 (mod 4831838208), clock 29, endpoint 82492526 + 129140163 z. -/
def route56 : Chain :=
  ⟨⟨3086495506, 4831838208⟩, 29, [], 29⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3086495506 4831838208 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 10501 (mod 16384): B = 3097112338 (mod 4831838208), clock 29, endpoint 27592094 + 43046721 z. -/
def route57 : Chain :=
  ⟨⟨3097112338, 4831838208⟩, 29, [], 29⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3097112338 4831838208 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 10783 (mod 16384): B = 3180277522 (mod 4831838208), clock 29, endpoint 254997092 + 387420489 z. -/
def route58 : Chain :=
  ⟨⟨3180277522, 4831838208⟩, 29, [], 29⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3180277522 4831838208 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 10841 (mod 16384): B = 3197382418 (mod 4831838208), clock 29, endpoint 28485398 + 43046721 z. -/
def route59 : Chain :=
  ⟨⟨3197382418, 4831838208⟩, 29, [], 29⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3197382418 4831838208 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 10911 (mod 16384): B = 3218026258 (mod 4831838208), clock 29, endpoint 28669313 + 43046721 z. -/
def route60 : Chain :=
  ⟨⟨3218026258, 4831838208⟩, 29, [], 29⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3218026258 4831838208 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 10917 (mod 16384): B = 3219795730 (mod 4831838208), clock 29, endpoint 774497072 + 1162261467 z. -/
def route61 : Chain :=
  ⟨⟨3219795730, 4831838208⟩, 29, [], 29⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3219795730 4831838208 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 11321 (mod 16384): B = 3338940178 (mod 4831838208), clock 29, endpoint 29746532 + 43046721 z. -/
def route62 : Chain :=
  ⟨⟨3338940178, 4831838208⟩, 29, [], 29⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3338940178 4831838208 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 11477 (mod 16384): B = 3384946450 (mod 4831838208), clock 29, endpoint 30156401 + 43046721 z. -/
def route63 : Chain :=
  ⟨⟨3384946450, 4831838208⟩, 29, [], 29⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3384946450 4831838208 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 11844 (mod 16384): B = 3493179154 (mod 4831838208), clock 29, endpoint 31120643 + 43046721 z. -/
def route64 : Chain :=
  ⟨⟨3493179154, 4831838208⟩, 29, [], 29⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3493179154 4831838208 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 12381 (mod 16384): B = 3651546898 (mod 4831838208), clock 29, endpoint 32531537 + 43046721 z. -/
def route65 : Chain :=
  ⟨⟨3651546898, 4831838208⟩, 29, [], 29⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3651546898 4831838208 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 12925 (mod 16384): B = 3811979026 (mod 4831838208), clock 29, endpoint 101882468 + 129140163 z. -/
def route66 : Chain :=
  ⟨⟨3811979026, 4831838208⟩, 29, [], 29⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3811979026 4831838208 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 13003 (mod 16384): B = 3834982162 (mod 4831838208), clock 29, endpoint 34165757 + 43046721 z. -/
def route67 : Chain :=
  ⟨⟨3834982162, 4831838208⟩, 29, [], 29⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3834982162 4831838208 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 13180 (mod 16384): B = 3887181586 (mod 4831838208), clock 29, endpoint 103892402 + 129140163 z. -/
def route68 : Chain :=
  ⟨⟨3887181586, 4831838208⟩, 29, [], 29⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3887181586 4831838208 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 13285 (mod 16384): B = 3918147346 (mod 4831838208), clock 29, endpoint 314160059 + 387420489 z. -/
def route69 : Chain :=
  ⟨⟨3918147346, 4831838208⟩, 29, [], 29⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3918147346 4831838208 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 13335 (mod 16384): B = 3932892946 (mod 4831838208), clock 29, endpoint 105114125 + 129140163 z. -/
def route70 : Chain :=
  ⟨⟨3932892946, 4831838208⟩, 29, [], 29⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3932892946 4831838208 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 13413 (mod 16384): B = 3955896082 (mod 4831838208), clock 29, endpoint 35242976 + 43046721 z. -/
def route71 : Chain :=
  ⟨⟨3955896082, 4831838208⟩, 29, [], 29⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3955896082 4831838208 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 13564 (mod 16384): B = 4000427794 (mod 4831838208), clock 29, endpoint 11879903 + 14348907 z. -/
def route72 : Chain :=
  ⟨⟨4000427794, 4831838208⟩, 29, [], 29⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4000427794 4831838208 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 13823 (mod 16384): B = 4076810002 (mod 4831838208), clock 29, endpoint 36320195 + 43046721 z. -/
def route73 : Chain :=
  ⟨⟨4076810002, 4831838208⟩, 29, [], 29⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4076810002 4831838208 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 14460 (mod 16384): B = 4264668946 (mod 4831838208), clock 29, endpoint 37993826 + 43046721 z. -/
def route74 : Chain :=
  ⟨⟨4264668946, 4831838208⟩, 29, [], 29⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4264668946 4831838208 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 14465 (mod 16384): B = 4266143506 (mod 4831838208), clock 29, endpoint 9235691705 + 10460353203 z. -/
def route75 : Chain :=
  ⟨⟨4266143506, 4831838208⟩, 29, [], 29⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4266143506 4831838208 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 14621 (mod 16384): B = 4312149778 (mod 4831838208), clock 29, endpoint 115250492 + 129140163 z. -/
def route76 : Chain :=
  ⟨⟨4312149778, 4831838208⟩, 29, [], 29⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4312149778 4831838208 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 15435 (mod 16384): B = 4552208146 (mod 4831838208), clock 29, endpoint 40555505 + 43046721 z. -/
def route77 : Chain :=
  ⟨⟨4552208146, 4831838208⟩, 29, [], 29⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4552208146 4831838208 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 15441 (mod 16384): B = 4553977618 (mod 4831838208), clock 29, endpoint 121713806 + 129140163 z. -/
def route78 : Chain :=
  ⟨⟨4553977618, 4831838208⟩, 29, [], 29⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4553977618 4831838208 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 15477 (mod 16384): B = 4564594450 (mod 4831838208), clock 29, endpoint 40665854 + 43046721 z. -/
def route79 : Chain :=
  ⟨⟨4564594450, 4831838208⟩, 29, [], 29⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4564594450 4831838208 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 15837 (mod 16384): B = 4670762770 (mod 4831838208), clock 29, endpoint 124835114 + 129140163 z. -/
def route80 : Chain :=
  ⟨⟨4670762770, 4831838208⟩, 29, [], 29⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4670762770 4831838208 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 16212 (mod 16384): B = 4781354770 (mod 4831838208), clock 29, endpoint 42596966 + 43046721 z. -/
def route81 : Chain :=
  ⟨⟨4781354770, 4831838208⟩, 29, [], 29⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4781354770 4831838208 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 16381 (mod 16384): B = 4831194898 (mod 4831838208), clock 29, endpoint 387368912 + 387420489 z. -/
def route82 : Chain :=
  ⟨⟨4831194898, 4831838208⟩, 29, [], 29⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4831194898 4831838208 :=
  path (face J) hinv route82 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow9Depth14
