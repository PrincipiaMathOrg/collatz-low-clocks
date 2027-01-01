import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,1) depth 23 A: 1796 of 32315 merged classes

Row (2,1) is `B = 82 + 1152 n` (mali's V J map n-70e7a5cbda).
Depth <= 22 merged classes were formalized separately
(UnifiedMergedRow1Depth22 n-a49c92b707 and earlier batches);
these are the minimal equal-clock merged classes at depth 23,
excluding largest subclasses. Residues n mod 8388608 begin
120, 679, 831, 1406, ...
(full list in summary.json of the generating work directory).
Arms `B` and `9B-1` meet at equal clock 30, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 32315/8388608 of row parameter,
pairwise disjoint, disjoint from depth <= 22 classes and from mali's
largest paid row-1 class `n = 121 (mod 512)` (32 excluded
largest subclasses). Ternary overlap not computed, no
net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow1Depth23A
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 120 (mod 8388608): B = 138322 (mod 9663676416), clock 30, endpoint 5546 + 387420489 z. -/
def route0 : Chain :=
  ⟨⟨138322, 9663676416⟩, 30, [], 30⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138322 9663676416 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 679 (mod 8388608): B = 782290 (mod 9663676416), clock 30, endpoint 94088 + 1162261467 z. -/
def route1 : Chain :=
  ⟨⟨782290, 9663676416⟩, 30, [], 30⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 782290 9663676416 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 831 (mod 8388608): B = 957394 (mod 9663676416), clock 30, endpoint 115148 + 1162261467 z. -/
def route2 : Chain :=
  ⟨⟨957394, 9663676416⟩, 30, [], 30⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 957394 9663676416 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 1406 (mod 8388608): B = 1619794 (mod 9663676416), clock 30, endpoint 21647 + 129140163 z. -/
def route3 : Chain :=
  ⟨⟨1619794, 9663676416⟩, 30, [], 30⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1619794 9663676416 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 1777 (mod 8388608): B = 2047186 (mod 9663676416), clock 30, endpoint 738659 + 3486784401 z. -/
def route4 : Chain :=
  ⟨⟨2047186, 9663676416⟩, 30, [], 30⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2047186 9663676416 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 2199 (mod 8388608): B = 2533330 (mod 9663676416), clock 30, endpoint 304688 + 1162261467 z. -/
def route5 : Chain :=
  ⟨⟨2533330, 9663676416⟩, 30, [], 30⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2533330 9663676416 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 2430 (mod 8388608): B = 2799442 (mod 9663676416), clock 30, endpoint 112232 + 387420489 z. -/
def route6 : Chain :=
  ⟨⟨2799442, 9663676416⟩, 30, [], 30⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2799442 9663676416 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 3286 (mod 8388608): B = 3785554 (mod 9663676416), clock 30, endpoint 455294 + 1162261467 z. -/
def route7 : Chain :=
  ⟨⟨3785554, 9663676416⟩, 30, [], 30⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3785554 9663676416 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 4096 (mod 8388608): B = 4718674 (mod 9663676416), clock 30, endpoint 567521 + 1162261467 z. -/
def route8 : Chain :=
  ⟨⟨4718674, 9663676416⟩, 30, [], 30⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4718674 9663676416 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 4247 (mod 8388608): B = 4892626 (mod 9663676416), clock 30, endpoint 196148 + 387420489 z. -/
def route9 : Chain :=
  ⟨⟨4892626, 9663676416⟩, 30, [], 30⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4892626 9663676416 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 5189 (mod 8388608): B = 5977810 (mod 9663676416), clock 30, endpoint 79886 + 129140163 z. -/
def route10 : Chain :=
  ⟨⟨5977810, 9663676416⟩, 30, [], 30⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5977810 9663676416 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 5774 (mod 8388608): B = 6651730 (mod 9663676416), clock 30, endpoint 266672 + 387420489 z. -/
def route11 : Chain :=
  ⟨⟨6651730, 9663676416⟩, 30, [], 30⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6651730 9663676416 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 6054 (mod 8388608): B = 6974290 (mod 9663676416), clock 30, endpoint 2516420 + 3486784401 z. -/
def route12 : Chain :=
  ⟨⟨6974290, 9663676416⟩, 30, [], 30⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6974290 9663676416 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 6465 (mod 8388608): B = 7447762 (mod 9663676416), clock 30, endpoint 298586 + 387420489 z. -/
def route13 : Chain :=
  ⟨⟨7447762, 9663676416⟩, 30, [], 30⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7447762 9663676416 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 6557 (mod 8388608): B = 7553746 (mod 9663676416), clock 30, endpoint 100946 + 129140163 z. -/
def route14 : Chain :=
  ⟨⟨7553746, 9663676416⟩, 30, [], 30⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7553746 9663676416 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 6558 (mod 8388608): B = 7554898 (mod 9663676416), clock 30, endpoint 2725913 + 3486784401 z. -/
def route15 : Chain :=
  ⟨⟨7554898, 9663676416⟩, 30, [], 30⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7554898 9663676416 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 6679 (mod 8388608): B = 7694290 (mod 9663676416), clock 30, endpoint 308468 + 387420489 z. -/
def route16 : Chain :=
  ⟨⟨7694290, 9663676416⟩, 30, [], 30⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7694290 9663676416 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 6714 (mod 8388608): B = 7734610 (mod 9663676416), clock 30, endpoint 930251 + 1162261467 z. -/
def route17 : Chain :=
  ⟨⟨7734610, 9663676416⟩, 30, [], 30⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7734610 9663676416 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 6799 (mod 8388608): B = 7832530 (mod 9663676416), clock 30, endpoint 104672 + 129140163 z. -/
def route18 : Chain :=
  ⟨⟨7832530, 9663676416⟩, 30, [], 30⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7832530 9663676416 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 7226 (mod 8388608): B = 8324434 (mod 9663676416), clock 30, endpoint 3003569 + 3486784401 z. -/
def route19 : Chain :=
  ⟨⟨8324434, 9663676416⟩, 30, [], 30⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8324434 9663676416 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 7547 (mod 8388608): B = 8694226 (mod 9663676416), clock 30, endpoint 38729 + 43046721 z. -/
def route20 : Chain :=
  ⟨⟨8694226, 9663676416⟩, 30, [], 30⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8694226 9663676416 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 7983 (mod 8388608): B = 9196498 (mod 9663676416), clock 30, endpoint 9954677 + 10460353203 z. -/
def route21 : Chain :=
  ⟨⟨9196498, 9663676416⟩, 30, [], 30⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9196498 9663676416 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 8169 (mod 8388608): B = 9410770 (mod 9663676416), clock 30, endpoint 377282 + 387420489 z. -/
def route22 : Chain :=
  ⟨⟨9410770, 9663676416⟩, 30, [], 30⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9410770 9663676416 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 8549 (mod 8388608): B = 9848530 (mod 9663676416), clock 30, endpoint 394832 + 387420489 z. -/
def route23 : Chain :=
  ⟨⟨9848530, 9663676416⟩, 30, [], 30⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9848530 9663676416 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 8574 (mod 8388608): B = 9877330 (mod 9663676416), clock 30, endpoint 131996 + 129140163 z. -/
def route24 : Chain :=
  ⟨⟨9877330, 9663676416⟩, 30, [], 30⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9877330 9663676416 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 8614 (mod 8388608): B = 9923410 (mod 9663676416), clock 30, endpoint 1193501 + 1162261467 z. -/
def route25 : Chain :=
  ⟨⟨9923410, 9663676416⟩, 30, [], 30⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9923410 9663676416 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 8794 (mod 8388608): B = 10130770 (mod 9663676416), clock 30, endpoint 1218440 + 1162261467 z. -/
def route26 : Chain :=
  ⟨⟨10130770, 9663676416⟩, 30, [], 30⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10130770 9663676416 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 8842 (mod 8388608): B = 10186066 (mod 9663676416), clock 30, endpoint 1225091 + 1162261467 z. -/
def route27 : Chain :=
  ⟨⟨10186066, 9663676416⟩, 30, [], 30⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10186066 9663676416 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 9491 (mod 8388608): B = 10933714 (mod 9663676416), clock 30, endpoint 438338 + 387420489 z. -/
def route28 : Chain :=
  ⟨⟨10933714, 9663676416⟩, 30, [], 30⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10933714 9663676416 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 9719 (mod 8388608): B = 11196370 (mod 9663676416), clock 30, endpoint 448868 + 387420489 z. -/
def route29 : Chain :=
  ⟨⟨11196370, 9663676416⟩, 30, [], 30⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11196370 9663676416 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 9833 (mod 8388608): B = 11327698 (mod 9663676416), clock 30, endpoint 454133 + 387420489 z. -/
def route30 : Chain :=
  ⟨⟨11327698, 9663676416⟩, 30, [], 30⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11327698 9663676416 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 10162 (mod 8388608): B = 11706706 (mod 9663676416), clock 30, endpoint 1407980 + 1162261467 z. -/
def route31 : Chain :=
  ⟨⟨11706706, 9663676416⟩, 30, [], 30⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11706706 9663676416 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 10168 (mod 8388608): B = 11713618 (mod 9663676416), clock 30, endpoint 469604 + 387420489 z. -/
def route32 : Chain :=
  ⟨⟨11713618, 9663676416⟩, 30, [], 30⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11713618 9663676416 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 10432 (mod 8388608): B = 12017746 (mod 9663676416), clock 30, endpoint 4336166 + 3486784401 z. -/
def route33 : Chain :=
  ⟨⟨12017746, 9663676416⟩, 30, [], 30⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12017746 9663676416 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 10458 (mod 8388608): B = 12047698 (mod 9663676416), clock 30, endpoint 13040918 + 10460353203 z. -/
def route34 : Chain :=
  ⟨⟨12047698, 9663676416⟩, 30, [], 30⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12047698 9663676416 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 10585 (mod 8388608): B = 12194002 (mod 9663676416), clock 30, endpoint 1466588 + 1162261467 z. -/
def route35 : Chain :=
  ⟨⟨12194002, 9663676416⟩, 30, [], 30⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12194002 9663676416 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 10851 (mod 8388608): B = 12500434 (mod 9663676416), clock 30, endpoint 1503443 + 1162261467 z. -/
def route36 : Chain :=
  ⟨⟨12500434, 9663676416⟩, 30, [], 30⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12500434 9663676416 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 11417 (mod 8388608): B = 13152466 (mod 9663676416), clock 30, endpoint 175763 + 129140163 z. -/
def route37 : Chain :=
  ⟨⟨13152466, 9663676416⟩, 30, [], 30⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13152466 9663676416 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 11743 (mod 8388608): B = 13528018 (mod 9663676416), clock 30, endpoint 1627031 + 1162261467 z. -/
def route38 : Chain :=
  ⟨⟨13528018, 9663676416⟩, 30, [], 30⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13528018 9663676416 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 11751 (mod 8388608): B = 13537234 (mod 9663676416), clock 30, endpoint 60302 + 43046721 z. -/
def route39 : Chain :=
  ⟨⟨13537234, 9663676416⟩, 30, [], 30⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13537234 9663676416 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 12021 (mod 8388608): B = 13848274 (mod 9663676416), clock 30, endpoint 61688 + 43046721 z. -/
def route40 : Chain :=
  ⟨⟨13848274, 9663676416⟩, 30, [], 30⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13848274 9663676416 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 12145 (mod 8388608): B = 13991122 (mod 9663676416), clock 30, endpoint 1682729 + 1162261467 z. -/
def route41 : Chain :=
  ⟨⟨13991122, 9663676416⟩, 30, [], 30⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13991122 9663676416 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 12201 (mod 8388608): B = 14055634 (mod 9663676416), clock 30, endpoint 1690490 + 1162261467 z. -/
def route42 : Chain :=
  ⟨⟨14055634, 9663676416⟩, 30, [], 30⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14055634 9663676416 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 12709 (mod 8388608): B = 14640850 (mod 9663676416), clock 30, endpoint 195653 + 129140163 z. -/
def route43 : Chain :=
  ⟨⟨14640850, 9663676416⟩, 30, [], 30⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14640850 9663676416 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 13051 (mod 8388608): B = 15034834 (mod 9663676416), clock 30, endpoint 200918 + 129140163 z. -/
def route44 : Chain :=
  ⟨⟨15034834, 9663676416⟩, 30, [], 30⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15034834 9663676416 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 13714 (mod 8388608): B = 15798610 (mod 9663676416), clock 30, endpoint 1900118 + 1162261467 z. -/
def route45 : Chain :=
  ⟨⟨15798610, 9663676416⟩, 30, [], 30⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15798610 9663676416 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 14099 (mod 8388608): B = 16242130 (mod 9663676416), clock 30, endpoint 1953461 + 1162261467 z. -/
def route46 : Chain :=
  ⟨⟨16242130, 9663676416⟩, 30, [], 30⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16242130 9663676416 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 14196 (mod 8388608): B = 16353874 (mod 9663676416), clock 30, endpoint 655634 + 387420489 z. -/
def route47 : Chain :=
  ⟨⟨16353874, 9663676416⟩, 30, [], 30⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16353874 9663676416 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 14697 (mod 8388608): B = 16931026 (mod 9663676416), clock 30, endpoint 2036315 + 1162261467 z. -/
def route48 : Chain :=
  ⟨⟨16931026, 9663676416⟩, 30, [], 30⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16931026 9663676416 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 15306 (mod 8388608): B = 17632594 (mod 9663676416), clock 30, endpoint 706898 + 387420489 z. -/
def route49 : Chain :=
  ⟨⟨17632594, 9663676416⟩, 30, [], 30⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17632594 9663676416 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 15418 (mod 8388608): B = 17761618 (mod 9663676416), clock 30, endpoint 6408632 + 3486784401 z. -/
def route50 : Chain :=
  ⟨⟨17761618, 9663676416⟩, 30, [], 30⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17761618 9663676416 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 15462 (mod 8388608): B = 17812306 (mod 9663676416), clock 30, endpoint 2142308 + 1162261467 z. -/
def route51 : Chain :=
  ⟨⟨17812306, 9663676416⟩, 30, [], 30⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17812306 9663676416 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 15880 (mod 8388608): B = 18293842 (mod 9663676416), clock 30, endpoint 2200223 + 1162261467 z. -/
def route52 : Chain :=
  ⟨⟨18293842, 9663676416⟩, 30, [], 30⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18293842 9663676416 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 16088 (mod 8388608): B = 18533458 (mod 9663676416), clock 30, endpoint 2229041 + 1162261467 z. -/
def route53 : Chain :=
  ⟨⟨18533458, 9663676416⟩, 30, [], 30⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18533458 9663676416 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 16522 (mod 8388608): B = 19033426 (mod 9663676416), clock 30, endpoint 763058 + 387420489 z. -/
def route54 : Chain :=
  ⟨⟨19033426, 9663676416⟩, 30, [], 30⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19033426 9663676416 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 16661 (mod 8388608): B = 19193554 (mod 9663676416), clock 30, endpoint 256493 + 129140163 z. -/
def route55 : Chain :=
  ⟨⟨19193554, 9663676416⟩, 30, [], 30⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19193554 9663676416 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 16674 (mod 8388608): B = 19208530 (mod 9663676416), clock 30, endpoint 770078 + 387420489 z. -/
def route56 : Chain :=
  ⟨⟨19208530, 9663676416⟩, 30, [], 30⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19208530 9663676416 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 16815 (mod 8388608): B = 19370962 (mod 9663676416), clock 30, endpoint 2329769 + 1162261467 z. -/
def route57 : Chain :=
  ⟨⟨19370962, 9663676416⟩, 30, [], 30⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19370962 9663676416 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 17206 (mod 8388608): B = 19821394 (mod 9663676416), clock 30, endpoint 794648 + 387420489 z. -/
def route58 : Chain :=
  ⟨⟨19821394, 9663676416⟩, 30, [], 30⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19821394 9663676416 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 17223 (mod 8388608): B = 19840978 (mod 9663676416), clock 30, endpoint 88382 + 43046721 z. -/
def route59 : Chain :=
  ⟨⟨19840978, 9663676416⟩, 30, [], 30⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19840978 9663676416 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 17259 (mod 8388608): B = 19882450 (mod 9663676416), clock 30, endpoint 265700 + 129140163 z. -/
def route60 : Chain :=
  ⟨⟨19882450, 9663676416⟩, 30, [], 30⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19882450 9663676416 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 17342 (mod 8388608): B = 19978066 (mod 9663676416), clock 30, endpoint 2402786 + 1162261467 z. -/
def route61 : Chain :=
  ⟨⟨19978066, 9663676416⟩, 30, [], 30⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19978066 9663676416 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 17879 (mod 8388608): B = 20596690 (mod 9663676416), clock 30, endpoint 2477189 + 1162261467 z. -/
def route62 : Chain :=
  ⟨⟨20596690, 9663676416⟩, 30, [], 30⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20596690 9663676416 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 19504 (mod 8388608): B = 22468690 (mod 9663676416), clock 30, endpoint 300260 + 129140163 z. -/
def route63 : Chain :=
  ⟨⟨22468690, 9663676416⟩, 30, [], 30⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22468690 9663676416 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 19623 (mod 8388608): B = 22605778 (mod 9663676416), clock 30, endpoint 906275 + 387420489 z. -/
def route64 : Chain :=
  ⟨⟨22605778, 9663676416⟩, 30, [], 30⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22605778 9663676416 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 19688 (mod 8388608): B = 22680658 (mod 9663676416), clock 30, endpoint 2727830 + 1162261467 z. -/
def route65 : Chain :=
  ⟨⟨22680658, 9663676416⟩, 30, [], 30⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22680658 9663676416 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 19754 (mod 8388608): B = 22756690 (mod 9663676416), clock 30, endpoint 2736974 + 1162261467 z. -/
def route66 : Chain :=
  ⟨⟨22756690, 9663676416⟩, 30, [], 30⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22756690 9663676416 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 19858 (mod 8388608): B = 22876498 (mod 9663676416), clock 30, endpoint 24762449 + 10460353203 z. -/
def route67 : Chain :=
  ⟨⟨22876498, 9663676416⟩, 30, [], 30⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22876498 9663676416 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 20210 (mod 8388608): B = 23282002 (mod 9663676416), clock 30, endpoint 2800154 + 1162261467 z. -/
def route68 : Chain :=
  ⟨⟨23282002, 9663676416⟩, 30, [], 30⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23282002 9663676416 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 20406 (mod 8388608): B = 23507794 (mod 9663676416), clock 30, endpoint 942437 + 387420489 z. -/
def route69 : Chain :=
  ⟨⟨23507794, 9663676416⟩, 30, [], 30⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23507794 9663676416 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 20910 (mod 8388608): B = 24088402 (mod 9663676416), clock 30, endpoint 321905 + 129140163 z. -/
def route70 : Chain :=
  ⟨⟨24088402, 9663676416⟩, 30, [], 30⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24088402 9663676416 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 21085 (mod 8388608): B = 24290002 (mod 9663676416), clock 30, endpoint 108200 + 43046721 z. -/
def route71 : Chain :=
  ⟨⟨24290002, 9663676416⟩, 30, [], 30⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24290002 9663676416 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 22687 (mod 8388608): B = 26135506 (mod 9663676416), clock 30, endpoint 3143348 + 1162261467 z. -/
def route72 : Chain :=
  ⟨⟨26135506, 9663676416⟩, 30, [], 30⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26135506 9663676416 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 22846 (mod 8388608): B = 26318674 (mod 9663676416), clock 30, endpoint 9496136 + 3486784401 z. -/
def route73 : Chain :=
  ⟨⟨26318674, 9663676416⟩, 30, [], 30⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26318674 9663676416 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 23511 (mod 8388608): B = 27084754 (mod 9663676416), clock 30, endpoint 3257516 + 1162261467 z. -/
def route74 : Chain :=
  ⟨⟨27084754, 9663676416⟩, 30, [], 30⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27084754 9663676416 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 23583 (mod 8388608): B = 27167698 (mod 9663676416), clock 30, endpoint 1089164 + 387420489 z. -/
def route75 : Chain :=
  ⟨⟨27167698, 9663676416⟩, 30, [], 30⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27167698 9663676416 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 23874 (mod 8388608): B = 27502930 (mod 9663676416), clock 30, endpoint 367535 + 129140163 z. -/
def route76 : Chain :=
  ⟨⟨27502930, 9663676416⟩, 30, [], 30⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27502930 9663676416 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 23967 (mod 8388608): B = 27610066 (mod 9663676416), clock 30, endpoint 3320696 + 1162261467 z. -/
def route77 : Chain :=
  ⟨⟨27610066, 9663676416⟩, 30, [], 30⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27610066 9663676416 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 23988 (mod 8388608): B = 27634258 (mod 9663676416), clock 30, endpoint 369290 + 129140163 z. -/
def route78 : Chain :=
  ⟨⟨27634258, 9663676416⟩, 30, [], 30⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27634258 9663676416 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 24218 (mod 8388608): B = 27899218 (mod 9663676416), clock 30, endpoint 3355472 + 1162261467 z. -/
def route79 : Chain :=
  ⟨⟨27899218, 9663676416⟩, 30, [], 30⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27899218 9663676416 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 24441 (mod 8388608): B = 28156114 (mod 9663676416), clock 30, endpoint 376265 + 129140163 z. -/
def route80 : Chain :=
  ⟨⟨28156114, 9663676416⟩, 30, [], 30⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28156114 9663676416 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 24474 (mod 8388608): B = 28194130 (mod 9663676416), clock 30, endpoint 3390941 + 1162261467 z. -/
def route81 : Chain :=
  ⟨⟨28194130, 9663676416⟩, 30, [], 30⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28194130 9663676416 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 24639 (mod 8388608): B = 28384210 (mod 9663676416), clock 30, endpoint 1137935 + 387420489 z. -/
def route82 : Chain :=
  ⟨⟨28384210, 9663676416⟩, 30, [], 30⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28384210 9663676416 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 24723 (mod 8388608): B = 28480978 (mod 9663676416), clock 30, endpoint 1141814 + 387420489 z. -/
def route83 : Chain :=
  ⟨⟨28480978, 9663676416⟩, 30, [], 30⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28480978 9663676416 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 25012 (mod 8388608): B = 28813906 (mod 9663676416), clock 30, endpoint 10396451 + 3486784401 z. -/
def route84 : Chain :=
  ⟨⟨28813906, 9663676416⟩, 30, [], 30⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28813906 9663676416 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 25183 (mod 8388608): B = 29010898 (mod 9663676416), clock 30, endpoint 3489176 + 1162261467 z. -/
def route85 : Chain :=
  ⟨⟨29010898, 9663676416⟩, 30, [], 30⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29010898 9663676416 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 25559 (mod 8388608): B = 29444050 (mod 9663676416), clock 30, endpoint 1180424 + 387420489 z. -/
def route86 : Chain :=
  ⟨⟨29444050, 9663676416⟩, 30, [], 30⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29444050 9663676416 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 25742 (mod 8388608): B = 29654866 (mod 9663676416), clock 30, endpoint 10699877 + 3486784401 z. -/
def route87 : Chain :=
  ⟨⟨29654866, 9663676416⟩, 30, [], 30⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29654866 9663676416 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 26053 (mod 8388608): B = 30013138 (mod 9663676416), clock 30, endpoint 1203239 + 387420489 z. -/
def route88 : Chain :=
  ⟨⟨30013138, 9663676416⟩, 30, [], 30⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30013138 9663676416 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 26228 (mod 8388608): B = 30214738 (mod 9663676416), clock 30, endpoint 1211321 + 387420489 z. -/
def route89 : Chain :=
  ⟨⟨30214738, 9663676416⟩, 30, [], 30⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30214738 9663676416 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 26422 (mod 8388608): B = 30438226 (mod 9663676416), clock 30, endpoint 3660842 + 1162261467 z. -/
def route90 : Chain :=
  ⟨⟨30438226, 9663676416⟩, 30, [], 30⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30438226 9663676416 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 26456 (mod 8388608): B = 30477394 (mod 9663676416), clock 30, endpoint 1221851 + 387420489 z. -/
def route91 : Chain :=
  ⟨⟨30477394, 9663676416⟩, 30, [], 30⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30477394 9663676416 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 27591 (mod 8388608): B = 31784914 (mod 9663676416), clock 30, endpoint 424757 + 129140163 z. -/
def route92 : Chain :=
  ⟨⟨31784914, 9663676416⟩, 30, [], 30⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31784914 9663676416 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 27955 (mod 8388608): B = 32204242 (mod 9663676416), clock 30, endpoint 3873242 + 1162261467 z. -/
def route93 : Chain :=
  ⟨⟨32204242, 9663676416⟩, 30, [], 30⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32204242 9663676416 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 27961 (mod 8388608): B = 32211154 (mod 9663676416), clock 30, endpoint 430454 + 129140163 z. -/
def route94 : Chain :=
  ⟨⟨32211154, 9663676416⟩, 30, [], 30⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32211154 9663676416 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 28199 (mod 8388608): B = 32485330 (mod 9663676416), clock 30, endpoint 434117 + 129140163 z. -/
def route95 : Chain :=
  ⟨⟨32485330, 9663676416⟩, 30, [], 30⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32485330 9663676416 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 28427 (mod 8388608): B = 32747986 (mod 9663676416), clock 30, endpoint 437627 + 129140163 z. -/
def route96 : Chain :=
  ⟨⟨32747986, 9663676416⟩, 30, [], 30⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32747986 9663676416 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 28883 (mod 8388608): B = 33273298 (mod 9663676416), clock 30, endpoint 444647 + 129140163 z. -/
def route97 : Chain :=
  ⟨⟨33273298, 9663676416⟩, 30, [], 30⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33273298 9663676416 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 29299 (mod 8388608): B = 33752530 (mod 9663676416), clock 30, endpoint 12178370 + 3486784401 z. -/
def route98 : Chain :=
  ⟨⟨33752530, 9663676416⟩, 30, [], 30⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33752530 9663676416 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 29648 (mod 8388608): B = 34154578 (mod 9663676416), clock 30, endpoint 1369271 + 387420489 z. -/
def route99 : Chain :=
  ⟨⟨34154578, 9663676416⟩, 30, [], 30⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34154578 9663676416 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 29861 (mod 8388608): B = 34399954 (mod 9663676416), clock 30, endpoint 1379108 + 387420489 z. -/
def route100 : Chain :=
  ⟨⟨34399954, 9663676416⟩, 30, [], 30⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34399954 9663676416 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 29909 (mod 8388608): B = 34455250 (mod 9663676416), clock 30, endpoint 460442 + 129140163 z. -/
def route101 : Chain :=
  ⟨⟨34455250, 9663676416⟩, 30, [], 30⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34455250 9663676416 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 30035 (mod 8388608): B = 34600402 (mod 9663676416), clock 30, endpoint 1387145 + 387420489 z. -/
def route102 : Chain :=
  ⟨⟨34600402, 9663676416⟩, 30, [], 30⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34600402 9663676416 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 30099 (mod 8388608): B = 34674130 (mod 9663676416), clock 30, endpoint 463367 + 129140163 z. -/
def route103 : Chain :=
  ⟨⟨34674130, 9663676416⟩, 30, [], 30⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34674130 9663676416 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 30218 (mod 8388608): B = 34811218 (mod 9663676416), clock 30, endpoint 1395596 + 387420489 z. -/
def route104 : Chain :=
  ⟨⟨34811218, 9663676416⟩, 30, [], 30⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34811218 9663676416 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 30377 (mod 8388608): B = 34994386 (mod 9663676416), clock 30, endpoint 1402940 + 387420489 z. -/
def route105 : Chain :=
  ⟨⟨34994386, 9663676416⟩, 30, [], 30⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34994386 9663676416 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 30659 (mod 8388608): B = 35319250 (mod 9663676416), clock 30, endpoint 1415963 + 387420489 z. -/
def route106 : Chain :=
  ⟨⟨35319250, 9663676416⟩, 30, [], 30⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35319250 9663676416 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 30726 (mod 8388608): B = 35396434 (mod 9663676416), clock 30, endpoint 1419059 + 387420489 z. -/
def route107 : Chain :=
  ⟨⟨35396434, 9663676416⟩, 30, [], 30⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35396434 9663676416 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 30866 (mod 8388608): B = 35557714 (mod 9663676416), clock 30, endpoint 4276568 + 1162261467 z. -/
def route108 : Chain :=
  ⟨⟨35557714, 9663676416⟩, 30, [], 30⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35557714 9663676416 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 31062 (mod 8388608): B = 35783506 (mod 9663676416), clock 30, endpoint 1434575 + 387420489 z. -/
def route109 : Chain :=
  ⟨⟨35783506, 9663676416⟩, 30, [], 30⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35783506 9663676416 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 31700 (mod 8388608): B = 36518482 (mod 9663676416), clock 30, endpoint 1464041 + 387420489 z. -/
def route110 : Chain :=
  ⟨⟨36518482, 9663676416⟩, 30, [], 30⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36518482 9663676416 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 31885 (mod 8388608): B = 36731602 (mod 9663676416), clock 30, endpoint 490862 + 129140163 z. -/
def route111 : Chain :=
  ⟨⟨36731602, 9663676416⟩, 30, [], 30⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36731602 9663676416 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 31966 (mod 8388608): B = 36824914 (mod 9663676416), clock 30, endpoint 1476326 + 387420489 z. -/
def route112 : Chain :=
  ⟨⟨36824914, 9663676416⟩, 30, [], 30⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36824914 9663676416 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 31973 (mod 8388608): B = 36832978 (mod 9663676416), clock 30, endpoint 1476650 + 387420489 z. -/
def route113 : Chain :=
  ⟨⟨36832978, 9663676416⟩, 30, [], 30⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36832978 9663676416 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 32054 (mod 8388608): B = 36926290 (mod 9663676416), clock 30, endpoint 4441169 + 1162261467 z. -/
def route114 : Chain :=
  ⟨⟨36926290, 9663676416⟩, 30, [], 30⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36926290 9663676416 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 32415 (mod 8388608): B = 37342162 (mod 9663676416), clock 30, endpoint 13473560 + 3486784401 z. -/
def route115 : Chain :=
  ⟨⟨37342162, 9663676416⟩, 30, [], 30⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37342162 9663676416 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 32429 (mod 8388608): B = 37358290 (mod 9663676416), clock 30, endpoint 1497710 + 387420489 z. -/
def route116 : Chain :=
  ⟨⟨37358290, 9663676416⟩, 30, [], 30⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37358290 9663676416 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 32478 (mod 8388608): B = 37414738 (mod 9663676416), clock 30, endpoint 166664 + 43046721 z. -/
def route117 : Chain :=
  ⟨⟨37414738, 9663676416⟩, 30, [], 30⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37414738 9663676416 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 33391 (mod 8388608): B = 38466514 (mod 9663676416), clock 30, endpoint 4626416 + 1162261467 z. -/
def route118 : Chain :=
  ⟨⟨38466514, 9663676416⟩, 30, [], 30⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38466514 9663676416 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 33418 (mod 8388608): B = 38497618 (mod 9663676416), clock 30, endpoint 1543385 + 387420489 z. -/
def route119 : Chain :=
  ⟨⟨38497618, 9663676416⟩, 30, [], 30⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38497618 9663676416 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 33710 (mod 8388608): B = 38834002 (mod 9663676416), clock 30, endpoint 14011832 + 3486784401 z. -/
def route120 : Chain :=
  ⟨⟨38834002, 9663676416⟩, 30, [], 30⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38834002 9663676416 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 33783 (mod 8388608): B = 38918098 (mod 9663676416), clock 30, endpoint 14042180 + 3486784401 z. -/
def route121 : Chain :=
  ⟨⟨38918098, 9663676416⟩, 30, [], 30⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38918098 9663676416 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 33939 (mod 8388608): B = 39097810 (mod 9663676416), clock 30, endpoint 4702340 + 1162261467 z. -/
def route122 : Chain :=
  ⟨⟨39097810, 9663676416⟩, 30, [], 30⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39097810 9663676416 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 33950 (mod 8388608): B = 39110482 (mod 9663676416), clock 30, endpoint 1567955 + 387420489 z. -/
def route123 : Chain :=
  ⟨⟨39110482, 9663676416⟩, 30, [], 30⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39110482 9663676416 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 35847 (mod 8388608): B = 41295826 (mod 9663676416), clock 30, endpoint 44700275 + 10460353203 z. -/
def route124 : Chain :=
  ⟨⟨41295826, 9663676416⟩, 30, [], 30⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41295826 9663676416 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 36042 (mod 8388608): B = 41520466 (mod 9663676416), clock 30, endpoint 4993715 + 1162261467 z. -/
def route125 : Chain :=
  ⟨⟨41520466, 9663676416⟩, 30, [], 30⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41520466 9663676416 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 36455 (mod 8388608): B = 41996242 (mod 9663676416), clock 30, endpoint 45458435 + 10460353203 z. -/
def route126 : Chain :=
  ⟨⟨41996242, 9663676416⟩, 30, [], 30⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41996242 9663676416 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 36982 (mod 8388608): B = 42603346 (mod 9663676416), clock 30, endpoint 1707986 + 387420489 z. -/
def route127 : Chain :=
  ⟨⟨42603346, 9663676416⟩, 30, [], 30⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42603346 9663676416 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 37264 (mod 8388608): B = 42928210 (mod 9663676416), clock 30, endpoint 1721009 + 387420489 z. -/
def route128 : Chain :=
  ⟨⟨42928210, 9663676416⟩, 30, [], 30⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42928210 9663676416 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 37844 (mod 8388608): B = 43596370 (mod 9663676416), clock 30, endpoint 582599 + 129140163 z. -/
def route129 : Chain :=
  ⟨⟨43596370, 9663676416⟩, 30, [], 30⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43596370 9663676416 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 38343 (mod 8388608): B = 44171218 (mod 9663676416), clock 30, endpoint 1770842 + 387420489 z. -/
def route130 : Chain :=
  ⟨⟨44171218, 9663676416⟩, 30, [], 30⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44171218 9663676416 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 39768 (mod 8388608): B = 45812818 (mod 9663676416), clock 30, endpoint 5509964 + 1162261467 z. -/
def route131 : Chain :=
  ⟨⟨45812818, 9663676416⟩, 30, [], 30⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45812818 9663676416 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 39936 (mod 8388608): B = 46006354 (mod 9663676416), clock 30, endpoint 5533238 + 1162261467 z. -/
def route132 : Chain :=
  ⟨⟨46006354, 9663676416⟩, 30, [], 30⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46006354 9663676416 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 40259 (mod 8388608): B = 46378450 (mod 9663676416), clock 30, endpoint 16733972 + 3486784401 z. -/
def route133 : Chain :=
  ⟨⟨46378450, 9663676416⟩, 30, [], 30⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46378450 9663676416 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 40357 (mod 8388608): B = 46491346 (mod 9663676416), clock 30, endpoint 1863857 + 387420489 z. -/
def route134 : Chain :=
  ⟨⟨46491346, 9663676416⟩, 30, [], 30⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46491346 9663676416 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 40962 (mod 8388608): B = 47188306 (mod 9663676416), clock 30, endpoint 5675393 + 1162261467 z. -/
def route135 : Chain :=
  ⟨⟨47188306, 9663676416⟩, 30, [], 30⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47188306 9663676416 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 41011 (mod 8388608): B = 47244754 (mod 9663676416), clock 30, endpoint 1894061 + 387420489 z. -/
def route136 : Chain :=
  ⟨⟨47244754, 9663676416⟩, 30, [], 30⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47244754 9663676416 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 41076 (mod 8388608): B = 47319634 (mod 9663676416), clock 30, endpoint 5691188 + 1162261467 z. -/
def route137 : Chain :=
  ⟨⟨47319634, 9663676416⟩, 30, [], 30⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47319634 9663676416 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 41157 (mod 8388608): B = 47412946 (mod 9663676416), clock 30, endpoint 633602 + 129140163 z. -/
def route138 : Chain :=
  ⟨⟨47412946, 9663676416⟩, 30, [], 30⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47412946 9663676416 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 41363 (mod 8388608): B = 47650258 (mod 9663676416), clock 30, endpoint 212258 + 43046721 z. -/
def route139 : Chain :=
  ⟨⟨47650258, 9663676416⟩, 30, [], 30⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47650258 9663676416 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 41429 (mod 8388608): B = 47726290 (mod 9663676416), clock 30, endpoint 1913366 + 387420489 z. -/
def route140 : Chain :=
  ⟨⟨47726290, 9663676416⟩, 30, [], 30⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47726290 9663676416 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 41451 (mod 8388608): B = 47751634 (mod 9663676416), clock 30, endpoint 5743145 + 1162261467 z. -/
def route141 : Chain :=
  ⟨⟨47751634, 9663676416⟩, 30, [], 30⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47751634 9663676416 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 41517 (mod 8388608): B = 47827666 (mod 9663676416), clock 30, endpoint 213050 + 43046721 z. -/
def route142 : Chain :=
  ⟨⟨47827666, 9663676416⟩, 30, [], 30⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47827666 9663676416 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 41541 (mod 8388608): B = 47855314 (mod 9663676416), clock 30, endpoint 639515 + 129140163 z. -/
def route143 : Chain :=
  ⟨⟨47855314, 9663676416⟩, 30, [], 30⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47855314 9663676416 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 41794 (mod 8388608): B = 48146770 (mod 9663676416), clock 30, endpoint 1930223 + 387420489 z. -/
def route144 : Chain :=
  ⟨⟨48146770, 9663676416⟩, 30, [], 30⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48146770 9663676416 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 41848 (mod 8388608): B = 48208978 (mod 9663676416), clock 30, endpoint 644240 + 129140163 z. -/
def route145 : Chain :=
  ⟨⟨48208978, 9663676416⟩, 30, [], 30⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48208978 9663676416 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 41902 (mod 8388608): B = 48271186 (mod 9663676416), clock 30, endpoint 5805632 + 1162261467 z. -/
def route146 : Chain :=
  ⟨⟨48271186, 9663676416⟩, 30, [], 30⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48271186 9663676416 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 42022 (mod 8388608): B = 48409426 (mod 9663676416), clock 30, endpoint 1940753 + 387420489 z. -/
def route147 : Chain :=
  ⟨⟨48409426, 9663676416⟩, 30, [], 30⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48409426 9663676416 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 42587 (mod 8388608): B = 49060306 (mod 9663676416), clock 30, endpoint 655616 + 129140163 z. -/
def route148 : Chain :=
  ⟨⟨49060306, 9663676416⟩, 30, [], 30⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49060306 9663676416 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 42693 (mod 8388608): B = 49182418 (mod 9663676416), clock 30, endpoint 73028 + 14348907 z. -/
def route149 : Chain :=
  ⟨⟨49182418, 9663676416⟩, 30, [], 30⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49182418 9663676416 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 42739 (mod 8388608): B = 49235410 (mod 9663676416), clock 30, endpoint 657956 + 129140163 z. -/
def route150 : Chain :=
  ⟨⟨49235410, 9663676416⟩, 30, [], 30⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49235410 9663676416 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 42759 (mod 8388608): B = 49258450 (mod 9663676416), clock 30, endpoint 1974791 + 387420489 z. -/
def route151 : Chain :=
  ⟨⟨49258450, 9663676416⟩, 30, [], 30⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49258450 9663676416 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 43379 (mod 8388608): B = 49972690 (mod 9663676416), clock 30, endpoint 6010274 + 1162261467 z. -/
def route152 : Chain :=
  ⟨⟨49972690, 9663676416⟩, 30, [], 30⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49972690 9663676416 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 43437 (mod 8388608): B = 50039506 (mod 9663676416), clock 30, endpoint 668702 + 129140163 z. -/
def route153 : Chain :=
  ⟨⟨50039506, 9663676416⟩, 30, [], 30⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50039506 9663676416 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 43478 (mod 8388608): B = 50086738 (mod 9663676416), clock 30, endpoint 54215912 + 10460353203 z. -/
def route154 : Chain :=
  ⟨⟨50086738, 9663676416⟩, 30, [], 30⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50086738 9663676416 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 44097 (mod 8388608): B = 50799826 (mod 9663676416), clock 30, endpoint 2036585 + 387420489 z. -/
def route155 : Chain :=
  ⟨⟨50799826, 9663676416⟩, 30, [], 30⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50799826 9663676416 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 44373 (mod 8388608): B = 51117778 (mod 9663676416), clock 30, endpoint 683111 + 129140163 z. -/
def route156 : Chain :=
  ⟨⟨51117778, 9663676416⟩, 30, [], 30⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51117778 9663676416 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 45399 (mod 8388608): B = 52299730 (mod 9663676416), clock 30, endpoint 698906 + 129140163 z. -/
def route157 : Chain :=
  ⟨⟨52299730, 9663676416⟩, 30, [], 30⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52299730 9663676416 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 45411 (mod 8388608): B = 52313554 (mod 9663676416), clock 30, endpoint 2097272 + 387420489 z. -/
def route158 : Chain :=
  ⟨⟨52313554, 9663676416⟩, 30, [], 30⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52313554 9663676416 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 45976 (mod 8388608): B = 52964434 (mod 9663676416), clock 30, endpoint 6370094 + 1162261467 z. -/
def route159 : Chain :=
  ⟨⟨52964434, 9663676416⟩, 30, [], 30⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52964434 9663676416 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 46083 (mod 8388608): B = 53087698 (mod 9663676416), clock 30, endpoint 709436 + 129140163 z. -/
def route160 : Chain :=
  ⟨⟨53087698, 9663676416⟩, 30, [], 30⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53087698 9663676416 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 46767 (mod 8388608): B = 53875666 (mod 9663676416), clock 30, endpoint 719966 + 129140163 z. -/
def route161 : Chain :=
  ⟨⟨53875666, 9663676416⟩, 30, [], 30⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53875666 9663676416 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 46893 (mod 8388608): B = 54020818 (mod 9663676416), clock 30, endpoint 2165717 + 387420489 z. -/
def route162 : Chain :=
  ⟨⟨54020818, 9663676416⟩, 30, [], 30⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54020818 9663676416 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 46900 (mod 8388608): B = 54028882 (mod 9663676416), clock 30, endpoint 2166041 + 387420489 z. -/
def route163 : Chain :=
  ⟨⟨54028882, 9663676416⟩, 30, [], 30⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54028882 9663676416 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 47183 (mod 8388608): B = 54354898 (mod 9663676416), clock 30, endpoint 19611983 + 3486784401 z. -/
def route164 : Chain :=
  ⟨⟨54354898, 9663676416⟩, 30, [], 30⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54354898 9663676416 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 47284 (mod 8388608): B = 54471250 (mod 9663676416), clock 30, endpoint 242642 + 43046721 z. -/
def route165 : Chain :=
  ⟨⟨54471250, 9663676416⟩, 30, [], 30⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54471250 9663676416 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 47350 (mod 8388608): B = 54547282 (mod 9663676416), clock 30, endpoint 2186822 + 387420489 z. -/
def route166 : Chain :=
  ⟨⟨54547282, 9663676416⟩, 30, [], 30⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54547282 9663676416 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 47449 (mod 8388608): B = 54661330 (mod 9663676416), clock 30, endpoint 19722548 + 3486784401 z. -/
def route167 : Chain :=
  ⟨⟨54661330, 9663676416⟩, 30, [], 30⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54661330 9663676416 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 47692 (mod 8388608): B = 54941266 (mod 9663676416), clock 30, endpoint 2202617 + 387420489 z. -/
def route168 : Chain :=
  ⟨⟨54941266, 9663676416⟩, 30, [], 30⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54941266 9663676416 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 47752 (mod 8388608): B = 55010386 (mod 9663676416), clock 30, endpoint 6616163 + 1162261467 z. -/
def route169 : Chain :=
  ⟨⟨55010386, 9663676416⟩, 30, [], 30⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55010386 9663676416 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 47855 (mod 8388608): B = 55129042 (mod 9663676416), clock 30, endpoint 6630437 + 1162261467 z. -/
def route170 : Chain :=
  ⟨⟨55129042, 9663676416⟩, 30, [], 30⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55129042 9663676416 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 47919 (mod 8388608): B = 55202770 (mod 9663676416), clock 30, endpoint 2213102 + 387420489 z. -/
def route171 : Chain :=
  ⟨⟨55202770, 9663676416⟩, 30, [], 30⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55202770 9663676416 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 47958 (mod 8388608): B = 55247698 (mod 9663676416), clock 30, endpoint 2214902 + 387420489 z. -/
def route172 : Chain :=
  ⟨⟨55247698, 9663676416⟩, 30, [], 30⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55247698 9663676416 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 48446 (mod 8388608): B = 55809874 (mod 9663676416), clock 30, endpoint 745814 + 129140163 z. -/
def route173 : Chain :=
  ⟨⟨55809874, 9663676416⟩, 30, [], 30⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55809874 9663676416 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 48591 (mod 8388608): B = 55976914 (mod 9663676416), clock 30, endpoint 748046 + 129140163 z. -/
def route174 : Chain :=
  ⟨⟨55976914, 9663676416⟩, 30, [], 30⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55976914 9663676416 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 49470 (mod 8388608): B = 56989522 (mod 9663676416), clock 30, endpoint 2284733 + 387420489 z. -/
def route175 : Chain :=
  ⟨⟨56989522, 9663676416⟩, 30, [], 30⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56989522 9663676416 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 49571 (mod 8388608): B = 57105874 (mod 9663676416), clock 30, endpoint 254378 + 43046721 z. -/
def route176 : Chain :=
  ⟨⟨57105874, 9663676416⟩, 30, [], 30⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57105874 9663676416 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 49927 (mod 8388608): B = 57515986 (mod 9663676416), clock 30, endpoint 20752544 + 3486784401 z. -/
def route177 : Chain :=
  ⟨⟨57515986, 9663676416⟩, 30, [], 30⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57515986 9663676416 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 50535 (mod 8388608): B = 58216402 (mod 9663676416), clock 30, endpoint 21005264 + 3486784401 z. -/
def route178 : Chain :=
  ⟨⟨58216402, 9663676416⟩, 30, [], 30⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58216402 9663676416 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 50698 (mod 8388608): B = 58404178 (mod 9663676416), clock 30, endpoint 7024340 + 1162261467 z. -/
def route179 : Chain :=
  ⟨⟨58404178, 9663676416⟩, 30, [], 30⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58404178 9663676416 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 50835 (mod 8388608): B = 58562002 (mod 9663676416), clock 30, endpoint 7043321 + 1162261467 z. -/
def route180 : Chain :=
  ⟨⟨58562002, 9663676416⟩, 30, [], 30⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58562002 9663676416 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 50939 (mod 8388608): B = 58681810 (mod 9663676416), clock 30, endpoint 261398 + 43046721 z. -/
def route181 : Chain :=
  ⟨⟨58681810, 9663676416⟩, 30, [], 30⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58681810 9663676416 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 51526 (mod 8388608): B = 59358034 (mod 9663676416), clock 30, endpoint 7139060 + 1162261467 z. -/
def route182 : Chain :=
  ⟨⟨59358034, 9663676416⟩, 30, [], 30⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59358034 9663676416 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 51624 (mod 8388608): B = 59470930 (mod 9663676416), clock 30, endpoint 794738 + 129140163 z. -/
def route183 : Chain :=
  ⟨⟨59470930, 9663676416⟩, 30, [], 30⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59470930 9663676416 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 52990 (mod 8388608): B = 61044562 (mod 9663676416), clock 30, endpoint 22025702 + 3486784401 z. -/
def route184 : Chain :=
  ⟨⟨61044562, 9663676416⟩, 30, [], 30⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61044562 9663676416 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 53460 (mod 8388608): B = 61586002 (mod 9663676416), clock 30, endpoint 7407020 + 1162261467 z. -/
def route185 : Chain :=
  ⟨⟨61586002, 9663676416⟩, 30, [], 30⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61586002 9663676416 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 54126 (mod 8388608): B = 62353234 (mod 9663676416), clock 30, endpoint 22497887 + 3486784401 z. -/
def route186 : Chain :=
  ⟨⟨62353234, 9663676416⟩, 30, [], 30⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62353234 9663676416 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 54666 (mod 8388608): B = 62975314 (mod 9663676416), clock 30, endpoint 7574114 + 1162261467 z. -/
def route187 : Chain :=
  ⟨⟨62975314, 9663676416⟩, 30, [], 30⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62975314 9663676416 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 54738 (mod 8388608): B = 63058258 (mod 9663676416), clock 30, endpoint 22752272 + 3486784401 z. -/
def route188 : Chain :=
  ⟨⟨63058258, 9663676416⟩, 30, [], 30⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63058258 9663676416 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 55029 (mod 8388608): B = 63393490 (mod 9663676416), clock 30, endpoint 282386 + 43046721 z. -/
def route189 : Chain :=
  ⟨⟨63393490, 9663676416⟩, 30, [], 30⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63393490 9663676416 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 55361 (mod 8388608): B = 63775954 (mod 9663676416), clock 30, endpoint 2556803 + 387420489 z. -/
def route190 : Chain :=
  ⟨⟨63775954, 9663676416⟩, 30, [], 30⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63775954 9663676416 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 55419 (mod 8388608): B = 63842770 (mod 9663676416), clock 30, endpoint 2559482 + 387420489 z. -/
def route191 : Chain :=
  ⟨⟨63842770, 9663676416⟩, 30, [], 30⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63842770 9663676416 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 55501 (mod 8388608): B = 63937234 (mod 9663676416), clock 30, endpoint 7689806 + 1162261467 z. -/
def route192 : Chain :=
  ⟨⟨63937234, 9663676416⟩, 30, [], 30⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63937234 9663676416 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 55665 (mod 8388608): B = 64126162 (mod 9663676416), clock 30, endpoint 2570843 + 387420489 z. -/
def route193 : Chain :=
  ⟨⟨64126162, 9663676416⟩, 30, [], 30⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64126162 9663676416 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 55735 (mod 8388608): B = 64206802 (mod 9663676416), clock 30, endpoint 7722227 + 1162261467 z. -/
def route194 : Chain :=
  ⟨⟨64206802, 9663676416⟩, 30, [], 30⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64206802 9663676416 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 56011 (mod 8388608): B = 64524754 (mod 9663676416), clock 30, endpoint 7760468 + 1162261467 z. -/
def route195 : Chain :=
  ⟨⟨64524754, 9663676416⟩, 30, [], 30⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64524754 9663676416 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 56099 (mod 8388608): B = 64626130 (mod 9663676416), clock 30, endpoint 7772660 + 1162261467 z. -/
def route196 : Chain :=
  ⟨⟨64626130, 9663676416⟩, 30, [], 30⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64626130 9663676416 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 56376 (mod 8388608): B = 64945234 (mod 9663676416), clock 30, endpoint 7811039 + 1162261467 z. -/
def route197 : Chain :=
  ⟨⟨64945234, 9663676416⟩, 30, [], 30⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64945234 9663676416 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 56719 (mod 8388608): B = 65340370 (mod 9663676416), clock 30, endpoint 2619521 + 387420489 z. -/
def route198 : Chain :=
  ⟨⟨65340370, 9663676416⟩, 30, [], 30⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65340370 9663676416 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 56767 (mod 8388608): B = 65395666 (mod 9663676416), clock 30, endpoint 2621738 + 387420489 z. -/
def route199 : Chain :=
  ⟨⟨65395666, 9663676416⟩, 30, [], 30⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65395666 9663676416 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 56911 (mod 8388608): B = 65561554 (mod 9663676416), clock 30, endpoint 2628389 + 387420489 z. -/
def route200 : Chain :=
  ⟨⟨65561554, 9663676416⟩, 30, [], 30⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65561554 9663676416 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 56939 (mod 8388608): B = 65593810 (mod 9663676416), clock 30, endpoint 2629685 + 387420489 z. -/
def route201 : Chain :=
  ⟨⟨65593810, 9663676416⟩, 30, [], 30⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65593810 9663676416 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 56989 (mod 8388608): B = 65651410 (mod 9663676416), clock 30, endpoint 877331 + 129140163 z. -/
def route202 : Chain :=
  ⟨⟨65651410, 9663676416⟩, 30, [], 30⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65651410 9663676416 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 57250 (mod 8388608): B = 65952082 (mod 9663676416), clock 30, endpoint 7932134 + 1162261467 z. -/
def route203 : Chain :=
  ⟨⟨65952082, 9663676416⟩, 30, [], 30⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65952082 9663676416 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 57330 (mod 8388608): B = 66044242 (mod 9663676416), clock 30, endpoint 23829653 + 3486784401 z. -/
def route204 : Chain :=
  ⟨⟨66044242, 9663676416⟩, 30, [], 30⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66044242 9663676416 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 57360 (mod 8388608): B = 66078802 (mod 9663676416), clock 30, endpoint 2649125 + 387420489 z. -/
def route205 : Chain :=
  ⟨⟨66078802, 9663676416⟩, 30, [], 30⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66078802 9663676416 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 57557 (mod 8388608): B = 66305746 (mod 9663676416), clock 30, endpoint 2658224 + 387420489 z. -/
def route206 : Chain :=
  ⟨⟨66305746, 9663676416⟩, 30, [], 30⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66305746 9663676416 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 57588 (mod 8388608): B = 66341458 (mod 9663676416), clock 30, endpoint 2659655 + 387420489 z. -/
def route207 : Chain :=
  ⟨⟨66341458, 9663676416⟩, 30, [], 30⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66341458 9663676416 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 57778 (mod 8388608): B = 66560338 (mod 9663676416), clock 30, endpoint 2668430 + 387420489 z. -/
def route208 : Chain :=
  ⟨⟨66560338, 9663676416⟩, 30, [], 30⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66560338 9663676416 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 57907 (mod 8388608): B = 66708946 (mod 9663676416), clock 30, endpoint 2674388 + 387420489 z. -/
def route209 : Chain :=
  ⟨⟨66708946, 9663676416⟩, 30, [], 30⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66708946 9663676416 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 58120 (mod 8388608): B = 66954322 (mod 9663676416), clock 30, endpoint 2684225 + 387420489 z. -/
def route210 : Chain :=
  ⟨⟨66954322, 9663676416⟩, 30, [], 30⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66954322 9663676416 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 58218 (mod 8388608): B = 67067218 (mod 9663676416), clock 30, endpoint 8066252 + 1162261467 z. -/
def route211 : Chain :=
  ⟨⟨67067218, 9663676416⟩, 30, [], 30⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67067218 9663676416 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 58929 (mod 8388608): B = 67886290 (mod 9663676416), clock 30, endpoint 8164763 + 1162261467 z. -/
def route212 : Chain :=
  ⟨⟨67886290, 9663676416⟩, 30, [], 30⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67886290 9663676416 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 59032 (mod 8388608): B = 68004946 (mod 9663676416), clock 30, endpoint 2726345 + 387420489 z. -/
def route213 : Chain :=
  ⟨⟨68004946, 9663676416⟩, 30, [], 30⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68004946 9663676416 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 59635 (mod 8388608): B = 68699602 (mod 9663676416), clock 30, endpoint 918065 + 129140163 z. -/
def route214 : Chain :=
  ⟨⟨68699602, 9663676416⟩, 30, [], 30⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68699602 9663676416 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 59830 (mod 8388608): B = 68924242 (mod 9663676416), clock 30, endpoint 2763200 + 387420489 z. -/
def route215 : Chain :=
  ⟨⟨68924242, 9663676416⟩, 30, [], 30⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68924242 9663676416 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 59999 (mod 8388608): B = 69118930 (mod 9663676416), clock 30, endpoint 8313014 + 1162261467 z. -/
def route216 : Chain :=
  ⟨⟨69118930, 9663676416⟩, 30, [], 30⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69118930 9663676416 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 60735 (mod 8388608): B = 69966802 (mod 9663676416), clock 30, endpoint 25244966 + 3486784401 z. -/
def route217 : Chain :=
  ⟨⟨69966802, 9663676416⟩, 30, [], 30⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69966802 9663676416 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 61079 (mod 8388608): B = 70363090 (mod 9663676416), clock 30, endpoint 940295 + 129140163 z. -/
def route218 : Chain :=
  ⟨⟨70363090, 9663676416⟩, 30, [], 30⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70363090 9663676416 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 61191 (mod 8388608): B = 70492114 (mod 9663676416), clock 30, endpoint 25434506 + 3486784401 z. -/
def route219 : Chain :=
  ⟨⟨70492114, 9663676416⟩, 30, [], 30⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70492114 9663676416 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 61221 (mod 8388608): B = 70526674 (mod 9663676416), clock 30, endpoint 2827442 + 387420489 z. -/
def route220 : Chain :=
  ⟨⟨70526674, 9663676416⟩, 30, [], 30⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70526674 9663676416 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 61231 (mod 8388608): B = 70538194 (mod 9663676416), clock 30, endpoint 942635 + 129140163 z. -/
def route221 : Chain :=
  ⟨⟨70538194, 9663676416⟩, 30, [], 30⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70538194 9663676416 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 61447 (mod 8388608): B = 70787026 (mod 9663676416), clock 30, endpoint 25540913 + 3486784401 z. -/
def route222 : Chain :=
  ⟨⟨70787026, 9663676416⟩, 30, [], 30⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70787026 9663676416 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 62286 (mod 8388608): B = 71753554 (mod 9663676416), clock 30, endpoint 8629883 + 1162261467 z. -/
def route223 : Chain :=
  ⟨⟨71753554, 9663676416⟩, 30, [], 30⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71753554 9663676416 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 62376 (mod 8388608): B = 71857234 (mod 9663676416), clock 30, endpoint 2880785 + 387420489 z. -/
def route224 : Chain :=
  ⟨⟨71857234, 9663676416⟩, 30, [], 30⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71857234 9663676416 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 62485 (mod 8388608): B = 71982802 (mod 9663676416), clock 30, endpoint 961940 + 129140163 z. -/
def route225 : Chain :=
  ⟨⟨71982802, 9663676416⟩, 30, [], 30⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71982802 9663676416 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 62718 (mod 8388608): B = 72251218 (mod 9663676416), clock 30, endpoint 2896580 + 387420489 z. -/
def route226 : Chain :=
  ⟨⟨72251218, 9663676416⟩, 30, [], 30⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72251218 9663676416 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 63030 (mod 8388608): B = 72610642 (mod 9663676416), clock 30, endpoint 2910989 + 387420489 z. -/
def route227 : Chain :=
  ⟨⟨72610642, 9663676416⟩, 30, [], 30⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72610642 9663676416 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 63055 (mod 8388608): B = 72639442 (mod 9663676416), clock 30, endpoint 970715 + 129140163 z. -/
def route228 : Chain :=
  ⟨⟨72639442, 9663676416⟩, 30, [], 30⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72639442 9663676416 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 63334 (mod 8388608): B = 72960850 (mod 9663676416), clock 30, endpoint 2925029 + 387420489 z. -/
def route229 : Chain :=
  ⟨⟨72960850, 9663676416⟩, 30, [], 30⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72960850 9663676416 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 63540 (mod 8388608): B = 73198162 (mod 9663676416), clock 30, endpoint 8803628 + 1162261467 z. -/
def route230 : Chain :=
  ⟨⟨73198162, 9663676416⟩, 30, [], 30⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73198162 9663676416 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 63546 (mod 8388608): B = 73205074 (mod 9663676416), clock 30, endpoint 8804459 + 1162261467 z. -/
def route231 : Chain :=
  ⟨⟨73205074, 9663676416⟩, 30, [], 30⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73205074 9663676416 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 63598 (mod 8388608): B = 73264978 (mod 9663676416), clock 30, endpoint 26434991 + 3486784401 z. -/
def route232 : Chain :=
  ⟨⟨73264978, 9663676416⟩, 30, [], 30⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73264978 9663676416 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 63604 (mod 8388608): B = 73271890 (mod 9663676416), clock 30, endpoint 8812496 + 1162261467 z. -/
def route233 : Chain :=
  ⟨⟨73271890, 9663676416⟩, 30, [], 30⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73271890 9663676416 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 63630 (mod 8388608): B = 73301842 (mod 9663676416), clock 30, endpoint 2938700 + 387420489 z. -/
def route234 : Chain :=
  ⟨⟨73301842, 9663676416⟩, 30, [], 30⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73301842 9663676416 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 64056 (mod 8388608): B = 73792594 (mod 9663676416), clock 30, endpoint 2958374 + 387420489 z. -/
def route235 : Chain :=
  ⟨⟨73792594, 9663676416⟩, 30, [], 30⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73792594 9663676416 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 64626 (mod 8388608): B = 74449234 (mod 9663676416), clock 30, endpoint 2984699 + 387420489 z. -/
def route236 : Chain :=
  ⟨⟨74449234, 9663676416⟩, 30, [], 30⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74449234 9663676416 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 64691 (mod 8388608): B = 74524114 (mod 9663676416), clock 30, endpoint 8963102 + 1162261467 z. -/
def route237 : Chain :=
  ⟨⟨74524114, 9663676416⟩, 30, [], 30⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74524114 9663676416 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 64767 (mod 8388608): B = 74611666 (mod 9663676416), clock 30, endpoint 8973632 + 1162261467 z. -/
def route238 : Chain :=
  ⟨⟨74611666, 9663676416⟩, 30, [], 30⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74611666 9663676416 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 64881 (mod 8388608): B = 74742994 (mod 9663676416), clock 30, endpoint 8989427 + 1162261467 z. -/
def route239 : Chain :=
  ⟨⟨74742994, 9663676416⟩, 30, [], 30⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74742994 9663676416 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 65071 (mod 8388608): B = 74961874 (mod 9663676416), clock 30, endpoint 9015752 + 1162261467 z. -/
def route240 : Chain :=
  ⟨⟨74961874, 9663676416⟩, 30, [], 30⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74961874 9663676416 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 65208 (mod 8388608): B = 75119698 (mod 9663676416), clock 30, endpoint 9034733 + 1162261467 z. -/
def route241 : Chain :=
  ⟨⟨75119698, 9663676416⟩, 30, [], 30⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75119698 9663676416 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 65375 (mod 8388608): B = 75312082 (mod 9663676416), clock 30, endpoint 9057872 + 1162261467 z. -/
def route242 : Chain :=
  ⟨⟨75312082, 9663676416⟩, 30, [], 30⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75312082 9663676416 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 65424 (mod 8388608): B = 75368530 (mod 9663676416), clock 30, endpoint 3021554 + 387420489 z. -/
def route243 : Chain :=
  ⟨⟨75368530, 9663676416⟩, 30, [], 30⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75368530 9663676416 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 65449 (mod 8388608): B = 75397330 (mod 9663676416), clock 30, endpoint 1007570 + 129140163 z. -/
def route244 : Chain :=
  ⟨⟨75397330, 9663676416⟩, 30, [], 30⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75397330 9663676416 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 65713 (mod 8388608): B = 75701458 (mod 9663676416), clock 30, endpoint 3034901 + 387420489 z. -/
def route245 : Chain :=
  ⟨⟨75701458, 9663676416⟩, 30, [], 30⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75701458 9663676416 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 66055 (mod 8388608): B = 76095442 (mod 9663676416), clock 30, endpoint 3050696 + 387420489 z. -/
def route246 : Chain :=
  ⟨⟨76095442, 9663676416⟩, 30, [], 30⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76095442 9663676416 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 66087 (mod 8388608): B = 76132306 (mod 9663676416), clock 30, endpoint 9156521 + 1162261467 z. -/
def route247 : Chain :=
  ⟨⟨76132306, 9663676416⟩, 30, [], 30⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76132306 9663676416 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 66361 (mod 8388608): B = 76447954 (mod 9663676416), clock 30, endpoint 1021610 + 129140163 z. -/
def route248 : Chain :=
  ⟨⟨76447954, 9663676416⟩, 30, [], 30⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76447954 9663676416 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 66367 (mod 8388608): B = 76454866 (mod 9663676416), clock 30, endpoint 27585947 + 3486784401 z. -/
def route249 : Chain :=
  ⟨⟨76454866, 9663676416⟩, 30, [], 30⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76454866 9663676416 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 67141 (mod 8388608): B = 77346514 (mod 9663676416), clock 30, endpoint 344540 + 43046721 z. -/
def route250 : Chain :=
  ⟨⟨77346514, 9663676416⟩, 30, [], 30⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77346514 9663676416 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 67499 (mod 8388608): B = 77758930 (mod 9663676416), clock 30, endpoint 28056476 + 3486784401 z. -/
def route251 : Chain :=
  ⟨⟨77758930, 9663676416⟩, 30, [], 30⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77758930 9663676416 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 67956 (mod 8388608): B = 78285394 (mod 9663676416), clock 30, endpoint 9415475 + 1162261467 z. -/
def route252 : Chain :=
  ⟨⟨78285394, 9663676416⟩, 30, [], 30⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78285394 9663676416 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 68418 (mod 8388608): B = 78817618 (mod 9663676416), clock 30, endpoint 3159830 + 387420489 z. -/
def route253 : Chain :=
  ⟨⟨78817618, 9663676416⟩, 30, [], 30⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78817618 9663676416 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 68575 (mod 8388608): B = 78998482 (mod 9663676416), clock 30, endpoint 85511153 + 10460353203 z. -/
def route254 : Chain :=
  ⟨⟨78998482, 9663676416⟩, 30, [], 30⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78998482 9663676416 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 68603 (mod 8388608): B = 79030738 (mod 9663676416), clock 30, endpoint 1056125 + 129140163 z. -/
def route255 : Chain :=
  ⟨⟨79030738, 9663676416⟩, 30, [], 30⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79030738 9663676416 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 69268 (mod 8388608): B = 79796818 (mod 9663676416), clock 30, endpoint 28791767 + 3486784401 z. -/
def route256 : Chain :=
  ⟨⟨79796818, 9663676416⟩, 30, [], 30⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79796818 9663676416 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 69493 (mod 8388608): B = 80056018 (mod 9663676416), clock 30, endpoint 356609 + 43046721 z. -/
def route257 : Chain :=
  ⟨⟨80056018, 9663676416⟩, 30, [], 30⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80056018 9663676416 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 69551 (mod 8388608): B = 80122834 (mod 9663676416), clock 30, endpoint 28909406 + 3486784401 z. -/
def route258 : Chain :=
  ⟨⟨80122834, 9663676416⟩, 30, [], 30⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80122834 9663676416 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 69969 (mod 8388608): B = 80604370 (mod 9663676416), clock 30, endpoint 3231461 + 387420489 z. -/
def route259 : Chain :=
  ⟨⟨80604370, 9663676416⟩, 30, [], 30⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80604370 9663676416 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 70002 (mod 8388608): B = 80642386 (mod 9663676416), clock 30, endpoint 1077662 + 129140163 z. -/
def route260 : Chain :=
  ⟨⟨80642386, 9663676416⟩, 30, [], 30⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80642386 9663676416 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 70014 (mod 8388608): B = 80656210 (mod 9663676416), clock 30, endpoint 3233540 + 387420489 z. -/
def route261 : Chain :=
  ⟨⟨80656210, 9663676416⟩, 30, [], 30⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80656210 9663676416 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 70068 (mod 8388608): B = 80718418 (mod 9663676416), clock 30, endpoint 3236033 + 387420489 z. -/
def route262 : Chain :=
  ⟨⟨80718418, 9663676416⟩, 30, [], 30⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80718418 9663676416 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 70533 (mod 8388608): B = 81254098 (mod 9663676416), clock 30, endpoint 361946 + 43046721 z. -/
def route263 : Chain :=
  ⟨⟨81254098, 9663676416⟩, 30, [], 30⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81254098 9663676416 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 70997 (mod 8388608): B = 81788626 (mod 9663676416), clock 30, endpoint 1092980 + 129140163 z. -/
def route264 : Chain :=
  ⟨⟨81788626, 9663676416⟩, 30, [], 30⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81788626 9663676416 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 71007 (mod 8388608): B = 81800146 (mod 9663676416), clock 30, endpoint 9838199 + 1162261467 z. -/
def route265 : Chain :=
  ⟨⟨81800146, 9663676416⟩, 30, [], 30⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81800146 9663676416 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 71231 (mod 8388608): B = 82058194 (mod 9663676416), clock 30, endpoint 3289745 + 387420489 z. -/
def route266 : Chain :=
  ⟨⟨82058194, 9663676416⟩, 30, [], 30⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82058194 9663676416 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 71272 (mod 8388608): B = 82105426 (mod 9663676416), clock 30, endpoint 29624744 + 3486784401 z. -/
def route267 : Chain :=
  ⟨⟨82105426, 9663676416⟩, 30, [], 30⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82105426 9663676416 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 71467 (mod 8388608): B = 82330066 (mod 9663676416), clock 30, endpoint 29705798 + 3486784401 z. -/
def route268 : Chain :=
  ⟨⟨82330066, 9663676416⟩, 30, [], 30⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82330066 9663676416 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 71644 (mod 8388608): B = 82533970 (mod 9663676416), clock 30, endpoint 1102940 + 129140163 z. -/
def route269 : Chain :=
  ⟨⟨82533970, 9663676416⟩, 30, [], 30⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82533970 9663676416 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 72001 (mod 8388608): B = 82945234 (mod 9663676416), clock 30, endpoint 369479 + 43046721 z. -/
def route270 : Chain :=
  ⟨⟨82945234, 9663676416⟩, 30, [], 30⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82945234 9663676416 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 72018 (mod 8388608): B = 82964818 (mod 9663676416), clock 30, endpoint 9978275 + 1162261467 z. -/
def route271 : Chain :=
  ⟨⟨82964818, 9663676416⟩, 30, [], 30⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82964818 9663676416 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 72103 (mod 8388608): B = 83062738 (mod 9663676416), clock 30, endpoint 29970155 + 3486784401 z. -/
def route272 : Chain :=
  ⟨⟨83062738, 9663676416⟩, 30, [], 30⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83062738 9663676416 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 72147 (mod 8388608): B = 83113426 (mod 9663676416), clock 30, endpoint 9996149 + 1162261467 z. -/
def route273 : Chain :=
  ⟨⟨83113426, 9663676416⟩, 30, [], 30⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83113426 9663676416 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 72158 (mod 8388608): B = 83126098 (mod 9663676416), clock 30, endpoint 1110854 + 129140163 z. -/
def route274 : Chain :=
  ⟨⟨83126098, 9663676416⟩, 30, [], 30⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83126098 9663676416 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 72170 (mod 8388608): B = 83139922 (mod 9663676416), clock 30, endpoint 9999335 + 1162261467 z. -/
def route275 : Chain :=
  ⟨⟨83139922, 9663676416⟩, 30, [], 30⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83139922 9663676416 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 72270 (mod 8388608): B = 83255122 (mod 9663676416), clock 30, endpoint 30039569 + 3486784401 z. -/
def route276 : Chain :=
  ⟨⟨83255122, 9663676416⟩, 30, [], 30⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83255122 9663676416 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 72489 (mod 8388608): B = 83507410 (mod 9663676416), clock 30, endpoint 10043534 + 1162261467 z. -/
def route277 : Chain :=
  ⟨⟨83507410, 9663676416⟩, 30, [], 30⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83507410 9663676416 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 72510 (mod 8388608): B = 83531602 (mod 9663676416), clock 30, endpoint 1116272 + 129140163 z. -/
def route278 : Chain :=
  ⟨⟨83531602, 9663676416⟩, 30, [], 30⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83531602 9663676416 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 72626 (mod 8388608): B = 83665234 (mod 9663676416), clock 30, endpoint 10062515 + 1162261467 z. -/
def route279 : Chain :=
  ⟨⟨83665234, 9663676416⟩, 30, [], 30⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83665234 9663676416 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 72664 (mod 8388608): B = 83709010 (mod 9663676416), clock 30, endpoint 10067780 + 1162261467 z. -/
def route280 : Chain :=
  ⟨⟨83709010, 9663676416⟩, 30, [], 30⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83709010 9663676416 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 73047 (mod 8388608): B = 84150226 (mod 9663676416), clock 30, endpoint 3373616 + 387420489 z. -/
def route281 : Chain :=
  ⟨⟨84150226, 9663676416⟩, 30, [], 30⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84150226 9663676416 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 73162 (mod 8388608): B = 84282706 (mod 9663676416), clock 30, endpoint 30410336 + 3486784401 z. -/
def route282 : Chain :=
  ⟨⟨84282706, 9663676416⟩, 30, [], 30⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84282706 9663676416 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 73234 (mod 8388608): B = 84365650 (mod 9663676416), clock 30, endpoint 10146755 + 1162261467 z. -/
def route283 : Chain :=
  ⟨⟨84365650, 9663676416⟩, 30, [], 30⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84365650 9663676416 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 73283 (mod 8388608): B = 84422098 (mod 9663676416), clock 30, endpoint 3384515 + 387420489 z. -/
def route284 : Chain :=
  ⟨⟨84422098, 9663676416⟩, 30, [], 30⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84422098 9663676416 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 73511 (mod 8388608): B = 84684754 (mod 9663676416), clock 30, endpoint 3395045 + 387420489 z. -/
def route285 : Chain :=
  ⟨⟨84684754, 9663676416⟩, 30, [], 30⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84684754 9663676416 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 73610 (mod 8388608): B = 84798802 (mod 9663676416), clock 30, endpoint 3399617 + 387420489 z. -/
def route286 : Chain :=
  ⟨⟨84798802, 9663676416⟩, 30, [], 30⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84798802 9663676416 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 73686 (mod 8388608): B = 84886354 (mod 9663676416), clock 30, endpoint 3403127 + 387420489 z. -/
def route287 : Chain :=
  ⟨⟨84886354, 9663676416⟩, 30, [], 30⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84886354 9663676416 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 73967 (mod 8388608): B = 85210066 (mod 9663676416), clock 30, endpoint 3416105 + 387420489 z. -/
def route288 : Chain :=
  ⟨⟨85210066, 9663676416⟩, 30, [], 30⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85210066 9663676416 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 74075 (mod 8388608): B = 85334482 (mod 9663676416), clock 30, endpoint 1140365 + 129140163 z. -/
def route289 : Chain :=
  ⟨⟨85334482, 9663676416⟩, 30, [], 30⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85334482 9663676416 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 74119 (mod 8388608): B = 85385170 (mod 9663676416), clock 30, endpoint 3423125 + 387420489 z. -/
def route290 : Chain :=
  ⟨⟨85385170, 9663676416⟩, 30, [], 30⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85385170 9663676416 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 74251 (mod 8388608): B = 85537234 (mod 9663676416), clock 30, endpoint 1143074 + 129140163 z. -/
def route291 : Chain :=
  ⟨⟨85537234, 9663676416⟩, 30, [], 30⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85537234 9663676416 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 74335 (mod 8388608): B = 85634002 (mod 9663676416), clock 30, endpoint 30897902 + 3486784401 z. -/
def route292 : Chain :=
  ⟨⟨85634002, 9663676416⟩, 30, [], 30⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85634002 9663676416 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 74623 (mod 8388608): B = 85965778 (mod 9663676416), clock 30, endpoint 382934 + 43046721 z. -/
def route293 : Chain :=
  ⟨⟨85965778, 9663676416⟩, 30, [], 30⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85965778 9663676416 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 75205 (mod 8388608): B = 86636242 (mod 9663676416), clock 30, endpoint 10419842 + 1162261467 z. -/
def route294 : Chain :=
  ⟨⟨86636242, 9663676416⟩, 30, [], 30⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 86636242 9663676416 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 75353 (mod 8388608): B = 86806738 (mod 9663676416), clock 30, endpoint 1160039 + 129140163 z. -/
def route295 : Chain :=
  ⟨⟨86806738, 9663676416⟩, 30, [], 30⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 86806738 9663676416 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 75429 (mod 8388608): B = 86894290 (mod 9663676416), clock 30, endpoint 1161209 + 129140163 z. -/
def route296 : Chain :=
  ⟨⟨86894290, 9663676416⟩, 30, [], 30⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 86894290 9663676416 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 75771 (mod 8388608): B = 87288274 (mod 9663676416), clock 30, endpoint 1166474 + 129140163 z. -/
def route297 : Chain :=
  ⟨⟨87288274, 9663676416⟩, 30, [], 30⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87288274 9663676416 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 76135 (mod 8388608): B = 87707602 (mod 9663676416), clock 30, endpoint 10548695 + 1162261467 z. -/
def route298 : Chain :=
  ⟨⟨87707602, 9663676416⟩, 30, [], 30⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87707602 9663676416 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 76334 (mod 8388608): B = 87936850 (mod 9663676416), clock 30, endpoint 31728800 + 3486784401 z. -/
def route299 : Chain :=
  ⟨⟨87936850, 9663676416⟩, 30, [], 30⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87936850 9663676416 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 76383 (mod 8388608): B = 87993298 (mod 9663676416), clock 30, endpoint 31749167 + 3486784401 z. -/
def route300 : Chain :=
  ⟨⟨87993298, 9663676416⟩, 30, [], 30⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87993298 9663676416 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 77279 (mod 8388608): B = 89025490 (mod 9663676416), clock 30, endpoint 32121596 + 3486784401 z. -/
def route301 : Chain :=
  ⟨⟨89025490, 9663676416⟩, 30, [], 30⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89025490 9663676416 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 77509 (mod 8388608): B = 89290450 (mod 9663676416), clock 30, endpoint 1193231 + 129140163 z. -/
def route302 : Chain :=
  ⟨⟨89290450, 9663676416⟩, 30, [], 30⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89290450 9663676416 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 77524 (mod 8388608): B = 89307730 (mod 9663676416), clock 30, endpoint 3580382 + 387420489 z. -/
def route303 : Chain :=
  ⟨⟨89307730, 9663676416⟩, 30, [], 30⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89307730 9663676416 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 78499 (mod 8388608): B = 90430930 (mod 9663676416), clock 30, endpoint 402824 + 43046721 z. -/
def route304 : Chain :=
  ⟨⟨90430930, 9663676416⟩, 30, [], 30⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90430930 9663676416 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 78786 (mod 8388608): B = 90761554 (mod 9663676416), clock 30, endpoint 3638666 + 387420489 z. -/
def route305 : Chain :=
  ⟨⟨90761554, 9663676416⟩, 30, [], 30⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90761554 9663676416 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 78999 (mod 8388608): B = 91006930 (mod 9663676416), clock 30, endpoint 32836529 + 3486784401 z. -/
def route306 : Chain :=
  ⟨⟨91006930, 9663676416⟩, 30, [], 30⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91006930 9663676416 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 79051 (mod 8388608): B = 91066834 (mod 9663676416), clock 30, endpoint 10952714 + 1162261467 z. -/
def route307 : Chain :=
  ⟨⟨91066834, 9663676416⟩, 30, [], 30⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91066834 9663676416 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 79205 (mod 8388608): B = 91244242 (mod 9663676416), clock 30, endpoint 1219340 + 129140163 z. -/
def route308 : Chain :=
  ⟨⟨91244242, 9663676416⟩, 30, [], 30⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91244242 9663676416 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 79758 (mod 8388608): B = 91881298 (mod 9663676416), clock 30, endpoint 11050670 + 1162261467 z. -/
def route309 : Chain :=
  ⟨⟨91881298, 9663676416⟩, 30, [], 30⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91881298 9663676416 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 79926 (mod 8388608): B = 92074834 (mod 9663676416), clock 30, endpoint 3691316 + 387420489 z. -/
def route310 : Chain :=
  ⟨⟨92074834, 9663676416⟩, 30, [], 30⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 92074834 9663676416 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 80234 (mod 8388608): B = 92429650 (mod 9663676416), clock 30, endpoint 33349862 + 3486784401 z. -/
def route311 : Chain :=
  ⟨⟨92429650, 9663676416⟩, 30, [], 30⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 92429650 9663676416 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 80447 (mod 8388608): B = 92675026 (mod 9663676416), clock 30, endpoint 11146133 + 1162261467 z. -/
def route312 : Chain :=
  ⟨⟨92675026, 9663676416⟩, 30, [], 30⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 92675026 9663676416 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 80990 (mod 8388608): B = 93300562 (mod 9663676416), clock 30, endpoint 3740456 + 387420489 z. -/
def route313 : Chain :=
  ⟨⟨93300562, 9663676416⟩, 30, [], 30⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93300562 9663676416 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 81002 (mod 8388608): B = 93314386 (mod 9663676416), clock 30, endpoint 11223029 + 1162261467 z. -/
def route314 : Chain :=
  ⟨⟨93314386, 9663676416⟩, 30, [], 30⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93314386 9663676416 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 81134 (mod 8388608): B = 93466450 (mod 9663676416), clock 30, endpoint 3747107 + 387420489 z. -/
def route315 : Chain :=
  ⟨⟨93466450, 9663676416⟩, 30, [], 30⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93466450 9663676416 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 81218 (mod 8388608): B = 93563218 (mod 9663676416), clock 30, endpoint 3750986 + 387420489 z. -/
def route316 : Chain :=
  ⟨⟨93563218, 9663676416⟩, 30, [], 30⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93563218 9663676416 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 81393 (mod 8388608): B = 93764818 (mod 9663676416), clock 30, endpoint 3759068 + 387420489 z. -/
def route317 : Chain :=
  ⟨⟨93764818, 9663676416⟩, 30, [], 30⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93764818 9663676416 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 81478 (mod 8388608): B = 93862738 (mod 9663676416), clock 30, endpoint 1254332 + 129140163 z. -/
def route318 : Chain :=
  ⟨⟨93862738, 9663676416⟩, 30, [], 30⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93862738 9663676416 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 81479 (mod 8388608): B = 93863890 (mod 9663676416), clock 30, endpoint 1254347 + 129140163 z. -/
def route319 : Chain :=
  ⟨⟨93863890, 9663676416⟩, 30, [], 30⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93863890 9663676416 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 81966 (mod 8388608): B = 94424914 (mod 9663676416), clock 30, endpoint 34069781 + 3486784401 z. -/
def route320 : Chain :=
  ⟨⟨94424914, 9663676416⟩, 30, [], 30⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94424914 9663676416 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 82343 (mod 8388608): B = 94859218 (mod 9663676416), clock 30, endpoint 3802943 + 387420489 z. -/
def route321 : Chain :=
  ⟨⟨94859218, 9663676416⟩, 30, [], 30⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94859218 9663676416 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 83288 (mod 8388608): B = 95947858 (mod 9663676416), clock 30, endpoint 1282196 + 129140163 z. -/
def route322 : Chain :=
  ⟨⟨95947858, 9663676416⟩, 30, [], 30⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95947858 9663676416 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 83310 (mod 8388608): B = 95973202 (mod 9663676416), clock 30, endpoint 11542808 + 1162261467 z. -/
def route323 : Chain :=
  ⟨⟨95973202, 9663676416⟩, 30, [], 30⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95973202 9663676416 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 83480 (mod 8388608): B = 96169042 (mod 9663676416), clock 30, endpoint 34699085 + 3486784401 z. -/
def route324 : Chain :=
  ⟨⟨96169042, 9663676416⟩, 30, [], 30⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96169042 9663676416 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 83635 (mod 8388608): B = 96347602 (mod 9663676416), clock 30, endpoint 3862613 + 387420489 z. -/
def route325 : Chain :=
  ⟨⟨96347602, 9663676416⟩, 30, [], 30⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96347602 9663676416 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 84222 (mod 8388608): B = 97023826 (mod 9663676416), clock 30, endpoint 11669168 + 1162261467 z. -/
def route326 : Chain :=
  ⟨⟨97023826, 9663676416⟩, 30, [], 30⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97023826 9663676416 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 84357 (mod 8388608): B = 97179346 (mod 9663676416), clock 30, endpoint 35063624 + 3486784401 z. -/
def route327 : Chain :=
  ⟨⟨97179346, 9663676416⟩, 30, [], 30⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97179346 9663676416 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 84655 (mod 8388608): B = 97522642 (mod 9663676416), clock 30, endpoint 434414 + 43046721 z. -/
def route328 : Chain :=
  ⟨⟨97522642, 9663676416⟩, 30, [], 30⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97522642 9663676416 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 85097 (mod 8388608): B = 98031826 (mod 9663676416), clock 30, endpoint 436682 + 43046721 z. -/
def route329 : Chain :=
  ⟨⟨98031826, 9663676416⟩, 30, [], 30⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98031826 9663676416 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 85150 (mod 8388608): B = 98092882 (mod 9663676416), clock 30, endpoint 1310861 + 129140163 z. -/
def route330 : Chain :=
  ⟨⟨98092882, 9663676416⟩, 30, [], 30⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98092882 9663676416 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 85339 (mod 8388608): B = 98310610 (mod 9663676416), clock 30, endpoint 437924 + 43046721 z. -/
def route331 : Chain :=
  ⟨⟨98310610, 9663676416⟩, 30, [], 30⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98310610 9663676416 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 85345 (mod 8388608): B = 98317522 (mod 9663676416), clock 30, endpoint 3941588 + 387420489 z. -/
def route332 : Chain :=
  ⟨⟨98317522, 9663676416⟩, 30, [], 30⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98317522 9663676416 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 85714 (mod 8388608): B = 98742610 (mod 9663676416), clock 30, endpoint 35627663 + 3486784401 z. -/
def route333 : Chain :=
  ⟨⟨98742610, 9663676416⟩, 30, [], 30⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98742610 9663676416 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 86485 (mod 8388608): B = 99630802 (mod 9663676416), clock 30, endpoint 3994238 + 387420489 z. -/
def route334 : Chain :=
  ⟨⟨99630802, 9663676416⟩, 30, [], 30⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99630802 9663676416 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 87011 (mod 8388608): B = 100236754 (mod 9663676416), clock 30, endpoint 148835 + 14348907 z. -/
def route335 : Chain :=
  ⟨⟨100236754, 9663676416⟩, 30, [], 30⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100236754 9663676416 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 87299 (mod 8388608): B = 100568530 (mod 9663676416), clock 30, endpoint 36286481 + 3486784401 z. -/
def route336 : Chain :=
  ⟨⟨100568530, 9663676416⟩, 30, [], 30⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100568530 9663676416 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 87511 (mod 8388608): B = 100812754 (mod 9663676416), clock 30, endpoint 4041623 + 387420489 z. -/
def route337 : Chain :=
  ⟨⟨100812754, 9663676416⟩, 30, [], 30⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100812754 9663676416 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 87763 (mod 8388608): B = 101103058 (mod 9663676416), clock 30, endpoint 12159782 + 1162261467 z. -/
def route338 : Chain :=
  ⟨⟨101103058, 9663676416⟩, 30, [], 30⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101103058 9663676416 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 87785 (mod 8388608): B = 101128402 (mod 9663676416), clock 30, endpoint 4054277 + 387420489 z. -/
def route339 : Chain :=
  ⟨⟨101128402, 9663676416⟩, 30, [], 30⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101128402 9663676416 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 88083 (mod 8388608): B = 101471698 (mod 9663676416), clock 30, endpoint 12204119 + 1162261467 z. -/
def route340 : Chain :=
  ⟨⟨101471698, 9663676416⟩, 30, [], 30⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101471698 9663676416 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 88306 (mod 8388608): B = 101728594 (mod 9663676416), clock 30, endpoint 12235016 + 1162261467 z. -/
def route341 : Chain :=
  ⟨⟨101728594, 9663676416⟩, 30, [], 30⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101728594 9663676416 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 88415 (mod 8388608): B = 101854162 (mod 9663676416), clock 30, endpoint 12250118 + 1162261467 z. -/
def route342 : Chain :=
  ⟨⟨101854162, 9663676416⟩, 30, [], 30⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101854162 9663676416 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 88458 (mod 8388608): B = 101903698 (mod 9663676416), clock 30, endpoint 12256076 + 1162261467 z. -/
def route343 : Chain :=
  ⟨⟨101903698, 9663676416⟩, 30, [], 30⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101903698 9663676416 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 88879 (mod 8388608): B = 102388690 (mod 9663676416), clock 30, endpoint 4104803 + 387420489 z. -/
def route344 : Chain :=
  ⟨⟨102388690, 9663676416⟩, 30, [], 30⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102388690 9663676416 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 88914 (mod 8388608): B = 102429010 (mod 9663676416), clock 30, endpoint 12319256 + 1162261467 z. -/
def route345 : Chain :=
  ⟨⟨102429010, 9663676416⟩, 30, [], 30⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102429010 9663676416 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 88995 (mod 8388608): B = 102522322 (mod 9663676416), clock 30, endpoint 1370054 + 129140163 z. -/
def route346 : Chain :=
  ⟨⟨102522322, 9663676416⟩, 30, [], 30⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102522322 9663676416 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 89039 (mod 8388608): B = 102573010 (mod 9663676416), clock 30, endpoint 4112192 + 387420489 z. -/
def route347 : Chain :=
  ⟨⟨102573010, 9663676416⟩, 30, [], 30⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102573010 9663676416 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 89067 (mod 8388608): B = 102605266 (mod 9663676416), clock 30, endpoint 4113485 + 387420489 z. -/
def route348 : Chain :=
  ⟨⟨102605266, 9663676416⟩, 30, [], 30⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102605266 9663676416 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 89266 (mod 8388608): B = 102834514 (mod 9663676416), clock 30, endpoint 37104077 + 3486784401 z. -/
def route349 : Chain :=
  ⟨⟨102834514, 9663676416⟩, 30, [], 30⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102834514 9663676416 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 89298 (mod 8388608): B = 102871378 (mod 9663676416), clock 30, endpoint 37117379 + 3486784401 z. -/
def route350 : Chain :=
  ⟨⟨102871378, 9663676416⟩, 30, [], 30⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102871378 9663676416 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 89471 (mod 8388608): B = 103070674 (mod 9663676416), clock 30, endpoint 459128 + 43046721 z. -/
def route351 : Chain :=
  ⟨⟨103070674, 9663676416⟩, 30, [], 30⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103070674 9663676416 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 90010 (mod 8388608): B = 103691602 (mod 9663676416), clock 30, endpoint 37413326 + 3486784401 z. -/
def route352 : Chain :=
  ⟨⟨103691602, 9663676416⟩, 30, [], 30⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103691602 9663676416 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 90162 (mod 8388608): B = 103866706 (mod 9663676416), clock 30, endpoint 37476506 + 3486784401 z. -/
def route353 : Chain :=
  ⟨⟨103866706, 9663676416⟩, 30, [], 30⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103866706 9663676416 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 90289 (mod 8388608): B = 104013010 (mod 9663676416), clock 30, endpoint 12509765 + 1162261467 z. -/
def route354 : Chain :=
  ⟨⟨104013010, 9663676416⟩, 30, [], 30⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104013010 9663676416 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 90449 (mod 8388608): B = 104197330 (mod 9663676416), clock 30, endpoint 12531935 + 1162261467 z. -/
def route355 : Chain :=
  ⟨⟨104197330, 9663676416⟩, 30, [], 30⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104197330 9663676416 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 90691 (mod 8388608): B = 104476114 (mod 9663676416), clock 30, endpoint 1396163 + 129140163 z. -/
def route356 : Chain :=
  ⟨⟨104476114, 9663676416⟩, 30, [], 30⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104476114 9663676416 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 90767 (mod 8388608): B = 104563666 (mod 9663676416), clock 30, endpoint 1397333 + 129140163 z. -/
def route357 : Chain :=
  ⟨⟨104563666, 9663676416⟩, 30, [], 30⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104563666 9663676416 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 91001 (mod 8388608): B = 104833234 (mod 9663676416), clock 30, endpoint 51887 + 4782969 z. -/
def route358 : Chain :=
  ⟨⟨104833234, 9663676416⟩, 30, [], 30⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104833234 9663676416 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 91103 (mod 8388608): B = 104950738 (mod 9663676416), clock 30, endpoint 12622547 + 1162261467 z. -/
def route359 : Chain :=
  ⟨⟨104950738, 9663676416⟩, 30, [], 30⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104950738 9663676416 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 91185 (mod 8388608): B = 105045202 (mod 9663676416), clock 30, endpoint 1403768 + 129140163 z. -/
def route360 : Chain :=
  ⟨⟨105045202, 9663676416⟩, 30, [], 30⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105045202 9663676416 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 91299 (mod 8388608): B = 105176530 (mod 9663676416), clock 30, endpoint 1405523 + 129140163 z. -/
def route361 : Chain :=
  ⟨⟨105176530, 9663676416⟩, 30, [], 30⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105176530 9663676416 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 91475 (mod 8388608): B = 105379282 (mod 9663676416), clock 30, endpoint 12674090 + 1162261467 z. -/
def route362 : Chain :=
  ⟨⟨105379282, 9663676416⟩, 30, [], 30⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105379282 9663676416 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 91815 (mod 8388608): B = 105770962 (mod 9663676416), clock 30, endpoint 12721196 + 1162261467 z. -/
def route363 : Chain :=
  ⟨⟨105770962, 9663676416⟩, 30, [], 30⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105770962 9663676416 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 91881 (mod 8388608): B = 105846994 (mod 9663676416), clock 30, endpoint 4243448 + 387420489 z. -/
def route364 : Chain :=
  ⟨⟨105846994, 9663676416⟩, 30, [], 30⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105846994 9663676416 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 91935 (mod 8388608): B = 105909202 (mod 9663676416), clock 30, endpoint 4245941 + 387420489 z. -/
def route365 : Chain :=
  ⟨⟨105909202, 9663676416⟩, 30, [], 30⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105909202 9663676416 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 91967 (mod 8388608): B = 105946066 (mod 9663676416), clock 30, endpoint 12742256 + 1162261467 z. -/
def route366 : Chain :=
  ⟨⟨105946066, 9663676416⟩, 30, [], 30⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105946066 9663676416 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 92985 (mod 8388608): B = 107118802 (mod 9663676416), clock 30, endpoint 1431479 + 129140163 z. -/
def route367 : Chain :=
  ⟨⟨107118802, 9663676416⟩, 30, [], 30⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107118802 9663676416 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 93645 (mod 8388608): B = 107879122 (mod 9663676416), clock 30, endpoint 4324916 + 387420489 z. -/
def route368 : Chain :=
  ⟨⟨107879122, 9663676416⟩, 30, [], 30⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107879122 9663676416 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 93874 (mod 8388608): B = 108142930 (mod 9663676416), clock 30, endpoint 13006475 + 1162261467 z. -/
def route369 : Chain :=
  ⟨⟨108142930, 9663676416⟩, 30, [], 30⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108142930 9663676416 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 94040 (mod 8388608): B = 108334162 (mod 9663676416), clock 30, endpoint 4343159 + 387420489 z. -/
def route370 : Chain :=
  ⟨⟨108334162, 9663676416⟩, 30, [], 30⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108334162 9663676416 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 94102 (mod 8388608): B = 108405586 (mod 9663676416), clock 30, endpoint 13038065 + 1162261467 z. -/
def route371 : Chain :=
  ⟨⟨108405586, 9663676416⟩, 30, [], 30⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108405586 9663676416 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 94227 (mod 8388608): B = 108549586 (mod 9663676416), clock 30, endpoint 117498458 + 10460353203 z. -/
def route372 : Chain :=
  ⟨⟨108549586, 9663676416⟩, 30, [], 30⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108549586 9663676416 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 94695 (mod 8388608): B = 109088722 (mod 9663676416), clock 30, endpoint 1457804 + 129140163 z. -/
def route373 : Chain :=
  ⟨⟨109088722, 9663676416⟩, 30, [], 30⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109088722 9663676416 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 94878 (mod 8388608): B = 109299538 (mod 9663676416), clock 30, endpoint 13145582 + 1162261467 z. -/
def route374 : Chain :=
  ⟨⟨109299538, 9663676416⟩, 30, [], 30⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109299538 9663676416 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 95028 (mod 8388608): B = 109472338 (mod 9663676416), clock 30, endpoint 4388789 + 387420489 z. -/
def route375 : Chain :=
  ⟨⟨109472338, 9663676416⟩, 30, [], 30⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109472338 9663676416 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 95704 (mod 8388608): B = 110251090 (mod 9663676416), clock 30, endpoint 13260026 + 1162261467 z. -/
def route376 : Chain :=
  ⟨⟨110251090, 9663676416⟩, 30, [], 30⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110251090 9663676416 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 95758 (mod 8388608): B = 110313298 (mod 9663676416), clock 30, endpoint 4422503 + 387420489 z. -/
def route377 : Chain :=
  ⟨⟨110313298, 9663676416⟩, 30, [], 30⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110313298 9663676416 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 95859 (mod 8388608): B = 110429650 (mod 9663676416), clock 30, endpoint 39844505 + 3486784401 z. -/
def route378 : Chain :=
  ⟨⟨110429650, 9663676416⟩, 30, [], 30⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110429650 9663676416 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 95973 (mod 8388608): B = 110560978 (mod 9663676416), clock 30, endpoint 1477478 + 129140163 z. -/
def route379 : Chain :=
  ⟨⟨110560978, 9663676416⟩, 30, [], 30⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110560978 9663676416 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 96218 (mod 8388608): B = 110843218 (mod 9663676416), clock 30, endpoint 39993725 + 3486784401 z. -/
def route380 : Chain :=
  ⟨⟨110843218, 9663676416⟩, 30, [], 30⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110843218 9663676416 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 96239 (mod 8388608): B = 110867410 (mod 9663676416), clock 30, endpoint 1481573 + 129140163 z. -/
def route381 : Chain :=
  ⟨⟨110867410, 9663676416⟩, 30, [], 30⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110867410 9663676416 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 96262 (mod 8388608): B = 110893906 (mod 9663676416), clock 30, endpoint 493976 + 43046721 z. -/
def route382 : Chain :=
  ⟨⟨110893906, 9663676416⟩, 30, [], 30⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110893906 9663676416 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 96290 (mod 8388608): B = 110926162 (mod 9663676416), clock 30, endpoint 4447073 + 387420489 z. -/
def route383 : Chain :=
  ⟨⟨110926162, 9663676416⟩, 30, [], 30⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110926162 9663676416 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 96294 (mod 8388608): B = 110930770 (mod 9663676416), clock 30, endpoint 13341773 + 1162261467 z. -/
def route384 : Chain :=
  ⟨⟨110930770, 9663676416⟩, 30, [], 30⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110930770 9663676416 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 96429 (mod 8388608): B = 111086290 (mod 9663676416), clock 30, endpoint 1484498 + 129140163 z. -/
def route385 : Chain :=
  ⟨⟨111086290, 9663676416⟩, 30, [], 30⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111086290 9663676416 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 97103 (mod 8388608): B = 111862738 (mod 9663676416), clock 30, endpoint 1494875 + 129140163 z. -/
def route386 : Chain :=
  ⟨⟨111862738, 9663676416⟩, 30, [], 30⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111862738 9663676416 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 97343 (mod 8388608): B = 112139218 (mod 9663676416), clock 30, endpoint 13487114 + 1162261467 z. -/
def route387 : Chain :=
  ⟨⟨112139218, 9663676416⟩, 30, [], 30⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112139218 9663676416 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 97683 (mod 8388608): B = 112530898 (mod 9663676416), clock 30, endpoint 1503803 + 129140163 z. -/
def route388 : Chain :=
  ⟨⟨112530898, 9663676416⟩, 30, [], 30⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112530898 9663676416 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 98078 (mod 8388608): B = 112985938 (mod 9663676416), clock 30, endpoint 122300543 + 10460353203 z. -/
def route389 : Chain :=
  ⟨⟨112985938, 9663676416⟩, 30, [], 30⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112985938 9663676416 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 98407 (mod 8388608): B = 113364946 (mod 9663676416), clock 30, endpoint 13634534 + 1162261467 z. -/
def route390 : Chain :=
  ⟨⟨113364946, 9663676416⟩, 30, [], 30⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113364946 9663676416 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 98436 (mod 8388608): B = 113398354 (mod 9663676416), clock 30, endpoint 1515395 + 129140163 z. -/
def route391 : Chain :=
  ⟨⟨113398354, 9663676416⟩, 30, [], 30⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113398354 9663676416 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 98559 (mod 8388608): B = 113540050 (mod 9663676416), clock 30, endpoint 13655594 + 1162261467 z. -/
def route392 : Chain :=
  ⟨⟨113540050, 9663676416⟩, 30, [], 30⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113540050 9663676416 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 99376 (mod 8388608): B = 114481234 (mod 9663676416), clock 30, endpoint 1529867 + 129140163 z. -/
def route393 : Chain :=
  ⟨⟨114481234, 9663676416⟩, 30, [], 30⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114481234 9663676416 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 99614 (mod 8388608): B = 114755410 (mod 9663676416), clock 30, endpoint 1533530 + 129140163 z. -/
def route394 : Chain :=
  ⟨⟨114755410, 9663676416⟩, 30, [], 30⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114755410 9663676416 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 99826 (mod 8388608): B = 114999634 (mod 9663676416), clock 30, endpoint 13831139 + 1162261467 z. -/
def route395 : Chain :=
  ⟨⟨114999634, 9663676416⟩, 30, [], 30⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114999634 9663676416 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 100458 (mod 8388608): B = 115727698 (mod 9663676416), clock 30, endpoint 41756111 + 3486784401 z. -/
def route396 : Chain :=
  ⟨⟨115727698, 9663676416⟩, 30, [], 30⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115727698 9663676416 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 101546 (mod 8388608): B = 116981074 (mod 9663676416), clock 30, endpoint 42208346 + 3486784401 z. -/
def route397 : Chain :=
  ⟨⟨116981074, 9663676416⟩, 30, [], 30⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116981074 9663676416 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 101721 (mod 8388608): B = 117182674 (mod 9663676416), clock 30, endpoint 126843266 + 10460353203 z. -/
def route398 : Chain :=
  ⟨⟨117182674, 9663676416⟩, 30, [], 30⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117182674 9663676416 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 102355 (mod 8388608): B = 117913042 (mod 9663676416), clock 30, endpoint 4727180 + 387420489 z. -/
def route399 : Chain :=
  ⟨⟨117913042, 9663676416⟩, 30, [], 30⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117913042 9663676416 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 102705 (mod 8388608): B = 118316242 (mod 9663676416), clock 30, endpoint 4743344 + 387420489 z. -/
def route400 : Chain :=
  ⟨⟨118316242, 9663676416⟩, 30, [], 30⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118316242 9663676416 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 103583 (mod 8388608): B = 119327698 (mod 9663676416), clock 30, endpoint 14351681 + 1162261467 z. -/
def route401 : Chain :=
  ⟨⟨119327698, 9663676416⟩, 30, [], 30⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119327698 9663676416 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 103617 (mod 8388608): B = 119366866 (mod 9663676416), clock 30, endpoint 4785464 + 387420489 z. -/
def route402 : Chain :=
  ⟨⟨119366866, 9663676416⟩, 30, [], 30⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119366866 9663676416 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 103811 (mod 8388608): B = 119590354 (mod 9663676416), clock 30, endpoint 14383271 + 1162261467 z. -/
def route403 : Chain :=
  ⟨⟨119590354, 9663676416⟩, 30, [], 30⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119590354 9663676416 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 104024 (mod 8388608): B = 119835730 (mod 9663676416), clock 30, endpoint 14412782 + 1162261467 z. -/
def route404 : Chain :=
  ⟨⟨119835730, 9663676416⟩, 30, [], 30⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119835730 9663676416 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 104138 (mod 8388608): B = 119967058 (mod 9663676416), clock 30, endpoint 14428577 + 1162261467 z. -/
def route405 : Chain :=
  ⟨⟨119967058, 9663676416⟩, 30, [], 30⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119967058 9663676416 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 104711 (mod 8388608): B = 120627154 (mod 9663676416), clock 30, endpoint 4835990 + 387420489 z. -/
def route406 : Chain :=
  ⟨⟨120627154, 9663676416⟩, 30, [], 30⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 120627154 9663676416 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 105274 (mod 8388608): B = 121275730 (mod 9663676416), clock 30, endpoint 4861991 + 387420489 z. -/
def route407 : Chain :=
  ⟨⟨121275730, 9663676416⟩, 30, [], 30⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121275730 9663676416 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 105395 (mod 8388608): B = 121415122 (mod 9663676416), clock 30, endpoint 4867580 + 387420489 z. -/
def route408 : Chain :=
  ⟨⟨121415122, 9663676416⟩, 30, [], 30⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121415122 9663676416 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 105479 (mod 8388608): B = 121511890 (mod 9663676416), clock 30, endpoint 4871459 + 387420489 z. -/
def route409 : Chain :=
  ⟨⟨121511890, 9663676416⟩, 30, [], 30⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121511890 9663676416 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 105838 (mod 8388608): B = 121925458 (mod 9663676416), clock 30, endpoint 14664116 + 1162261467 z. -/
def route410 : Chain :=
  ⟨⟨121925458, 9663676416⟩, 30, [], 30⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121925458 9663676416 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 105939 (mod 8388608): B = 122041810 (mod 9663676416), clock 30, endpoint 14678111 + 1162261467 z. -/
def route411 : Chain :=
  ⟨⟨122041810, 9663676416⟩, 30, [], 30⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122041810 9663676416 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 106087 (mod 8388608): B = 122212306 (mod 9663676416), clock 30, endpoint 4899539 + 387420489 z. -/
def route412 : Chain :=
  ⟨⟨122212306, 9663676416⟩, 30, [], 30⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122212306 9663676416 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 106095 (mod 8388608): B = 122221522 (mod 9663676416), clock 30, endpoint 1633304 + 129140163 z. -/
def route413 : Chain :=
  ⟨⟨122221522, 9663676416⟩, 30, [], 30⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122221522 9663676416 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 106233 (mod 8388608): B = 122380498 (mod 9663676416), clock 30, endpoint 1635428 + 129140163 z. -/
def route414 : Chain :=
  ⟨⟨122380498, 9663676416⟩, 30, [], 30⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122380498 9663676416 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 106512 (mod 8388608): B = 122701906 (mod 9663676416), clock 30, endpoint 14757500 + 1162261467 z. -/
def route415 : Chain :=
  ⟨⟨122701906, 9663676416⟩, 30, [], 30⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122701906 9663676416 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 106566 (mod 8388608): B = 122764114 (mod 9663676416), clock 30, endpoint 44294951 + 3486784401 z. -/
def route416 : Chain :=
  ⟨⟨122764114, 9663676416⟩, 30, [], 30⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122764114 9663676416 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 106737 (mod 8388608): B = 122961106 (mod 9663676416), clock 30, endpoint 14788676 + 1162261467 z. -/
def route417 : Chain :=
  ⟨⟨122961106, 9663676416⟩, 30, [], 30⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122961106 9663676416 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 106794 (mod 8388608): B = 123026770 (mod 9663676416), clock 30, endpoint 4932191 + 387420489 z. -/
def route418 : Chain :=
  ⟨⟨123026770, 9663676416⟩, 30, [], 30⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123026770 9663676416 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 106965 (mod 8388608): B = 123223762 (mod 9663676416), clock 30, endpoint 14820266 + 1162261467 z. -/
def route419 : Chain :=
  ⟨⟨123223762, 9663676416⟩, 30, [], 30⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123223762 9663676416 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 107791 (mod 8388608): B = 124175314 (mod 9663676416), clock 30, endpoint 1659413 + 129140163 z. -/
def route420 : Chain :=
  ⟨⟨124175314, 9663676416⟩, 30, [], 30⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 124175314 9663676416 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 107870 (mod 8388608): B = 124266322 (mod 9663676416), clock 30, endpoint 134510888 + 10460353203 z. -/
def route421 : Chain :=
  ⟨⟨124266322, 9663676416⟩, 30, [], 30⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 124266322 9663676416 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 109646 (mod 8388608): B = 126312274 (mod 9663676416), clock 30, endpoint 15191723 + 1162261467 z. -/
def route422 : Chain :=
  ⟨⟨126312274, 9663676416⟩, 30, [], 30⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126312274 9663676416 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 109677 (mod 8388608): B = 126347986 (mod 9663676416), clock 30, endpoint 1688447 + 129140163 z. -/
def route423 : Chain :=
  ⟨⟨126347986, 9663676416⟩, 30, [], 30⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126347986 9663676416 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 109765 (mod 8388608): B = 126449362 (mod 9663676416), clock 30, endpoint 5069405 + 387420489 z. -/
def route424 : Chain :=
  ⟨⟨126449362, 9663676416⟩, 30, [], 30⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126449362 9663676416 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 109834 (mod 8388608): B = 126528850 (mod 9663676416), clock 30, endpoint 5072591 + 387420489 z. -/
def route425 : Chain :=
  ⟨⟨126528850, 9663676416⟩, 30, [], 30⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126528850 9663676416 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 109843 (mod 8388608): B = 126539218 (mod 9663676416), clock 30, endpoint 1691003 + 129140163 z. -/
def route426 : Chain :=
  ⟨⟨126539218, 9663676416⟩, 30, [], 30⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126539218 9663676416 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 109981 (mod 8388608): B = 126698194 (mod 9663676416), clock 30, endpoint 1693127 + 129140163 z. -/
def route427 : Chain :=
  ⟨⟨126698194, 9663676416⟩, 30, [], 30⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126698194 9663676416 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 110344 (mod 8388608): B = 127116370 (mod 9663676416), clock 30, endpoint 45865298 + 3486784401 z. -/
def route428 : Chain :=
  ⟨⟨127116370, 9663676416⟩, 30, [], 30⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127116370 9663676416 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 110437 (mod 8388608): B = 127223506 (mod 9663676416), clock 30, endpoint 1700147 + 129140163 z. -/
def route429 : Chain :=
  ⟨⟨127223506, 9663676416⟩, 30, [], 30⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127223506 9663676416 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 110482 (mod 8388608): B = 127275346 (mod 9663676416), clock 30, endpoint 15307553 + 1162261467 z. -/
def route430 : Chain :=
  ⟨⟨127275346, 9663676416⟩, 30, [], 30⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127275346 9663676416 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 110733 (mod 8388608): B = 127564498 (mod 9663676416), clock 30, endpoint 568235 + 43046721 z. -/
def route431 : Chain :=
  ⟨⟨127564498, 9663676416⟩, 30, [], 30⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127564498 9663676416 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 111062 (mod 8388608): B = 127943506 (mod 9663676416), clock 30, endpoint 15387914 + 1162261467 z. -/
def route432 : Chain :=
  ⟨⟨127943506, 9663676416⟩, 30, [], 30⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127943506 9663676416 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 111381 (mod 8388608): B = 128310994 (mod 9663676416), clock 30, endpoint 15432113 + 1162261467 z. -/
def route433 : Chain :=
  ⟨⟨128310994, 9663676416⟩, 30, [], 30⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128310994 9663676416 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 111417 (mod 8388608): B = 128352466 (mod 9663676416), clock 30, endpoint 571745 + 43046721 z. -/
def route434 : Chain :=
  ⟨⟨128352466, 9663676416⟩, 30, [], 30⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128352466 9663676416 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 111476 (mod 8388608): B = 128420434 (mod 9663676416), clock 30, endpoint 5148425 + 387420489 z. -/
def route435 : Chain :=
  ⟨⟨128420434, 9663676416⟩, 30, [], 30⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128420434 9663676416 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 111518 (mod 8388608): B = 128468818 (mod 9663676416), clock 30, endpoint 15451094 + 1162261467 z. -/
def route436 : Chain :=
  ⟨⟨128468818, 9663676416⟩, 30, [], 30⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128468818 9663676416 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 111547 (mod 8388608): B = 128502226 (mod 9663676416), clock 30, endpoint 1717235 + 129140163 z. -/
def route437 : Chain :=
  ⟨⟨128502226, 9663676416⟩, 30, [], 30⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128502226 9663676416 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 111577 (mod 8388608): B = 128536786 (mod 9663676416), clock 30, endpoint 1717697 + 129140163 z. -/
def route438 : Chain :=
  ⟨⟨128536786, 9663676416⟩, 30, [], 30⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128536786 9663676416 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 111670 (mod 8388608): B = 128643922 (mod 9663676416), clock 30, endpoint 15472154 + 1162261467 z. -/
def route439 : Chain :=
  ⟨⟨128643922, 9663676416⟩, 30, [], 30⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128643922 9663676416 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 112160 (mod 8388608): B = 129208402 (mod 9663676416), clock 30, endpoint 5180015 + 387420489 z. -/
def route440 : Chain :=
  ⟨⟨129208402, 9663676416⟩, 30, [], 30⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129208402 9663676416 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 112436 (mod 8388608): B = 129526354 (mod 9663676416), clock 30, endpoint 576974 + 43046721 z. -/
def route441 : Chain :=
  ⟨⟨129526354, 9663676416⟩, 30, [], 30⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129526354 9663676416 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 112582 (mod 8388608): B = 129694546 (mod 9663676416), clock 30, endpoint 15598514 + 1162261467 z. -/
def route442 : Chain :=
  ⟨⟨129694546, 9663676416⟩, 30, [], 30⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129694546 9663676416 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 112658 (mod 8388608): B = 129782098 (mod 9663676416), clock 30, endpoint 15609044 + 1162261467 z. -/
def route443 : Chain :=
  ⟨⟨129782098, 9663676416⟩, 30, [], 30⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129782098 9663676416 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 113175 (mod 8388608): B = 130377682 (mod 9663676416), clock 30, endpoint 15680675 + 1162261467 z. -/
def route444 : Chain :=
  ⟨⟨130377682, 9663676416⟩, 30, [], 30⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 130377682 9663676416 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 113360 (mod 8388608): B = 130590802 (mod 9663676416), clock 30, endpoint 15706307 + 1162261467 z. -/
def route445 : Chain :=
  ⟨⟨130590802, 9663676416⟩, 30, [], 30⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 130590802 9663676416 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 113486 (mod 8388608): B = 130735954 (mod 9663676416), clock 30, endpoint 15723764 + 1162261467 z. -/
def route446 : Chain :=
  ⟨⟨130735954, 9663676416⟩, 30, [], 30⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 130735954 9663676416 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 113779 (mod 8388608): B = 131073490 (mod 9663676416), clock 30, endpoint 5254787 + 387420489 z. -/
def route447 : Chain :=
  ⟨⟨131073490, 9663676416⟩, 30, [], 30⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131073490 9663676416 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 114271 (mod 8388608): B = 131640274 (mod 9663676416), clock 30, endpoint 47497583 + 3486784401 z. -/
def route448 : Chain :=
  ⟨⟨131640274, 9663676416⟩, 30, [], 30⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131640274 9663676416 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 115658 (mod 8388608): B = 133238098 (mod 9663676416), clock 30, endpoint 16024700 + 1162261467 z. -/
def route449 : Chain :=
  ⟨⟨133238098, 9663676416⟩, 30, [], 30⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133238098 9663676416 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 115664 (mod 8388608): B = 133245010 (mod 9663676416), clock 30, endpoint 5341844 + 387420489 z. -/
def route450 : Chain :=
  ⟨⟨133245010, 9663676416⟩, 30, [], 30⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133245010 9663676416 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 115705 (mod 8388608): B = 133292242 (mod 9663676416), clock 30, endpoint 593750 + 43046721 z. -/
def route451 : Chain :=
  ⟨⟨133292242, 9663676416⟩, 30, [], 30⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133292242 9663676416 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 115850 (mod 8388608): B = 133459282 (mod 9663676416), clock 30, endpoint 16051304 + 1162261467 z. -/
def route452 : Chain :=
  ⟨⟨133459282, 9663676416⟩, 30, [], 30⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133459282 9663676416 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 116101 (mod 8388608): B = 133748434 (mod 9663676416), clock 30, endpoint 16086080 + 1162261467 z. -/
def route453 : Chain :=
  ⟨⟨133748434, 9663676416⟩, 30, [], 30⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133748434 9663676416 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 116116 (mod 8388608): B = 133765714 (mod 9663676416), clock 30, endpoint 48264470 + 3486784401 z. -/
def route454 : Chain :=
  ⟨⟨133765714, 9663676416⟩, 30, [], 30⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133765714 9663676416 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 116210 (mod 8388608): B = 133874002 (mod 9663676416), clock 30, endpoint 48303542 + 3486784401 z. -/
def route455 : Chain :=
  ⟨⟨133874002, 9663676416⟩, 30, [], 30⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133874002 9663676416 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 116280 (mod 8388608): B = 133954642 (mod 9663676416), clock 30, endpoint 48332639 + 3486784401 z. -/
def route456 : Chain :=
  ⟨⟨133954642, 9663676416⟩, 30, [], 30⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133954642 9663676416 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 117541 (mod 8388608): B = 135407314 (mod 9663676416), clock 30, endpoint 5428532 + 387420489 z. -/
def route457 : Chain :=
  ⟨⟨135407314, 9663676416⟩, 30, [], 30⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135407314 9663676416 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 118118 (mod 8388608): B = 136072018 (mod 9663676416), clock 30, endpoint 16365539 + 1162261467 z. -/
def route458 : Chain :=
  ⟨⟨136072018, 9663676416⟩, 30, [], 30⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136072018 9663676416 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 118149 (mod 8388608): B = 136107730 (mod 9663676416), clock 30, endpoint 5456612 + 387420489 z. -/
def route459 : Chain :=
  ⟨⟨136107730, 9663676416⟩, 30, [], 30⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136107730 9663676416 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 119263 (mod 8388608): B = 137391058 (mod 9663676416), clock 30, endpoint 16524182 + 1162261467 z. -/
def route460 : Chain :=
  ⟨⟨137391058, 9663676416⟩, 30, [], 30⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137391058 9663676416 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 119405 (mod 8388608): B = 137554642 (mod 9663676416), clock 30, endpoint 1838207 + 129140163 z. -/
def route461 : Chain :=
  ⟨⟨137554642, 9663676416⟩, 30, [], 30⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137554642 9663676416 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 120006 (mod 8388608): B = 138246994 (mod 9663676416), clock 30, endpoint 1847459 + 129140163 z. -/
def route462 : Chain :=
  ⟨⟨138246994, 9663676416⟩, 30, [], 30⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138246994 9663676416 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 120008 (mod 8388608): B = 138249298 (mod 9663676416), clock 30, endpoint 16627403 + 1162261467 z. -/
def route463 : Chain :=
  ⟨⟨138249298, 9663676416⟩, 30, [], 30⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138249298 9663676416 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 120312 (mod 8388608): B = 138599506 (mod 9663676416), clock 30, endpoint 16669523 + 1162261467 z. -/
def route464 : Chain :=
  ⟨⟨138599506, 9663676416⟩, 30, [], 30⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138599506 9663676416 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 120399 (mod 8388608): B = 138699730 (mod 9663676416), clock 30, endpoint 5560526 + 387420489 z. -/
def route465 : Chain :=
  ⟨⟨138699730, 9663676416⟩, 30, [], 30⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138699730 9663676416 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 120702 (mod 8388608): B = 139048786 (mod 9663676416), clock 30, endpoint 5574521 + 387420489 z. -/
def route466 : Chain :=
  ⟨⟨139048786, 9663676416⟩, 30, [], 30⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139048786 9663676416 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 120731 (mod 8388608): B = 139082194 (mod 9663676416), clock 30, endpoint 5575859 + 387420489 z. -/
def route467 : Chain :=
  ⟨⟨139082194, 9663676416⟩, 30, [], 30⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139082194 9663676416 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 120855 (mod 8388608): B = 139225042 (mod 9663676416), clock 30, endpoint 5581586 + 387420489 z. -/
def route468 : Chain :=
  ⟨⟨139225042, 9663676416⟩, 30, [], 30⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139225042 9663676416 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 120999 (mod 8388608): B = 139390930 (mod 9663676416), clock 30, endpoint 5588237 + 387420489 z. -/
def route469 : Chain :=
  ⟨⟨139390930, 9663676416⟩, 30, [], 30⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139390930 9663676416 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 121045 (mod 8388608): B = 139443922 (mod 9663676416), clock 30, endpoint 5590361 + 387420489 z. -/
def route470 : Chain :=
  ⟨⟨139443922, 9663676416⟩, 30, [], 30⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139443922 9663676416 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 121414 (mod 8388608): B = 139869010 (mod 9663676416), clock 30, endpoint 16822208 + 1162261467 z. -/
def route471 : Chain :=
  ⟨⟨139869010, 9663676416⟩, 30, [], 30⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139869010 9663676416 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 121927 (mod 8388608): B = 140459986 (mod 9663676416), clock 30, endpoint 1877033 + 129140163 z. -/
def route472 : Chain :=
  ⟨⟨140459986, 9663676416⟩, 30, [], 30⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140459986 9663676416 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 121950 (mod 8388608): B = 140486482 (mod 9663676416), clock 30, endpoint 50689415 + 3486784401 z. -/
def route473 : Chain :=
  ⟨⟨140486482, 9663676416⟩, 30, [], 30⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140486482 9663676416 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 122475 (mod 8388608): B = 141091282 (mod 9663676416), clock 30, endpoint 628490 + 43046721 z. -/
def route474 : Chain :=
  ⟨⟨141091282, 9663676416⟩, 30, [], 30⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141091282 9663676416 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 123259 (mod 8388608): B = 141994450 (mod 9663676416), clock 30, endpoint 632513 + 43046721 z. -/
def route475 : Chain :=
  ⟨⟨141994450, 9663676416⟩, 30, [], 30⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141994450 9663676416 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 123623 (mod 8388608): B = 142413778 (mod 9663676416), clock 30, endpoint 1903142 + 129140163 z. -/
def route476 : Chain :=
  ⟨⟨142413778, 9663676416⟩, 30, [], 30⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142413778 9663676416 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 123647 (mod 8388608): B = 142441426 (mod 9663676416), clock 30, endpoint 1903511 + 129140163 z. -/
def route477 : Chain :=
  ⟨⟨142441426, 9663676416⟩, 30, [], 30⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142441426 9663676416 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 123702 (mod 8388608): B = 142504786 (mod 9663676416), clock 30, endpoint 154252937 + 10460353203 z. -/
def route478 : Chain :=
  ⟨⟨142504786, 9663676416⟩, 30, [], 30⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142504786 9663676416 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 124407 (mod 8388608): B = 143316946 (mod 9663676416), clock 30, endpoint 1915211 + 129140163 z. -/
def route479 : Chain :=
  ⟨⟨143316946, 9663676416⟩, 30, [], 30⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143316946 9663676416 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 124519 (mod 8388608): B = 143445970 (mod 9663676416), clock 30, endpoint 51757238 + 3486784401 z. -/
def route480 : Chain :=
  ⟨⟨143445970, 9663676416⟩, 30, [], 30⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143445970 9663676416 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 124671 (mod 8388608): B = 143621074 (mod 9663676416), clock 30, endpoint 466383764 + 31381059609 z. -/
def route481 : Chain :=
  ⟨⟨143621074, 9663676416⟩, 30, [], 30⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143621074 9663676416 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 124901 (mod 8388608): B = 143886034 (mod 9663676416), clock 30, endpoint 1922816 + 129140163 z. -/
def route482 : Chain :=
  ⟨⟨143886034, 9663676416⟩, 30, [], 30⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143886034 9663676416 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 125585 (mod 8388608): B = 144674002 (mod 9663676416), clock 30, endpoint 1933346 + 129140163 z. -/
def route483 : Chain :=
  ⟨⟨144674002, 9663676416⟩, 30, [], 30⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144674002 9663676416 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 125704 (mod 8388608): B = 144811090 (mod 9663676416), clock 30, endpoint 5805533 + 387420489 z. -/
def route484 : Chain :=
  ⟨⟨144811090, 9663676416⟩, 30, [], 30⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144811090 9663676416 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 125811 (mod 8388608): B = 144934354 (mod 9663676416), clock 30, endpoint 52294268 + 3486784401 z. -/
def route485 : Chain :=
  ⟨⟨144934354, 9663676416⟩, 30, [], 30⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144934354 9663676416 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 126008 (mod 8388608): B = 145161298 (mod 9663676416), clock 30, endpoint 5819573 + 387420489 z. -/
def route486 : Chain :=
  ⟨⟨145161298, 9663676416⟩, 30, [], 30⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145161298 9663676416 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 126031 (mod 8388608): B = 145187794 (mod 9663676416), clock 30, endpoint 1940213 + 129140163 z. -/
def route487 : Chain :=
  ⟨⟨145187794, 9663676416⟩, 30, [], 30⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145187794 9663676416 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 126518 (mod 8388608): B = 145748818 (mod 9663676416), clock 30, endpoint 52588136 + 3486784401 z. -/
def route488 : Chain :=
  ⟨⟨145748818, 9663676416⟩, 30, [], 30⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145748818 9663676416 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 126692 (mod 8388608): B = 145949266 (mod 9663676416), clock 30, endpoint 5851163 + 387420489 z. -/
def route489 : Chain :=
  ⟨⟨145949266, 9663676416⟩, 30, [], 30⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145949266 9663676416 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 126818 (mod 8388608): B = 146094418 (mod 9663676416), clock 30, endpoint 17570945 + 1162261467 z. -/
def route490 : Chain :=
  ⟨⟨146094418, 9663676416⟩, 30, [], 30⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146094418 9663676416 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 126966 (mod 8388608): B = 146264914 (mod 9663676416), clock 30, endpoint 5863817 + 387420489 z. -/
def route491 : Chain :=
  ⟨⟨146264914, 9663676416⟩, 30, [], 30⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146264914 9663676416 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 127096 (mod 8388608): B = 146414674 (mod 9663676416), clock 30, endpoint 17609462 + 1162261467 z. -/
def route492 : Chain :=
  ⟨⟨146414674, 9663676416⟩, 30, [], 30⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146414674 9663676416 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 127407 (mod 8388608): B = 146772946 (mod 9663676416), clock 30, endpoint 52957658 + 3486784401 z. -/
def route493 : Chain :=
  ⟨⟨146772946, 9663676416⟩, 30, [], 30⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146772946 9663676416 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 127422 (mod 8388608): B = 146790226 (mod 9663676416), clock 30, endpoint 5884877 + 387420489 z. -/
def route494 : Chain :=
  ⟨⟨146790226, 9663676416⟩, 30, [], 30⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146790226 9663676416 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 127601 (mod 8388608): B = 146996434 (mod 9663676416), clock 30, endpoint 17679431 + 1162261467 z. -/
def route495 : Chain :=
  ⟨⟨146996434, 9663676416⟩, 30, [], 30⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146996434 9663676416 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 127720 (mod 8388608): B = 147133522 (mod 9663676416), clock 30, endpoint 1966214 + 129140163 z. -/
def route496 : Chain :=
  ⟨⟨147133522, 9663676416⟩, 30, [], 30⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147133522 9663676416 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 127726 (mod 8388608): B = 147140434 (mod 9663676416), clock 30, endpoint 5898917 + 387420489 z. -/
def route497 : Chain :=
  ⟨⟨147140434, 9663676416⟩, 30, [], 30⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147140434 9663676416 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 128062 (mod 8388608): B = 147527506 (mod 9663676416), clock 30, endpoint 1971479 + 129140163 z. -/
def route498 : Chain :=
  ⟨⟨147527506, 9663676416⟩, 30, [], 30⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147527506 9663676416 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 128258 (mod 8388608): B = 147753298 (mod 9663676416), clock 30, endpoint 5923487 + 387420489 z. -/
def route499 : Chain :=
  ⟨⟨147753298, 9663676416⟩, 30, [], 30⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147753298 9663676416 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 128275 (mod 8388608): B = 147772882 (mod 9663676416), clock 30, endpoint 658253 + 43046721 z. -/
def route500 : Chain :=
  ⟨⟨147772882, 9663676416⟩, 30, [], 30⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147772882 9663676416 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 128383 (mod 8388608): B = 147897298 (mod 9663676416), clock 30, endpoint 17787782 + 1162261467 z. -/
def route501 : Chain :=
  ⟨⟨147897298, 9663676416⟩, 30, [], 30⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147897298 9663676416 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 128551 (mod 8388608): B = 148090834 (mod 9663676416), clock 30, endpoint 17811056 + 1162261467 z. -/
def route502 : Chain :=
  ⟨⟨148090834, 9663676416⟩, 30, [], 30⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148090834 9663676416 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 128600 (mod 8388608): B = 148147282 (mod 9663676416), clock 30, endpoint 5939282 + 387420489 z. -/
def route503 : Chain :=
  ⟨⟨148147282, 9663676416⟩, 30, [], 30⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148147282 9663676416 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 128729 (mod 8388608): B = 148295890 (mod 9663676416), clock 30, endpoint 5945240 + 387420489 z. -/
def route504 : Chain :=
  ⟨⟨148295890, 9663676416⟩, 30, [], 30⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148295890 9663676416 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 129234 (mod 8388608): B = 148877650 (mod 9663676416), clock 30, endpoint 53717060 + 3486784401 z. -/
def route505 : Chain :=
  ⟨⟨148877650, 9663676416⟩, 30, [], 30⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148877650 9663676416 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 129719 (mod 8388608): B = 149436370 (mod 9663676416), clock 30, endpoint 17972885 + 1162261467 z. -/
def route506 : Chain :=
  ⟨⟨149436370, 9663676416⟩, 30, [], 30⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149436370 9663676416 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 129873 (mod 8388608): B = 149613778 (mod 9663676416), clock 30, endpoint 53982665 + 3486784401 z. -/
def route507 : Chain :=
  ⟨⟨149613778, 9663676416⟩, 30, [], 30⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149613778 9663676416 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 129910 (mod 8388608): B = 149656402 (mod 9663676416), clock 30, endpoint 1999928 + 129140163 z. -/
def route508 : Chain :=
  ⟨⟨149656402, 9663676416⟩, 30, [], 30⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149656402 9663676416 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 130056 (mod 8388608): B = 149824594 (mod 9663676416), clock 30, endpoint 18019577 + 1162261467 z. -/
def route509 : Chain :=
  ⟨⟨149824594, 9663676416⟩, 30, [], 30⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149824594 9663676416 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 130099 (mod 8388608): B = 149874130 (mod 9663676416), clock 30, endpoint 18025535 + 1162261467 z. -/
def route510 : Chain :=
  ⟨⟨149874130, 9663676416⟩, 30, [], 30⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149874130 9663676416 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 131414 (mod 8388608): B = 151389010 (mod 9663676416), clock 30, endpoint 18207731 + 1162261467 z. -/
def route511 : Chain :=
  ⟨⟨151389010, 9663676416⟩, 30, [], 30⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151389010 9663676416 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 131910 (mod 8388608): B = 151960402 (mod 9663676416), clock 30, endpoint 18276455 + 1162261467 z. -/
def route512 : Chain :=
  ⟨⟨151960402, 9663676416⟩, 30, [], 30⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151960402 9663676416 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 132017 (mod 8388608): B = 152083666 (mod 9663676416), clock 30, endpoint 164621504 + 10460353203 z. -/
def route513 : Chain :=
  ⟨⟨152083666, 9663676416⟩, 30, [], 30⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 152083666 9663676416 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 132038 (mod 8388608): B = 152107858 (mod 9663676416), clock 30, endpoint 2032688 + 129140163 z. -/
def route514 : Chain :=
  ⟨⟨152107858, 9663676416⟩, 30, [], 30⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 152107858 9663676416 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 132042 (mod 8388608): B = 152112466 (mod 9663676416), clock 30, endpoint 54884225 + 3486784401 z. -/
def route515 : Chain :=
  ⟨⟨152112466, 9663676416⟩, 30, [], 30⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 152112466 9663676416 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 132506 (mod 8388608): B = 152646994 (mod 9663676416), clock 30, endpoint 18359030 + 1162261467 z. -/
def route516 : Chain :=
  ⟨⟨152646994, 9663676416⟩, 30, [], 30⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 152646994 9663676416 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 133054 (mod 8388608): B = 153278290 (mod 9663676416), clock 30, endpoint 6144986 + 387420489 z. -/
def route517 : Chain :=
  ⟨⟨153278290, 9663676416⟩, 30, [], 30⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 153278290 9663676416 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 133978 (mod 8388608): B = 154342738 (mod 9663676416), clock 30, endpoint 18562979 + 1162261467 z. -/
def route518 : Chain :=
  ⟨⟨154342738, 9663676416⟩, 30, [], 30⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 154342738 9663676416 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 133993 (mod 8388608): B = 154360018 (mod 9663676416), clock 30, endpoint 18565058 + 1162261467 z. -/
def route519 : Chain :=
  ⟨⟨154360018, 9663676416⟩, 30, [], 30⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 154360018 9663676416 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 134014 (mod 8388608): B = 154384210 (mod 9663676416), clock 30, endpoint 2063108 + 129140163 z. -/
def route520 : Chain :=
  ⟨⟨154384210, 9663676416⟩, 30, [], 30⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 154384210 9663676416 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 134680 (mod 8388608): B = 155151442 (mod 9663676416), clock 30, endpoint 55980728 + 3486784401 z. -/
def route521 : Chain :=
  ⟨⟨155151442, 9663676416⟩, 30, [], 30⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 155151442 9663676416 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 134955 (mod 8388608): B = 155468242 (mod 9663676416), clock 30, endpoint 18698345 + 1162261467 z. -/
def route522 : Chain :=
  ⟨⟨155468242, 9663676416⟩, 30, [], 30⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 155468242 9663676416 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 136109 (mod 8388608): B = 156797650 (mod 9663676416), clock 30, endpoint 6286079 + 387420489 z. -/
def route523 : Chain :=
  ⟨⟨156797650, 9663676416⟩, 30, [], 30⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 156797650 9663676416 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 136296 (mod 8388608): B = 157013074 (mod 9663676416), clock 30, endpoint 18884144 + 1162261467 z. -/
def route524 : Chain :=
  ⟨⟨157013074, 9663676416⟩, 30, [], 30⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 157013074 9663676416 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 136490 (mod 8388608): B = 157236562 (mod 9663676416), clock 30, endpoint 56733068 + 3486784401 z. -/
def route525 : Chain :=
  ⟨⟨157236562, 9663676416⟩, 30, [], 30⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 157236562 9663676416 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 136638 (mod 8388608): B = 157407058 (mod 9663676416), clock 30, endpoint 18931529 + 1162261467 z. -/
def route526 : Chain :=
  ⟨⟨157407058, 9663676416⟩, 30, [], 30⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 157407058 9663676416 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 136839 (mod 8388608): B = 157638610 (mod 9663676416), clock 30, endpoint 6319793 + 387420489 z. -/
def route527 : Chain :=
  ⟨⟨157638610, 9663676416⟩, 30, [], 30⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 157638610 9663676416 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 137071 (mod 8388608): B = 157905874 (mod 9663676416), clock 30, endpoint 18991523 + 1162261467 z. -/
def route528 : Chain :=
  ⟨⟨157905874, 9663676416⟩, 30, [], 30⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 157905874 9663676416 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 137622 (mod 8388608): B = 158540626 (mod 9663676416), clock 30, endpoint 6355955 + 387420489 z. -/
def route529 : Chain :=
  ⟨⟨158540626, 9663676416⟩, 30, [], 30⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 158540626 9663676416 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 138040 (mod 8388608): B = 159022162 (mod 9663676416), clock 30, endpoint 6375260 + 387420489 z. -/
def route530 : Chain :=
  ⟨⟨159022162, 9663676416⟩, 30, [], 30⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 159022162 9663676416 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 138087 (mod 8388608): B = 159076306 (mod 9663676416), clock 30, endpoint 2125811 + 129140163 z. -/
def route531 : Chain :=
  ⟨⟨159076306, 9663676416⟩, 30, [], 30⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 159076306 9663676416 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 138143 (mod 8388608): B = 159140818 (mod 9663676416), clock 30, endpoint 19140050 + 1162261467 z. -/
def route532 : Chain :=
  ⟨⟨159140818, 9663676416⟩, 30, [], 30⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 159140818 9663676416 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 138310 (mod 8388608): B = 159333202 (mod 9663676416), clock 30, endpoint 19163189 + 1162261467 z. -/
def route533 : Chain :=
  ⟨⟨159333202, 9663676416⟩, 30, [], 30⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 159333202 9663676416 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 138843 (mod 8388608): B = 159947218 (mod 9663676416), clock 30, endpoint 6412346 + 387420489 z. -/
def route534 : Chain :=
  ⟨⟨159947218, 9663676416⟩, 30, [], 30⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 159947218 9663676416 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 139099 (mod 8388608): B = 160242130 (mod 9663676416), clock 30, endpoint 2141390 + 129140163 z. -/
def route535 : Chain :=
  ⟨⟨160242130, 9663676416⟩, 30, [], 30⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 160242130 9663676416 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 139496 (mod 8388608): B = 160699474 (mod 9663676416), clock 30, endpoint 173947601 + 10460353203 z. -/
def route536 : Chain :=
  ⟨⟨160699474, 9663676416⟩, 30, [], 30⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 160699474 9663676416 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 139655 (mod 8388608): B = 160882642 (mod 9663676416), clock 30, endpoint 19349543 + 1162261467 z. -/
def route537 : Chain :=
  ⟨⟨160882642, 9663676416⟩, 30, [], 30⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 160882642 9663676416 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 140651 (mod 8388608): B = 162030034 (mod 9663676416), clock 30, endpoint 19487540 + 1162261467 z. -/
def route538 : Chain :=
  ⟨⟨162030034, 9663676416⟩, 30, [], 30⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 162030034 9663676416 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 140903 (mod 8388608): B = 162320338 (mod 9663676416), clock 30, endpoint 175702088 + 10460353203 z. -/
def route539 : Chain :=
  ⟨⟨162320338, 9663676416⟩, 30, [], 30⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 162320338 9663676416 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 141075 (mod 8388608): B = 162518482 (mod 9663676416), clock 30, endpoint 2171810 + 129140163 z. -/
def route540 : Chain :=
  ⟨⟨162518482, 9663676416⟩, 30, [], 30⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 162518482 9663676416 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 141141 (mod 8388608): B = 162594514 (mod 9663676416), clock 30, endpoint 6518477 + 387420489 z. -/
def route541 : Chain :=
  ⟨⟨162594514, 9663676416⟩, 30, [], 30⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 162594514 9663676416 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 141878 (mod 8388608): B = 163443538 (mod 9663676416), clock 30, endpoint 6552515 + 387420489 z. -/
def route542 : Chain :=
  ⟨⟨163443538, 9663676416⟩, 30, [], 30⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 163443538 9663676416 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 141940 (mod 8388608): B = 163514962 (mod 9663676416), clock 30, endpoint 19666133 + 1162261467 z. -/
def route543 : Chain :=
  ⟨⟨163514962, 9663676416⟩, 30, [], 30⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 163514962 9663676416 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 141970 (mod 8388608): B = 163549522 (mod 9663676416), clock 30, endpoint 59010869 + 3486784401 z. -/
def route544 : Chain :=
  ⟨⟨163549522, 9663676416⟩, 30, [], 30⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 163549522 9663676416 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 142350 (mod 8388608): B = 163987282 (mod 9663676416), clock 30, endpoint 59168819 + 3486784401 z. -/
def route545 : Chain :=
  ⟨⟨163987282, 9663676416⟩, 30, [], 30⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 163987282 9663676416 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 142872 (mod 8388608): B = 164588626 (mod 9663676416), clock 30, endpoint 59385791 + 3486784401 z. -/
def route546 : Chain :=
  ⟨⟨164588626, 9663676416⟩, 30, [], 30⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 164588626 9663676416 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 142992 (mod 8388608): B = 164726866 (mod 9663676416), clock 30, endpoint 19811891 + 1162261467 z. -/
def route547 : Chain :=
  ⟨⟨164726866, 9663676416⟩, 30, [], 30⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 164726866 9663676416 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 143106 (mod 8388608): B = 164858194 (mod 9663676416), clock 30, endpoint 19827686 + 1162261467 z. -/
def route548 : Chain :=
  ⟨⟨164858194, 9663676416⟩, 30, [], 30⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 164858194 9663676416 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 143127 (mod 8388608): B = 164882386 (mod 9663676416), clock 30, endpoint 2203400 + 129140163 z. -/
def route549 : Chain :=
  ⟨⟨164882386, 9663676416⟩, 30, [], 30⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 164882386 9663676416 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 143208 (mod 8388608): B = 164975698 (mod 9663676416), clock 30, endpoint 6613940 + 387420489 z. -/
def route550 : Chain :=
  ⟨⟨164975698, 9663676416⟩, 30, [], 30⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 164975698 9663676416 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 143220 (mod 8388608): B = 164989522 (mod 9663676416), clock 30, endpoint 19843481 + 1162261467 z. -/
def route551 : Chain :=
  ⟨⟨164989522, 9663676416⟩, 30, [], 30⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 164989522 9663676416 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 143634 (mod 8388608): B = 165466450 (mod 9663676416), clock 30, endpoint 6633614 + 387420489 z. -/
def route552 : Chain :=
  ⟨⟨165466450, 9663676416⟩, 30, [], 30⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 165466450 9663676416 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 143735 (mod 8388608): B = 165582802 (mod 9663676416), clock 30, endpoint 2212760 + 129140163 z. -/
def route553 : Chain :=
  ⟨⟨165582802, 9663676416⟩, 30, [], 30⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 165582802 9663676416 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 143775 (mod 8388608): B = 165628882 (mod 9663676416), clock 30, endpoint 19920377 + 1162261467 z. -/
def route554 : Chain :=
  ⟨⟨165628882, 9663676416⟩, 30, [], 30⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 165628882 9663676416 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 144014 (mod 8388608): B = 165904210 (mod 9663676416), clock 30, endpoint 6651164 + 387420489 z. -/
def route555 : Chain :=
  ⟨⟨165904210, 9663676416⟩, 30, [], 30⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 165904210 9663676416 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 144584 (mod 8388608): B = 166560850 (mod 9663676416), clock 30, endpoint 6677489 + 387420489 z. -/
def route556 : Chain :=
  ⟨⟨166560850, 9663676416⟩, 30, [], 30⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 166560850 9663676416 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 144839 (mod 8388608): B = 166854610 (mod 9663676416), clock 30, endpoint 20067797 + 1162261467 z. -/
def route557 : Chain :=
  ⟨⟨166854610, 9663676416⟩, 30, [], 30⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 166854610 9663676416 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 144941 (mod 8388608): B = 166972114 (mod 9663676416), clock 30, endpoint 2231327 + 129140163 z. -/
def route558 : Chain :=
  ⟨⟨166972114, 9663676416⟩, 30, [], 30⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 166972114 9663676416 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 145328 (mod 8388608): B = 167417938 (mod 9663676416), clock 30, endpoint 20135549 + 1162261467 z. -/
def route559 : Chain :=
  ⟨⟨167417938, 9663676416⟩, 30, [], 30⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 167417938 9663676416 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 145635 (mod 8388608): B = 167771602 (mod 9663676416), clock 30, endpoint 2242010 + 129140163 z. -/
def route560 : Chain :=
  ⟨⟨167771602, 9663676416⟩, 30, [], 30⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 167771602 9663676416 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 145637 (mod 8388608): B = 167773906 (mod 9663676416), clock 30, endpoint 20178362 + 1162261467 z. -/
def route561 : Chain :=
  ⟨⟨167773906, 9663676416⟩, 30, [], 30⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 167773906 9663676416 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 147018 (mod 8388608): B = 169364818 (mod 9663676416), clock 30, endpoint 20369702 + 1162261467 z. -/
def route562 : Chain :=
  ⟨⟨169364818, 9663676416⟩, 30, [], 30⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 169364818 9663676416 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 147208 (mod 8388608): B = 169583698 (mod 9663676416), clock 30, endpoint 20396027 + 1162261467 z. -/
def route563 : Chain :=
  ⟨⟨169583698, 9663676416⟩, 30, [], 30⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 169583698 9663676416 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 147214 (mod 8388608): B = 169590610 (mod 9663676416), clock 30, endpoint 2266319 + 129140163 z. -/
def route564 : Chain :=
  ⟨⟨169590610, 9663676416⟩, 30, [], 30⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 169590610 9663676416 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 147327 (mod 8388608): B = 169720786 (mod 9663676416), clock 30, endpoint 756020 + 43046721 z. -/
def route565 : Chain :=
  ⟨⟨169720786, 9663676416⟩, 30, [], 30⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 169720786 9663676416 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 147332 (mod 8388608): B = 169726546 (mod 9663676416), clock 30, endpoint 20413208 + 1162261467 z. -/
def route566 : Chain :=
  ⟨⟨169726546, 9663676416⟩, 30, [], 30⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 169726546 9663676416 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 147507 (mod 8388608): B = 169928146 (mod 9663676416), clock 30, endpoint 183937088 + 10460353203 z. -/
def route567 : Chain :=
  ⟨⟨169928146, 9663676416⟩, 30, [], 30⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 169928146 9663676416 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 147742 (mod 8388608): B = 170198866 (mod 9663676416), clock 30, endpoint 20470016 + 1162261467 z. -/
def route568 : Chain :=
  ⟨⟨170198866, 9663676416⟩, 30, [], 30⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 170198866 9663676416 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 148103 (mod 8388608): B = 170614738 (mod 9663676416), clock 30, endpoint 6840011 + 387420489 z. -/
def route569 : Chain :=
  ⟨⟨170614738, 9663676416⟩, 30, [], 30⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 170614738 9663676416 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 148514 (mod 8388608): B = 171088210 (mod 9663676416), clock 30, endpoint 61730930 + 3486784401 z. -/
def route570 : Chain :=
  ⟨⟨171088210, 9663676416⟩, 30, [], 30⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 171088210 9663676416 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 148953 (mod 8388608): B = 171593938 (mod 9663676416), clock 30, endpoint 6879269 + 387420489 z. -/
def route571 : Chain :=
  ⟨⟨171593938, 9663676416⟩, 30, [], 30⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 171593938 9663676416 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 149352 (mod 8388608): B = 172053586 (mod 9663676416), clock 30, endpoint 2299232 + 129140163 z. -/
def route572 : Chain :=
  ⟨⟨172053586, 9663676416⟩, 30, [], 30⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 172053586 9663676416 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 149596 (mod 8388608): B = 172334674 (mod 9663676416), clock 30, endpoint 20726891 + 1162261467 z. -/
def route573 : Chain :=
  ⟨⟨172334674, 9663676416⟩, 30, [], 30⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 172334674 9663676416 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 149863 (mod 8388608): B = 172642258 (mod 9663676416), clock 30, endpoint 20763884 + 1162261467 z. -/
def route574 : Chain :=
  ⟨⟨172642258, 9663676416⟩, 30, [], 30⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 172642258 9663676416 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 150620 (mod 8388608): B = 173514322 (mod 9663676416), clock 30, endpoint 2318753 + 129140163 z. -/
def route575 : Chain :=
  ⟨⟨173514322, 9663676416⟩, 30, [], 30⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 173514322 9663676416 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 150889 (mod 8388608): B = 173824210 (mod 9663676416), clock 30, endpoint 20906039 + 1162261467 z. -/
def route576 : Chain :=
  ⟨⟨173824210, 9663676416⟩, 30, [], 30⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 173824210 9663676416 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 151219 (mod 8388608): B = 174204370 (mod 9663676416), clock 30, endpoint 6983921 + 387420489 z. -/
def route577 : Chain :=
  ⟨⟨174204370, 9663676416⟩, 30, [], 30⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 174204370 9663676416 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 151295 (mod 8388608): B = 174291922 (mod 9663676416), clock 30, endpoint 6987431 + 387420489 z. -/
def route578 : Chain :=
  ⟨⟨174291922, 9663676416⟩, 30, [], 30⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 174291922 9663676416 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 151335 (mod 8388608): B = 174338002 (mod 9663676416), clock 30, endpoint 20967833 + 1162261467 z. -/
def route579 : Chain :=
  ⟨⟨174338002, 9663676416⟩, 30, [], 30⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 174338002 9663676416 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 151365 (mod 8388608): B = 174372562 (mod 9663676416), clock 30, endpoint 258914 + 14348907 z. -/
def route580 : Chain :=
  ⟨⟨174372562, 9663676416⟩, 30, [], 30⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 174372562 9663676416 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 151668 (mod 8388608): B = 174721618 (mod 9663676416), clock 30, endpoint 63041915 + 3486784401 z. -/
def route581 : Chain :=
  ⟨⟨174721618, 9663676416⟩, 30, [], 30⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 174721618 9663676416 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 151670 (mod 8388608): B = 174723922 (mod 9663676416), clock 30, endpoint 2334917 + 129140163 z. -/
def route582 : Chain :=
  ⟨⟨174723922, 9663676416⟩, 30, [], 30⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 174723922 9663676416 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 151699 (mod 8388608): B = 174757330 (mod 9663676416), clock 30, endpoint 21018266 + 1162261467 z. -/
def route583 : Chain :=
  ⟨⟨174757330, 9663676416⟩, 30, [], 30⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 174757330 9663676416 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 151710 (mod 8388608): B = 174770002 (mod 9663676416), clock 30, endpoint 21019790 + 1162261467 z. -/
def route584 : Chain :=
  ⟨⟨174770002, 9663676416⟩, 30, [], 30⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 174770002 9663676416 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 151903 (mod 8388608): B = 174992338 (mod 9663676416), clock 30, endpoint 7015511 + 387420489 z. -/
def route585 : Chain :=
  ⟨⟨174992338, 9663676416⟩, 30, [], 30⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 174992338 9663676416 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 151938 (mod 8388608): B = 175032658 (mod 9663676416), clock 30, endpoint 21051380 + 1162261467 z. -/
def route586 : Chain :=
  ⟨⟨175032658, 9663676416⟩, 30, [], 30⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 175032658 9663676416 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 152014 (mod 8388608): B = 175120210 (mod 9663676416), clock 30, endpoint 21061910 + 1162261467 z. -/
def route587 : Chain :=
  ⟨⟨175120210, 9663676416⟩, 30, [], 30⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 175120210 9663676416 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 152187 (mod 8388608): B = 175319506 (mod 9663676416), clock 30, endpoint 780959 + 43046721 z. -/
def route588 : Chain :=
  ⟨⟨175319506, 9663676416⟩, 30, [], 30⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 175319506 9663676416 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 152561 (mod 8388608): B = 175750354 (mod 9663676416), clock 30, endpoint 21137699 + 1162261467 z. -/
def route589 : Chain :=
  ⟨⟨175750354, 9663676416⟩, 30, [], 30⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 175750354 9663676416 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 152622 (mod 8388608): B = 175820626 (mod 9663676416), clock 30, endpoint 21146150 + 1162261467 z. -/
def route590 : Chain :=
  ⟨⟨175820626, 9663676416⟩, 30, [], 30⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 175820626 9663676416 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 152664 (mod 8388608): B = 175869010 (mod 9663676416), clock 30, endpoint 63455906 + 3486784401 z. -/
def route591 : Chain :=
  ⟨⟨175869010, 9663676416⟩, 30, [], 30⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 175869010 9663676416 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 152709 (mod 8388608): B = 175920850 (mod 9663676416), clock 30, endpoint 7052735 + 387420489 z. -/
def route592 : Chain :=
  ⟨⟨175920850, 9663676416⟩, 30, [], 30⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 175920850 9663676416 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 152903 (mod 8388608): B = 176144338 (mod 9663676416), clock 30, endpoint 21185084 + 1162261467 z. -/
def route593 : Chain :=
  ⟨⟨176144338, 9663676416⟩, 30, [], 30⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 176144338 9663676416 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 153302 (mod 8388608): B = 176603986 (mod 9663676416), clock 30, endpoint 7080122 + 387420489 z. -/
def route594 : Chain :=
  ⟨⟨176603986, 9663676416⟩, 30, [], 30⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 176603986 9663676416 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 153349 (mod 8388608): B = 176658130 (mod 9663676416), clock 30, endpoint 2360765 + 129140163 z. -/
def route595 : Chain :=
  ⟨⟨176658130, 9663676416⟩, 30, [], 30⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 176658130 9663676416 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 153454 (mod 8388608): B = 176779090 (mod 9663676416), clock 30, endpoint 7087142 + 387420489 z. -/
def route596 : Chain :=
  ⟨⟨176779090, 9663676416⟩, 30, [], 30⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 176779090 9663676416 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 153507 (mod 8388608): B = 176840146 (mod 9663676416), clock 30, endpoint 7089590 + 387420489 z. -/
def route597 : Chain :=
  ⟨⟨176840146, 9663676416⟩, 30, [], 30⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 176840146 9663676416 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 153670 (mod 8388608): B = 177027922 (mod 9663676416), clock 30, endpoint 21291356 + 1162261467 z. -/
def route598 : Chain :=
  ⟨⟨177027922, 9663676416⟩, 30, [], 30⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 177027922 9663676416 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 153867 (mod 8388608): B = 177254866 (mod 9663676416), clock 30, endpoint 2368739 + 129140163 z. -/
def route599 : Chain :=
  ⟨⟨177254866, 9663676416⟩, 30, [], 30⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 177254866 9663676416 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 154083 (mod 8388608): B = 177503698 (mod 9663676416), clock 30, endpoint 7116194 + 387420489 z. -/
def route600 : Chain :=
  ⟨⟨177503698, 9663676416⟩, 30, [], 30⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 177503698 9663676416 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 154545 (mod 8388608): B = 178035922 (mod 9663676416), clock 30, endpoint 21412586 + 1162261467 z. -/
def route601 : Chain :=
  ⟨⟨178035922, 9663676416⟩, 30, [], 30⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 178035922 9663676416 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 154627 (mod 8388608): B = 178130386 (mod 9663676416), clock 30, endpoint 2380439 + 129140163 z. -/
def route602 : Chain :=
  ⟨⟨178130386, 9663676416⟩, 30, [], 30⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 178130386 9663676416 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 154834 (mod 8388608): B = 178368850 (mod 9663676416), clock 30, endpoint 193073645 + 10460353203 z. -/
def route603 : Chain :=
  ⟨⟨178368850, 9663676416⟩, 30, [], 30⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 178368850 9663676416 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 155027 (mod 8388608): B = 178591186 (mod 9663676416), clock 30, endpoint 7159790 + 387420489 z. -/
def route604 : Chain :=
  ⟨⟨178591186, 9663676416⟩, 30, [], 30⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 178591186 9663676416 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 155045 (mod 8388608): B = 178611922 (mod 9663676416), clock 30, endpoint 2386874 + 129140163 z. -/
def route605 : Chain :=
  ⟨⟨178611922, 9663676416⟩, 30, [], 30⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 178611922 9663676416 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 155301 (mod 8388608): B = 178906834 (mod 9663676416), clock 30, endpoint 2390816 + 129140163 z. -/
def route606 : Chain :=
  ⟨⟨178906834, 9663676416⟩, 30, [], 30⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 178906834 9663676416 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 156017 (mod 8388608): B = 179731666 (mod 9663676416), clock 30, endpoint 21616535 + 1162261467 z. -/
def route607 : Chain :=
  ⟨⟨179731666, 9663676416⟩, 30, [], 30⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 179731666 9663676416 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 156115 (mod 8388608): B = 179844562 (mod 9663676416), clock 30, endpoint 21630113 + 1162261467 z. -/
def route608 : Chain :=
  ⟨⟨179844562, 9663676416⟩, 30, [], 30⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 179844562 9663676416 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 156145 (mod 8388608): B = 179879122 (mod 9663676416), clock 30, endpoint 64902809 + 3486784401 z. -/
def route609 : Chain :=
  ⟨⟨179879122, 9663676416⟩, 30, [], 30⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 179879122 9663676416 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 157076 (mod 8388608): B = 180951634 (mod 9663676416), clock 30, endpoint 21763262 + 1162261467 z. -/
def route610 : Chain :=
  ⟨⟨180951634, 9663676416⟩, 30, [], 30⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 180951634 9663676416 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 157591 (mod 8388608): B = 181544914 (mod 9663676416), clock 30, endpoint 2426069 + 129140163 z. -/
def route611 : Chain :=
  ⟨⟨181544914, 9663676416⟩, 30, [], 30⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 181544914 9663676416 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 157650 (mod 8388608): B = 181612882 (mod 9663676416), clock 30, endpoint 65528372 + 3486784401 z. -/
def route612 : Chain :=
  ⟨⟨181612882, 9663676416⟩, 30, [], 30⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 181612882 9663676416 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 157717 (mod 8388608): B = 181690066 (mod 9663676416), clock 30, endpoint 7284026 + 387420489 z. -/
def route613 : Chain :=
  ⟨⟨181690066, 9663676416⟩, 30, [], 30⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 181690066 9663676416 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 157819 (mod 8388608): B = 181807570 (mod 9663676416), clock 30, endpoint 2429579 + 129140163 z. -/
def route614 : Chain :=
  ⟨⟨181807570, 9663676416⟩, 30, [], 30⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 181807570 9663676416 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 158144 (mod 8388608): B = 182181970 (mod 9663676416), clock 30, endpoint 65733707 + 3486784401 z. -/
def route615 : Chain :=
  ⟨⟨182181970, 9663676416⟩, 30, [], 30⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 182181970 9663676416 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 158254 (mod 8388608): B = 182308690 (mod 9663676416), clock 30, endpoint 21926477 + 1162261467 z. -/
def route616 : Chain :=
  ⟨⟨182308690, 9663676416⟩, 30, [], 30⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 182308690 9663676416 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 158341 (mod 8388608): B = 182408914 (mod 9663676416), clock 30, endpoint 7312844 + 387420489 z. -/
def route617 : Chain :=
  ⟨⟨182408914, 9663676416⟩, 30, [], 30⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 182408914 9663676416 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 158402 (mod 8388608): B = 182479186 (mod 9663676416), clock 30, endpoint 7315661 + 387420489 z. -/
def route618 : Chain :=
  ⟨⟨182479186, 9663676416⟩, 30, [], 30⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 182479186 9663676416 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 158760 (mod 8388608): B = 182891602 (mod 9663676416), clock 30, endpoint 21996584 + 1162261467 z. -/
def route619 : Chain :=
  ⟨⟨182891602, 9663676416⟩, 30, [], 30⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 182891602 9663676416 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 158824 (mod 8388608): B = 182965330 (mod 9663676416), clock 30, endpoint 22005452 + 1162261467 z. -/
def route620 : Chain :=
  ⟨⟨182965330, 9663676416⟩, 30, [], 30⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 182965330 9663676416 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 159040 (mod 8388608): B = 183214162 (mod 9663676416), clock 30, endpoint 7345127 + 387420489 z. -/
def route621 : Chain :=
  ⟨⟨183214162, 9663676416⟩, 30, [], 30⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 183214162 9663676416 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 159071 (mod 8388608): B = 183249874 (mod 9663676416), clock 30, endpoint 66119024 + 3486784401 z. -/
def route622 : Chain :=
  ⟨⟨183249874, 9663676416⟩, 30, [], 30⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 183249874 9663676416 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 159122 (mod 8388608): B = 183308626 (mod 9663676416), clock 30, endpoint 66140219 + 3486784401 z. -/
def route623 : Chain :=
  ⟨⟨183308626, 9663676416⟩, 30, [], 30⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 183308626 9663676416 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 159466 (mod 8388608): B = 183704914 (mod 9663676416), clock 30, endpoint 7364801 + 387420489 z. -/
def route624 : Chain :=
  ⟨⟨183704914, 9663676416⟩, 30, [], 30⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 183704914 9663676416 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 159700 (mod 8388608): B = 183974482 (mod 9663676416), clock 30, endpoint 22126823 + 1162261467 z. -/
def route625 : Chain :=
  ⟨⟨183974482, 9663676416⟩, 30, [], 30⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 183974482 9663676416 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 160063 (mod 8388608): B = 184392658 (mod 9663676416), clock 30, endpoint 22177118 + 1162261467 z. -/
def route626 : Chain :=
  ⟨⟨184392658, 9663676416⟩, 30, [], 30⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 184392658 9663676416 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 160294 (mod 8388608): B = 184658770 (mod 9663676416), clock 30, endpoint 7403042 + 387420489 z. -/
def route627 : Chain :=
  ⟨⟨184658770, 9663676416⟩, 30, [], 30⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 184658770 9663676416 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 160302 (mod 8388608): B = 184667986 (mod 9663676416), clock 30, endpoint 7403411 + 387420489 z. -/
def route628 : Chain :=
  ⟨⟨184667986, 9663676416⟩, 30, [], 30⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 184667986 9663676416 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 160400 (mod 8388608): B = 184780882 (mod 9663676416), clock 30, endpoint 22223810 + 1162261467 z. -/
def route629 : Chain :=
  ⟨⟨184780882, 9663676416⟩, 30, [], 30⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 184780882 9663676416 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 160519 (mod 8388608): B = 184917970 (mod 9663676416), clock 30, endpoint 22240298 + 1162261467 z. -/
def route630 : Chain :=
  ⟨⟨184917970, 9663676416⟩, 30, [], 30⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 184917970 9663676416 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 161125 (mod 8388608): B = 185616082 (mod 9663676416), clock 30, endpoint 2480474 + 129140163 z. -/
def route631 : Chain :=
  ⟨⟨185616082, 9663676416⟩, 30, [], 30⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 185616082 9663676416 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 161172 (mod 8388608): B = 185670226 (mod 9663676416), clock 30, endpoint 22330772 + 1162261467 z. -/
def route632 : Chain :=
  ⟨⟨185670226, 9663676416⟩, 30, [], 30⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 185670226 9663676416 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 161662 (mod 8388608): B = 186234706 (mod 9663676416), clock 30, endpoint 7466222 + 387420489 z. -/
def route633 : Chain :=
  ⟨⟨186234706, 9663676416⟩, 30, [], 30⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 186234706 9663676416 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 162270 (mod 8388608): B = 186935122 (mod 9663676416), clock 30, endpoint 67448720 + 3486784401 z. -/
def route634 : Chain :=
  ⟨⟨186935122, 9663676416⟩, 30, [], 30⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 186935122 9663676416 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 162871 (mod 8388608): B = 187627474 (mod 9663676416), clock 30, endpoint 7522058 + 387420489 z. -/
def route635 : Chain :=
  ⟨⟨187627474, 9663676416⟩, 30, [], 30⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 187627474 9663676416 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 163251 (mod 8388608): B = 188065234 (mod 9663676416), clock 30, endpoint 7539608 + 387420489 z. -/
def route636 : Chain :=
  ⟨⟨188065234, 9663676416⟩, 30, [], 30⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 188065234 9663676416 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 163382 (mod 8388608): B = 188216146 (mod 9663676416), clock 30, endpoint 22636973 + 1162261467 z. -/
def route637 : Chain :=
  ⟨⟨188216146, 9663676416⟩, 30, [], 30⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 188216146 9663676416 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 164158 (mod 8388608): B = 189110098 (mod 9663676416), clock 30, endpoint 2527166 + 129140163 z. -/
def route638 : Chain :=
  ⟨⟨189110098, 9663676416⟩, 30, [], 30⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 189110098 9663676416 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 164593 (mod 8388608): B = 189611218 (mod 9663676416), clock 30, endpoint 205242842 + 10460353203 z. -/
def route639 : Chain :=
  ⟨⟨189611218, 9663676416⟩, 30, [], 30⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 189611218 9663676416 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 165184 (mod 8388608): B = 190292050 (mod 9663676416), clock 30, endpoint 2542961 + 129140163 z. -/
def route640 : Chain :=
  ⟨⟨190292050, 9663676416⟩, 30, [], 30⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 190292050 9663676416 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 165797 (mod 8388608): B = 190998226 (mod 9663676416), clock 30, endpoint 7657193 + 387420489 z. -/
def route641 : Chain :=
  ⟨⟨190998226, 9663676416⟩, 30, [], 30⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 190998226 9663676416 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 166407 (mod 8388608): B = 191700946 (mod 9663676416), clock 30, endpoint 23056094 + 1162261467 z. -/
def route642 : Chain :=
  ⟨⟨191700946, 9663676416⟩, 30, [], 30⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 191700946 9663676416 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 166961 (mod 8388608): B = 192339154 (mod 9663676416), clock 30, endpoint 23132852 + 1162261467 z. -/
def route643 : Chain :=
  ⟨⟨192339154, 9663676416⟩, 30, [], 30⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 192339154 9663676416 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 167211 (mod 8388608): B = 192627154 (mod 9663676416), clock 30, endpoint 7722497 + 387420489 z. -/
def route644 : Chain :=
  ⟨⟨192627154, 9663676416⟩, 30, [], 30⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 192627154 9663676416 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 167314 (mod 8388608): B = 192745810 (mod 9663676416), clock 30, endpoint 23181761 + 1162261467 z. -/
def route645 : Chain :=
  ⟨⟨192745810, 9663676416⟩, 30, [], 30⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 192745810 9663676416 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 167367 (mod 8388608): B = 192806866 (mod 9663676416), clock 30, endpoint 23189105 + 1162261467 z. -/
def route646 : Chain :=
  ⟨⟨192806866, 9663676416⟩, 30, [], 30⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 192806866 9663676416 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 167697 (mod 8388608): B = 193187026 (mod 9663676416), clock 30, endpoint 7744943 + 387420489 z. -/
def route647 : Chain :=
  ⟨⟨193187026, 9663676416⟩, 30, [], 30⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193187026 9663676416 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 167846 (mod 8388608): B = 193358674 (mod 9663676416), clock 30, endpoint 23255471 + 1162261467 z. -/
def route648 : Chain :=
  ⟨⟨193358674, 9663676416⟩, 30, [], 30⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193358674 9663676416 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 167895 (mod 8388608): B = 193415122 (mod 9663676416), clock 30, endpoint 7754087 + 387420489 z. -/
def route649 : Chain :=
  ⟨⟨193415122, 9663676416⟩, 30, [], 30⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193415122 9663676416 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 167922 (mod 8388608): B = 193446226 (mod 9663676416), clock 30, endpoint 23266001 + 1162261467 z. -/
def route650 : Chain :=
  ⟨⟨193446226, 9663676416⟩, 30, [], 30⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193446226 9663676416 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 168047 (mod 8388608): B = 193590226 (mod 9663676416), clock 30, endpoint 7761107 + 387420489 z. -/
def route651 : Chain :=
  ⟨⟨193590226, 9663676416⟩, 30, [], 30⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193590226 9663676416 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 168165 (mod 8388608): B = 193726162 (mod 9663676416), clock 30, endpoint 23299670 + 1162261467 z. -/
def route652 : Chain :=
  ⟨⟨193726162, 9663676416⟩, 30, [], 30⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193726162 9663676416 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 168247 (mod 8388608): B = 193820626 (mod 9663676416), clock 30, endpoint 863372 + 43046721 z. -/
def route653 : Chain :=
  ⟨⟨193820626, 9663676416⟩, 30, [], 30⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193820626 9663676416 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 168344 (mod 8388608): B = 193932370 (mod 9663676416), clock 30, endpoint 69973409 + 3486784401 z. -/
def route654 : Chain :=
  ⟨⟨193932370, 9663676416⟩, 30, [], 30⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193932370 9663676416 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 168959 (mod 8388608): B = 194640850 (mod 9663676416), clock 30, endpoint 7803227 + 387420489 z. -/
def route655 : Chain :=
  ⟨⟨194640850, 9663676416⟩, 30, [], 30⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 194640850 9663676416 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 168982 (mod 8388608): B = 194667346 (mod 9663676416), clock 30, endpoint 7804289 + 387420489 z. -/
def route656 : Chain :=
  ⟨⟨194667346, 9663676416⟩, 30, [], 30⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 194667346 9663676416 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 169736 (mod 8388608): B = 195535954 (mod 9663676416), clock 30, endpoint 23517335 + 1162261467 z. -/
def route657 : Chain :=
  ⟨⟨195535954, 9663676416⟩, 30, [], 30⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 195535954 9663676416 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 170197 (mod 8388608): B = 196067026 (mod 9663676416), clock 30, endpoint 23581208 + 1162261467 z. -/
def route658 : Chain :=
  ⟨⟨196067026, 9663676416⟩, 30, [], 30⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 196067026 9663676416 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 170534 (mod 8388608): B = 196455250 (mod 9663676416), clock 30, endpoint 23627900 + 1162261467 z. -/
def route659 : Chain :=
  ⟨⟨196455250, 9663676416⟩, 30, [], 30⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 196455250 9663676416 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 170719 (mod 8388608): B = 196668370 (mod 9663676416), clock 30, endpoint 23653532 + 1162261467 z. -/
def route660 : Chain :=
  ⟨⟨196668370, 9663676416⟩, 30, [], 30⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 196668370 9663676416 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 170763 (mod 8388608): B = 196719058 (mod 9663676416), clock 30, endpoint 2628848 + 129140163 z. -/
def route661 : Chain :=
  ⟨⟨196719058, 9663676416⟩, 30, [], 30⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 196719058 9663676416 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 170806 (mod 8388608): B = 196768594 (mod 9663676416), clock 30, endpoint 7888529 + 387420489 z. -/
def route662 : Chain :=
  ⟨⟨196768594, 9663676416⟩, 30, [], 30⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 196768594 9663676416 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 170920 (mod 8388608): B = 196899922 (mod 9663676416), clock 30, endpoint 71044148 + 3486784401 z. -/
def route663 : Chain :=
  ⟨⟨196899922, 9663676416⟩, 30, [], 30⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 196899922 9663676416 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 171143 (mod 8388608): B = 197156818 (mod 9663676416), clock 30, endpoint 2634698 + 129140163 z. -/
def route664 : Chain :=
  ⟨⟨197156818, 9663676416⟩, 30, [], 30⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 197156818 9663676416 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 171377 (mod 8388608): B = 197426386 (mod 9663676416), clock 30, endpoint 23744699 + 1162261467 z. -/
def route665 : Chain :=
  ⟨⟨197426386, 9663676416⟩, 30, [], 30⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 197426386 9663676416 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 171447 (mod 8388608): B = 197507026 (mod 9663676416), clock 30, endpoint 2639378 + 129140163 z. -/
def route666 : Chain :=
  ⟨⟨197507026, 9663676416⟩, 30, [], 30⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 197507026 9663676416 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 172914 (mod 8388608): B = 199197010 (mod 9663676416), clock 30, endpoint 887321 + 43046721 z. -/
def route667 : Chain :=
  ⟨⟨199197010, 9663676416⟩, 30, [], 30⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 199197010 9663676416 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 173283 (mod 8388608): B = 199622098 (mod 9663676416), clock 30, endpoint 8002928 + 387420489 z. -/
def route668 : Chain :=
  ⟨⟨199622098, 9663676416⟩, 30, [], 30⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 199622098 9663676416 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 173423 (mod 8388608): B = 199783378 (mod 9663676416), clock 30, endpoint 2669798 + 129140163 z. -/
def route669 : Chain :=
  ⟨⟨199783378, 9663676416⟩, 30, [], 30⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 199783378 9663676416 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 173490 (mod 8388608): B = 199860562 (mod 9663676416), clock 30, endpoint 24037460 + 1162261467 z. -/
def route670 : Chain :=
  ⟨⟨199860562, 9663676416⟩, 30, [], 30⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 199860562 9663676416 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 173658 (mod 8388608): B = 200054098 (mod 9663676416), clock 30, endpoint 24060737 + 1162261467 z. -/
def route671 : Chain :=
  ⟨⟨200054098, 9663676416⟩, 30, [], 30⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 200054098 9663676416 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 173706 (mod 8388608): B = 200109394 (mod 9663676416), clock 30, endpoint 216606494 + 10460353203 z. -/
def route672 : Chain :=
  ⟨⟨200109394, 9663676416⟩, 30, [], 30⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 200109394 9663676416 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 173739 (mod 8388608): B = 200147410 (mod 9663676416), clock 30, endpoint 24071960 + 1162261467 z. -/
def route673 : Chain :=
  ⟨⟨200147410, 9663676416⟩, 30, [], 30⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 200147410 9663676416 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 174326 (mod 8388608): B = 200823634 (mod 9663676416), clock 30, endpoint 24153290 + 1162261467 z. -/
def route674 : Chain :=
  ⟨⟨200823634, 9663676416⟩, 30, [], 30⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 200823634 9663676416 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 174494 (mod 8388608): B = 201017170 (mod 9663676416), clock 30, endpoint 24176567 + 1162261467 z. -/
def route675 : Chain :=
  ⟨⟨201017170, 9663676416⟩, 30, [], 30⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 201017170 9663676416 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 174575 (mod 8388608): B = 201110482 (mod 9663676416), clock 30, endpoint 8062598 + 387420489 z. -/
def route676 : Chain :=
  ⟨⟨201110482, 9663676416⟩, 30, [], 30⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 201110482 9663676416 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 174905 (mod 8388608): B = 201490642 (mod 9663676416), clock 30, endpoint 2692613 + 129140163 z. -/
def route677 : Chain :=
  ⟨⟨201490642, 9663676416⟩, 30, [], 30⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 201490642 9663676416 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 175298 (mod 8388608): B = 201943378 (mod 9663676416), clock 30, endpoint 8095988 + 387420489 z. -/
def route678 : Chain :=
  ⟨⟨201943378, 9663676416⟩, 30, [], 30⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 201943378 9663676416 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 175492 (mod 8388608): B = 202166866 (mod 9663676416), clock 30, endpoint 24314843 + 1162261467 z. -/
def route679 : Chain :=
  ⟨⟨202166866, 9663676416⟩, 30, [], 30⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 202166866 9663676416 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 175943 (mod 8388608): B = 202686418 (mod 9663676416), clock 30, endpoint 8125778 + 387420489 z. -/
def route680 : Chain :=
  ⟨⟨202686418, 9663676416⟩, 30, [], 30⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 202686418 9663676416 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 176438 (mod 8388608): B = 203256658 (mod 9663676416), clock 30, endpoint 8148638 + 387420489 z. -/
def route681 : Chain :=
  ⟨⟨203256658, 9663676416⟩, 30, [], 30⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 203256658 9663676416 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 176563 (mod 8388608): B = 203400658 (mod 9663676416), clock 30, endpoint 24463235 + 1162261467 z. -/
def route682 : Chain :=
  ⟨⟨203400658, 9663676416⟩, 30, [], 30⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 203400658 9663676416 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 176894 (mod 8388608): B = 203781970 (mod 9663676416), clock 30, endpoint 8169698 + 387420489 z. -/
def route683 : Chain :=
  ⟨⟨203781970, 9663676416⟩, 30, [], 30⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 203781970 9663676416 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 177154 (mod 8388608): B = 204081490 (mod 9663676416), clock 30, endpoint 2727236 + 129140163 z. -/
def route684 : Chain :=
  ⟨⟨204081490, 9663676416⟩, 30, [], 30⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 204081490 9663676416 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 177696 (mod 8388608): B = 204705874 (mod 9663676416), clock 30, endpoint 24620213 + 1162261467 z. -/
def route685 : Chain :=
  ⟨⟨204705874, 9663676416⟩, 30, [], 30⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 204705874 9663676416 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 177715 (mod 8388608): B = 204727762 (mod 9663676416), clock 30, endpoint 8207615 + 387420489 z. -/
def route686 : Chain :=
  ⟨⟨204727762, 9663676416⟩, 30, [], 30⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 204727762 9663676416 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 177862 (mod 8388608): B = 204897106 (mod 9663676416), clock 30, endpoint 2738135 + 129140163 z. -/
def route687 : Chain :=
  ⟨⟨204897106, 9663676416⟩, 30, [], 30⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 204897106 9663676416 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 178494 (mod 8388608): B = 205625170 (mod 9663676416), clock 30, endpoint 24730778 + 1162261467 z. -/
def route688 : Chain :=
  ⟨⟨205625170, 9663676416⟩, 30, [], 30⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205625170 9663676416 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 178872 (mod 8388608): B = 206060626 (mod 9663676416), clock 30, endpoint 24783149 + 1162261467 z. -/
def route689 : Chain :=
  ⟨⟨206060626, 9663676416⟩, 30, [], 30⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 206060626 9663676416 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 179070 (mod 8388608): B = 206288722 (mod 9663676416), clock 30, endpoint 918911 + 43046721 z. -/
def route690 : Chain :=
  ⟨⟨206288722, 9663676416⟩, 30, [], 30⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 206288722 9663676416 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 179122 (mod 8388608): B = 206348626 (mod 9663676416), clock 30, endpoint 24817787 + 1162261467 z. -/
def route691 : Chain :=
  ⟨⟨206348626, 9663676416⟩, 30, [], 30⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 206348626 9663676416 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 179320 (mod 8388608): B = 206576722 (mod 9663676416), clock 30, endpoint 2760581 + 129140163 z. -/
def route692 : Chain :=
  ⟨⟨206576722, 9663676416⟩, 30, [], 30⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 206576722 9663676416 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 179366 (mod 8388608): B = 206629714 (mod 9663676416), clock 30, endpoint 24851594 + 1162261467 z. -/
def route693 : Chain :=
  ⟨⟨206629714, 9663676416⟩, 30, [], 30⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 206629714 9663676416 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 179470 (mod 8388608): B = 206749522 (mod 9663676416), clock 30, endpoint 8288669 + 387420489 z. -/
def route694 : Chain :=
  ⟨⟨206749522, 9663676416⟩, 30, [], 30⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 206749522 9663676416 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 179950 (mod 8388608): B = 207302482 (mod 9663676416), clock 30, endpoint 74797526 + 3486784401 z. -/
def route695 : Chain :=
  ⟨⟨207302482, 9663676416⟩, 30, [], 30⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 207302482 9663676416 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 180216 (mod 8388608): B = 207608914 (mod 9663676416), clock 30, endpoint 74908091 + 3486784401 z. -/
def route696 : Chain :=
  ⟨⟨207608914, 9663676416⟩, 30, [], 30⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 207608914 9663676416 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 180788 (mod 8388608): B = 208267858 (mod 9663676416), clock 30, endpoint 2783180 + 129140163 z. -/
def route697 : Chain :=
  ⟨⟨208267858, 9663676416⟩, 30, [], 30⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 208267858 9663676416 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 180800 (mod 8388608): B = 208281682 (mod 9663676416), clock 30, endpoint 25050278 + 1162261467 z. -/
def route698 : Chain :=
  ⟨⟨208281682, 9663676416⟩, 30, [], 30⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 208281682 9663676416 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 181745 (mod 8388608): B = 209370322 (mod 9663676416), clock 30, endpoint 25181210 + 1162261467 z. -/
def route699 : Chain :=
  ⟨⟨209370322, 9663676416⟩, 30, [], 30⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 209370322 9663676416 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 181971 (mod 8388608): B = 209630674 (mod 9663676416), clock 30, endpoint 8404175 + 387420489 z. -/
def route700 : Chain :=
  ⟨⟨209630674, 9663676416⟩, 30, [], 30⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 209630674 9663676416 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 182239 (mod 8388608): B = 209939410 (mod 9663676416), clock 30, endpoint 25249655 + 1162261467 z. -/
def route701 : Chain :=
  ⟨⟨209939410, 9663676416⟩, 30, [], 30⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 209939410 9663676416 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 182726 (mod 8388608): B = 210500434 (mod 9663676416), clock 30, endpoint 2813015 + 129140163 z. -/
def route702 : Chain :=
  ⟨⟨210500434, 9663676416⟩, 30, [], 30⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 210500434 9663676416 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 183043 (mod 8388608): B = 210865618 (mod 9663676416), clock 30, endpoint 8453684 + 387420489 z. -/
def route703 : Chain :=
  ⟨⟨210865618, 9663676416⟩, 30, [], 30⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 210865618 9663676416 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 183053 (mod 8388608): B = 210877138 (mod 9663676416), clock 30, endpoint 939350 + 43046721 z. -/
def route704 : Chain :=
  ⟨⟨210877138, 9663676416⟩, 30, [], 30⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 210877138 9663676416 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 183427 (mod 8388608): B = 211307986 (mod 9663676416), clock 30, endpoint 25414256 + 1162261467 z. -/
def route705 : Chain :=
  ⟨⟨211307986, 9663676416⟩, 30, [], 30⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 211307986 9663676416 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 183531 (mod 8388608): B = 211427794 (mod 9663676416), clock 30, endpoint 2825408 + 129140163 z. -/
def route706 : Chain :=
  ⟨⟨211427794, 9663676416⟩, 30, [], 30⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 211427794 9663676416 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 183731 (mod 8388608): B = 211658194 (mod 9663676416), clock 30, endpoint 25456376 + 1162261467 z. -/
def route707 : Chain :=
  ⟨⟨211658194, 9663676416⟩, 30, [], 30⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 211658194 9663676416 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 183754 (mod 8388608): B = 211684690 (mod 9663676416), clock 30, endpoint 25459562 + 1162261467 z. -/
def route708 : Chain :=
  ⟨⟨211684690, 9663676416⟩, 30, [], 30⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 211684690 9663676416 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 183757 (mod 8388608): B = 211688146 (mod 9663676416), clock 30, endpoint 8486660 + 387420489 z. -/
def route709 : Chain :=
  ⟨⟨211688146, 9663676416⟩, 30, [], 30⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 211688146 9663676416 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 183871 (mod 8388608): B = 211819474 (mod 9663676416), clock 30, endpoint 8491925 + 387420489 z. -/
def route710 : Chain :=
  ⟨⟨211819474, 9663676416⟩, 30, [], 30⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 211819474 9663676416 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 184020 (mod 8388608): B = 211991122 (mod 9663676416), clock 30, endpoint 25496417 + 1162261467 z. -/
def route711 : Chain :=
  ⟨⟨211991122, 9663676416⟩, 30, [], 30⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 211991122 9663676416 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 184453 (mod 8388608): B = 212489938 (mod 9663676416), clock 30, endpoint 25556411 + 1162261467 z. -/
def route712 : Chain :=
  ⟨⟨212489938, 9663676416⟩, 30, [], 30⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 212489938 9663676416 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 184555 (mod 8388608): B = 212607442 (mod 9663676416), clock 30, endpoint 8523515 + 387420489 z. -/
def route713 : Chain :=
  ⟨⟨212607442, 9663676416⟩, 30, [], 30⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 212607442 9663676416 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 184702 (mod 8388608): B = 212776786 (mod 9663676416), clock 30, endpoint 2843435 + 129140163 z. -/
def route714 : Chain :=
  ⟨⟨212776786, 9663676416⟩, 30, [], 30⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 212776786 9663676416 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 184943 (mod 8388608): B = 213054418 (mod 9663676416), clock 30, endpoint 8541434 + 387420489 z. -/
def route715 : Chain :=
  ⟨⟨213054418, 9663676416⟩, 30, [], 30⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 213054418 9663676416 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 185147 (mod 8388608): B = 213289426 (mod 9663676416), clock 30, endpoint 950096 + 43046721 z. -/
def route716 : Chain :=
  ⟨⟨213289426, 9663676416⟩, 30, [], 30⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 213289426 9663676416 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 185460 (mod 8388608): B = 213650002 (mod 9663676416), clock 30, endpoint 8565311 + 387420489 z. -/
def route717 : Chain :=
  ⟨⟨213650002, 9663676416⟩, 30, [], 30⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 213650002 9663676416 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 185748 (mod 8388608): B = 213981778 (mod 9663676416), clock 30, endpoint 25735835 + 1162261467 z. -/
def route718 : Chain :=
  ⟨⟨213981778, 9663676416⟩, 30, [], 30⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 213981778 9663676416 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 186155 (mod 8388608): B = 214450642 (mod 9663676416), clock 30, endpoint 25792226 + 1162261467 z. -/
def route719 : Chain :=
  ⟨⟨214450642, 9663676416⟩, 30, [], 30⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 214450642 9663676416 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 186399 (mod 8388608): B = 214731730 (mod 9663676416), clock 30, endpoint 25826033 + 1162261467 z. -/
def route720 : Chain :=
  ⟨⟨214731730, 9663676416⟩, 30, [], 30⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 214731730 9663676416 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 186633 (mod 8388608): B = 215001298 (mod 9663676416), clock 30, endpoint 2873162 + 129140163 z. -/
def route721 : Chain :=
  ⟨⟨215001298, 9663676416⟩, 30, [], 30⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 215001298 9663676416 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 186645 (mod 8388608): B = 215015122 (mod 9663676416), clock 30, endpoint 8620040 + 387420489 z. -/
def route722 : Chain :=
  ⟨⟨215015122, 9663676416⟩, 30, [], 30⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 215015122 9663676416 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 187121 (mod 8388608): B = 215563474 (mod 9663676416), clock 30, endpoint 25926068 + 1162261467 z. -/
def route723 : Chain :=
  ⟨⟨215563474, 9663676416⟩, 30, [], 30⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 215563474 9663676416 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 187293 (mod 8388608): B = 215761618 (mod 9663676416), clock 30, endpoint 2883323 + 129140163 z. -/
def route724 : Chain :=
  ⟨⟨215761618, 9663676416⟩, 30, [], 30⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 215761618 9663676416 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 187551 (mod 8388608): B = 216058834 (mod 9663676416), clock 30, endpoint 25985645 + 1162261467 z. -/
def route725 : Chain :=
  ⟨⟨216058834, 9663676416⟩, 30, [], 30⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 216058834 9663676416 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 187565 (mod 8388608): B = 216074962 (mod 9663676416), clock 30, endpoint 8662529 + 387420489 z. -/
def route726 : Chain :=
  ⟨⟨216074962, 9663676416⟩, 30, [], 30⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 216074962 9663676416 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 187735 (mod 8388608): B = 216270802 (mod 9663676416), clock 30, endpoint 2890127 + 129140163 z. -/
def route727 : Chain :=
  ⟨⟨216270802, 9663676416⟩, 30, [], 30⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 216270802 9663676416 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 187749 (mod 8388608): B = 216286930 (mod 9663676416), clock 30, endpoint 2890343 + 129140163 z. -/
def route728 : Chain :=
  ⟨⟨216286930, 9663676416⟩, 30, [], 30⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 216286930 9663676416 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 189255 (mod 8388608): B = 218021842 (mod 9663676416), clock 30, endpoint 2913527 + 129140163 z. -/
def route729 : Chain :=
  ⟨⟨218021842, 9663676416⟩, 30, [], 30⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 218021842 9663676416 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 189262 (mod 8388608): B = 218029906 (mod 9663676416), clock 30, endpoint 26222708 + 1162261467 z. -/
def route730 : Chain :=
  ⟨⟨218029906, 9663676416⟩, 30, [], 30⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 218029906 9663676416 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 189369 (mod 8388608): B = 218153170 (mod 9663676416), clock 30, endpoint 2915282 + 129140163 z. -/
def route731 : Chain :=
  ⟨⟨218153170, 9663676416⟩, 30, [], 30⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 218153170 9663676416 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 189381 (mod 8388608): B = 218166994 (mod 9663676416), clock 30, endpoint 8746400 + 387420489 z. -/
def route732 : Chain :=
  ⟨⟨218166994, 9663676416⟩, 30, [], 30⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 218166994 9663676416 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 189618 (mod 8388608): B = 218440018 (mod 9663676416), clock 30, endpoint 78816098 + 3486784401 z. -/
def route733 : Chain :=
  ⟨⟨218440018, 9663676416⟩, 30, [], 30⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 218440018 9663676416 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 189671 (mod 8388608): B = 218501074 (mod 9663676416), clock 30, endpoint 78838130 + 3486784401 z. -/
def route734 : Chain :=
  ⟨⟨218501074, 9663676416⟩, 30, [], 30⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 218501074 9663676416 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 189687 (mod 8388608): B = 218519506 (mod 9663676416), clock 30, endpoint 2920178 + 129140163 z. -/
def route735 : Chain :=
  ⟨⟨218519506, 9663676416⟩, 30, [], 30⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 218519506 9663676416 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 189882 (mod 8388608): B = 218744146 (mod 9663676416), clock 30, endpoint 236777492 + 10460353203 z. -/
def route736 : Chain :=
  ⟨⟨218744146, 9663676416⟩, 30, [], 30⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 218744146 9663676416 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 190180 (mod 8388608): B = 219087442 (mod 9663676416), clock 30, endpoint 8783300 + 387420489 z. -/
def route737 : Chain :=
  ⟨⟨219087442, 9663676416⟩, 30, [], 30⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 219087442 9663676416 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 190514 (mod 8388608): B = 219472210 (mod 9663676416), clock 30, endpoint 8798726 + 387420489 z. -/
def route738 : Chain :=
  ⟨⟨219472210, 9663676416⟩, 30, [], 30⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 219472210 9663676416 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 190597 (mod 8388608): B = 219567826 (mod 9663676416), clock 30, endpoint 26407676 + 1162261467 z. -/
def route739 : Chain :=
  ⟨⟨219567826, 9663676416⟩, 30, [], 30⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 219567826 9663676416 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 190602 (mod 8388608): B = 219573586 (mod 9663676416), clock 30, endpoint 26408369 + 1162261467 z. -/
def route740 : Chain :=
  ⟨⟨219573586, 9663676416⟩, 30, [], 30⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 219573586 9663676416 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 190713 (mod 8388608): B = 219701458 (mod 9663676416), clock 30, endpoint 2935973 + 129140163 z. -/
def route741 : Chain :=
  ⟨⟨219701458, 9663676416⟩, 30, [], 30⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 219701458 9663676416 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 191000 (mod 8388608): B = 220032082 (mod 9663676416), clock 30, endpoint 26463512 + 1162261467 z. -/
def route742 : Chain :=
  ⟨⟨220032082, 9663676416⟩, 30, [], 30⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 220032082 9663676416 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 191046 (mod 8388608): B = 220085074 (mod 9663676416), clock 30, endpoint 8823296 + 387420489 z. -/
def route743 : Chain :=
  ⟨⟨220085074, 9663676416⟩, 30, [], 30⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 220085074 9663676416 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 191055 (mod 8388608): B = 220095442 (mod 9663676416), clock 30, endpoint 2941238 + 129140163 z. -/
def route744 : Chain :=
  ⟨⟨220095442, 9663676416⟩, 30, [], 30⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 220095442 9663676416 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 191079 (mod 8388608): B = 220123090 (mod 9663676416), clock 30, endpoint 2941607 + 129140163 z. -/
def route745 : Chain :=
  ⟨⟨220123090, 9663676416⟩, 30, [], 30⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 220123090 9663676416 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 191134 (mod 8388608): B = 220186450 (mod 9663676416), clock 30, endpoint 26482079 + 1162261467 z. -/
def route746 : Chain :=
  ⟨⟨220186450, 9663676416⟩, 30, [], 30⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 220186450 9663676416 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 191168 (mod 8388608): B = 220225618 (mod 9663676416), clock 30, endpoint 8828930 + 387420489 z. -/
def route747 : Chain :=
  ⟨⟨220225618, 9663676416⟩, 30, [], 30⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 220225618 9663676416 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 191206 (mod 8388608): B = 220269394 (mod 9663676416), clock 30, endpoint 8830685 + 387420489 z. -/
def route748 : Chain :=
  ⟨⟨220269394, 9663676416⟩, 30, [], 30⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 220269394 9663676416 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 191277 (mod 8388608): B = 220351186 (mod 9663676416), clock 30, endpoint 2944655 + 129140163 z. -/
def route749 : Chain :=
  ⟨⟨220351186, 9663676416⟩, 30, [], 30⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 220351186 9663676416 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 191282 (mod 8388608): B = 220356946 (mod 9663676416), clock 30, endpoint 8834195 + 387420489 z. -/
def route750 : Chain :=
  ⟨⟨220356946, 9663676416⟩, 30, [], 30⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 220356946 9663676416 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 191514 (mod 8388608): B = 220624210 (mod 9663676416), clock 30, endpoint 79604183 + 3486784401 z. -/
def route751 : Chain :=
  ⟨⟨220624210, 9663676416⟩, 30, [], 30⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 220624210 9663676416 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 191598 (mod 8388608): B = 220720978 (mod 9663676416), clock 30, endpoint 238917296 + 10460353203 z. -/
def route752 : Chain :=
  ⟨⟨220720978, 9663676416⟩, 30, [], 30⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 220720978 9663676416 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 191763 (mod 8388608): B = 220911058 (mod 9663676416), clock 30, endpoint 2952137 + 129140163 z. -/
def route753 : Chain :=
  ⟨⟨220911058, 9663676416⟩, 30, [], 30⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 220911058 9663676416 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 191928 (mod 8388608): B = 221101138 (mod 9663676416), clock 30, endpoint 8864030 + 387420489 z. -/
def route754 : Chain :=
  ⟨⟨221101138, 9663676416⟩, 30, [], 30⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 221101138 9663676416 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 192140 (mod 8388608): B = 221345362 (mod 9663676416), clock 30, endpoint 26621462 + 1162261467 z. -/
def route755 : Chain :=
  ⟨⟨221345362, 9663676416⟩, 30, [], 30⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 221345362 9663676416 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 192488 (mod 8388608): B = 221746258 (mod 9663676416), clock 30, endpoint 8889893 + 387420489 z. -/
def route756 : Chain :=
  ⟨⟨221746258, 9663676416⟩, 30, [], 30⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 221746258 9663676416 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 192654 (mod 8388608): B = 221937490 (mod 9663676416), clock 30, endpoint 26692679 + 1162261467 z. -/
def route757 : Chain :=
  ⟨⟨221937490, 9663676416⟩, 30, [], 30⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 221937490 9663676416 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 193131 (mod 8388608): B = 222486994 (mod 9663676416), clock 30, endpoint 2973197 + 129140163 z. -/
def route758 : Chain :=
  ⟨⟨222486994, 9663676416⟩, 30, [], 30⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 222486994 9663676416 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 193763 (mod 8388608): B = 223215058 (mod 9663676416), clock 30, endpoint 26846336 + 1162261467 z. -/
def route759 : Chain :=
  ⟨⟨223215058, 9663676416⟩, 30, [], 30⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 223215058 9663676416 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 193813 (mod 8388608): B = 223272658 (mod 9663676416), clock 30, endpoint 80559785 + 3486784401 z. -/
def route760 : Chain :=
  ⟨⟨223272658, 9663676416⟩, 30, [], 30⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 223272658 9663676416 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 194514 (mod 8388608): B = 224080210 (mod 9663676416), clock 30, endpoint 26950385 + 1162261467 z. -/
def route761 : Chain :=
  ⟨⟨224080210, 9663676416⟩, 30, [], 30⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 224080210 9663676416 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 194718 (mod 8388608): B = 224315218 (mod 9663676416), clock 30, endpoint 728423543 + 31381059609 z. -/
def route762 : Chain :=
  ⟨⟨224315218, 9663676416⟩, 30, [], 30⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 224315218 9663676416 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 195079 (mod 8388608): B = 224731090 (mod 9663676416), clock 30, endpoint 243258005 + 10460353203 z. -/
def route763 : Chain :=
  ⟨⟨224731090, 9663676416⟩, 30, [], 30⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 224731090 9663676416 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 195280 (mod 8388608): B = 224962642 (mod 9663676416), clock 30, endpoint 9018839 + 387420489 z. -/
def route764 : Chain :=
  ⟨⟨224962642, 9663676416⟩, 30, [], 30⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 224962642 9663676416 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 195302 (mod 8388608): B = 224987986 (mod 9663676416), clock 30, endpoint 9019856 + 387420489 z. -/
def route765 : Chain :=
  ⟨⟨224987986, 9663676416⟩, 30, [], 30⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 224987986 9663676416 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 195323 (mod 8388608): B = 225012178 (mod 9663676416), clock 30, endpoint 9020828 + 387420489 z. -/
def route766 : Chain :=
  ⟨⟨225012178, 9663676416⟩, 30, [], 30⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 225012178 9663676416 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 195366 (mod 8388608): B = 225061714 (mod 9663676416), clock 30, endpoint 3007604 + 129140163 z. -/
def route767 : Chain :=
  ⟨⟨225061714, 9663676416⟩, 30, [], 30⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 225061714 9663676416 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 195616 (mod 8388608): B = 225349714 (mod 9663676416), clock 30, endpoint 27103070 + 1162261467 z. -/
def route768 : Chain :=
  ⟨⟨225349714, 9663676416⟩, 30, [], 30⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 225349714 9663676416 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 195632 (mod 8388608): B = 225368146 (mod 9663676416), clock 30, endpoint 3011699 + 129140163 z. -/
def route769 : Chain :=
  ⟨⟨225368146, 9663676416⟩, 30, [], 30⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 225368146 9663676416 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 195822 (mod 8388608): B = 225587026 (mod 9663676416), clock 30, endpoint 3014624 + 129140163 z. -/
def route770 : Chain :=
  ⟨⟨225587026, 9663676416⟩, 30, [], 30⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 225587026 9663676416 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 196608 (mod 8388608): B = 226492498 (mod 9663676416), clock 30, endpoint 81721541 + 3486784401 z. -/
def route771 : Chain :=
  ⟨⟨226492498, 9663676416⟩, 30, [], 30⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 226492498 9663676416 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 196947 (mod 8388608): B = 226883026 (mod 9663676416), clock 30, endpoint 1010648 + 43046721 z. -/
def route772 : Chain :=
  ⟨⟨226883026, 9663676416⟩, 30, [], 30⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 226883026 9663676416 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 197468 (mod 8388608): B = 227483218 (mod 9663676416), clock 30, endpoint 9119891 + 387420489 z. -/
def route773 : Chain :=
  ⟨⟨227483218, 9663676416⟩, 30, [], 30⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 227483218 9663676416 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 197967 (mod 8388608): B = 228058066 (mod 9663676416), clock 30, endpoint 246859265 + 10460353203 z. -/
def route774 : Chain :=
  ⟨⟨228058066, 9663676416⟩, 30, [], 30⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 228058066 9663676416 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 198373 (mod 8388608): B = 228525778 (mod 9663676416), clock 30, endpoint 9161687 + 387420489 z. -/
def route775 : Chain :=
  ⟨⟨228525778, 9663676416⟩, 30, [], 30⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 228525778 9663676416 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 198449 (mod 8388608): B = 228613330 (mod 9663676416), clock 30, endpoint 9165197 + 387420489 z. -/
def route776 : Chain :=
  ⟨⟨228613330, 9663676416⟩, 30, [], 30⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 228613330 9663676416 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 198723 (mod 8388608): B = 228928978 (mod 9663676416), clock 30, endpoint 9177851 + 387420489 z. -/
def route777 : Chain :=
  ⟨⟨228928978, 9663676416⟩, 30, [], 30⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 228928978 9663676416 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 198791 (mod 8388608): B = 229007314 (mod 9663676416), clock 30, endpoint 9180992 + 387420489 z. -/
def route778 : Chain :=
  ⟨⟨229007314, 9663676416⟩, 30, [], 30⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 229007314 9663676416 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 198929 (mod 8388608): B = 229166290 (mod 9663676416), clock 30, endpoint 27562094 + 1162261467 z. -/
def route779 : Chain :=
  ⟨⟨229166290, 9663676416⟩, 30, [], 30⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 229166290 9663676416 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 199506 (mod 8388608): B = 229830994 (mod 9663676416), clock 30, endpoint 82926119 + 3486784401 z. -/
def route780 : Chain :=
  ⟨⟨229830994, 9663676416⟩, 30, [], 30⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 229830994 9663676416 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 199703 (mod 8388608): B = 230057938 (mod 9663676416), clock 30, endpoint 9223112 + 387420489 z. -/
def route781 : Chain :=
  ⟨⟨230057938, 9663676416⟩, 30, [], 30⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 230057938 9663676416 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 199939 (mod 8388608): B = 230329810 (mod 9663676416), clock 30, endpoint 9234011 + 387420489 z. -/
def route782 : Chain :=
  ⟨⟨230329810, 9663676416⟩, 30, [], 30⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 230329810 9663676416 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 200091 (mod 8388608): B = 230504914 (mod 9663676416), clock 30, endpoint 9241031 + 387420489 z. -/
def route783 : Chain :=
  ⟨⟨230504914, 9663676416⟩, 30, [], 30⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 230504914 9663676416 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 200571 (mod 8388608): B = 231057874 (mod 9663676416), clock 30, endpoint 343082 + 14348907 z. -/
def route784 : Chain :=
  ⟨⟨231057874, 9663676416⟩, 30, [], 30⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 231057874 9663676416 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 200574 (mod 8388608): B = 231061330 (mod 9663676416), clock 30, endpoint 27790013 + 1162261467 z. -/
def route785 : Chain :=
  ⟨⟨231061330, 9663676416⟩, 30, [], 30⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 231061330 9663676416 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 200845 (mod 8388608): B = 231373522 (mod 9663676416), clock 30, endpoint 3091952 + 129140163 z. -/
def route786 : Chain :=
  ⟨⟨231373522, 9663676416⟩, 30, [], 30⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 231373522 9663676416 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 200851 (mod 8388608): B = 231380434 (mod 9663676416), clock 30, endpoint 9276131 + 387420489 z. -/
def route787 : Chain :=
  ⟨⟨231380434, 9663676416⟩, 30, [], 30⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 231380434 9663676416 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 201299 (mod 8388608): B = 231896530 (mod 9663676416), clock 30, endpoint 9296822 + 387420489 z. -/
def route788 : Chain :=
  ⟨⟨231896530, 9663676416⟩, 30, [], 30⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 231896530 9663676416 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 201368 (mod 8388608): B = 231976018 (mod 9663676416), clock 30, endpoint 9300008 + 387420489 z. -/
def route789 : Chain :=
  ⟨⟨231976018, 9663676416⟩, 30, [], 30⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 231976018 9663676416 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 201518 (mod 8388608): B = 232148818 (mod 9663676416), clock 30, endpoint 83762417 + 3486784401 z. -/
def route790 : Chain :=
  ⟨⟨232148818, 9663676416⟩, 30, [], 30⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 232148818 9663676416 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 201759 (mod 8388608): B = 232426450 (mod 9663676416), clock 30, endpoint 27954197 + 1162261467 z. -/
def route791 : Chain :=
  ⟨⟨232426450, 9663676416⟩, 30, [], 30⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 232426450 9663676416 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 201861 (mod 8388608): B = 232543954 (mod 9663676416), clock 30, endpoint 27968330 + 1162261467 z. -/
def route792 : Chain :=
  ⟨⟨232543954, 9663676416⟩, 30, [], 30⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 232543954 9663676416 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 201957 (mod 8388608): B = 232654546 (mod 9663676416), clock 30, endpoint 27981632 + 1162261467 z. -/
def route793 : Chain :=
  ⟨⟨232654546, 9663676416⟩, 30, [], 30⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 232654546 9663676416 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 202447 (mod 8388608): B = 233219026 (mod 9663676416), clock 30, endpoint 1038872 + 43046721 z. -/
def route794 : Chain :=
  ⟨⟨233219026, 9663676416⟩, 30, [], 30⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 233219026 9663676416 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 202938 (mod 8388608): B = 233784658 (mod 9663676416), clock 30, endpoint 28117550 + 1162261467 z. -/
def route795 : Chain :=
  ⟨⟨233784658, 9663676416⟩, 30, [], 30⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 233784658 9663676416 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 203161 (mod 8388608): B = 234041554 (mod 9663676416), clock 30, endpoint 9382817 + 387420489 z. -/
def route796 : Chain :=
  ⟨⟨234041554, 9663676416⟩, 30, [], 30⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 234041554 9663676416 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 203407 (mod 8388608): B = 234324946 (mod 9663676416), clock 30, endpoint 347933 + 14348907 z. -/
def route797 : Chain :=
  ⟨⟨234324946, 9663676416⟩, 30, [], 30⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 234324946 9663676416 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 203567 (mod 8388608): B = 234509266 (mod 9663676416), clock 30, endpoint 3133856 + 129140163 z. -/
def route798 : Chain :=
  ⟨⟨234509266, 9663676416⟩, 30, [], 30⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 234509266 9663676416 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 203719 (mod 8388608): B = 234684370 (mod 9663676416), clock 30, endpoint 3136196 + 129140163 z. -/
def route799 : Chain :=
  ⟨⟨234684370, 9663676416⟩, 30, [], 30⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 234684370 9663676416 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 204788 (mod 8388608): B = 235915858 (mod 9663676416), clock 30, endpoint 9457958 + 387420489 z. -/
def route800 : Chain :=
  ⟨⟨235915858, 9663676416⟩, 30, [], 30⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 235915858 9663676416 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 204973 (mod 8388608): B = 236128978 (mod 9663676416), clock 30, endpoint 3155501 + 129140163 z. -/
def route801 : Chain :=
  ⟨⟨236128978, 9663676416⟩, 30, [], 30⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 236128978 9663676416 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 205023 (mod 8388608): B = 236186578 (mod 9663676416), clock 30, endpoint 28406432 + 1162261467 z. -/
def route802 : Chain :=
  ⟨⟨236186578, 9663676416⟩, 30, [], 30⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 236186578 9663676416 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 205204 (mod 8388608): B = 236395090 (mod 9663676416), clock 30, endpoint 85294529 + 3486784401 z. -/
def route803 : Chain :=
  ⟨⟨236395090, 9663676416⟩, 30, [], 30⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 236395090 9663676416 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 205733 (mod 8388608): B = 237004498 (mod 9663676416), clock 30, endpoint 3167201 + 129140163 z. -/
def route804 : Chain :=
  ⟨⟨237004498, 9663676416⟩, 30, [], 30⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 237004498 9663676416 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 205978 (mod 8388608): B = 237286738 (mod 9663676416), clock 30, endpoint 28538750 + 1162261467 z. -/
def route805 : Chain :=
  ⟨⟨237286738, 9663676416⟩, 30, [], 30⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 237286738 9663676416 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 206630 (mod 8388608): B = 238037842 (mod 9663676416), clock 30, endpoint 1060337 + 43046721 z. -/
def route806 : Chain :=
  ⟨⟨238037842, 9663676416⟩, 30, [], 30⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 238037842 9663676416 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 206766 (mod 8388608): B = 238194514 (mod 9663676416), clock 30, endpoint 28647929 + 1162261467 z. -/
def route807 : Chain :=
  ⟨⟨238194514, 9663676416⟩, 30, [], 30⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 238194514 9663676416 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 206776 (mod 8388608): B = 238206034 (mod 9663676416), clock 30, endpoint 28649315 + 1162261467 z. -/
def route808 : Chain :=
  ⟨⟨238206034, 9663676416⟩, 30, [], 30⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 238206034 9663676416 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 207151 (mod 8388608): B = 238638034 (mod 9663676416), clock 30, endpoint 9567092 + 387420489 z. -/
def route809 : Chain :=
  ⟨⟨238638034, 9663676416⟩, 30, [], 30⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 238638034 9663676416 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 207486 (mod 8388608): B = 239023954 (mod 9663676416), clock 30, endpoint 9582563 + 387420489 z. -/
def route810 : Chain :=
  ⟨⟨239023954, 9663676416⟩, 30, [], 30⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 239023954 9663676416 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 207798 (mod 8388608): B = 239383378 (mod 9663676416), clock 30, endpoint 9596972 + 387420489 z. -/
def route811 : Chain :=
  ⟨⟨239383378, 9663676416⟩, 30, [], 30⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 239383378 9663676416 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 207823 (mod 8388608): B = 239412178 (mod 9663676416), clock 30, endpoint 3199376 + 129140163 z. -/
def route812 : Chain :=
  ⟨⟨239412178, 9663676416⟩, 30, [], 30⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 239412178 9663676416 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 208216 (mod 8388608): B = 239864914 (mod 9663676416), clock 30, endpoint 9616277 + 387420489 z. -/
def route813 : Chain :=
  ⟨⟨239864914, 9663676416⟩, 30, [], 30⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 239864914 9663676416 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 208248 (mod 8388608): B = 239901778 (mod 9663676416), clock 30, endpoint 3205919 + 129140163 z. -/
def route814 : Chain :=
  ⟨⟨239901778, 9663676416⟩, 30, [], 30⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 239901778 9663676416 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 208319 (mod 8388608): B = 239983570 (mod 9663676416), clock 30, endpoint 28863101 + 1162261467 z. -/
def route815 : Chain :=
  ⟨⟨239983570, 9663676416⟩, 30, [], 30⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 239983570 9663676416 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 208851 (mod 8388608): B = 240596434 (mod 9663676416), clock 30, endpoint 28936811 + 1162261467 z. -/
def route816 : Chain :=
  ⟨⟨240596434, 9663676416⟩, 30, [], 30⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 240596434 9663676416 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 208855 (mod 8388608): B = 240601042 (mod 9663676416), clock 30, endpoint 86812094 + 3486784401 z. -/
def route817 : Chain :=
  ⟨⟨240601042, 9663676416⟩, 30, [], 30⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 240601042 9663676416 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 209048 (mod 8388608): B = 240823378 (mod 9663676416), clock 30, endpoint 28964105 + 1162261467 z. -/
def route818 : Chain :=
  ⟨⟨240823378, 9663676416⟩, 30, [], 30⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 240823378 9663676416 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 209272 (mod 8388608): B = 241081426 (mod 9663676416), clock 30, endpoint 9665048 + 387420489 z. -/
def route819 : Chain :=
  ⟨⟨241081426, 9663676416⟩, 30, [], 30⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 241081426 9663676416 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 209412 (mod 8388608): B = 241242706 (mod 9663676416), clock 30, endpoint 3223838 + 129140163 z. -/
def route820 : Chain :=
  ⟨⟨241242706, 9663676416⟩, 30, [], 30⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 241242706 9663676416 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 209839 (mod 8388608): B = 241734610 (mod 9663676416), clock 30, endpoint 29073701 + 1162261467 z. -/
def route821 : Chain :=
  ⟨⟨241734610, 9663676416⟩, 30, [], 30⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 241734610 9663676416 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 209943 (mod 8388608): B = 241854418 (mod 9663676416), clock 30, endpoint 29088110 + 1162261467 z. -/
def route822 : Chain :=
  ⟨⟨241854418, 9663676416⟩, 30, [], 30⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 241854418 9663676416 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 210158 (mod 8388608): B = 242102098 (mod 9663676416), clock 30, endpoint 29117900 + 1162261467 z. -/
def route823 : Chain :=
  ⟨⟨242102098, 9663676416⟩, 30, [], 30⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 242102098 9663676416 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 210161 (mod 8388608): B = 242105554 (mod 9663676416), clock 30, endpoint 29118314 + 1162261467 z. -/
def route824 : Chain :=
  ⟨⟨242105554, 9663676416⟩, 30, [], 30⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 242105554 9663676416 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 210346 (mod 8388608): B = 242318674 (mod 9663676416), clock 30, endpoint 29143946 + 1162261467 z. -/
def route825 : Chain :=
  ⟨⟨242318674, 9663676416⟩, 30, [], 30⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 242318674 9663676416 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 210386 (mod 8388608): B = 242364754 (mod 9663676416), clock 30, endpoint 29149490 + 1162261467 z. -/
def route826 : Chain :=
  ⟨⟨242364754, 9663676416⟩, 30, [], 30⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 242364754 9663676416 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 210824 (mod 8388608): B = 242869330 (mod 9663676416), clock 30, endpoint 29210174 + 1162261467 z. -/
def route827 : Chain :=
  ⟨⟨242869330, 9663676416⟩, 30, [], 30⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 242869330 9663676416 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 210870 (mod 8388608): B = 242922322 (mod 9663676416), clock 30, endpoint 3246284 + 129140163 z. -/
def route828 : Chain :=
  ⟨⟨242922322, 9663676416⟩, 30, [], 30⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 242922322 9663676416 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 210911 (mod 8388608): B = 242969554 (mod 9663676416), clock 30, endpoint 263000054 + 10460353203 z. -/
def route829 : Chain :=
  ⟨⟨242969554, 9663676416⟩, 30, [], 30⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 242969554 9663676416 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 211470 (mod 8388608): B = 243613522 (mod 9663676416), clock 30, endpoint 29299679 + 1162261467 z. -/
def route830 : Chain :=
  ⟨⟨243613522, 9663676416⟩, 30, [], 30⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 243613522 9663676416 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 211486 (mod 8388608): B = 243631954 (mod 9663676416), clock 30, endpoint 29301896 + 1162261467 z. -/
def route831 : Chain :=
  ⟨⟨243631954, 9663676416⟩, 30, [], 30⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 243631954 9663676416 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 211539 (mod 8388608): B = 243693010 (mod 9663676416), clock 30, endpoint 1085528 + 43046721 z. -/
def route832 : Chain :=
  ⟨⟨243693010, 9663676416⟩, 30, [], 30⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 243693010 9663676416 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 211544 (mod 8388608): B = 243698770 (mod 9663676416), clock 30, endpoint 87929795 + 3486784401 z. -/
def route833 : Chain :=
  ⟨⟨243698770, 9663676416⟩, 30, [], 30⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 243698770 9663676416 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 211806 (mod 8388608): B = 244000594 (mod 9663676416), clock 30, endpoint 3260693 + 129140163 z. -/
def route834 : Chain :=
  ⟨⟨244000594, 9663676416⟩, 30, [], 30⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 244000594 9663676416 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 212437 (mod 8388608): B = 244727506 (mod 9663676416), clock 30, endpoint 1090136 + 43046721 z. -/
def route835 : Chain :=
  ⟨⟨244727506, 9663676416⟩, 30, [], 30⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 244727506 9663676416 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 212556 (mod 8388608): B = 244864594 (mod 9663676416), clock 30, endpoint 9816716 + 387420489 z. -/
def route836 : Chain :=
  ⟨⟨244864594, 9663676416⟩, 30, [], 30⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 244864594 9663676416 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 212868 (mod 8388608): B = 245224018 (mod 9663676416), clock 30, endpoint 88480127 + 3486784401 z. -/
def route837 : Chain :=
  ⟨⟨245224018, 9663676416⟩, 30, [], 30⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 245224018 9663676416 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 213174 (mod 8388608): B = 245576530 (mod 9663676416), clock 30, endpoint 3281753 + 129140163 z. -/
def route838 : Chain :=
  ⟨⟨245576530, 9663676416⟩, 30, [], 30⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 245576530 9663676416 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 213812 (mod 8388608): B = 246311506 (mod 9663676416), clock 30, endpoint 1097192 + 43046721 z. -/
def route839 : Chain :=
  ⟨⟨246311506, 9663676416⟩, 30, [], 30⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 246311506 9663676416 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 214167 (mod 8388608): B = 246720466 (mod 9663676416), clock 30, endpoint 9891119 + 387420489 z. -/
def route840 : Chain :=
  ⟨⟨246720466, 9663676416⟩, 30, [], 30⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 246720466 9663676416 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 214169 (mod 8388608): B = 246722770 (mod 9663676416), clock 30, endpoint 3297071 + 129140163 z. -/
def route841 : Chain :=
  ⟨⟨246722770, 9663676416⟩, 30, [], 30⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 246722770 9663676416 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 214410 (mod 8388608): B = 247000402 (mod 9663676416), clock 30, endpoint 89121068 + 3486784401 z. -/
def route842 : Chain :=
  ⟨⟨247000402, 9663676416⟩, 30, [], 30⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 247000402 9663676416 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 214555 (mod 8388608): B = 247167442 (mod 9663676416), clock 30, endpoint 9909038 + 387420489 z. -/
def route843 : Chain :=
  ⟨⟨247167442, 9663676416⟩, 30, [], 30⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 247167442 9663676416 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 214559 (mod 8388608): B = 247172050 (mod 9663676416), clock 30, endpoint 29727668 + 1162261467 z. -/
def route844 : Chain :=
  ⟨⟨247172050, 9663676416⟩, 30, [], 30⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 247172050 9663676416 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 215304 (mod 8388608): B = 248030290 (mod 9663676416), clock 30, endpoint 29830889 + 1162261467 z. -/
def route845 : Chain :=
  ⟨⟨248030290, 9663676416⟩, 30, [], 30⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 248030290 9663676416 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 215391 (mod 8388608): B = 248130514 (mod 9663676416), clock 30, endpoint 9947648 + 387420489 z. -/
def route846 : Chain :=
  ⟨⟨248130514, 9663676416⟩, 30, [], 30⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 248130514 9663676416 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 215416 (mod 8388608): B = 248159314 (mod 9663676416), clock 30, endpoint 3316268 + 129140163 z. -/
def route847 : Chain :=
  ⟨⟨248159314, 9663676416⟩, 30, [], 30⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 248159314 9663676416 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 215859 (mod 8388608): B = 248669650 (mod 9663676416), clock 30, endpoint 269170067 + 10460353203 z. -/
def route848 : Chain :=
  ⟨⟨248669650, 9663676416⟩, 30, [], 30⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 248669650 9663676416 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 216003 (mod 8388608): B = 248835538 (mod 9663676416), clock 30, endpoint 29927738 + 1162261467 z. -/
def route849 : Chain :=
  ⟨⟨248835538, 9663676416⟩, 30, [], 30⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 248835538 9663676416 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 216102 (mod 8388608): B = 248949586 (mod 9663676416), clock 30, endpoint 29941454 + 1162261467 z. -/
def route850 : Chain :=
  ⟨⟨248949586, 9663676416⟩, 30, [], 30⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 248949586 9663676416 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 217010 (mod 8388608): B = 249995602 (mod 9663676416), clock 30, endpoint 10022420 + 387420489 z. -/
def route851 : Chain :=
  ⟨⟨249995602, 9663676416⟩, 30, [], 30⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 249995602 9663676416 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 217118 (mod 8388608): B = 250120018 (mod 9663676416), clock 30, endpoint 30082223 + 1162261467 z. -/
def route852 : Chain :=
  ⟨⟨250120018, 9663676416⟩, 30, [], 30⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250120018 9663676416 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 217346 (mod 8388608): B = 250382674 (mod 9663676416), clock 30, endpoint 30113813 + 1162261467 z. -/
def route853 : Chain :=
  ⟨⟨250382674, 9663676416⟩, 30, [], 30⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250382674 9663676416 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 217432 (mod 8388608): B = 250481746 (mod 9663676416), clock 30, endpoint 30125729 + 1162261467 z. -/
def route854 : Chain :=
  ⟨⟨250481746, 9663676416⟩, 30, [], 30⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250481746 9663676416 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 217499 (mod 8388608): B = 250558930 (mod 9663676416), clock 30, endpoint 3348335 + 129140163 z. -/
def route855 : Chain :=
  ⟨⟨250558930, 9663676416⟩, 30, [], 30⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250558930 9663676416 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 217861 (mod 8388608): B = 250975954 (mod 9663676416), clock 30, endpoint 10061723 + 387420489 z. -/
def route856 : Chain :=
  ⟨⟨250975954, 9663676416⟩, 30, [], 30⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250975954 9663676416 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 218387 (mod 8388608): B = 251581906 (mod 9663676416), clock 30, endpoint 3362006 + 129140163 z. -/
def route857 : Chain :=
  ⟨⟨251581906, 9663676416⟩, 30, [], 30⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 251581906 9663676416 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 218437 (mod 8388608): B = 251639506 (mod 9663676416), clock 30, endpoint 10088327 + 387420489 z. -/
def route858 : Chain :=
  ⟨⟨251639506, 9663676416⟩, 30, [], 30⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 251639506 9663676416 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 218821 (mod 8388608): B = 252081874 (mod 9663676416), clock 30, endpoint 1122896 + 43046721 z. -/
def route859 : Chain :=
  ⟨⟨252081874, 9663676416⟩, 30, [], 30⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 252081874 9663676416 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 218981 (mod 8388608): B = 252266194 (mod 9663676416), clock 30, endpoint 3371150 + 129140163 z. -/
def route860 : Chain :=
  ⟨⟨252266194, 9663676416⟩, 30, [], 30⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 252266194 9663676416 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 219043 (mod 8388608): B = 252337618 (mod 9663676416), clock 30, endpoint 30348938 + 1162261467 z. -/
def route861 : Chain :=
  ⟨⟨252337618, 9663676416⟩, 30, [], 30⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 252337618 9663676416 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 219231 (mod 8388608): B = 252554194 (mod 9663676416), clock 30, endpoint 30374984 + 1162261467 z. -/
def route862 : Chain :=
  ⟨⟨252554194, 9663676416⟩, 30, [], 30⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 252554194 9663676416 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 219335 (mod 8388608): B = 252674002 (mod 9663676416), clock 30, endpoint 10129799 + 387420489 z. -/
def route863 : Chain :=
  ⟨⟨252674002, 9663676416⟩, 30, [], 30⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 252674002 9663676416 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 219399 (mod 8388608): B = 252747730 (mod 9663676416), clock 30, endpoint 3377585 + 129140163 z. -/
def route864 : Chain :=
  ⟨⟨252747730, 9663676416⟩, 30, [], 30⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 252747730 9663676416 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 219619 (mod 8388608): B = 253001170 (mod 9663676416), clock 30, endpoint 1126991 + 43046721 z. -/
def route865 : Chain :=
  ⟨⟨253001170, 9663676416⟩, 30, [], 30⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 253001170 9663676416 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 220019 (mod 8388608): B = 253461970 (mod 9663676416), clock 30, endpoint 10161389 + 387420489 z. -/
def route866 : Chain :=
  ⟨⟨253461970, 9663676416⟩, 30, [], 30⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 253461970 9663676416 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 220083 (mod 8388608): B = 253535698 (mod 9663676416), clock 30, endpoint 3388115 + 129140163 z. -/
def route867 : Chain :=
  ⟨⟨253535698, 9663676416⟩, 30, [], 30⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 253535698 9663676416 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 220190 (mod 8388608): B = 253658962 (mod 9663676416), clock 30, endpoint 91523567 + 3486784401 z. -/
def route868 : Chain :=
  ⟨⟨253658962, 9663676416⟩, 30, [], 30⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 253658962 9663676416 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 220423 (mod 8388608): B = 253927378 (mod 9663676416), clock 30, endpoint 91620416 + 3486784401 z. -/
def route869 : Chain :=
  ⟨⟨253927378, 9663676416⟩, 30, [], 30⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 253927378 9663676416 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 220691 (mod 8388608): B = 254236114 (mod 9663676416), clock 30, endpoint 3397475 + 129140163 z. -/
def route870 : Chain :=
  ⟨⟨254236114, 9663676416⟩, 30, [], 30⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 254236114 9663676416 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 221147 (mod 8388608): B = 254761426 (mod 9663676416), clock 30, endpoint 3404495 + 129140163 z. -/
def route871 : Chain :=
  ⟨⟨254761426, 9663676416⟩, 30, [], 30⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 254761426 9663676416 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 221387 (mod 8388608): B = 255037906 (mod 9663676416), clock 30, endpoint 10224569 + 387420489 z. -/
def route872 : Chain :=
  ⟨⟨255037906, 9663676416⟩, 30, [], 30⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 255037906 9663676416 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 222287 (mod 8388608): B = 256074706 (mod 9663676416), clock 30, endpoint 3422045 + 129140163 z. -/
def route873 : Chain :=
  ⟨⟨256074706, 9663676416⟩, 30, [], 30⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 256074706 9663676416 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 222602 (mod 8388608): B = 256437586 (mod 9663676416), clock 30, endpoint 92526131 + 3486784401 z. -/
def route874 : Chain :=
  ⟨⟨256437586, 9663676416⟩, 30, [], 30⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 256437586 9663676416 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 222836 (mod 8388608): B = 256707154 (mod 9663676416), clock 30, endpoint 30874466 + 1162261467 z. -/
def route875 : Chain :=
  ⟨⟨256707154, 9663676416⟩, 30, [], 30⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 256707154 9663676416 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 223064 (mod 8388608): B = 256969810 (mod 9663676416), clock 30, endpoint 30906056 + 1162261467 z. -/
def route876 : Chain :=
  ⟨⟨256969810, 9663676416⟩, 30, [], 30⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 256969810 9663676416 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 223427 (mod 8388608): B = 257387986 (mod 9663676416), clock 30, endpoint 3439595 + 129140163 z. -/
def route877 : Chain :=
  ⟨⟨257387986, 9663676416⟩, 30, [], 30⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 257387986 9663676416 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 223439 (mod 8388608): B = 257401810 (mod 9663676416), clock 30, endpoint 10319339 + 387420489 z. -/
def route878 : Chain :=
  ⟨⟨257401810, 9663676416⟩, 30, [], 30⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 257401810 9663676416 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 223767 (mod 8388608): B = 257779666 (mod 9663676416), clock 30, endpoint 93010376 + 3486784401 z. -/
def route879 : Chain :=
  ⟨⟨257779666, 9663676416⟩, 30, [], 30⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 257779666 9663676416 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 224010 (mod 8388608): B = 258059602 (mod 9663676416), clock 30, endpoint 10345709 + 387420489 z. -/
def route880 : Chain :=
  ⟨⟨258059602, 9663676416⟩, 30, [], 30⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 258059602 9663676416 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 224440 (mod 8388608): B = 258554962 (mod 9663676416), clock 30, endpoint 31096703 + 1162261467 z. -/
def route881 : Chain :=
  ⟨⟨258554962, 9663676416⟩, 30, [], 30⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 258554962 9663676416 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 225319 (mod 8388608): B = 259567570 (mod 9663676416), clock 30, endpoint 31218491 + 1162261467 z. -/
def route882 : Chain :=
  ⟨⟨259567570, 9663676416⟩, 30, [], 30⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 259567570 9663676416 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 225320 (mod 8388608): B = 259568722 (mod 9663676416), clock 30, endpoint 3468737 + 129140163 z. -/
def route883 : Chain :=
  ⟨⟨259568722, 9663676416⟩, 30, [], 30⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 259568722 9663676416 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 226619 (mod 8388608): B = 261065170 (mod 9663676416), clock 30, endpoint 3488735 + 129140163 z. -/
def route884 : Chain :=
  ⟨⟨261065170, 9663676416⟩, 30, [], 30⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 261065170 9663676416 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 226634 (mod 8388608): B = 261082450 (mod 9663676416), clock 30, endpoint 31400687 + 1162261467 z. -/
def route885 : Chain :=
  ⟨⟨261082450, 9663676416⟩, 30, [], 30⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 261082450 9663676416 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 226954 (mod 8388608): B = 261451090 (mod 9663676416), clock 30, endpoint 3493892 + 129140163 z. -/
def route886 : Chain :=
  ⟨⟨261451090, 9663676416⟩, 30, [], 30⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 261451090 9663676416 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 226966 (mod 8388608): B = 261464914 (mod 9663676416), clock 30, endpoint 10482230 + 387420489 z. -/
def route887 : Chain :=
  ⟨⟨261464914, 9663676416⟩, 30, [], 30⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 261464914 9663676416 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 227248 (mod 8388608): B = 261789778 (mod 9663676416), clock 30, endpoint 10495253 + 387420489 z. -/
def route888 : Chain :=
  ⟨⟨261789778, 9663676416⟩, 30, [], 30⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 261789778 9663676416 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 227351 (mod 8388608): B = 261908434 (mod 9663676416), clock 30, endpoint 283500263 + 10460353203 z. -/
def route889 : Chain :=
  ⟨⟨261908434, 9663676416⟩, 30, [], 30⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 261908434 9663676416 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 227358 (mod 8388608): B = 261916498 (mod 9663676416), clock 30, endpoint 31501001 + 1162261467 z. -/
def route890 : Chain :=
  ⟨⟨261916498, 9663676416⟩, 30, [], 30⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 261916498 9663676416 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 227432 (mod 8388608): B = 262001746 (mod 9663676416), clock 30, endpoint 31511252 + 1162261467 z. -/
def route891 : Chain :=
  ⟨⟨262001746, 9663676416⟩, 30, [], 30⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 262001746 9663676416 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 227764 (mod 8388608): B = 262384210 (mod 9663676416), clock 30, endpoint 10519085 + 387420489 z. -/
def route892 : Chain :=
  ⟨⟨262384210, 9663676416⟩, 30, [], 30⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 262384210 9663676416 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 227774 (mod 8388608): B = 262395730 (mod 9663676416), clock 30, endpoint 31558637 + 1162261467 z. -/
def route893 : Chain :=
  ⟨⟨262395730, 9663676416⟩, 30, [], 30⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 262395730 9663676416 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 228094 (mod 8388608): B = 262764370 (mod 9663676416), clock 30, endpoint 3511442 + 129140163 z. -/
def route894 : Chain :=
  ⟨⟨262764370, 9663676416⟩, 30, [], 30⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 262764370 9663676416 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 229825 (mod 8388608): B = 264758482 (mod 9663676416), clock 30, endpoint 95528423 + 3486784401 z. -/
def route895 : Chain :=
  ⟨⟨264758482, 9663676416⟩, 30, [], 30⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 264758482 9663676416 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 230215 (mod 8388608): B = 265207762 (mod 9663676416), clock 30, endpoint 31896848 + 1162261467 z. -/
def route896 : Chain :=
  ⟨⟨265207762, 9663676416⟩, 30, [], 30⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 265207762 9663676416 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 230239 (mod 8388608): B = 265235410 (mod 9663676416), clock 30, endpoint 31900169 + 1162261467 z. -/
def route897 : Chain :=
  ⟨⟨265235410, 9663676416⟩, 30, [], 30⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 265235410 9663676416 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 230343 (mod 8388608): B = 265355218 (mod 9663676416), clock 30, endpoint 3546065 + 129140163 z. -/
def route898 : Chain :=
  ⟨⟨265355218, 9663676416⟩, 30, [], 30⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 265355218 9663676416 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 230457 (mod 8388608): B = 265486546 (mod 9663676416), clock 30, endpoint 3547820 + 129140163 z. -/
def route899 : Chain :=
  ⟨⟨265486546, 9663676416⟩, 30, [], 30⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 265486546 9663676416 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 230593 (mod 8388608): B = 265643218 (mod 9663676416), clock 30, endpoint 31949216 + 1162261467 z. -/
def route900 : Chain :=
  ⟨⟨265643218, 9663676416⟩, 30, [], 30⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 265643218 9663676416 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 231027 (mod 8388608): B = 266143186 (mod 9663676416), clock 30, endpoint 32009348 + 1162261467 z. -/
def route901 : Chain :=
  ⟨⟨266143186, 9663676416⟩, 30, [], 30⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 266143186 9663676416 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 231379 (mod 8388608): B = 266548690 (mod 9663676416), clock 30, endpoint 32058119 + 1162261467 z. -/
def route902 : Chain :=
  ⟨⟨266548690, 9663676416⟩, 30, [], 30⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 266548690 9663676416 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 231616 (mod 8388608): B = 266821714 (mod 9663676416), clock 30, endpoint 96272864 + 3486784401 z. -/
def route903 : Chain :=
  ⟨⟨266821714, 9663676416⟩, 30, [], 30⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 266821714 9663676416 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 231641 (mod 8388608): B = 266850514 (mod 9663676416), clock 30, endpoint 10698140 + 387420489 z. -/
def route904 : Chain :=
  ⟨⟨266850514, 9663676416⟩, 30, [], 30⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 266850514 9663676416 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 231759 (mod 8388608): B = 266986450 (mod 9663676416), clock 30, endpoint 32110769 + 1162261467 z. -/
def route905 : Chain :=
  ⟨⟨266986450, 9663676416⟩, 30, [], 30⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 266986450 9663676416 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 231831 (mod 8388608): B = 267069394 (mod 9663676416), clock 30, endpoint 10706915 + 387420489 z. -/
def route906 : Chain :=
  ⟨⟨267069394, 9663676416⟩, 30, [], 30⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 267069394 9663676416 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 231886 (mod 8388608): B = 267132754 (mod 9663676416), clock 30, endpoint 32128364 + 1162261467 z. -/
def route907 : Chain :=
  ⟨⟨267132754, 9663676416⟩, 30, [], 30⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 267132754 9663676416 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 231896 (mod 8388608): B = 267144274 (mod 9663676416), clock 30, endpoint 32129750 + 1162261467 z. -/
def route908 : Chain :=
  ⟨⟨267144274, 9663676416⟩, 30, [], 30⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 267144274 9663676416 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 232466 (mod 8388608): B = 267800914 (mod 9663676416), clock 30, endpoint 32208725 + 1162261467 z. -/
def route909 : Chain :=
  ⟨⟨267800914, 9663676416⟩, 30, [], 30⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 267800914 9663676416 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 232621 (mod 8388608): B = 267979474 (mod 9663676416), clock 30, endpoint 10743401 + 387420489 z. -/
def route910 : Chain :=
  ⟨⟨267979474, 9663676416⟩, 30, [], 30⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 267979474 9663676416 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 232743 (mod 8388608): B = 268120018 (mod 9663676416), clock 30, endpoint 10749035 + 387420489 z. -/
def route911 : Chain :=
  ⟨⟨268120018, 9663676416⟩, 30, [], 30⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 268120018 9663676416 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 232830 (mod 8388608): B = 268220242 (mod 9663676416), clock 30, endpoint 32259161 + 1162261467 z. -/
def route912 : Chain :=
  ⟨⟨268220242, 9663676416⟩, 30, [], 30⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 268220242 9663676416 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 232918 (mod 8388608): B = 268321618 (mod 9663676416), clock 30, endpoint 10757117 + 387420489 z. -/
def route913 : Chain :=
  ⟨⟨268321618, 9663676416⟩, 30, [], 30⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 268321618 9663676416 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 233199 (mod 8388608): B = 268645330 (mod 9663676416), clock 30, endpoint 10770095 + 387420489 z. -/
def route914 : Chain :=
  ⟨⟨268645330, 9663676416⟩, 30, [], 30⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 268645330 9663676416 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 233258 (mod 8388608): B = 268713298 (mod 9663676416), clock 30, endpoint 96955373 + 3486784401 z. -/
def route915 : Chain :=
  ⟨⟨268713298, 9663676416⟩, 30, [], 30⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 268713298 9663676416 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 233298 (mod 8388608): B = 268759378 (mod 9663676416), clock 30, endpoint 10774667 + 387420489 z. -/
def route916 : Chain :=
  ⟨⟨268759378, 9663676416⟩, 30, [], 30⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 268759378 9663676416 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 233374 (mod 8388608): B = 268846930 (mod 9663676416), clock 30, endpoint 10778177 + 387420489 z. -/
def route917 : Chain :=
  ⟨⟨268846930, 9663676416⟩, 30, [], 30⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 268846930 9663676416 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 233435 (mod 8388608): B = 268917202 (mod 9663676416), clock 30, endpoint 3593666 + 129140163 z. -/
def route918 : Chain :=
  ⟨⟨268917202, 9663676416⟩, 30, [], 30⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 268917202 9663676416 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 234129 (mod 8388608): B = 269716690 (mod 9663676416), clock 30, endpoint 3604349 + 129140163 z. -/
def route919 : Chain :=
  ⟨⟨269716690, 9663676416⟩, 30, [], 30⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 269716690 9663676416 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 234419 (mod 8388608): B = 270050770 (mod 9663676416), clock 30, endpoint 32479319 + 1162261467 z. -/
def route920 : Chain :=
  ⟨⟨270050770, 9663676416⟩, 30, [], 30⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 270050770 9663676416 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 234552 (mod 8388608): B = 270203986 (mod 9663676416), clock 30, endpoint 10832582 + 387420489 z. -/
def route921 : Chain :=
  ⟨⟨270203986, 9663676416⟩, 30, [], 30⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 270203986 9663676416 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 234647 (mod 8388608): B = 270313426 (mod 9663676416), clock 30, endpoint 32510909 + 1162261467 z. -/
def route922 : Chain :=
  ⟨⟨270313426, 9663676416⟩, 30, [], 30⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 270313426 9663676416 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 234754 (mod 8388608): B = 270436690 (mod 9663676416), clock 30, endpoint 292731590 + 10460353203 z. -/
def route923 : Chain :=
  ⟨⟨270436690, 9663676416⟩, 30, [], 30⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 270436690 9663676416 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 235459 (mod 8388608): B = 271248850 (mod 9663676416), clock 30, endpoint 3624824 + 129140163 z. -/
def route924 : Chain :=
  ⟨⟨271248850, 9663676416⟩, 30, [], 30⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 271248850 9663676416 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 236523 (mod 8388608): B = 272474578 (mod 9663676416), clock 30, endpoint 3641204 + 129140163 z. -/
def route925 : Chain :=
  ⟨⟨272474578, 9663676416⟩, 30, [], 30⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 272474578 9663676416 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 236602 (mod 8388608): B = 272565586 (mod 9663676416), clock 30, endpoint 98345330 + 3486784401 z. -/
def route926 : Chain :=
  ⟨⟨272565586, 9663676416⟩, 30, [], 30⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 272565586 9663676416 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 236711 (mod 8388608): B = 272691154 (mod 9663676416), clock 30, endpoint 98390639 + 3486784401 z. -/
def route927 : Chain :=
  ⟨⟨272691154, 9663676416⟩, 30, [], 30⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 272691154 9663676416 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 236948 (mod 8388608): B = 272964178 (mod 9663676416), clock 30, endpoint 32829716 + 1162261467 z. -/
def route928 : Chain :=
  ⟨⟨272964178, 9663676416⟩, 30, [], 30⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 272964178 9663676416 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 237183 (mod 8388608): B = 273234898 (mod 9663676416), clock 30, endpoint 3651365 + 129140163 z. -/
def route929 : Chain :=
  ⟨⟨273234898, 9663676416⟩, 30, [], 30⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 273234898 9663676416 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 237319 (mod 8388608): B = 273391570 (mod 9663676416), clock 30, endpoint 98643359 + 3486784401 z. -/
def route930 : Chain :=
  ⟨⟨273391570, 9663676416⟩, 30, [], 30⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 273391570 9663676416 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 237516 (mod 8388608): B = 273618514 (mod 9663676416), clock 30, endpoint 10969472 + 387420489 z. -/
def route931 : Chain :=
  ⟨⟨273618514, 9663676416⟩, 30, [], 30⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 273618514 9663676416 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 237637 (mod 8388608): B = 273757906 (mod 9663676416), clock 30, endpoint 10975061 + 387420489 z. -/
def route932 : Chain :=
  ⟨⟨273757906, 9663676416⟩, 30, [], 30⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 273757906 9663676416 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 237903 (mod 8388608): B = 274064338 (mod 9663676416), clock 30, endpoint 10987346 + 387420489 z. -/
def route933 : Chain :=
  ⟨⟨274064338, 9663676416⟩, 30, [], 30⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 274064338 9663676416 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 238126 (mod 8388608): B = 274321234 (mod 9663676416), clock 30, endpoint 32992931 + 1162261467 z. -/
def route934 : Chain :=
  ⟨⟨274321234, 9663676416⟩, 30, [], 30⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 274321234 9663676416 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 238149 (mod 8388608): B = 274347730 (mod 9663676416), clock 30, endpoint 407360 + 14348907 z. -/
def route935 : Chain :=
  ⟨⟨274347730, 9663676416⟩, 30, [], 30⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 274347730 9663676416 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 238869 (mod 8388608): B = 275177170 (mod 9663676416), clock 30, endpoint 11031959 + 387420489 z. -/
def route936 : Chain :=
  ⟨⟨275177170, 9663676416⟩, 30, [], 30⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 275177170 9663676416 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 239150 (mod 8388608): B = 275500882 (mod 9663676416), clock 30, endpoint 11044937 + 387420489 z. -/
def route937 : Chain :=
  ⟨⟨275500882, 9663676416⟩, 30, [], 30⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 275500882 9663676416 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 240070 (mod 8388608): B = 276560722 (mod 9663676416), clock 30, endpoint 11087426 + 387420489 z. -/
def route938 : Chain :=
  ⟨⟨276560722, 9663676416⟩, 30, [], 30⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 276560722 9663676416 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 240646 (mod 8388608): B = 277224274 (mod 9663676416), clock 30, endpoint 11114030 + 387420489 z. -/
def route939 : Chain :=
  ⟨⟨277224274, 9663676416⟩, 30, [], 30⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 277224274 9663676416 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 241047 (mod 8388608): B = 277686226 (mod 9663676416), clock 30, endpoint 33397643 + 1162261467 z. -/
def route940 : Chain :=
  ⟨⟨277686226, 9663676416⟩, 30, [], 30⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 277686226 9663676416 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 241612 (mod 8388608): B = 278337106 (mod 9663676416), clock 30, endpoint 33475925 + 1162261467 z. -/
def route941 : Chain :=
  ⟨⟨278337106, 9663676416⟩, 30, [], 30⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 278337106 9663676416 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 241683 (mod 8388608): B = 278418898 (mod 9663676416), clock 30, endpoint 33485762 + 1162261467 z. -/
def route942 : Chain :=
  ⟨⟨278418898, 9663676416⟩, 30, [], 30⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 278418898 9663676416 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 241727 (mod 8388608): B = 278469586 (mod 9663676416), clock 30, endpoint 11163953 + 387420489 z. -/
def route943 : Chain :=
  ⟨⟨278469586, 9663676416⟩, 30, [], 30⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 278469586 9663676416 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 242542 (mod 8388608): B = 279408466 (mod 9663676416), clock 30, endpoint 33604778 + 1162261467 z. -/
def route944 : Chain :=
  ⟨⟨279408466, 9663676416⟩, 30, [], 30⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 279408466 9663676416 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 242565 (mod 8388608): B = 279434962 (mod 9663676416), clock 30, endpoint 3734219 + 129140163 z. -/
def route945 : Chain :=
  ⟨⟨279434962, 9663676416⟩, 30, [], 30⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 279434962 9663676416 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 242867 (mod 8388608): B = 279782866 (mod 9663676416), clock 30, endpoint 11216603 + 387420489 z. -/
def route946 : Chain :=
  ⟨⟨279782866, 9663676416⟩, 30, [], 30⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 279782866 9663676416 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 243050 (mod 8388608): B = 279993682 (mod 9663676416), clock 30, endpoint 101025488 + 3486784401 z. -/
def route947 : Chain :=
  ⟨⟨279993682, 9663676416⟩, 30, [], 30⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 279993682 9663676416 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 243134 (mod 8388608): B = 280090450 (mod 9663676416), clock 30, endpoint 33686801 + 1162261467 z. -/
def route948 : Chain :=
  ⟨⟨280090450, 9663676416⟩, 30, [], 30⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 280090450 9663676416 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 243506 (mod 8388608): B = 280518994 (mod 9663676416), clock 30, endpoint 101215028 + 3486784401 z. -/
def route949 : Chain :=
  ⟨⟨280518994, 9663676416⟩, 30, [], 30⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 280518994 9663676416 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 243938 (mod 8388608): B = 281016658 (mod 9663676416), clock 30, endpoint 33798197 + 1162261467 z. -/
def route950 : Chain :=
  ⟨⟨281016658, 9663676416⟩, 30, [], 30⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 281016658 9663676416 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 244166 (mod 8388608): B = 281279314 (mod 9663676416), clock 30, endpoint 11276597 + 387420489 z. -/
def route951 : Chain :=
  ⟨⟨281279314, 9663676416⟩, 30, [], 30⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 281279314 9663676416 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 244671 (mod 8388608): B = 281861074 (mod 9663676416), clock 30, endpoint 1255547 + 43046721 z. -/
def route952 : Chain :=
  ⟨⟨281861074, 9663676416⟩, 30, [], 30⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 281861074 9663676416 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 244902 (mod 8388608): B = 282127186 (mod 9663676416), clock 30, endpoint 101795285 + 3486784401 z. -/
def route953 : Chain :=
  ⟨⟨282127186, 9663676416⟩, 30, [], 30⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 282127186 9663676416 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 245717 (mod 8388608): B = 283066066 (mod 9663676416), clock 30, endpoint 11348228 + 387420489 z. -/
def route954 : Chain :=
  ⟨⟨283066066, 9663676416⟩, 30, [], 30⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 283066066 9663676416 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 246610 (mod 8388608): B = 284094802 (mod 9663676416), clock 30, endpoint 34168412 + 1162261467 z. -/
def route955 : Chain :=
  ⟨⟨284094802, 9663676416⟩, 30, [], 30⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 284094802 9663676416 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 247023 (mod 8388608): B = 284570578 (mod 9663676416), clock 30, endpoint 11408546 + 387420489 z. -/
def route956 : Chain :=
  ⟨⟨284570578, 9663676416⟩, 30, [], 30⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 284570578 9663676416 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 247281 (mod 8388608): B = 284867794 (mod 9663676416), clock 30, endpoint 102784133 + 3486784401 z. -/
def route957 : Chain :=
  ⟨⟨284867794, 9663676416⟩, 30, [], 30⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 284867794 9663676416 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 247375 (mod 8388608): B = 284976082 (mod 9663676416), clock 30, endpoint 34274402 + 1162261467 z. -/
def route958 : Chain :=
  ⟨⟨284976082, 9663676416⟩, 30, [], 30⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 284976082 9663676416 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 247397 (mod 8388608): B = 285001426 (mod 9663676416), clock 30, endpoint 11425817 + 387420489 z. -/
def route959 : Chain :=
  ⟨⟨285001426, 9663676416⟩, 30, [], 30⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 285001426 9663676416 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 247501 (mod 8388608): B = 285121234 (mod 9663676416), clock 30, endpoint 11430620 + 387420489 z. -/
def route960 : Chain :=
  ⟨⟨285121234, 9663676416⟩, 30, [], 30⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 285121234 9663676416 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 247655 (mod 8388608): B = 285298642 (mod 9663676416), clock 30, endpoint 11437733 + 387420489 z. -/
def route961 : Chain :=
  ⟨⟨285298642, 9663676416⟩, 30, [], 30⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 285298642 9663676416 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 247769 (mod 8388608): B = 285429970 (mod 9663676416), clock 30, endpoint 11442998 + 387420489 z. -/
def route962 : Chain :=
  ⟨⟨285429970, 9663676416⟩, 30, [], 30⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 285429970 9663676416 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 247781 (mod 8388608): B = 285443794 (mod 9663676416), clock 30, endpoint 34330655 + 1162261467 z. -/
def route963 : Chain :=
  ⟨⟨285443794, 9663676416⟩, 30, [], 30⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 285443794 9663676416 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 248536 (mod 8388608): B = 286313554 (mod 9663676416), clock 30, endpoint 103305782 + 3486784401 z. -/
def route964 : Chain :=
  ⟨⟨286313554, 9663676416⟩, 30, [], 30⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 286313554 9663676416 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 248864 (mod 8388608): B = 286691410 (mod 9663676416), clock 30, endpoint 11493569 + 387420489 z. -/
def route965 : Chain :=
  ⟨⟨286691410, 9663676416⟩, 30, [], 30⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 286691410 9663676416 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 249054 (mod 8388608): B = 286910290 (mod 9663676416), clock 30, endpoint 103521098 + 3486784401 z. -/
def route966 : Chain :=
  ⟨⟨286910290, 9663676416⟩, 30, [], 30⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 286910290 9663676416 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 249224 (mod 8388608): B = 287106130 (mod 9663676416), clock 30, endpoint 103591754 + 3486784401 z. -/
def route967 : Chain :=
  ⟨⟨287106130, 9663676416⟩, 30, [], 30⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 287106130 9663676416 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 249253 (mod 8388608): B = 287139538 (mod 9663676416), clock 30, endpoint 3837179 + 129140163 z. -/
def route968 : Chain :=
  ⟨⟨287139538, 9663676416⟩, 30, [], 30⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 287139538 9663676416 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 249263 (mod 8388608): B = 287151058 (mod 9663676416), clock 30, endpoint 34535990 + 1162261467 z. -/
def route969 : Chain :=
  ⟨⟨287151058, 9663676416⟩, 30, [], 30⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 287151058 9663676416 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 249429 (mod 8388608): B = 287342290 (mod 9663676416), clock 30, endpoint 3839888 + 129140163 z. -/
def route970 : Chain :=
  ⟨⟨287342290, 9663676416⟩, 30, [], 30⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 287342290 9663676416 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 249438 (mod 8388608): B = 287352658 (mod 9663676416), clock 30, endpoint 34560236 + 1162261467 z. -/
def route971 : Chain :=
  ⟨⟨287352658, 9663676416⟩, 30, [], 30⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 287352658 9663676416 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 249491 (mod 8388608): B = 287413714 (mod 9663676416), clock 30, endpoint 34567580 + 1162261467 z. -/
def route972 : Chain :=
  ⟨⟨287413714, 9663676416⟩, 30, [], 30⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 287413714 9663676416 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 249595 (mod 8388608): B = 287533522 (mod 9663676416), clock 30, endpoint 3842444 + 129140163 z. -/
def route973 : Chain :=
  ⟨⟨287533522, 9663676416⟩, 30, [], 30⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 287533522 9663676416 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 249694 (mod 8388608): B = 287647570 (mod 9663676416), clock 30, endpoint 34595705 + 1162261467 z. -/
def route974 : Chain :=
  ⟨⟨287647570, 9663676416⟩, 30, [], 30⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 287647570 9663676416 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 249813 (mod 8388608): B = 287784658 (mod 9663676416), clock 30, endpoint 34612193 + 1162261467 z. -/
def route975 : Chain :=
  ⟨⟨287784658, 9663676416⟩, 30, [], 30⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 287784658 9663676416 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 249966 (mod 8388608): B = 287960914 (mod 9663676416), clock 30, endpoint 11544464 + 387420489 z. -/
def route976 : Chain :=
  ⟨⟨287960914, 9663676416⟩, 30, [], 30⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 287960914 9663676416 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 250479 (mod 8388608): B = 288551890 (mod 9663676416), clock 30, endpoint 34704470 + 1162261467 z. -/
def route977 : Chain :=
  ⟨⟨288551890, 9663676416⟩, 30, [], 30⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 288551890 9663676416 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 250531 (mod 8388608): B = 288611794 (mod 9663676416), clock 30, endpoint 3856853 + 129140163 z. -/
def route978 : Chain :=
  ⟨⟨288611794, 9663676416⟩, 30, [], 30⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 288611794 9663676416 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 250635 (mod 8388608): B = 288731602 (mod 9663676416), clock 30, endpoint 3858455 + 129140163 z. -/
def route979 : Chain :=
  ⟨⟨288731602, 9663676416⟩, 30, [], 30⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 288731602 9663676416 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 250791 (mod 8388608): B = 288911314 (mod 9663676416), clock 30, endpoint 34747697 + 1162261467 z. -/
def route980 : Chain :=
  ⟨⟨288911314, 9663676416⟩, 30, [], 30⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 288911314 9663676416 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 251037 (mod 8388608): B = 289194706 (mod 9663676416), clock 30, endpoint 11593928 + 387420489 z. -/
def route981 : Chain :=
  ⟨⟨289194706, 9663676416⟩, 30, [], 30⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 289194706 9663676416 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 251123 (mod 8388608): B = 289293778 (mod 9663676416), clock 30, endpoint 34793696 + 1162261467 z. -/
def route982 : Chain :=
  ⟨⟨289293778, 9663676416⟩, 30, [], 30⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 289293778 9663676416 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 251199 (mod 8388608): B = 289381330 (mod 9663676416), clock 30, endpoint 34804226 + 1162261467 z. -/
def route983 : Chain :=
  ⟨⟨289381330, 9663676416⟩, 30, [], 30⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 289381330 9663676416 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 251215 (mod 8388608): B = 289399762 (mod 9663676416), clock 30, endpoint 3867383 + 129140163 z. -/
def route984 : Chain :=
  ⟨⟨289399762, 9663676416⟩, 30, [], 30⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 289399762 9663676416 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 251557 (mod 8388608): B = 289793746 (mod 9663676416), clock 30, endpoint 3872648 + 129140163 z. -/
def route985 : Chain :=
  ⟨⟨289793746, 9663676416⟩, 30, [], 30⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 289793746 9663676416 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 251633 (mod 8388608): B = 289881298 (mod 9663676416), clock 30, endpoint 3873818 + 129140163 z. -/
def route986 : Chain :=
  ⟨⟨289881298, 9663676416⟩, 30, [], 30⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 289881298 9663676416 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 252133 (mod 8388608): B = 290457298 (mod 9663676416), clock 30, endpoint 34933634 + 1162261467 z. -/
def route987 : Chain :=
  ⟨⟨290457298, 9663676416⟩, 30, [], 30⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 290457298 9663676416 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 252469 (mod 8388608): B = 290844370 (mod 9663676416), clock 30, endpoint 3886688 + 129140163 z. -/
def route988 : Chain :=
  ⟨⟨290844370, 9663676416⟩, 30, [], 30⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 290844370 9663676416 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 252818 (mod 8388608): B = 291246418 (mod 9663676416), clock 30, endpoint 35028542 + 1162261467 z. -/
def route989 : Chain :=
  ⟨⟨291246418, 9663676416⟩, 30, [], 30⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 291246418 9663676416 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 253098 (mod 8388608): B = 291568978 (mod 9663676416), clock 30, endpoint 105202010 + 3486784401 z. -/
def route990 : Chain :=
  ⟨⟨291568978, 9663676416⟩, 30, [], 30⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 291568978 9663676416 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 253326 (mod 8388608): B = 291831634 (mod 9663676416), clock 30, endpoint 105296780 + 3486784401 z. -/
def route991 : Chain :=
  ⟨⟨291831634, 9663676416⟩, 30, [], 30⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 291831634 9663676416 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 253334 (mod 8388608): B = 291840850 (mod 9663676416), clock 30, endpoint 35100035 + 1162261467 z. -/
def route992 : Chain :=
  ⟨⟨291840850, 9663676416⟩, 30, [], 30⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 291840850 9663676416 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 253533 (mod 8388608): B = 292070098 (mod 9663676416), clock 30, endpoint 3903068 + 129140163 z. -/
def route993 : Chain :=
  ⟨⟨292070098, 9663676416⟩, 30, [], 30⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 292070098 9663676416 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 253799 (mod 8388608): B = 292376530 (mod 9663676416), clock 30, endpoint 3907163 + 129140163 z. -/
def route994 : Chain :=
  ⟨⟨292376530, 9663676416⟩, 30, [], 30⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 292376530 9663676416 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 254386 (mod 8388608): B = 293052754 (mod 9663676416), clock 30, endpoint 35245793 + 1162261467 z. -/
def route995 : Chain :=
  ⟨⟨293052754, 9663676416⟩, 30, [], 30⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 293052754 9663676416 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 254483 (mod 8388608): B = 293164498 (mod 9663676416), clock 30, endpoint 3917693 + 129140163 z. -/
def route996 : Chain :=
  ⟨⟨293164498, 9663676416⟩, 30, [], 30⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 293164498 9663676416 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 254728 (mod 8388608): B = 293446738 (mod 9663676416), clock 30, endpoint 35293178 + 1162261467 z. -/
def route997 : Chain :=
  ⟨⟨293446738, 9663676416⟩, 30, [], 30⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 293446738 9663676416 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 255283 (mod 8388608): B = 294086098 (mod 9663676416), clock 30, endpoint 35370074 + 1162261467 z. -/
def route998 : Chain :=
  ⟨⟨294086098, 9663676416⟩, 30, [], 30⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 294086098 9663676416 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 255298 (mod 8388608): B = 294103378 (mod 9663676416), clock 30, endpoint 35372153 + 1162261467 z. -/
def route999 : Chain :=
  ⟨⟨294103378, 9663676416⟩, 30, [], 30⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 294103378 9663676416 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 255431 (mod 8388608): B = 294256594 (mod 9663676416), clock 30, endpoint 106171742 + 3486784401 z. -/
def route1000 : Chain :=
  ⟨⟨294256594, 9663676416⟩, 30, [], 30⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 294256594 9663676416 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 255630 (mod 8388608): B = 294485842 (mod 9663676416), clock 30, endpoint 3935351 + 129140163 z. -/
def route1001 : Chain :=
  ⟨⟨294485842, 9663676416⟩, 30, [], 30⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 294485842 9663676416 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 255742 (mod 8388608): B = 294614866 (mod 9663676416), clock 30, endpoint 11811224 + 387420489 z. -/
def route1002 : Chain :=
  ⟨⟨294614866, 9663676416⟩, 30, [], 30⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 294614866 9663676416 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 256092 (mod 8388608): B = 295018066 (mod 9663676416), clock 30, endpoint 11827388 + 387420489 z. -/
def route1003 : Chain :=
  ⟨⟨295018066, 9663676416⟩, 30, [], 30⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 295018066 9663676416 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 256312 (mod 8388608): B = 295271506 (mod 9663676416), clock 30, endpoint 11837549 + 387420489 z. -/
def route1004 : Chain :=
  ⟨⟨295271506, 9663676416⟩, 30, [], 30⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 295271506 9663676416 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 256413 (mod 8388608): B = 295387858 (mod 9663676416), clock 30, endpoint 1315802 + 43046721 z. -/
def route1005 : Chain :=
  ⟨⟨295387858, 9663676416⟩, 30, [], 30⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 295387858 9663676416 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 256696 (mod 8388608): B = 295713874 (mod 9663676416), clock 30, endpoint 35565848 + 1162261467 z. -/
def route1006 : Chain :=
  ⟨⟨295713874, 9663676416⟩, 30, [], 30⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 295713874 9663676416 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 257781 (mod 8388608): B = 296963794 (mod 9663676416), clock 30, endpoint 1322822 + 43046721 z. -/
def route1007 : Chain :=
  ⟨⟨296963794, 9663676416⟩, 30, [], 30⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 296963794 9663676416 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 258471 (mod 8388608): B = 297758674 (mod 9663676416), clock 30, endpoint 11937260 + 387420489 z. -/
def route1008 : Chain :=
  ⟨⟨297758674, 9663676416⟩, 30, [], 30⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 297758674 9663676416 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 258509 (mod 8388608): B = 297802450 (mod 9663676416), clock 30, endpoint 107451137 + 3486784401 z. -/
def route1009 : Chain :=
  ⟨⟨297802450, 9663676416⟩, 30, [], 30⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 297802450 9663676416 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 258706 (mod 8388608): B = 298029394 (mod 9663676416), clock 30, endpoint 322599044 + 10460353203 z. -/
def route1010 : Chain :=
  ⟨⟨298029394, 9663676416⟩, 30, [], 30⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 298029394 9663676416 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 258754 (mod 8388608): B = 298084690 (mod 9663676416), clock 30, endpoint 35850989 + 1162261467 z. -/
def route1011 : Chain :=
  ⟨⟨298084690, 9663676416⟩, 30, [], 30⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 298084690 9663676416 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 258912 (mod 8388608): B = 298266706 (mod 9663676416), clock 30, endpoint 11957627 + 387420489 z. -/
def route1012 : Chain :=
  ⟨⟨298266706, 9663676416⟩, 30, [], 30⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 298266706 9663676416 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 258966 (mod 8388608): B = 298328914 (mod 9663676416), clock 30, endpoint 35880362 + 1162261467 z. -/
def route1013 : Chain :=
  ⟨⟨298328914, 9663676416⟩, 30, [], 30⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 298328914 9663676416 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 259832 (mod 8388608): B = 299326546 (mod 9663676416), clock 30, endpoint 108001046 + 3486784401 z. -/
def route1014 : Chain :=
  ⟨⟨299326546, 9663676416⟩, 30, [], 30⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 299326546 9663676416 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 259934 (mod 8388608): B = 299444050 (mod 9663676416), clock 30, endpoint 36014483 + 1162261467 z. -/
def route1015 : Chain :=
  ⟨⟨299444050, 9663676416⟩, 30, [], 30⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 299444050 9663676416 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 260050 (mod 8388608): B = 299577682 (mod 9663676416), clock 30, endpoint 108091658 + 3486784401 z. -/
def route1016 : Chain :=
  ⟨⟨299577682, 9663676416⟩, 30, [], 30⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 299577682 9663676416 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 260731 (mod 8388608): B = 300362194 (mod 9663676416), clock 30, endpoint 1337960 + 43046721 z. -/
def route1017 : Chain :=
  ⟨⟨300362194, 9663676416⟩, 30, [], 30⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 300362194 9663676416 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 260859 (mod 8388608): B = 300509650 (mod 9663676416), clock 30, endpoint 1338617 + 43046721 z. -/
def route1018 : Chain :=
  ⟨⟨300509650, 9663676416⟩, 30, [], 30⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 300509650 9663676416 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 260865 (mod 8388608): B = 300516562 (mod 9663676416), clock 30, endpoint 12047825 + 387420489 z. -/
def route1019 : Chain :=
  ⟨⟨300516562, 9663676416⟩, 30, [], 30⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 300516562 9663676416 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 260948 (mod 8388608): B = 300612178 (mod 9663676416), clock 30, endpoint 36154973 + 1162261467 z. -/
def route1020 : Chain :=
  ⟨⟨300612178, 9663676416⟩, 30, [], 30⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 300612178 9663676416 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 262347 (mod 8388608): B = 302223826 (mod 9663676416), clock 30, endpoint 12116270 + 387420489 z. -/
def route1021 : Chain :=
  ⟨⟨302223826, 9663676416⟩, 30, [], 30⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 302223826 9663676416 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 262663 (mod 8388608): B = 302587858 (mod 9663676416), clock 30, endpoint 36392591 + 1162261467 z. -/
def route1022 : Chain :=
  ⟨⟨302587858, 9663676416⟩, 30, [], 30⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 302587858 9663676416 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 262803 (mod 8388608): B = 302749138 (mod 9663676416), clock 30, endpoint 12137330 + 387420489 z. -/
def route1023 : Chain :=
  ⟨⟨302749138, 9663676416⟩, 30, [], 30⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 302749138 9663676416 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 262815 (mod 8388608): B = 302762962 (mod 9663676416), clock 30, endpoint 36413651 + 1162261467 z. -/
def route1024 : Chain :=
  ⟨⟨302762962, 9663676416⟩, 30, [], 30⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 302762962 9663676416 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 262917 (mod 8388608): B = 302880466 (mod 9663676416), clock 30, endpoint 12142595 + 387420489 z. -/
def route1025 : Chain :=
  ⟨⟨302880466, 9663676416⟩, 30, [], 30⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 302880466 9663676416 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 262929 (mod 8388608): B = 302894290 (mod 9663676416), clock 30, endpoint 36429446 + 1162261467 z. -/
def route1026 : Chain :=
  ⟨⟨302894290, 9663676416⟩, 30, [], 30⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 302894290 9663676416 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 263001 (mod 8388608): B = 302977234 (mod 9663676416), clock 30, endpoint 12146474 + 387420489 z. -/
def route1027 : Chain :=
  ⟨⟨302977234, 9663676416⟩, 30, [], 30⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 302977234 9663676416 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 263218 (mod 8388608): B = 303227218 (mod 9663676416), clock 30, endpoint 36469487 + 1162261467 z. -/
def route1028 : Chain :=
  ⟨⟨303227218, 9663676416⟩, 30, [], 30⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 303227218 9663676416 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 263375 (mod 8388608): B = 303408082 (mod 9663676416), clock 30, endpoint 4054583 + 129140163 z. -/
def route1029 : Chain :=
  ⟨⟨303408082, 9663676416⟩, 30, [], 30⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 303408082 9663676416 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 263487 (mod 8388608): B = 303537106 (mod 9663676416), clock 30, endpoint 12168920 + 387420489 z. -/
def route1030 : Chain :=
  ⟨⟨303537106, 9663676416⟩, 30, [], 30⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 303537106 9663676416 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 264031 (mod 8388608): B = 304163794 (mod 9663676416), clock 30, endpoint 36582131 + 1162261467 z. -/
def route1031 : Chain :=
  ⟨⟨304163794, 9663676416⟩, 30, [], 30⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 304163794 9663676416 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 264293 (mod 8388608): B = 304465618 (mod 9663676416), clock 30, endpoint 12206144 + 387420489 z. -/
def route1032 : Chain :=
  ⟨⟨304465618, 9663676416⟩, 30, [], 30⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 304465618 9663676416 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 264358 (mod 8388608): B = 304540498 (mod 9663676416), clock 30, endpoint 36627437 + 1162261467 z. -/
def route1033 : Chain :=
  ⟨⟨304540498, 9663676416⟩, 30, [], 30⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 304540498 9663676416 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 265070 (mod 8388608): B = 305360722 (mod 9663676416), clock 30, endpoint 36726086 + 1162261467 z. -/
def route1034 : Chain :=
  ⟨⟨305360722, 9663676416⟩, 30, [], 30⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 305360722 9663676416 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 265199 (mod 8388608): B = 305509330 (mod 9663676416), clock 30, endpoint 4082663 + 129140163 z. -/
def route1035 : Chain :=
  ⟨⟨305509330, 9663676416⟩, 30, [], 30⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 305509330 9663676416 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 265627 (mod 8388608): B = 306002386 (mod 9663676416), clock 30, endpoint 36803261 + 1162261467 z. -/
def route1036 : Chain :=
  ⟨⟨306002386, 9663676416⟩, 30, [], 30⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 306002386 9663676416 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 265874 (mod 8388608): B = 306286930 (mod 9663676416), clock 30, endpoint 12279161 + 387420489 z. -/
def route1037 : Chain :=
  ⟨⟨306286930, 9663676416⟩, 30, [], 30⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 306286930 9663676416 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 266297 (mod 8388608): B = 306774226 (mod 9663676416), clock 30, endpoint 12298697 + 387420489 z. -/
def route1038 : Chain :=
  ⟨⟨306774226, 9663676416⟩, 30, [], 30⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 306774226 9663676416 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 267411 (mod 8388608): B = 308057554 (mod 9663676416), clock 30, endpoint 37050437 + 1162261467 z. -/
def route1039 : Chain :=
  ⟨⟨308057554, 9663676416⟩, 30, [], 30⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 308057554 9663676416 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 267731 (mod 8388608): B = 308426194 (mod 9663676416), clock 30, endpoint 4121642 + 129140163 z. -/
def route1040 : Chain :=
  ⟨⟨308426194, 9663676416⟩, 30, [], 30⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 308426194 9663676416 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 268415 (mod 8388608): B = 309214162 (mod 9663676416), clock 30, endpoint 4132172 + 129140163 z. -/
def route1041 : Chain :=
  ⟨⟨309214162, 9663676416⟩, 30, [], 30⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 309214162 9663676416 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 268992 (mod 8388608): B = 309878866 (mod 9663676416), clock 30, endpoint 37269488 + 1162261467 z. -/
def route1042 : Chain :=
  ⟨⟨309878866, 9663676416⟩, 30, [], 30⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 309878866 9663676416 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 269189 (mod 8388608): B = 310105810 (mod 9663676416), clock 30, endpoint 4144088 + 129140163 z. -/
def route1043 : Chain :=
  ⟨⟨310105810, 9663676416⟩, 30, [], 30⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 310105810 9663676416 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 269327 (mod 8388608): B = 310264786 (mod 9663676416), clock 30, endpoint 4146212 + 129140163 z. -/
def route1044 : Chain :=
  ⟨⟨310264786, 9663676416⟩, 30, [], 30⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 310264786 9663676416 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 269560 (mod 8388608): B = 310533202 (mod 9663676416), clock 30, endpoint 12449396 + 387420489 z. -/
def route1045 : Chain :=
  ⟨⟨310533202, 9663676416⟩, 30, [], 30⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 310533202 9663676416 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 269714 (mod 8388608): B = 310710610 (mod 9663676416), clock 30, endpoint 37369523 + 1162261467 z. -/
def route1046 : Chain :=
  ⟨⟨310710610, 9663676416⟩, 30, [], 30⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 310710610 9663676416 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 269872 (mod 8388608): B = 310892626 (mod 9663676416), clock 30, endpoint 12463805 + 387420489 z. -/
def route1047 : Chain :=
  ⟨⟨310892626, 9663676416⟩, 30, [], 30⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 310892626 9663676416 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 270320 (mod 8388608): B = 311408722 (mod 9663676416), clock 30, endpoint 12484496 + 387420489 z. -/
def route1048 : Chain :=
  ⟨⟨311408722, 9663676416⟩, 30, [], 30⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 311408722 9663676416 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 270632 (mod 8388608): B = 311768146 (mod 9663676416), clock 30, endpoint 12498905 + 387420489 z. -/
def route1049 : Chain :=
  ⟨⟨311768146, 9663676416⟩, 30, [], 30⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 311768146 9663676416 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 270806 (mod 8388608): B = 311968594 (mod 9663676416), clock 30, endpoint 37520822 + 1162261467 z. -/
def route1050 : Chain :=
  ⟨⟨311968594, 9663676416⟩, 30, [], 30⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 311968594 9663676416 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 270898 (mod 8388608): B = 312074578 (mod 9663676416), clock 30, endpoint 12511190 + 387420489 z. -/
def route1051 : Chain :=
  ⟨⟨312074578, 9663676416⟩, 30, [], 30⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 312074578 9663676416 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 271277 (mod 8388608): B = 312511186 (mod 9663676416), clock 30, endpoint 12528695 + 387420489 z. -/
def route1052 : Chain :=
  ⟨⟨312511186, 9663676416⟩, 30, [], 30⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 312511186 9663676416 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 271990 (mod 8388608): B = 313332562 (mod 9663676416), clock 30, endpoint 12561623 + 387420489 z. -/
def route1053 : Chain :=
  ⟨⟨313332562, 9663676416⟩, 30, [], 30⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 313332562 9663676416 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 272088 (mod 8388608): B = 313445458 (mod 9663676416), clock 30, endpoint 37698446 + 1162261467 z. -/
def route1054 : Chain :=
  ⟨⟨313445458, 9663676416⟩, 30, [], 30⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 313445458 9663676416 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 272633 (mod 8388608): B = 314073298 (mod 9663676416), clock 30, endpoint 4197107 + 129140163 z. -/
def route1055 : Chain :=
  ⟨⟨314073298, 9663676416⟩, 30, [], 30⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 314073298 9663676416 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 272718 (mod 8388608): B = 314171218 (mod 9663676416), clock 30, endpoint 37785734 + 1162261467 z. -/
def route1056 : Chain :=
  ⟨⟨314171218, 9663676416⟩, 30, [], 30⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 314171218 9663676416 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 272975 (mod 8388608): B = 314467282 (mod 9663676416), clock 30, endpoint 4202372 + 129140163 z. -/
def route1057 : Chain :=
  ⟨⟨314467282, 9663676416⟩, 30, [], 30⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 314467282 9663676416 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 274227 (mod 8388608): B = 315909586 (mod 9663676416), clock 30, endpoint 12664937 + 387420489 z. -/
def route1058 : Chain :=
  ⟨⟨315909586, 9663676416⟩, 30, [], 30⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 315909586 9663676416 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 274868 (mod 8388608): B = 316648018 (mod 9663676416), clock 30, endpoint 4231514 + 129140163 z. -/
def route1059 : Chain :=
  ⟨⟨316648018, 9663676416⟩, 30, [], 30⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 316648018 9663676416 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 274982 (mod 8388608): B = 316779346 (mod 9663676416), clock 30, endpoint 4233269 + 129140163 z. -/
def route1060 : Chain :=
  ⟨⟨316779346, 9663676416⟩, 30, [], 30⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 316779346 9663676416 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 276041 (mod 8388608): B = 317999314 (mod 9663676416), clock 30, endpoint 12748715 + 387420489 z. -/
def route1061 : Chain :=
  ⟨⟨317999314, 9663676416⟩, 30, [], 30⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 317999314 9663676416 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 276115 (mod 8388608): B = 318084562 (mod 9663676416), clock 30, endpoint 114769190 + 3486784401 z. -/
def route1062 : Chain :=
  ⟨⟨318084562, 9663676416⟩, 30, [], 30⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 318084562 9663676416 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 276350 (mod 8388608): B = 318355282 (mod 9663676416), clock 30, endpoint 4254329 + 129140163 z. -/
def route1063 : Chain :=
  ⟨⟨318355282, 9663676416⟩, 30, [], 30⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 318355282 9663676416 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 276806 (mod 8388608): B = 318880594 (mod 9663676416), clock 30, endpoint 4261349 + 129140163 z. -/
def route1064 : Chain :=
  ⟨⟨318880594, 9663676416⟩, 30, [], 30⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 318880594 9663676416 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 276849 (mod 8388608): B = 318930130 (mod 9663676416), clock 30, endpoint 12786032 + 387420489 z. -/
def route1065 : Chain :=
  ⟨⟨318930130, 9663676416⟩, 30, [], 30⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 318930130 9663676416 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 276856 (mod 8388608): B = 318938194 (mod 9663676416), clock 30, endpoint 12786356 + 387420489 z. -/
def route1066 : Chain :=
  ⟨⟨318938194, 9663676416⟩, 30, [], 30⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 318938194 9663676416 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 277061 (mod 8388608): B = 319174354 (mod 9663676416), clock 30, endpoint 1421759 + 43046721 z. -/
def route1067 : Chain :=
  ⟨⟨319174354, 9663676416⟩, 30, [], 30⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 319174354 9663676416 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 277375 (mod 8388608): B = 319536082 (mod 9663676416), clock 30, endpoint 1423370 + 43046721 z. -/
def route1068 : Chain :=
  ⟨⟨319536082, 9663676416⟩, 30, [], 30⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 319536082 9663676416 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 277609 (mod 8388608): B = 319805650 (mod 9663676416), clock 30, endpoint 12821132 + 387420489 z. -/
def route1069 : Chain :=
  ⟨⟨319805650, 9663676416⟩, 30, [], 30⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 319805650 9663676416 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 277951 (mod 8388608): B = 320199634 (mod 9663676416), clock 30, endpoint 12836927 + 387420489 z. -/
def route1070 : Chain :=
  ⟨⟨320199634, 9663676416⟩, 30, [], 30⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 320199634 9663676416 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 278377 (mod 8388608): B = 320690386 (mod 9663676416), clock 30, endpoint 12856601 + 387420489 z. -/
def route1071 : Chain :=
  ⟨⟨320690386, 9663676416⟩, 30, [], 30⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 320690386 9663676416 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 278863 (mod 8388608): B = 321250258 (mod 9663676416), clock 30, endpoint 12879047 + 387420489 z. -/
def route1072 : Chain :=
  ⟨⟨321250258, 9663676416⟩, 30, [], 30⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 321250258 9663676416 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 278951 (mod 8388608): B = 321351634 (mod 9663676416), clock 30, endpoint 38649332 + 1162261467 z. -/
def route1073 : Chain :=
  ⟨⟨321351634, 9663676416⟩, 30, [], 30⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 321351634 9663676416 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 279506 (mod 8388608): B = 321990994 (mod 9663676416), clock 30, endpoint 38726228 + 1162261467 z. -/
def route1074 : Chain :=
  ⟨⟨321990994, 9663676416⟩, 30, [], 30⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 321990994 9663676416 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 279559 (mod 8388608): B = 322052050 (mod 9663676416), clock 30, endpoint 38733572 + 1162261467 z. -/
def route1075 : Chain :=
  ⟨⟨322052050, 9663676416⟩, 30, [], 30⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 322052050 9663676416 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 279963 (mod 8388608): B = 322517458 (mod 9663676416), clock 30, endpoint 12929849 + 387420489 z. -/
def route1076 : Chain :=
  ⟨⟨322517458, 9663676416⟩, 30, [], 30⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 322517458 9663676416 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 280190 (mod 8388608): B = 322778962 (mod 9663676416), clock 30, endpoint 38820998 + 1162261467 z. -/
def route1077 : Chain :=
  ⟨⟨322778962, 9663676416⟩, 30, [], 30⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 322778962 9663676416 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 280243 (mod 8388608): B = 322840018 (mod 9663676416), clock 30, endpoint 38828342 + 1162261467 z. -/
def route1078 : Chain :=
  ⟨⟨322840018, 9663676416⟩, 30, [], 30⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 322840018 9663676416 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 280390 (mod 8388608): B = 323009362 (mod 9663676416), clock 30, endpoint 12949571 + 387420489 z. -/
def route1079 : Chain :=
  ⟨⟨323009362, 9663676416⟩, 30, [], 30⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 323009362 9663676416 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 280391 (mod 8388608): B = 323010514 (mod 9663676416), clock 30, endpoint 12949616 + 387420489 z. -/
def route1080 : Chain :=
  ⟨⟨323010514, 9663676416⟩, 30, [], 30⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 323010514 9663676416 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 280471 (mod 8388608): B = 323102674 (mod 9663676416), clock 30, endpoint 38859932 + 1162261467 z. -/
def route1081 : Chain :=
  ⟨⟨323102674, 9663676416⟩, 30, [], 30⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 323102674 9663676416 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 280574 (mod 8388608): B = 323221330 (mod 9663676416), clock 30, endpoint 116622605 + 3486784401 z. -/
def route1082 : Chain :=
  ⟨⟨323221330, 9663676416⟩, 30, [], 30⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 323221330 9663676416 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 280809 (mod 8388608): B = 323492050 (mod 9663676416), clock 30, endpoint 12968921 + 387420489 z. -/
def route1083 : Chain :=
  ⟨⟨323492050, 9663676416⟩, 30, [], 30⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 323492050 9663676416 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 281016 (mod 8388608): B = 323730514 (mod 9663676416), clock 30, endpoint 38935442 + 1162261467 z. -/
def route1084 : Chain :=
  ⟨⟨323730514, 9663676416⟩, 30, [], 30⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 323730514 9663676416 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 281182 (mod 8388608): B = 323921746 (mod 9663676416), clock 30, endpoint 116875325 + 3486784401 z. -/
def route1085 : Chain :=
  ⟨⟨323921746, 9663676416⟩, 30, [], 30⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 323921746 9663676416 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 281283 (mod 8388608): B = 324038098 (mod 9663676416), clock 30, endpoint 4330271 + 129140163 z. -/
def route1086 : Chain :=
  ⟨⟨324038098, 9663676416⟩, 30, [], 30⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 324038098 9663676416 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 282777 (mod 8388608): B = 325759186 (mod 9663676416), clock 30, endpoint 13059812 + 387420489 z. -/
def route1087 : Chain :=
  ⟨⟨325759186, 9663676416⟩, 30, [], 30⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 325759186 9663676416 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 282934 (mod 8388608): B = 325940050 (mod 9663676416), clock 30, endpoint 352810667 + 10460353203 z. -/
def route1088 : Chain :=
  ⟨⟨325940050, 9663676416⟩, 30, [], 30⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 325940050 9663676416 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 283397 (mod 8388608): B = 326473426 (mod 9663676416), clock 30, endpoint 39265337 + 1162261467 z. -/
def route1089 : Chain :=
  ⟨⟨326473426, 9663676416⟩, 30, [], 30⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 326473426 9663676416 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 283717 (mod 8388608): B = 326842066 (mod 9663676416), clock 30, endpoint 13103228 + 387420489 z. -/
def route1090 : Chain :=
  ⟨⟨326842066, 9663676416⟩, 30, [], 30⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 326842066 9663676416 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 283973 (mod 8388608): B = 327136978 (mod 9663676416), clock 30, endpoint 1457228 + 43046721 z. -/
def route1091 : Chain :=
  ⟨⟨327136978, 9663676416⟩, 30, [], 30⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 327136978 9663676416 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 283995 (mod 8388608): B = 327162322 (mod 9663676416), clock 30, endpoint 4372022 + 129140163 z. -/
def route1092 : Chain :=
  ⟨⟨327162322, 9663676416⟩, 30, [], 30⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 327162322 9663676416 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 284209 (mod 8388608): B = 327408850 (mod 9663676416), clock 30, endpoint 4375316 + 129140163 z. -/
def route1093 : Chain :=
  ⟨⟨327408850, 9663676416⟩, 30, [], 30⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 327408850 9663676416 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 284373 (mod 8388608): B = 327597778 (mod 9663676416), clock 30, endpoint 13133522 + 387420489 z. -/
def route1094 : Chain :=
  ⟨⟨327597778, 9663676416⟩, 30, [], 30⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 327597778 9663676416 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 285273 (mod 8388608): B = 328634578 (mod 9663676416), clock 30, endpoint 4391696 + 129140163 z. -/
def route1095 : Chain :=
  ⟨⟨328634578, 9663676416⟩, 30, [], 30⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 328634578 9663676416 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 285399 (mod 8388608): B = 328779730 (mod 9663676416), clock 30, endpoint 13180907 + 387420489 z. -/
def route1096 : Chain :=
  ⟨⟨328779730, 9663676416⟩, 30, [], 30⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 328779730 9663676416 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 285780 (mod 8388608): B = 329218642 (mod 9663676416), clock 30, endpoint 13198502 + 387420489 z. -/
def route1097 : Chain :=
  ⟨⟨329218642, 9663676416⟩, 30, [], 30⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 329218642 9663676416 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 286147 (mod 8388608): B = 329641426 (mod 9663676416), clock 30, endpoint 4405151 + 129140163 z. -/
def route1098 : Chain :=
  ⟨⟨329641426, 9663676416⟩, 30, [], 30⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 329641426 9663676416 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 286350 (mod 8388608): B = 329875282 (mod 9663676416), clock 30, endpoint 13224827 + 387420489 z. -/
def route1099 : Chain :=
  ⟨⟨329875282, 9663676416⟩, 30, [], 30⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 329875282 9663676416 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 286474 (mod 8388608): B = 330018130 (mod 9663676416), clock 30, endpoint 1470062 + 43046721 z. -/
def route1100 : Chain :=
  ⟨⟨330018130, 9663676416⟩, 30, [], 30⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 330018130 9663676416 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 286600 (mod 8388608): B = 330163282 (mod 9663676416), clock 30, endpoint 39709118 + 1162261467 z. -/
def route1101 : Chain :=
  ⟨⟨330163282, 9663676416⟩, 30, [], 30⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 330163282 9663676416 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 286608 (mod 8388608): B = 330172498 (mod 9663676416), clock 30, endpoint 13236743 + 387420489 z. -/
def route1102 : Chain :=
  ⟨⟨330172498, 9663676416⟩, 30, [], 30⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 330172498 9663676416 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 286755 (mod 8388608): B = 330341842 (mod 9663676416), clock 30, endpoint 4414511 + 129140163 z. -/
def route1103 : Chain :=
  ⟨⟨330341842, 9663676416⟩, 30, [], 30⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 330341842 9663676416 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 286958 (mod 8388608): B = 330575698 (mod 9663676416), clock 30, endpoint 13252907 + 387420489 z. -/
def route1104 : Chain :=
  ⟨⟨330575698, 9663676416⟩, 30, [], 30⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 330575698 9663676416 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 286983 (mod 8388608): B = 330604498 (mod 9663676416), clock 30, endpoint 4418021 + 129140163 z. -/
def route1105 : Chain :=
  ⟨⟨330604498, 9663676416⟩, 30, [], 30⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 330604498 9663676416 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 287173 (mod 8388608): B = 330823378 (mod 9663676416), clock 30, endpoint 4420946 + 129140163 z. -/
def route1106 : Chain :=
  ⟨⟨330823378, 9663676416⟩, 30, [], 30⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 330823378 9663676416 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 287262 (mod 8388608): B = 330925906 (mod 9663676416), clock 30, endpoint 13266947 + 387420489 z. -/
def route1107 : Chain :=
  ⟨⟨330925906, 9663676416⟩, 30, [], 30⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 330925906 9663676416 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 287429 (mod 8388608): B = 331118290 (mod 9663676416), clock 30, endpoint 4424888 + 129140163 z. -/
def route1108 : Chain :=
  ⟨⟨331118290, 9663676416⟩, 30, [], 30⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 331118290 9663676416 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 287621 (mod 8388608): B = 331339474 (mod 9663676416), clock 30, endpoint 1475948 + 43046721 z. -/
def route1109 : Chain :=
  ⟨⟨331339474, 9663676416⟩, 30, [], 30⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 331339474 9663676416 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 287779 (mod 8388608): B = 331521490 (mod 9663676416), clock 30, endpoint 119617418 + 3486784401 z. -/
def route1110 : Chain :=
  ⟨⟨331521490, 9663676416⟩, 30, [], 30⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 331521490 9663676416 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 288365 (mod 8388608): B = 332196562 (mod 9663676416), clock 30, endpoint 493256 + 14348907 z. -/
def route1111 : Chain :=
  ⟨⟨332196562, 9663676416⟩, 30, [], 30⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 332196562 9663676416 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 288467 (mod 8388608): B = 332314066 (mod 9663676416), clock 30, endpoint 39967796 + 1162261467 z. -/
def route1112 : Chain :=
  ⟨⟨332314066, 9663676416⟩, 30, [], 30⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 332314066 9663676416 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 288881 (mod 8388608): B = 332790994 (mod 9663676416), clock 30, endpoint 13341719 + 387420489 z. -/
def route1113 : Chain :=
  ⟨⟨332790994, 9663676416⟩, 30, [], 30⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 332790994 9663676416 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 289189 (mod 8388608): B = 333145810 (mod 9663676416), clock 30, endpoint 40067831 + 1162261467 z. -/
def route1114 : Chain :=
  ⟨⟨333145810, 9663676416⟩, 30, [], 30⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 333145810 9663676416 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 289223 (mod 8388608): B = 333184978 (mod 9663676416), clock 30, endpoint 13357514 + 387420489 z. -/
def route1115 : Chain :=
  ⟨⟨333184978, 9663676416⟩, 30, [], 30⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 333184978 9663676416 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 289331 (mod 8388608): B = 333309394 (mod 9663676416), clock 30, endpoint 40087505 + 1162261467 z. -/
def route1116 : Chain :=
  ⟨⟨333309394, 9663676416⟩, 30, [], 30⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 333309394 9663676416 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 289332 (mod 8388608): B = 333310546 (mod 9663676416), clock 30, endpoint 4454183 + 129140163 z. -/
def route1117 : Chain :=
  ⟨⟨333310546, 9663676416⟩, 30, [], 30⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 333310546 9663676416 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 289546 (mod 8388608): B = 333557074 (mod 9663676416), clock 30, endpoint 40117295 + 1162261467 z. -/
def route1118 : Chain :=
  ⟨⟨333557074, 9663676416⟩, 30, [], 30⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 333557074 9663676416 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 289858 (mod 8388608): B = 333916498 (mod 9663676416), clock 30, endpoint 40160522 + 1162261467 z. -/
def route1119 : Chain :=
  ⟨⟨333916498, 9663676416⟩, 30, [], 30⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 333916498 9663676416 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 290135 (mod 8388608): B = 334235602 (mod 9663676416), clock 30, endpoint 13399634 + 387420489 z. -/
def route1120 : Chain :=
  ⟨⟨334235602, 9663676416⟩, 30, [], 30⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 334235602 9663676416 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 290266 (mod 8388608): B = 334386514 (mod 9663676416), clock 30, endpoint 40217051 + 1162261467 z. -/
def route1121 : Chain :=
  ⟨⟨334386514, 9663676416⟩, 30, [], 30⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 334386514 9663676416 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 290440 (mod 8388608): B = 334586962 (mod 9663676416), clock 30, endpoint 40241159 + 1162261467 z. -/
def route1122 : Chain :=
  ⟨⟨334586962, 9663676416⟩, 30, [], 30⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 334586962 9663676416 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 290646 (mod 8388608): B = 334824274 (mod 9663676416), clock 30, endpoint 40269701 + 1162261467 z. -/
def route1123 : Chain :=
  ⟨⟨334824274, 9663676416⟩, 30, [], 30⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 334824274 9663676416 :=
  path (face J) hinv route1123 (by decide +kernel)

/-- n = 291064 (mod 8388608): B = 335305810 (mod 9663676416), clock 30, endpoint 40327616 + 1162261467 z. -/
def route1124 : Chain :=
  ⟨⟨335305810, 9663676416⟩, 30, [], 30⟩

theorem line1124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 335305810 9663676416 :=
  path (face J) hinv route1124 (by decide +kernel)

/-- n = 291154 (mod 8388608): B = 335409490 (mod 9663676416), clock 30, endpoint 121020257 + 3486784401 z. -/
def route1125 : Chain :=
  ⟨⟨335409490, 9663676416⟩, 30, [], 30⟩

theorem line1125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 335409490 9663676416 :=
  path (face J) hinv route1125 (by decide +kernel)

/-- n = 291731 (mod 8388608): B = 336074194 (mod 9663676416), clock 30, endpoint 13473344 + 387420489 z. -/
def route1126 : Chain :=
  ⟨⟨336074194, 9663676416⟩, 30, [], 30⟩

theorem line1126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 336074194 9663676416 :=
  path (face J) hinv route1126 (by decide +kernel)

/-- n = 291838 (mod 8388608): B = 336197458 (mod 9663676416), clock 30, endpoint 121304567 + 3486784401 z. -/
def route1127 : Chain :=
  ⟨⟨336197458, 9663676416⟩, 30, [], 30⟩

theorem line1127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 336197458 9663676416 :=
  path (face J) hinv route1127 (by decide +kernel)

/-- n = 291939 (mod 8388608): B = 336313810 (mod 9663676416), clock 30, endpoint 1498106 + 43046721 z. -/
def route1128 : Chain :=
  ⟨⟨336313810, 9663676416⟩, 30, [], 30⟩

theorem line1128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 336313810 9663676416 :=
  path (face J) hinv route1128 (by decide +kernel)

/-- n = 292170 (mod 8388608): B = 336579922 (mod 9663676416), clock 30, endpoint 121442564 + 3486784401 z. -/
def route1129 : Chain :=
  ⟨⟨336579922, 9663676416⟩, 30, [], 30⟩

theorem line1129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 336579922 9663676416 :=
  path (face J) hinv route1129 (by decide +kernel)

/-- n = 292275 (mod 8388608): B = 336700882 (mod 9663676416), clock 30, endpoint 364458629 + 10460353203 z. -/
def route1130 : Chain :=
  ⟨⟨336700882, 9663676416⟩, 30, [], 30⟩

theorem line1130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 336700882 9663676416 :=
  path (face J) hinv route1130 (by decide +kernel)

/-- n = 292676 (mod 8388608): B = 337162834 (mod 9663676416), clock 30, endpoint 4505663 + 129140163 z. -/
def route1131 : Chain :=
  ⟨⟨337162834, 9663676416⟩, 30, [], 30⟩

theorem line1131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 337162834 9663676416 :=
  path (face J) hinv route1131 (by decide +kernel)

/-- n = 292866 (mod 8388608): B = 337381714 (mod 9663676416), clock 30, endpoint 4508588 + 129140163 z. -/
def route1132 : Chain :=
  ⟨⟨337381714, 9663676416⟩, 30, [], 30⟩

theorem line1132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 337381714 9663676416 :=
  path (face J) hinv route1132 (by decide +kernel)

/-- n = 292902 (mod 8388608): B = 337423186 (mod 9663676416), clock 30, endpoint 121746827 + 3486784401 z. -/
def route1133 : Chain :=
  ⟨⟨337423186, 9663676416⟩, 30, [], 30⟩

theorem line1133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 337423186 9663676416 :=
  path (face J) hinv route1133 (by decide +kernel)

/-- n = 293030 (mod 8388608): B = 337570642 (mod 9663676416), clock 30, endpoint 13533338 + 387420489 z. -/
def route1134 : Chain :=
  ⟨⟨337570642, 9663676416⟩, 30, [], 30⟩

theorem line1134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 337570642 9663676416 :=
  path (face J) hinv route1134 (by decide +kernel)

/-- n = 293702 (mod 8388608): B = 338344786 (mod 9663676416), clock 30, endpoint 4521458 + 129140163 z. -/
def route1135 : Chain :=
  ⟨⟨338344786, 9663676416⟩, 30, [], 30⟩

theorem line1135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 338344786 9663676416 :=
  path (face J) hinv route1135 (by decide +kernel)

/-- n = 293719 (mod 8388608): B = 338364370 (mod 9663676416), clock 30, endpoint 40695473 + 1162261467 z. -/
def route1136 : Chain :=
  ⟨⟨338364370, 9663676416⟩, 30, [], 30⟩

theorem line1136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 338364370 9663676416 :=
  path (face J) hinv route1136 (by decide +kernel)

/-- n = 293897 (mod 8388608): B = 338569426 (mod 9663676416), clock 30, endpoint 13573379 + 387420489 z. -/
def route1137 : Chain :=
  ⟨⟨338569426, 9663676416⟩, 30, [], 30⟩

theorem line1137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 338569426 9663676416 :=
  path (face J) hinv route1137 (by decide +kernel)

/-- n = 294187 (mod 8388608): B = 338903506 (mod 9663676416), clock 30, endpoint 40760315 + 1162261467 z. -/
def route1138 : Chain :=
  ⟨⟨338903506, 9663676416⟩, 30, [], 30⟩

theorem line1138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 338903506 9663676416 :=
  path (face J) hinv route1138 (by decide +kernel)

/-- n = 294209 (mod 8388608): B = 338928850 (mod 9663676416), clock 30, endpoint 13587788 + 387420489 z. -/
def route1139 : Chain :=
  ⟨⟨338928850, 9663676416⟩, 30, [], 30⟩

theorem line1139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 338928850 9663676416 :=
  path (face J) hinv route1139 (by decide +kernel)

/-- n = 294467 (mod 8388608): B = 339226066 (mod 9663676416), clock 30, endpoint 13599704 + 387420489 z. -/
def route1140 : Chain :=
  ⟨⟨339226066, 9663676416⟩, 30, [], 30⟩

theorem line1140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 339226066 9663676416 :=
  path (face J) hinv route1140 (by decide +kernel)

/-- n = 294665 (mod 8388608): B = 339454162 (mod 9663676416), clock 30, endpoint 13608848 + 387420489 z. -/
def route1141 : Chain :=
  ⟨⟨339454162, 9663676416⟩, 30, [], 30⟩

theorem line1141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 339454162 9663676416 :=
  path (face J) hinv route1141 (by decide +kernel)

/-- n = 294821 (mod 8388608): B = 339633874 (mod 9663676416), clock 30, endpoint 40848158 + 1162261467 z. -/
def route1142 : Chain :=
  ⟨⟨339633874, 9663676416⟩, 30, [], 30⟩

theorem line1142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 339633874 9663676416 :=
  path (face J) hinv route1142 (by decide +kernel)

/-- n = 294854 (mod 8388608): B = 339671890 (mod 9663676416), clock 30, endpoint 13617578 + 387420489 z. -/
def route1143 : Chain :=
  ⟨⟨339671890, 9663676416⟩, 30, [], 30⟩

theorem line1143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 339671890 9663676416 :=
  path (face J) hinv route1143 (by decide +kernel)

/-- n = 294855 (mod 8388608): B = 339673042 (mod 9663676416), clock 30, endpoint 13617623 + 387420489 z. -/
def route1144 : Chain :=
  ⟨⟨339673042, 9663676416⟩, 30, [], 30⟩

theorem line1144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 339673042 9663676416 :=
  path (face J) hinv route1144 (by decide +kernel)

/-- n = 295262 (mod 8388608): B = 340141906 (mod 9663676416), clock 30, endpoint 40909259 + 1162261467 z. -/
def route1145 : Chain :=
  ⟨⟨340141906, 9663676416⟩, 30, [], 30⟩

theorem line1145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 340141906 9663676416 :=
  path (face J) hinv route1145 (by decide +kernel)

/-- n = 295381 (mod 8388608): B = 340278994 (mod 9663676416), clock 30, endpoint 4547306 + 129140163 z. -/
def route1146 : Chain :=
  ⟨⟨340278994, 9663676416⟩, 30, [], 30⟩

theorem line1146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 340278994 9663676416 :=
  path (face J) hinv route1146 (by decide +kernel)

/-- n = 295680 (mod 8388608): B = 340623442 (mod 9663676416), clock 30, endpoint 40967174 + 1162261467 z. -/
def route1147 : Chain :=
  ⟨⟨340623442, 9663676416⟩, 30, [], 30⟩

theorem line1147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 340623442 9663676416 :=
  path (face J) hinv route1147 (by decide +kernel)

/-- n = 295887 (mod 8388608): B = 340861906 (mod 9663676416), clock 30, endpoint 13665287 + 387420489 z. -/
def route1148 : Chain :=
  ⟨⟨340861906, 9663676416⟩, 30, [], 30⟩

theorem line1148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 340861906 9663676416 :=
  path (face J) hinv route1148 (by decide +kernel)

/-- n = 296291 (mod 8388608): B = 341327314 (mod 9663676416), clock 30, endpoint 13683944 + 387420489 z. -/
def route1149 : Chain :=
  ⟨⟨341327314, 9663676416⟩, 30, [], 30⟩

theorem line1149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 341327314 9663676416 :=
  path (face J) hinv route1149 (by decide +kernel)

/-- n = 296375 (mod 8388608): B = 341424082 (mod 9663676416), clock 30, endpoint 13687823 + 387420489 z. -/
def route1150 : Chain :=
  ⟨⟨341424082, 9663676416⟩, 30, [], 30⟩

theorem line1150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 341424082 9663676416 :=
  path (face J) hinv route1150 (by decide +kernel)

/-- n = 296478 (mod 8388608): B = 341542738 (mod 9663676416), clock 30, endpoint 41077739 + 1162261467 z. -/
def route1151 : Chain :=
  ⟨⟨341542738, 9663676416⟩, 30, [], 30⟩

theorem line1151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 341542738 9663676416 :=
  path (face J) hinv route1151 (by decide +kernel)

/-- n = 296527 (mod 8388608): B = 341599186 (mod 9663676416), clock 30, endpoint 13694843 + 387420489 z. -/
def route1152 : Chain :=
  ⟨⟨341599186, 9663676416⟩, 30, [], 30⟩

theorem line1152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 341599186 9663676416 :=
  path (face J) hinv route1152 (by decide +kernel)

/-- n = 296571 (mod 8388608): B = 341649874 (mod 9663676416), clock 30, endpoint 13696877 + 387420489 z. -/
def route1153 : Chain :=
  ⟨⟨341649874, 9663676416⟩, 30, [], 30⟩

theorem line1153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 341649874 9663676416 :=
  path (face J) hinv route1153 (by decide +kernel)

/-- n = 296607 (mod 8388608): B = 341691346 (mod 9663676416), clock 30, endpoint 41095613 + 1162261467 z. -/
def route1154 : Chain :=
  ⟨⟨341691346, 9663676416⟩, 30, [], 30⟩

theorem line1154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 341691346 9663676416 :=
  path (face J) hinv route1154 (by decide +kernel)

/-- n = 296793 (mod 8388608): B = 341905618 (mod 9663676416), clock 30, endpoint 13707128 + 387420489 z. -/
def route1155 : Chain :=
  ⟨⟨341905618, 9663676416⟩, 30, [], 30⟩

theorem line1155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 341905618 9663676416 :=
  path (face J) hinv route1155 (by decide +kernel)

/-- n = 296890 (mod 8388608): B = 342017362 (mod 9663676416), clock 30, endpoint 123404465 + 3486784401 z. -/
def route1156 : Chain :=
  ⟨⟨342017362, 9663676416⟩, 30, [], 30⟩

theorem line1156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 342017362 9663676416 :=
  path (face J) hinv route1156 (by decide +kernel)

/-- n = 297177 (mod 8388608): B = 342347986 (mod 9663676416), clock 30, endpoint 41174588 + 1162261467 z. -/
def route1157 : Chain :=
  ⟨⟨342347986, 9663676416⟩, 30, [], 30⟩

theorem line1157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 342347986 9663676416 :=
  path (face J) hinv route1157 (by decide +kernel)

/-- n = 297647 (mod 8388608): B = 342889426 (mod 9663676416), clock 30, endpoint 41239712 + 1162261467 z. -/
def route1158 : Chain :=
  ⟨⟨342889426, 9663676416⟩, 30, [], 30⟩

theorem line1158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 342889426 9663676416 :=
  path (face J) hinv route1158 (by decide +kernel)

/-- n = 297775 (mod 8388608): B = 343036882 (mod 9663676416), clock 30, endpoint 4584161 + 129140163 z. -/
def route1159 : Chain :=
  ⟨⟨343036882, 9663676416⟩, 30, [], 30⟩

theorem line1159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 343036882 9663676416 :=
  path (face J) hinv route1159 (by decide +kernel)

/-- n = 298424 (mod 8388608): B = 343784530 (mod 9663676416), clock 30, endpoint 372126251 + 10460353203 z. -/
def route1160 : Chain :=
  ⟨⟨343784530, 9663676416⟩, 30, [], 30⟩

theorem line1160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 343784530 9663676416 :=
  path (face J) hinv route1160 (by decide +kernel)

/-- n = 298445 (mod 8388608): B = 343808722 (mod 9663676416), clock 30, endpoint 4594475 + 129140163 z. -/
def route1161 : Chain :=
  ⟨⟨343808722, 9663676416⟩, 30, [], 30⟩

theorem line1161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 343808722 9663676416 :=
  path (face J) hinv route1161 (by decide +kernel)

/-- n = 298459 (mod 8388608): B = 343824850 (mod 9663676416), clock 30, endpoint 4594691 + 129140163 z. -/
def route1162 : Chain :=
  ⟨⟨343824850, 9663676416⟩, 30, [], 30⟩

theorem line1162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 343824850 9663676416 :=
  path (face J) hinv route1162 (by decide +kernel)

/-- n = 298559 (mod 8388608): B = 343940050 (mod 9663676416), clock 30, endpoint 4596230 + 129140163 z. -/
def route1163 : Chain :=
  ⟨⟨343940050, 9663676416⟩, 30, [], 30⟩

theorem line1163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 343940050 9663676416 :=
  path (face J) hinv route1163 (by decide +kernel)

/-- n = 298847 (mod 8388608): B = 344271826 (mod 9663676416), clock 30, endpoint 41405969 + 1162261467 z. -/
def route1164 : Chain :=
  ⟨⟨344271826, 9663676416⟩, 30, [], 30⟩

theorem line1164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 344271826 9663676416 :=
  path (face J) hinv route1164 (by decide +kernel)

/-- n = 299157 (mod 8388608): B = 344628946 (mod 9663676416), clock 30, endpoint 4605437 + 129140163 z. -/
def route1165 : Chain :=
  ⟨⟨344628946, 9663676416⟩, 30, [], 30⟩

theorem line1165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 344628946 9663676416 :=
  path (face J) hinv route1165 (by decide +kernel)

/-- n = 299313 (mod 8388608): B = 344808658 (mod 9663676416), clock 30, endpoint 41470535 + 1162261467 z. -/
def route1166 : Chain :=
  ⟨⟨344808658, 9663676416⟩, 30, [], 30⟩

theorem line1166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 344808658 9663676416 :=
  path (face J) hinv route1166 (by decide +kernel)

/-- n = 299599 (mod 8388608): B = 345138130 (mod 9663676416), clock 30, endpoint 4612241 + 129140163 z. -/
def route1167 : Chain :=
  ⟨⟨345138130, 9663676416⟩, 30, [], 30⟩

theorem line1167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 345138130 9663676416 :=
  path (face J) hinv route1167 (by decide +kernel)

/-- n = 299749 (mod 8388608): B = 345310930 (mod 9663676416), clock 30, endpoint 13843649 + 387420489 z. -/
def route1168 : Chain :=
  ⟨⟨345310930, 9663676416⟩, 30, [], 30⟩

theorem line1168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 345310930 9663676416 :=
  path (face J) hinv route1168 (by decide +kernel)

/-- n = 299887 (mod 8388608): B = 345469906 (mod 9663676416), clock 30, endpoint 124650191 + 3486784401 z. -/
def route1169 : Chain :=
  ⟨⟨345469906, 9663676416⟩, 30, [], 30⟩

theorem line1169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 345469906 9663676416 :=
  path (face J) hinv route1169 (by decide +kernel)

/-- n = 300039 (mod 8388608): B = 345645010 (mod 9663676416), clock 30, endpoint 124713371 + 3486784401 z. -/
def route1170 : Chain :=
  ⟨⟨345645010, 9663676416⟩, 30, [], 30⟩

theorem line1170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 345645010 9663676416 :=
  path (face J) hinv route1170 (by decide +kernel)

/-- n = 300419 (mod 8388608): B = 346082770 (mod 9663676416), clock 30, endpoint 124871321 + 3486784401 z. -/
def route1171 : Chain :=
  ⟨⟨346082770, 9663676416⟩, 30, [], 30⟩

theorem line1171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 346082770 9663676416 :=
  path (face J) hinv route1171 (by decide +kernel)

/-- n = 300611 (mod 8388608): B = 346303954 (mod 9663676416), clock 30, endpoint 4627820 + 129140163 z. -/
def route1172 : Chain :=
  ⟨⟨346303954, 9663676416⟩, 30, [], 30⟩

theorem line1172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 346303954 9663676416 :=
  path (face J) hinv route1172 (by decide +kernel)

/-- n = 300647 (mod 8388608): B = 346345426 (mod 9663676416), clock 30, endpoint 124966091 + 3486784401 z. -/
def route1173 : Chain :=
  ⟨⟨346345426, 9663676416⟩, 30, [], 30⟩

theorem line1173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 346345426 9663676416 :=
  path (face J) hinv route1173 (by decide +kernel)

/-- n = 300882 (mod 8388608): B = 346616146 (mod 9663676416), clock 30, endpoint 13895975 + 387420489 z. -/
def route1174 : Chain :=
  ⟨⟨346616146, 9663676416⟩, 30, [], 30⟩

theorem line1174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 346616146 9663676416 :=
  path (face J) hinv route1174 (by decide +kernel)

/-- n = 301110 (mod 8388608): B = 346878802 (mod 9663676416), clock 30, endpoint 13906505 + 387420489 z. -/
def route1175 : Chain :=
  ⟨⟨346878802, 9663676416⟩, 30, [], 30⟩

theorem line1175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 346878802 9663676416 :=
  path (face J) hinv route1175 (by decide +kernel)

/-- n = 301173 (mod 8388608): B = 346951378 (mod 9663676416), clock 30, endpoint 1545491 + 43046721 z. -/
def route1176 : Chain :=
  ⟨⟨346951378, 9663676416⟩, 30, [], 30⟩

theorem line1176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 346951378 9663676416 :=
  path (face J) hinv route1176 (by decide +kernel)

/-- n = 301720 (mod 8388608): B = 347581522 (mod 9663676416), clock 30, endpoint 41804030 + 1162261467 z. -/
def route1177 : Chain :=
  ⟨⟨347581522, 9663676416⟩, 30, [], 30⟩

theorem line1177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 347581522 9663676416 :=
  path (face J) hinv route1177 (by decide +kernel)

/-- n = 301758 (mod 8388608): B = 347625298 (mod 9663676416), clock 30, endpoint 4645478 + 129140163 z. -/
def route1178 : Chain :=
  ⟨⟨347625298, 9663676416⟩, 30, [], 30⟩

theorem line1178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 347625298 9663676416 :=
  path (face J) hinv route1178 (by decide +kernel)

/-- n = 301840 (mod 8388608): B = 347719762 (mod 9663676416), clock 30, endpoint 13940219 + 387420489 z. -/
def route1179 : Chain :=
  ⟨⟨347719762, 9663676416⟩, 30, [], 30⟩

theorem line1179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 347719762 9663676416 :=
  path (face J) hinv route1179 (by decide +kernel)

/-- n = 301882 (mod 8388608): B = 347768146 (mod 9663676416), clock 30, endpoint 41826476 + 1162261467 z. -/
def route1180 : Chain :=
  ⟨⟨347768146, 9663676416⟩, 30, [], 30⟩

theorem line1180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 347768146 9663676416 :=
  path (face J) hinv route1180 (by decide +kernel)

/-- n = 301920 (mod 8388608): B = 347811922 (mod 9663676416), clock 30, endpoint 41831741 + 1162261467 z. -/
def route1181 : Chain :=
  ⟨⟨347811922, 9663676416⟩, 30, [], 30⟩

theorem line1181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 347811922 9663676416 :=
  path (face J) hinv route1181 (by decide +kernel)

/-- n = 302098 (mod 8388608): B = 348016978 (mod 9663676416), clock 30, endpoint 13952135 + 387420489 z. -/
def route1182 : Chain :=
  ⟨⟨348016978, 9663676416⟩, 30, [], 30⟩

theorem line1182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 348016978 9663676416 :=
  path (face J) hinv route1182 (by decide +kernel)

/-- n = 302136 (mod 8388608): B = 348060754 (mod 9663676416), clock 30, endpoint 13953890 + 387420489 z. -/
def route1183 : Chain :=
  ⟨⟨348060754, 9663676416⟩, 30, [], 30⟩

theorem line1183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 348060754 9663676416 :=
  path (face J) hinv route1183 (by decide +kernel)

/-- n = 302600 (mod 8388608): B = 348595282 (mod 9663676416), clock 30, endpoint 13975319 + 387420489 z. -/
def route1184 : Chain :=
  ⟨⟨348595282, 9663676416⟩, 30, [], 30⟩

theorem line1184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 348595282 9663676416 :=
  path (face J) hinv route1184 (by decide +kernel)

/-- n = 303230 (mod 8388608): B = 349321042 (mod 9663676416), clock 30, endpoint 42013244 + 1162261467 z. -/
def route1185 : Chain :=
  ⟨⟨349321042, 9663676416⟩, 30, [], 30⟩

theorem line1185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 349321042 9663676416 :=
  path (face J) hinv route1185 (by decide +kernel)

/-- n = 303283 (mod 8388608): B = 349382098 (mod 9663676416), clock 30, endpoint 14006864 + 387420489 z. -/
def route1186 : Chain :=
  ⟨⟨349382098, 9663676416⟩, 30, [], 30⟩

theorem line1186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 349382098 9663676416 :=
  path (face J) hinv route1186 (by decide +kernel)

/-- n = 303786 (mod 8388608): B = 349961554 (mod 9663676416), clock 30, endpoint 126270836 + 3486784401 z. -/
def route1187 : Chain :=
  ⟨⟨349961554, 9663676416⟩, 30, [], 30⟩

theorem line1187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 349961554 9663676416 :=
  path (face J) hinv route1187 (by decide +kernel)

/-- n = 303924 (mod 8388608): B = 350120530 (mod 9663676416), clock 30, endpoint 4678823 + 129140163 z. -/
def route1188 : Chain :=
  ⟨⟨350120530, 9663676416⟩, 30, [], 30⟩

theorem line1188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 350120530 9663676416 :=
  path (face J) hinv route1188 (by decide +kernel)

/-- n = 303934 (mod 8388608): B = 350132050 (mod 9663676416), clock 30, endpoint 42110786 + 1162261467 z. -/
def route1189 : Chain :=
  ⟨⟨350132050, 9663676416⟩, 30, [], 30⟩

theorem line1189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 350132050 9663676416 :=
  path (face J) hinv route1189 (by decide +kernel)

/-- n = 304869 (mod 8388608): B = 351209170 (mod 9663676416), clock 30, endpoint 42240332 + 1162261467 z. -/
def route1190 : Chain :=
  ⟨⟨351209170, 9663676416⟩, 30, [], 30⟩

theorem line1190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 351209170 9663676416 :=
  path (face J) hinv route1190 (by decide +kernel)

/-- n = 306174 (mod 8388608): B = 352712530 (mod 9663676416), clock 30, endpoint 42421142 + 1162261467 z. -/
def route1191 : Chain :=
  ⟨⟨352712530, 9663676416⟩, 30, [], 30⟩

theorem line1191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 352712530 9663676416 :=
  path (face J) hinv route1191 (by decide +kernel)

/-- n = 306182 (mod 8388608): B = 352721746 (mod 9663676416), clock 30, endpoint 1571195 + 43046721 z. -/
def route1192 : Chain :=
  ⟨⟨352721746, 9663676416⟩, 30, [], 30⟩

theorem line1192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 352721746 9663676416 :=
  path (face J) hinv route1192 (by decide +kernel)

/-- n = 306478 (mod 8388608): B = 353062738 (mod 9663676416), clock 30, endpoint 42463262 + 1162261467 z. -/
def route1193 : Chain :=
  ⟨⟨353062738, 9663676416⟩, 30, [], 30⟩

theorem line1193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 353062738 9663676416 :=
  path (face J) hinv route1193 (by decide +kernel)

/-- n = 306531 (mod 8388608): B = 353123794 (mod 9663676416), clock 30, endpoint 1572986 + 43046721 z. -/
def route1194 : Chain :=
  ⟨⟨353123794, 9663676416⟩, 30, [], 30⟩

theorem line1194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 353123794 9663676416 :=
  path (face J) hinv route1194 (by decide +kernel)

/-- n = 306804 (mod 8388608): B = 353438290 (mod 9663676416), clock 30, endpoint 42508430 + 1162261467 z. -/
def route1195 : Chain :=
  ⟨⟨353438290, 9663676416⟩, 30, [], 30⟩

theorem line1195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 353438290 9663676416 :=
  path (face J) hinv route1195 (by decide +kernel)

/-- n = 307030 (mod 8388608): B = 353698642 (mod 9663676416), clock 30, endpoint 127619228 + 3486784401 z. -/
def route1196 : Chain :=
  ⟨⟨353698642, 9663676416⟩, 30, [], 30⟩

theorem line1196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 353698642 9663676416 :=
  path (face J) hinv route1196 (by decide +kernel)

/-- n = 307088 (mod 8388608): B = 353765458 (mod 9663676416), clock 30, endpoint 42547781 + 1162261467 z. -/
def route1197 : Chain :=
  ⟨⟨353765458, 9663676416⟩, 30, [], 30⟩

theorem line1197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 353765458 9663676416 :=
  path (face J) hinv route1197 (by decide +kernel)

/-- n = 308133 (mod 8388608): B = 354969298 (mod 9663676416), clock 30, endpoint 14230856 + 387420489 z. -/
def route1198 : Chain :=
  ⟨⟨354969298, 9663676416⟩, 30, [], 30⟩

theorem line1198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 354969298 9663676416 :=
  path (face J) hinv route1198 (by decide +kernel)

/-- n = 308166 (mod 8388608): B = 355007314 (mod 9663676416), clock 30, endpoint 4744127 + 129140163 z. -/
def route1199 : Chain :=
  ⟨⟨355007314, 9663676416⟩, 30, [], 30⟩

theorem line1199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 355007314 9663676416 :=
  path (face J) hinv route1199 (by decide +kernel)

/-- n = 308969 (mod 8388608): B = 355932370 (mod 9663676416), clock 30, endpoint 14269466 + 387420489 z. -/
def route1200 : Chain :=
  ⟨⟨355932370, 9663676416⟩, 30, [], 30⟩

theorem line1200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 355932370 9663676416 :=
  path (face J) hinv route1200 (by decide +kernel)

/-- n = 309054 (mod 8388608): B = 356030290 (mod 9663676416), clock 30, endpoint 4757798 + 129140163 z. -/
def route1201 : Chain :=
  ⟨⟨356030290, 9663676416⟩, 30, [], 30⟩

theorem line1201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 356030290 9663676416 :=
  path (face J) hinv route1201 (by decide +kernel)

/-- n = 309311 (mod 8388608): B = 356326354 (mod 9663676416), clock 30, endpoint 14285261 + 387420489 z. -/
def route1202 : Chain :=
  ⟨⟨356326354, 9663676416⟩, 30, [], 30⟩

theorem line1202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 356326354 9663676416 :=
  path (face J) hinv route1202 (by decide +kernel)

/-- n = 309550 (mod 8388608): B = 356601682 (mod 9663676416), clock 30, endpoint 128666684 + 3486784401 z. -/
def route1203 : Chain :=
  ⟨⟨356601682, 9663676416⟩, 30, [], 30⟩

theorem line1203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 356601682 9663676416 :=
  path (face J) hinv route1203 (by decide +kernel)

/-- n = 309745 (mod 8388608): B = 356826322 (mod 9663676416), clock 30, endpoint 128747738 + 3486784401 z. -/
def route1204 : Chain :=
  ⟨⟨356826322, 9663676416⟩, 30, [], 30⟩

theorem line1204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 356826322 9663676416 :=
  path (face J) hinv route1204 (by decide +kernel)

/-- n = 310019 (mod 8388608): B = 357141970 (mod 9663676416), clock 30, endpoint 42953876 + 1162261467 z. -/
def route1205 : Chain :=
  ⟨⟨357141970, 9663676416⟩, 30, [], 30⟩

theorem line1205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 357141970 9663676416 :=
  path (face J) hinv route1205 (by decide +kernel)

/-- n = 310223 (mod 8388608): B = 357376978 (mod 9663676416), clock 30, endpoint 14327381 + 387420489 z. -/
def route1206 : Chain :=
  ⟨⟨357376978, 9663676416⟩, 30, [], 30⟩

theorem line1206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 357376978 9663676416 :=
  path (face J) hinv route1206 (by decide +kernel)

/-- n = 310942 (mod 8388608): B = 358205266 (mod 9663676416), clock 30, endpoint 43081760 + 1162261467 z. -/
def route1207 : Chain :=
  ⟨⟨358205266, 9663676416⟩, 30, [], 30⟩

theorem line1207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 358205266 9663676416 :=
  path (face J) hinv route1207 (by decide +kernel)

/-- n = 311018 (mod 8388608): B = 358292818 (mod 9663676416), clock 30, endpoint 43092290 + 1162261467 z. -/
def route1208 : Chain :=
  ⟨⟨358292818, 9663676416⟩, 30, [], 30⟩

theorem line1208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 358292818 9663676416 :=
  path (face J) hinv route1208 (by decide +kernel)

/-- n = 311094 (mod 8388608): B = 358380370 (mod 9663676416), clock 30, endpoint 43102820 + 1162261467 z. -/
def route1209 : Chain :=
  ⟨⟨358380370, 9663676416⟩, 30, [], 30⟩

theorem line1209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 358380370 9663676416 :=
  path (face J) hinv route1209 (by decide +kernel)

/-- n = 311211 (mod 8388608): B = 358515154 (mod 9663676416), clock 30, endpoint 14373011 + 387420489 z. -/
def route1210 : Chain :=
  ⟨⟨358515154, 9663676416⟩, 30, [], 30⟩

theorem line1210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 358515154 9663676416 :=
  path (face J) hinv route1210 (by decide +kernel)

/-- n = 311219 (mod 8388608): B = 358524370 (mod 9663676416), clock 30, endpoint 14373380 + 387420489 z. -/
def route1211 : Chain :=
  ⟨⟨358524370, 9663676416⟩, 30, [], 30⟩

theorem line1211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 358524370 9663676416 :=
  path (face J) hinv route1211 (by decide +kernel)

/-- n = 311360 (mod 8388608): B = 358686802 (mod 9663676416), clock 30, endpoint 43139675 + 1162261467 z. -/
def route1212 : Chain :=
  ⟨⟨358686802, 9663676416⟩, 30, [], 30⟩

theorem line1212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 358686802 9663676416 :=
  path (face J) hinv route1212 (by decide +kernel)

/-- n = 311854 (mod 8388608): B = 359255890 (mod 9663676416), clock 30, endpoint 43208120 + 1162261467 z. -/
def route1213 : Chain :=
  ⟨⟨359255890, 9663676416⟩, 30, [], 30⟩

theorem line1213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 359255890 9663676416 :=
  path (face J) hinv route1213 (by decide +kernel)

/-- n = 311896 (mod 8388608): B = 359304274 (mod 9663676416), clock 30, endpoint 129641816 + 3486784401 z. -/
def route1214 : Chain :=
  ⟨⟨359304274, 9663676416⟩, 30, [], 30⟩

theorem line1214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 359304274 9663676416 :=
  path (face J) hinv route1214 (by decide +kernel)

/-- n = 312275 (mod 8388608): B = 359740882 (mod 9663676416), clock 30, endpoint 14422151 + 387420489 z. -/
def route1215 : Chain :=
  ⟨⟨359740882, 9663676416⟩, 30, [], 30⟩

theorem line1215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 359740882 9663676416 :=
  path (face J) hinv route1215 (by decide +kernel)

/-- n = 312462 (mod 8388608): B = 359956306 (mod 9663676416), clock 30, endpoint 43292360 + 1162261467 z. -/
def route1216 : Chain :=
  ⟨⟨359956306, 9663676416⟩, 30, [], 30⟩

theorem line1216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 359956306 9663676416 :=
  path (face J) hinv route1216 (by decide +kernel)

/-- n = 312559 (mod 8388608): B = 360068050 (mod 9663676416), clock 30, endpoint 1603919 + 43046721 z. -/
def route1217 : Chain :=
  ⟨⟨360068050, 9663676416⟩, 30, [], 30⟩

theorem line1217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 360068050 9663676416 :=
  path (face J) hinv route1217 (by decide +kernel)

/-- n = 313183 (mod 8388608): B = 360786898 (mod 9663676416), clock 30, endpoint 130176767 + 3486784401 z. -/
def route1218 : Chain :=
  ⟨⟨360786898, 9663676416⟩, 30, [], 30⟩

theorem line1218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 360786898 9663676416 :=
  path (face J) hinv route1218 (by decide +kernel)

/-- n = 313263 (mod 8388608): B = 360879058 (mod 9663676416), clock 30, endpoint 14467781 + 387420489 z. -/
def route1219 : Chain :=
  ⟨⟨360879058, 9663676416⟩, 30, [], 30⟩

theorem line1219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 360879058 9663676416 :=
  path (face J) hinv route1219 (by decide +kernel)

/-- n = 314168 (mod 8388608): B = 361921618 (mod 9663676416), clock 30, endpoint 14509577 + 387420489 z. -/
def route1220 : Chain :=
  ⟨⟨361921618, 9663676416⟩, 30, [], 30⟩

theorem line1220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 361921618 9663676416 :=
  path (face J) hinv route1220 (by decide +kernel)

/-- n = 314391 (mod 8388608): B = 362178514 (mod 9663676416), clock 30, endpoint 4839959 + 129140163 z. -/
def route1221 : Chain :=
  ⟨⟨362178514, 9663676416⟩, 30, [], 30⟩

theorem line1221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 362178514 9663676416 :=
  path (face J) hinv route1221 (by decide +kernel)

/-- n = 314712 (mod 8388608): B = 362548306 (mod 9663676416), clock 30, endpoint 392436920 + 10460353203 z. -/
def route1222 : Chain :=
  ⟨⟨362548306, 9663676416⟩, 30, [], 30⟩

theorem line1222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 362548306 9663676416 :=
  path (face J) hinv route1222 (by decide +kernel)

/-- n = 314989 (mod 8388608): B = 362867410 (mod 9663676416), clock 30, endpoint 4849166 + 129140163 z. -/
def route1223 : Chain :=
  ⟨⟨362867410, 9663676416⟩, 30, [], 30⟩

theorem line1223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 362867410 9663676416 :=
  path (face J) hinv route1223 (by decide +kernel)

/-- n = 315377 (mod 8388608): B = 363314386 (mod 9663676416), clock 30, endpoint 131088719 + 3486784401 z. -/
def route1224 : Chain :=
  ⟨⟨363314386, 9663676416⟩, 30, [], 30⟩

theorem line1224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 363314386 9663676416 :=
  path (face J) hinv route1224 (by decide +kernel)

/-- n = 315987 (mod 8388608): B = 364017106 (mod 9663676416), clock 30, endpoint 4864529 + 129140163 z. -/
def route1225 : Chain :=
  ⟨⟨364017106, 9663676416⟩, 30, [], 30⟩

theorem line1225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 364017106 9663676416 :=
  path (face J) hinv route1225 (by decide +kernel)

/-- n = 316659 (mod 8388608): B = 364791250 (mod 9663676416), clock 30, endpoint 131621591 + 3486784401 z. -/
def route1226 : Chain :=
  ⟨⟨364791250, 9663676416⟩, 30, [], 30⟩

theorem line1226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 364791250 9663676416 :=
  path (face J) hinv route1226 (by decide +kernel)

/-- n = 316676 (mod 8388608): B = 364810834 (mod 9663676416), clock 30, endpoint 14625407 + 387420489 z. -/
def route1227 : Chain :=
  ⟨⟨364810834, 9663676416⟩, 30, [], 30⟩

theorem line1227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 364810834 9663676416 :=
  path (face J) hinv route1227 (by decide +kernel)

/-- n = 316942 (mod 8388608): B = 365117266 (mod 9663676416), clock 30, endpoint 14637692 + 387420489 z. -/
def route1228 : Chain :=
  ⟨⟨365117266, 9663676416⟩, 30, [], 30⟩

theorem line1228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 365117266 9663676416 :=
  path (face J) hinv route1228 (by decide +kernel)

/-- n = 317062 (mod 8388608): B = 365255506 (mod 9663676416), clock 30, endpoint 4881080 + 129140163 z. -/
def route1229 : Chain :=
  ⟨⟨365255506, 9663676416⟩, 30, [], 30⟩

theorem line1229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 365255506 9663676416 :=
  path (face J) hinv route1229 (by decide +kernel)

/-- n = 317186 (mod 8388608): B = 365398354 (mod 9663676416), clock 30, endpoint 131840642 + 3486784401 z. -/
def route1230 : Chain :=
  ⟨⟨365398354, 9663676416⟩, 30, [], 30⟩

theorem line1230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 365398354 9663676416 :=
  path (face J) hinv route1230 (by decide +kernel)

/-- n = 317384 (mod 8388608): B = 365626450 (mod 9663676416), clock 30, endpoint 43974314 + 1162261467 z. -/
def route1231 : Chain :=
  ⟨⟨365626450, 9663676416⟩, 30, [], 30⟩

theorem line1231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 365626450 9663676416 :=
  path (face J) hinv route1231 (by decide +kernel)

/-- n = 317689 (mod 8388608): B = 365977810 (mod 9663676416), clock 30, endpoint 1630244 + 43046721 z. -/
def route1232 : Chain :=
  ⟨⟨365977810, 9663676416⟩, 30, [], 30⟩

theorem line1232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 365977810 9663676416 :=
  path (face J) hinv route1232 (by decide +kernel)

/-- n = 318354 (mod 8388608): B = 366743890 (mod 9663676416), clock 30, endpoint 132326129 + 3486784401 z. -/
def route1233 : Chain :=
  ⟨⟨366743890, 9663676416⟩, 30, [], 30⟩

theorem line1233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 366743890 9663676416 :=
  path (face J) hinv route1233 (by decide +kernel)

/-- n = 318419 (mod 8388608): B = 366818770 (mod 9663676416), clock 30, endpoint 4901969 + 129140163 z. -/
def route1234 : Chain :=
  ⟨⟨366818770, 9663676416⟩, 30, [], 30⟩

theorem line1234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 366818770 9663676416 :=
  path (face J) hinv route1234 (by decide +kernel)

/-- n = 318687 (mod 8388608): B = 367127506 (mod 9663676416), clock 30, endpoint 44154848 + 1162261467 z. -/
def route1235 : Chain :=
  ⟨⟨367127506, 9663676416⟩, 30, [], 30⟩

theorem line1235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 367127506 9663676416 :=
  path (face J) hinv route1235 (by decide +kernel)

/-- n = 318730 (mod 8388608): B = 367177042 (mod 9663676416), clock 30, endpoint 4906757 + 129140163 z. -/
def route1236 : Chain :=
  ⟨⟨367177042, 9663676416⟩, 30, [], 30⟩

theorem line1236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 367177042 9663676416 :=
  path (face J) hinv route1236 (by decide +kernel)

/-- n = 318926 (mod 8388608): B = 367402834 (mod 9663676416), clock 30, endpoint 14729321 + 387420489 z. -/
def route1237 : Chain :=
  ⟨⟨367402834, 9663676416⟩, 30, [], 30⟩

theorem line1237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 367402834 9663676416 :=
  path (face J) hinv route1237 (by decide +kernel)

/-- n = 319144 (mod 8388608): B = 367653970 (mod 9663676416), clock 30, endpoint 14739389 + 387420489 z. -/
def route1238 : Chain :=
  ⟨⟨367653970, 9663676416⟩, 30, [], 30⟩

theorem line1238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 367653970 9663676416 :=
  path (face J) hinv route1238 (by decide +kernel)

/-- n = 319295 (mod 8388608): B = 367827922 (mod 9663676416), clock 30, endpoint 44239088 + 1162261467 z. -/
def route1239 : Chain :=
  ⟨⟨367827922, 9663676416⟩, 30, [], 30⟩

theorem line1239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 367827922 9663676416 :=
  path (face J) hinv route1239 (by decide +kernel)

/-- n = 319443 (mod 8388608): B = 367998418 (mod 9663676416), clock 30, endpoint 132778784 + 3486784401 z. -/
def route1240 : Chain :=
  ⟨⟨367998418, 9663676416⟩, 30, [], 30⟩

theorem line1240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 367998418 9663676416 :=
  path (face J) hinv route1240 (by decide +kernel)

/-- n = 319876 (mod 8388608): B = 368497234 (mod 9663676416), clock 30, endpoint 14773196 + 387420489 z. -/
def route1241 : Chain :=
  ⟨⟨368497234, 9663676416⟩, 30, [], 30⟩

theorem line1241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 368497234 9663676416 :=
  path (face J) hinv route1241 (by decide +kernel)

/-- n = 319901 (mod 8388608): B = 368526034 (mod 9663676416), clock 30, endpoint 4924784 + 129140163 z. -/
def route1242 : Chain :=
  ⟨⟨368526034, 9663676416⟩, 30, [], 30⟩

theorem line1242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 368526034 9663676416 :=
  path (face J) hinv route1242 (by decide +kernel)

/-- n = 320083 (mod 8388608): B = 368735698 (mod 9663676416), clock 30, endpoint 1642529 + 43046721 z. -/
def route1243 : Chain :=
  ⟨⟨368735698, 9663676416⟩, 30, [], 30⟩

theorem line1243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 368735698 9663676416 :=
  path (face J) hinv route1243 (by decide +kernel)

/-- n = 321839 (mod 8388608): B = 370758610 (mod 9663676416), clock 30, endpoint 4954619 + 129140163 z. -/
def route1244 : Chain :=
  ⟨⟨370758610, 9663676416⟩, 30, [], 30⟩

theorem line1244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 370758610 9663676416 :=
  path (face J) hinv route1244 (by decide +kernel)

/-- n = 322006 (mod 8388608): B = 370950994 (mod 9663676416), clock 30, endpoint 44614703 + 1162261467 z. -/
def route1245 : Chain :=
  ⟨⟨370950994, 9663676416⟩, 30, [], 30⟩

theorem line1245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 370950994 9663676416 :=
  path (face J) hinv route1245 (by decide +kernel)

/-- n = 322014 (mod 8388608): B = 370960210 (mod 9663676416), clock 30, endpoint 1652438 + 43046721 z. -/
def route1246 : Chain :=
  ⟨⟨370960210, 9663676416⟩, 30, [], 30⟩

theorem line1246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 370960210 9663676416 :=
  path (face J) hinv route1246 (by decide +kernel)

/-- n = 322021 (mod 8388608): B = 370968274 (mod 9663676416), clock 30, endpoint 44616782 + 1162261467 z. -/
def route1247 : Chain :=
  ⟨⟨370968274, 9663676416⟩, 30, [], 30⟩

theorem line1247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 370968274 9663676416 :=
  path (face J) hinv route1247 (by decide +kernel)

/-- n = 322766 (mod 8388608): B = 371826514 (mod 9663676416), clock 30, endpoint 44720003 + 1162261467 z. -/
def route1248 : Chain :=
  ⟨⟨371826514, 9663676416⟩, 30, [], 30⟩

theorem line1248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 371826514 9663676416 :=
  path (face J) hinv route1248 (by decide +kernel)

/-- n = 322788 (mod 8388608): B = 371851858 (mod 9663676416), clock 30, endpoint 44723051 + 1162261467 z. -/
def route1249 : Chain :=
  ⟨⟨371851858, 9663676416⟩, 30, [], 30⟩

theorem line1249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 371851858 9663676416 :=
  path (face J) hinv route1249 (by decide +kernel)

/-- n = 323008 (mod 8388608): B = 372105298 (mod 9663676416), clock 30, endpoint 134260598 + 3486784401 z. -/
def route1250 : Chain :=
  ⟨⟨372105298, 9663676416⟩, 30, [], 30⟩

theorem line1250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 372105298 9663676416 :=
  path (face J) hinv route1250 (by decide +kernel)

/-- n = 323122 (mod 8388608): B = 372236626 (mod 9663676416), clock 30, endpoint 134307983 + 3486784401 z. -/
def route1251 : Chain :=
  ⟨⟨372236626, 9663676416⟩, 30, [], 30⟩

theorem line1251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 372236626 9663676416 :=
  path (face J) hinv route1251 (by decide +kernel)

/-- n = 323160 (mod 8388608): B = 372280402 (mod 9663676416), clock 30, endpoint 134323778 + 3486784401 z. -/
def route1252 : Chain :=
  ⟨⟨372280402, 9663676416⟩, 30, [], 30⟩

theorem line1252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 372280402 9663676416 :=
  path (face J) hinv route1252 (by decide +kernel)

/-- n = 323565 (mod 8388608): B = 372746962 (mod 9663676416), clock 30, endpoint 553466 + 14348907 z. -/
def route1253 : Chain :=
  ⟨⟨372746962, 9663676416⟩, 30, [], 30⟩

theorem line1253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 372746962 9663676416 :=
  path (face J) hinv route1253 (by decide +kernel)

/-- n = 323574 (mod 8388608): B = 372757330 (mod 9663676416), clock 30, endpoint 44831954 + 1162261467 z. -/
def route1254 : Chain :=
  ⟨⟨372757330, 9663676416⟩, 30, [], 30⟩

theorem line1254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 372757330 9663676416 :=
  path (face J) hinv route1254 (by decide +kernel)

/-- n = 324515 (mod 8388608): B = 373841362 (mod 9663676416), clock 30, endpoint 1665272 + 43046721 z. -/
def route1255 : Chain :=
  ⟨⟨373841362, 9663676416⟩, 30, [], 30⟩

theorem line1255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 373841362 9663676416 :=
  path (face J) hinv route1255 (by decide +kernel)

/-- n = 324801 (mod 8388608): B = 374170834 (mod 9663676416), clock 30, endpoint 15000653 + 387420489 z. -/
def route1256 : Chain :=
  ⟨⟨374170834, 9663676416⟩, 30, [], 30⟩

theorem line1256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 374170834 9663676416 :=
  path (face J) hinv route1256 (by decide +kernel)

/-- n = 325447 (mod 8388608): B = 374915026 (mod 9663676416), clock 30, endpoint 15030488 + 387420489 z. -/
def route1257 : Chain :=
  ⟨⟨374915026, 9663676416⟩, 30, [], 30⟩

theorem line1257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 374915026 9663676416 :=
  path (face J) hinv route1257 (by decide +kernel)

/-- n = 325639 (mod 8388608): B = 375136210 (mod 9663676416), clock 30, endpoint 45118064 + 1162261467 z. -/
def route1258 : Chain :=
  ⟨⟨375136210, 9663676416⟩, 30, [], 30⟩

theorem line1258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 375136210 9663676416 :=
  path (face J) hinv route1258 (by decide +kernel)

/-- n = 325797 (mod 8388608): B = 375318226 (mod 9663676416), clock 30, endpoint 15046652 + 387420489 z. -/
def route1259 : Chain :=
  ⟨⟨375318226, 9663676416⟩, 30, [], 30⟩

theorem line1259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 375318226 9663676416 :=
  path (face J) hinv route1259 (by decide +kernel)

/-- n = 325997 (mod 8388608): B = 375548626 (mod 9663676416), clock 30, endpoint 1672877 + 43046721 z. -/
def route1260 : Chain :=
  ⟨⟨375548626, 9663676416⟩, 30, [], 30⟩

theorem line1260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 375548626 9663676416 :=
  path (face J) hinv route1260 (by decide +kernel)

/-- n = 326093 (mod 8388608): B = 375659218 (mod 9663676416), clock 30, endpoint 15060323 + 387420489 z. -/
def route1261 : Chain :=
  ⟨⟨375659218, 9663676416⟩, 30, [], 30⟩

theorem line1261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 375659218 9663676416 :=
  path (face J) hinv route1261 (by decide +kernel)

/-- n = 326443 (mod 8388608): B = 376062418 (mod 9663676416), clock 30, endpoint 15076487 + 387420489 z. -/
def route1262 : Chain :=
  ⟨⟨376062418, 9663676416⟩, 30, [], 30⟩

theorem line1262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 376062418 9663676416 :=
  path (face J) hinv route1262 (by decide +kernel)

/-- n = 326627 (mod 8388608): B = 376274386 (mod 9663676416), clock 30, endpoint 558704 + 14348907 z. -/
def route1263 : Chain :=
  ⟨⟨376274386, 9663676416⟩, 30, [], 30⟩

theorem line1263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 376274386 9663676416 :=
  path (face J) hinv route1263 (by decide +kernel)

/-- n = 327154 (mod 8388608): B = 376881490 (mod 9663676416), clock 30, endpoint 45327971 + 1162261467 z. -/
def route1264 : Chain :=
  ⟨⟨376881490, 9663676416⟩, 30, [], 30⟩

theorem line1264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 376881490 9663676416 :=
  path (face J) hinv route1264 (by decide +kernel)

/-- n = 327386 (mod 8388608): B = 377148754 (mod 9663676416), clock 30, endpoint 136080344 + 3486784401 z. -/
def route1265 : Chain :=
  ⟨⟨377148754, 9663676416⟩, 30, [], 30⟩

theorem line1265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 377148754 9663676416 :=
  path (face J) hinv route1265 (by decide +kernel)

/-- n = 327480 (mod 8388608): B = 377257042 (mod 9663676416), clock 30, endpoint 45373142 + 1162261467 z. -/
def route1266 : Chain :=
  ⟨⟨377257042, 9663676416⟩, 30, [], 30⟩

theorem line1266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 377257042 9663676416 :=
  path (face J) hinv route1266 (by decide +kernel)

/-- n = 327486 (mod 8388608): B = 377263954 (mod 9663676416), clock 30, endpoint 1680518 + 43046721 z. -/
def route1267 : Chain :=
  ⟨⟨377263954, 9663676416⟩, 30, [], 30⟩

theorem line1267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 377263954 9663676416 :=
  path (face J) hinv route1267 (by decide +kernel)

/-- n = 327544 (mod 8388608): B = 377330770 (mod 9663676416), clock 30, endpoint 15127337 + 387420489 z. -/
def route1268 : Chain :=
  ⟨⟨377330770, 9663676416⟩, 30, [], 30⟩

theorem line1268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 377330770 9663676416 :=
  path (face J) hinv route1268 (by decide +kernel)

/-- n = 328069 (mod 8388608): B = 377935570 (mod 9663676416), clock 30, endpoint 15151583 + 387420489 z. -/
def route1269 : Chain :=
  ⟨⟨377935570, 9663676416⟩, 30, [], 30⟩

theorem line1269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 377935570 9663676416 :=
  path (face J) hinv route1269 (by decide +kernel)

/-- n = 328071 (mod 8388608): B = 377937874 (mod 9663676416), clock 30, endpoint 5050559 + 129140163 z. -/
def route1270 : Chain :=
  ⟨⟨377937874, 9663676416⟩, 30, [], 30⟩

theorem line1270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 377937874 9663676416 :=
  path (face J) hinv route1270 (by decide +kernel)

/-- n = 328409 (mod 8388608): B = 378327250 (mod 9663676416), clock 30, endpoint 15167285 + 387420489 z. -/
def route1271 : Chain :=
  ⟨⟨378327250, 9663676416⟩, 30, [], 30⟩

theorem line1271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 378327250 9663676416 :=
  path (face J) hinv route1271 (by decide +kernel)

/-- n = 328457 (mod 8388608): B = 378382546 (mod 9663676416), clock 30, endpoint 15169502 + 387420489 z. -/
def route1272 : Chain :=
  ⟨⟨378382546, 9663676416⟩, 30, [], 30⟩

theorem line1272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 378382546 9663676416 :=
  path (face J) hinv route1272 (by decide +kernel)

/-- n = 328527 (mod 8388608): B = 378463186 (mod 9663676416), clock 30, endpoint 5057579 + 129140163 z. -/
def route1273 : Chain :=
  ⟨⟨378463186, 9663676416⟩, 30, [], 30⟩

theorem line1273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 378463186 9663676416 :=
  path (face J) hinv route1273 (by decide +kernel)

/-- n = 328594 (mod 8388608): B = 378540370 (mod 9663676416), clock 30, endpoint 15175829 + 387420489 z. -/
def route1274 : Chain :=
  ⟨⟨378540370, 9663676416⟩, 30, [], 30⟩

theorem line1274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 378540370 9663676416 :=
  path (face J) hinv route1274 (by decide +kernel)

/-- n = 328723 (mod 8388608): B = 378688978 (mod 9663676416), clock 30, endpoint 15181787 + 387420489 z. -/
def route1275 : Chain :=
  ⟨⟨378688978, 9663676416⟩, 30, [], 30⟩

theorem line1275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 378688978 9663676416 :=
  path (face J) hinv route1275 (by decide +kernel)

/-- n = 329095 (mod 8388608): B = 379117522 (mod 9663676416), clock 30, endpoint 15198968 + 387420489 z. -/
def route1276 : Chain :=
  ⟨⟨379117522, 9663676416⟩, 30, [], 30⟩

theorem line1276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 379117522 9663676416 :=
  path (face J) hinv route1276 (by decide +kernel)

/-- n = 329543 (mod 8388608): B = 379633618 (mod 9663676416), clock 30, endpoint 45658973 + 1162261467 z. -/
def route1277 : Chain :=
  ⟨⟨379633618, 9663676416⟩, 30, [], 30⟩

theorem line1277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 379633618 9663676416 :=
  path (face J) hinv route1277 (by decide +kernel)

/-- n = 329595 (mod 8388608): B = 379693522 (mod 9663676416), clock 30, endpoint 5074022 + 129140163 z. -/
def route1278 : Chain :=
  ⟨⟨379693522, 9663676416⟩, 30, [], 30⟩

theorem line1278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 379693522 9663676416 :=
  path (face J) hinv route1278 (by decide +kernel)

/-- n = 329653 (mod 8388608): B = 379760338 (mod 9663676416), clock 30, endpoint 5074913 + 129140163 z. -/
def route1279 : Chain :=
  ⟨⟨379760338, 9663676416⟩, 30, [], 30⟩

theorem line1279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 379760338 9663676416 :=
  path (face J) hinv route1279 (by decide +kernel)

/-- n = 329886 (mod 8388608): B = 380028754 (mod 9663676416), clock 30, endpoint 15235499 + 387420489 z. -/
def route1280 : Chain :=
  ⟨⟨380028754, 9663676416⟩, 30, [], 30⟩

theorem line1280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 380028754 9663676416 :=
  path (face J) hinv route1280 (by decide +kernel)

/-- n = 330095 (mod 8388608): B = 380269522 (mod 9663676416), clock 30, endpoint 45735455 + 1162261467 z. -/
def route1281 : Chain :=
  ⟨⟨380269522, 9663676416⟩, 30, [], 30⟩

theorem line1281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 380269522 9663676416 :=
  path (face J) hinv route1281 (by decide +kernel)

/-- n = 330207 (mod 8388608): B = 380398546 (mod 9663676416), clock 30, endpoint 45750971 + 1162261467 z. -/
def route1282 : Chain :=
  ⟨⟨380398546, 9663676416⟩, 30, [], 30⟩

theorem line1282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 380398546 9663676416 :=
  path (face J) hinv route1282 (by decide +kernel)

/-- n = 330783 (mod 8388608): B = 381062098 (mod 9663676416), clock 30, endpoint 15276926 + 387420489 z. -/
def route1283 : Chain :=
  ⟨⟨381062098, 9663676416⟩, 30, [], 30⟩

theorem line1283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 381062098 9663676416 :=
  path (face J) hinv route1283 (by decide +kernel)

/-- n = 331491 (mod 8388608): B = 381877714 (mod 9663676416), clock 30, endpoint 5103209 + 129140163 z. -/
def route1284 : Chain :=
  ⟨⟨381877714, 9663676416⟩, 30, [], 30⟩

theorem line1284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 381877714 9663676416 :=
  path (face J) hinv route1284 (by decide +kernel)

/-- n = 332835 (mod 8388608): B = 383426002 (mod 9663676416), clock 30, endpoint 15371696 + 387420489 z. -/
def route1285 : Chain :=
  ⟨⟨383426002, 9663676416⟩, 30, [], 30⟩

theorem line1285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 383426002 9663676416 :=
  path (face J) hinv route1285 (by decide +kernel)

/-- n = 332850 (mod 8388608): B = 383443282 (mod 9663676416), clock 30, endpoint 15372389 + 387420489 z. -/
def route1286 : Chain :=
  ⟨⟨383443282, 9663676416⟩, 30, [], 30⟩

theorem line1286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 383443282 9663676416 :=
  path (face J) hinv route1286 (by decide +kernel)

/-- n = 332947 (mod 8388608): B = 383555026 (mod 9663676416), clock 30, endpoint 138391814 + 3486784401 z. -/
def route1287 : Chain :=
  ⟨⟨383555026, 9663676416⟩, 30, [], 30⟩

theorem line1287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 383555026 9663676416 :=
  path (face J) hinv route1287 (by decide +kernel)

/-- n = 333679 (mod 8388608): B = 384398290 (mod 9663676416), clock 30, endpoint 138696077 + 3486784401 z. -/
def route1288 : Chain :=
  ⟨⟨384398290, 9663676416⟩, 30, [], 30⟩

theorem line1288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 384398290 9663676416 :=
  path (face J) hinv route1288 (by decide +kernel)

/-- n = 333846 (mod 8388608): B = 384590674 (mod 9663676416), clock 30, endpoint 15418388 + 387420489 z. -/
def route1289 : Chain :=
  ⟨⟨384590674, 9663676416⟩, 30, [], 30⟩

theorem line1289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 384590674 9663676416 :=
  path (face J) hinv route1289 (by decide +kernel)

/-- n = 333876 (mod 8388608): B = 384625234 (mod 9663676416), clock 30, endpoint 15419774 + 387420489 z. -/
def route1290 : Chain :=
  ⟨⟨384625234, 9663676416⟩, 30, [], 30⟩

theorem line1290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 384625234 9663676416 :=
  path (face J) hinv route1290 (by decide +kernel)

/-- n = 333938 (mod 8388608): B = 384696658 (mod 9663676416), clock 30, endpoint 46267910 + 1162261467 z. -/
def route1291 : Chain :=
  ⟨⟨384696658, 9663676416⟩, 30, [], 30⟩

theorem line1291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 384696658 9663676416 :=
  path (face J) hinv route1291 (by decide +kernel)

/-- n = 334230 (mod 8388608): B = 385033042 (mod 9663676416), clock 30, endpoint 46308368 + 1162261467 z. -/
def route1292 : Chain :=
  ⟨⟨385033042, 9663676416⟩, 30, [], 30⟩

theorem line1292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 385033042 9663676416 :=
  path (face J) hinv route1292 (by decide +kernel)

/-- n = 334528 (mod 8388608): B = 385376338 (mod 9663676416), clock 30, endpoint 139048967 + 3486784401 z. -/
def route1293 : Chain :=
  ⟨⟨385376338, 9663676416⟩, 30, [], 30⟩

theorem line1293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 385376338 9663676416 :=
  path (face J) hinv route1293 (by decide +kernel)

/-- n = 334605 (mod 8388608): B = 385465042 (mod 9663676416), clock 30, endpoint 15453443 + 387420489 z. -/
def route1294 : Chain :=
  ⟨⟨385465042, 9663676416⟩, 30, [], 30⟩

theorem line1294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 385465042 9663676416 :=
  path (face J) hinv route1294 (by decide +kernel)

/-- n = 334644 (mod 8388608): B = 385509970 (mod 9663676416), clock 30, endpoint 15455243 + 387420489 z. -/
def route1295 : Chain :=
  ⟨⟨385509970, 9663676416⟩, 30, [], 30⟩

theorem line1295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 385509970 9663676416 :=
  path (face J) hinv route1295 (by decide +kernel)

/-- n = 334648 (mod 8388608): B = 385514578 (mod 9663676416), clock 30, endpoint 46366283 + 1162261467 z. -/
def route1296 : Chain :=
  ⟨⟨385514578, 9663676416⟩, 30, [], 30⟩

theorem line1296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 385514578 9663676416 :=
  path (face J) hinv route1296 (by decide +kernel)

/-- n = 334902 (mod 8388608): B = 385807186 (mod 9663676416), clock 30, endpoint 15467159 + 387420489 z. -/
def route1297 : Chain :=
  ⟨⟨385807186, 9663676416⟩, 30, [], 30⟩

theorem line1297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 385807186 9663676416 :=
  path (face J) hinv route1297 (by decide +kernel)

/-- n = 335214 (mod 8388608): B = 386166610 (mod 9663676416), clock 30, endpoint 15481568 + 387420489 z. -/
def route1298 : Chain :=
  ⟨⟨386166610, 9663676416⟩, 30, [], 30⟩

theorem line1298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 386166610 9663676416 :=
  path (face J) hinv route1298 (by decide +kernel)

/-- n = 335467 (mod 8388608): B = 386458066 (mod 9663676416), clock 30, endpoint 46479764 + 1162261467 z. -/
def route1299 : Chain :=
  ⟨⟨386458066, 9663676416⟩, 30, [], 30⟩

theorem line1299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 386458066 9663676416 :=
  path (face J) hinv route1299 (by decide +kernel)

/-- n = 335594 (mod 8388608): B = 386604370 (mod 9663676416), clock 30, endpoint 15499118 + 387420489 z. -/
def route1300 : Chain :=
  ⟨⟨386604370, 9663676416⟩, 30, [], 30⟩

theorem line1300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 386604370 9663676416 :=
  path (face J) hinv route1300 (by decide +kernel)

/-- n = 335849 (mod 8388608): B = 386898130 (mod 9663676416), clock 30, endpoint 46532684 + 1162261467 z. -/
def route1301 : Chain :=
  ⟨⟨386898130, 9663676416⟩, 30, [], 30⟩

theorem line1301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 386898130 9663676416 :=
  path (face J) hinv route1301 (by decide +kernel)

/-- n = 336115 (mod 8388608): B = 387204562 (mod 9663676416), clock 30, endpoint 46569539 + 1162261467 z. -/
def route1302 : Chain :=
  ⟨⟨387204562, 9663676416⟩, 30, [], 30⟩

theorem line1302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 387204562 9663676416 :=
  path (face J) hinv route1302 (by decide +kernel)

/-- n = 336499 (mod 8388608): B = 387646930 (mod 9663676416), clock 30, endpoint 139868228 + 3486784401 z. -/
def route1303 : Chain :=
  ⟨⟨387646930, 9663676416⟩, 30, [], 30⟩

theorem line1303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 387646930 9663676416 :=
  path (face J) hinv route1303 (by decide +kernel)

/-- n = 336645 (mod 8388608): B = 387815122 (mod 9663676416), clock 30, endpoint 5182553 + 129140163 z. -/
def route1304 : Chain :=
  ⟨⟨387815122, 9663676416⟩, 30, [], 30⟩

theorem line1304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 387815122 9663676416 :=
  path (face J) hinv route1304 (by decide +kernel)

/-- n = 336825 (mod 8388608): B = 388022482 (mod 9663676416), clock 30, endpoint 15555971 + 387420489 z. -/
def route1305 : Chain :=
  ⟨⟨388022482, 9663676416⟩, 30, [], 30⟩

theorem line1305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 388022482 9663676416 :=
  path (face J) hinv route1305 (by decide +kernel)

/-- n = 337854 (mod 8388608): B = 389207890 (mod 9663676416), clock 30, endpoint 5201165 + 129140163 z. -/
def route1306 : Chain :=
  ⟨⟨389207890, 9663676416⟩, 30, [], 30⟩

theorem line1306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 389207890 9663676416 :=
  path (face J) hinv route1306 (by decide +kernel)

/-- n = 338218 (mod 8388608): B = 389627218 (mod 9663676416), clock 30, endpoint 46860914 + 1162261467 z. -/
def route1307 : Chain :=
  ⟨⟨389627218, 9663676416⟩, 30, [], 30⟩

theorem line1307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 389627218 9663676416 :=
  path (face J) hinv route1307 (by decide +kernel)

/-- n = 338327 (mod 8388608): B = 389752786 (mod 9663676416), clock 30, endpoint 421884146 + 10460353203 z. -/
def route1308 : Chain :=
  ⟨⟨389752786, 9663676416⟩, 30, [], 30⟩

theorem line1308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 389752786 9663676416 :=
  path (face J) hinv route1308 (by decide +kernel)

/-- n = 338462 (mod 8388608): B = 389908306 (mod 9663676416), clock 30, endpoint 5210525 + 129140163 z. -/
def route1309 : Chain :=
  ⟨⟨389908306, 9663676416⟩, 30, [], 30⟩

theorem line1309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 389908306 9663676416 :=
  path (face J) hinv route1309 (by decide +kernel)

/-- n = 338618 (mod 8388608): B = 390088018 (mod 9663676416), clock 30, endpoint 140749004 + 3486784401 z. -/
def route1310 : Chain :=
  ⟨⟨390088018, 9663676416⟩, 30, [], 30⟩

theorem line1310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 390088018 9663676416 :=
  path (face J) hinv route1310 (by decide +kernel)

/-- n = 339944 (mod 8388608): B = 391615570 (mod 9663676416), clock 30, endpoint 5233340 + 129140163 z. -/
def route1311 : Chain :=
  ⟨⟨391615570, 9663676416⟩, 30, [], 30⟩

theorem line1311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 391615570 9663676416 :=
  path (face J) hinv route1311 (by decide +kernel)

/-- n = 340020 (mod 8388608): B = 391703122 (mod 9663676416), clock 30, endpoint 5234510 + 129140163 z. -/
def route1312 : Chain :=
  ⟨⟨391703122, 9663676416⟩, 30, [], 30⟩

theorem line1312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 391703122 9663676416 :=
  path (face J) hinv route1312 (by decide +kernel)

/-- n = 340856 (mod 8388608): B = 392666194 (mod 9663676416), clock 30, endpoint 5247380 + 129140163 z. -/
def route1313 : Chain :=
  ⟨⟨392666194, 9663676416⟩, 30, [], 30⟩

theorem line1313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 392666194 9663676416 :=
  path (face J) hinv route1313 (by decide +kernel)

/-- n = 341433 (mod 8388608): B = 393330898 (mod 9663676416), clock 30, endpoint 584030 + 14348907 z. -/
def route1314 : Chain :=
  ⟨⟨393330898, 9663676416⟩, 30, [], 30⟩

theorem line1314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 393330898 9663676416 :=
  path (face J) hinv route1314 (by decide +kernel)

/-- n = 341865 (mod 8388608): B = 393828562 (mod 9663676416), clock 30, endpoint 142098644 + 3486784401 z. -/
def route1315 : Chain :=
  ⟨⟨393828562, 9663676416⟩, 30, [], 30⟩

theorem line1315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 393828562 9663676416 :=
  path (face J) hinv route1315 (by decide +kernel)

/-- n = 342275 (mod 8388608): B = 394300882 (mod 9663676416), clock 30, endpoint 15807674 + 387420489 z. -/
def route1316 : Chain :=
  ⟨⟨394300882, 9663676416⟩, 30, [], 30⟩

theorem line1316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 394300882 9663676416 :=
  path (face J) hinv route1316 (by decide +kernel)

/-- n = 342566 (mod 8388608): B = 394636114 (mod 9663676416), clock 30, endpoint 5273705 + 129140163 z. -/
def route1317 : Chain :=
  ⟨⟨394636114, 9663676416⟩, 30, [], 30⟩

theorem line1317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 394636114 9663676416 :=
  path (face J) hinv route1317 (by decide +kernel)

/-- n = 342986 (mod 8388608): B = 395119954 (mod 9663676416), clock 30, endpoint 47521532 + 1162261467 z. -/
def route1318 : Chain :=
  ⟨⟨395119954, 9663676416⟩, 30, [], 30⟩

theorem line1318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 395119954 9663676416 :=
  path (face J) hinv route1318 (by decide +kernel)

/-- n = 343176 (mod 8388608): B = 395338834 (mod 9663676416), clock 30, endpoint 47547857 + 1162261467 z. -/
def route1319 : Chain :=
  ⟨⟨395338834, 9663676416⟩, 30, [], 30⟩

theorem line1319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 395338834 9663676416 :=
  path (face J) hinv route1319 (by decide +kernel)

/-- n = 343491 (mod 8388608): B = 395701714 (mod 9663676416), clock 30, endpoint 15863834 + 387420489 z. -/
def route1320 : Chain :=
  ⟨⟨395701714, 9663676416⟩, 30, [], 30⟩

theorem line1320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 395701714 9663676416 :=
  path (face J) hinv route1320 (by decide +kernel)

/-- n = 343685 (mod 8388608): B = 395925202 (mod 9663676416), clock 30, endpoint 47618381 + 1162261467 z. -/
def route1321 : Chain :=
  ⟨⟨395925202, 9663676416⟩, 30, [], 30⟩

theorem line1321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 395925202 9663676416 :=
  path (face J) hinv route1321 (by decide +kernel)

/-- n = 343871 (mod 8388608): B = 396139474 (mod 9663676416), clock 30, endpoint 15881384 + 387420489 z. -/
def route1322 : Chain :=
  ⟨⟨396139474, 9663676416⟩, 30, [], 30⟩

theorem line1322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 396139474 9663676416 :=
  path (face J) hinv route1322 (by decide +kernel)

/-- n = 344243 (mod 8388608): B = 396568018 (mod 9663676416), clock 30, endpoint 15898565 + 387420489 z. -/
def route1323 : Chain :=
  ⟨⟨396568018, 9663676416⟩, 30, [], 30⟩

theorem line1323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 396568018 9663676416 :=
  path (face J) hinv route1323 (by decide +kernel)

/-- n = 344517 (mod 8388608): B = 396883666 (mod 9663676416), clock 30, endpoint 15911219 + 387420489 z. -/
def route1324 : Chain :=
  ⟨⟨396883666, 9663676416⟩, 30, [], 30⟩

theorem line1324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 396883666 9663676416 :=
  path (face J) hinv route1324 (by decide +kernel)

/-- n = 344559 (mod 8388608): B = 396932050 (mod 9663676416), clock 30, endpoint 429655286 + 10460353203 z. -/
def route1325 : Chain :=
  ⟨⟨396932050, 9663676416⟩, 30, [], 30⟩

theorem line1325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 396932050 9663676416 :=
  path (face J) hinv route1325 (by decide +kernel)

/-- n = 344935 (mod 8388608): B = 397365202 (mod 9663676416), clock 30, endpoint 15930524 + 387420489 z. -/
def route1326 : Chain :=
  ⟨⟨397365202, 9663676416⟩, 30, [], 30⟩

theorem line1326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 397365202 9663676416 :=
  path (face J) hinv route1326 (by decide +kernel)

/-- n = 345685 (mod 8388608): B = 398229202 (mod 9663676416), clock 30, endpoint 15965162 + 387420489 z. -/
def route1327 : Chain :=
  ⟨⟨398229202, 9663676416⟩, 30, [], 30⟩

theorem line1327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 398229202 9663676416 :=
  path (face J) hinv route1327 (by decide +kernel)

/-- n = 345941 (mod 8388608): B = 398524114 (mod 9663676416), clock 30, endpoint 5325662 + 129140163 z. -/
def route1328 : Chain :=
  ⟨⟨398524114, 9663676416⟩, 30, [], 30⟩

theorem line1328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 398524114 9663676416 :=
  path (face J) hinv route1328 (by decide +kernel)

/-- n = 346110 (mod 8388608): B = 398718802 (mod 9663676416), clock 30, endpoint 431589323 + 10460353203 z. -/
def route1329 : Chain :=
  ⟨⟨398718802, 9663676416⟩, 30, [], 30⟩

theorem line1329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 398718802 9663676416 :=
  path (face J) hinv route1329 (by decide +kernel)

/-- n = 346718 (mod 8388608): B = 399419218 (mod 9663676416), clock 30, endpoint 432347483 + 10460353203 z. -/
def route1330 : Chain :=
  ⟨⟨399419218, 9663676416⟩, 30, [], 30⟩

theorem line1330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 399419218 9663676416 :=
  path (face J) hinv route1330 (by decide +kernel)

/-- n = 347587 (mod 8388608): B = 400420306 (mod 9663676416), clock 30, endpoint 16053005 + 387420489 z. -/
def route1331 : Chain :=
  ⟨⟨400420306, 9663676416⟩, 30, [], 30⟩

theorem line1331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 400420306 9663676416 :=
  path (face J) hinv route1331 (by decide +kernel)

/-- n = 348266 (mod 8388608): B = 401202514 (mod 9663676416), clock 30, endpoint 48253088 + 1162261467 z. -/
def route1332 : Chain :=
  ⟨⟨401202514, 9663676416⟩, 30, [], 30⟩

theorem line1332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 401202514 9663676416 :=
  path (face J) hinv route1332 (by decide +kernel)

/-- n = 348601 (mod 8388608): B = 401588434 (mod 9663676416), clock 30, endpoint 5366612 + 129140163 z. -/
def route1333 : Chain :=
  ⟨⟨401588434, 9663676416⟩, 30, [], 30⟩

theorem line1333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 401588434 9663676416 :=
  path (face J) hinv route1333 (by decide +kernel)

/-- n = 348606 (mod 8388608): B = 401594194 (mod 9663676416), clock 30, endpoint 16100066 + 387420489 z. -/
def route1334 : Chain :=
  ⟨⟨401594194, 9663676416⟩, 30, [], 30⟩

theorem line1334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 401594194 9663676416 :=
  path (face J) hinv route1334 (by decide +kernel)

/-- n = 348613 (mod 8388608): B = 401602258 (mod 9663676416), clock 30, endpoint 16100390 + 387420489 z. -/
def route1335 : Chain :=
  ⟨⟨401602258, 9663676416⟩, 30, [], 30⟩

theorem line1335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 401602258 9663676416 :=
  path (face J) hinv route1335 (by decide +kernel)

/-- n = 348727 (mod 8388608): B = 401733586 (mod 9663676416), clock 30, endpoint 16105655 + 387420489 z. -/
def route1336 : Chain :=
  ⟨⟨401733586, 9663676416⟩, 30, [], 30⟩

theorem line1336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 401733586 9663676416 :=
  path (face J) hinv route1336 (by decide +kernel)

/-- n = 349169 (mod 8388608): B = 402242770 (mod 9663676416), clock 30, endpoint 145134605 + 3486784401 z. -/
def route1337 : Chain :=
  ⟨⟨402242770, 9663676416⟩, 30, [], 30⟩

theorem line1337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 402242770 9663676416 :=
  path (face J) hinv route1337 (by decide +kernel)

/-- n = 349192 (mod 8388608): B = 402269266 (mod 9663676416), clock 30, endpoint 145144163 + 3486784401 z. -/
def route1338 : Chain :=
  ⟨⟨402269266, 9663676416⟩, 30, [], 30⟩

theorem line1338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 402269266 9663676416 :=
  path (face J) hinv route1338 (by decide +kernel)

/-- n = 349253 (mod 8388608): B = 402339538 (mod 9663676416), clock 30, endpoint 1792217 + 43046721 z. -/
def route1339 : Chain :=
  ⟨⟨402339538, 9663676416⟩, 30, [], 30⟩

theorem line1339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 402339538 9663676416 :=
  path (face J) hinv route1339 (by decide +kernel)

/-- n = 349411 (mod 8388608): B = 402521554 (mod 9663676416), clock 30, endpoint 16137245 + 387420489 z. -/
def route1340 : Chain :=
  ⟨⟨402521554, 9663676416⟩, 30, [], 30⟩

theorem line1340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 402521554 9663676416 :=
  path (face J) hinv route1340 (by decide +kernel)

/-- n = 349511 (mod 8388608): B = 402636754 (mod 9663676416), clock 30, endpoint 145276760 + 3486784401 z. -/
def route1341 : Chain :=
  ⟨⟨402636754, 9663676416⟩, 30, [], 30⟩

theorem line1341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 402636754 9663676416 :=
  path (face J) hinv route1341 (by decide +kernel)

/-- n = 350096 (mod 8388608): B = 403310674 (mod 9663676416), clock 30, endpoint 16168880 + 387420489 z. -/
def route1342 : Chain :=
  ⟨⟨403310674, 9663676416⟩, 30, [], 30⟩

theorem line1342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 403310674 9663676416 :=
  path (face J) hinv route1342 (by decide +kernel)

/-- n = 350232 (mod 8388608): B = 403467346 (mod 9663676416), clock 30, endpoint 48525482 + 1162261467 z. -/
def route1343 : Chain :=
  ⟨⟨403467346, 9663676416⟩, 30, [], 30⟩

theorem line1343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 403467346 9663676416 :=
  path (face J) hinv route1343 (by decide +kernel)

/-- n = 350360 (mod 8388608): B = 403614802 (mod 9663676416), clock 30, endpoint 145629650 + 3486784401 z. -/
def route1344 : Chain :=
  ⟨⟨403614802, 9663676416⟩, 30, [], 30⟩

theorem line1344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 403614802 9663676416 :=
  path (face J) hinv route1344 (by decide +kernel)

/-- n = 350995 (mod 8388608): B = 404346322 (mod 9663676416), clock 30, endpoint 5403467 + 129140163 z. -/
def route1345 : Chain :=
  ⟨⟨404346322, 9663676416⟩, 30, [], 30⟩

theorem line1345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 404346322 9663676416 :=
  path (face J) hinv route1345 (by decide +kernel)

/-- n = 351109 (mod 8388608): B = 404477650 (mod 9663676416), clock 30, endpoint 5405222 + 129140163 z. -/
def route1346 : Chain :=
  ⟨⟨404477650, 9663676416⟩, 30, [], 30⟩

theorem line1346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 404477650 9663676416 :=
  path (face J) hinv route1346 (by decide +kernel)

/-- n = 351491 (mod 8388608): B = 404917714 (mod 9663676416), clock 30, endpoint 48699920 + 1162261467 z. -/
def route1347 : Chain :=
  ⟨⟨404917714, 9663676416⟩, 30, [], 30⟩

theorem line1347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 404917714 9663676416 :=
  path (face J) hinv route1347 (by decide +kernel)

/-- n = 351666 (mod 8388608): B = 405119314 (mod 9663676416), clock 30, endpoint 48724166 + 1162261467 z. -/
def route1348 : Chain :=
  ⟨⟨405119314, 9663676416⟩, 30, [], 30⟩

theorem line1348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 405119314 9663676416 :=
  path (face J) hinv route1348 (by decide +kernel)

/-- n = 352083 (mod 8388608): B = 405599698 (mod 9663676416), clock 30, endpoint 48781946 + 1162261467 z. -/
def route1349 : Chain :=
  ⟨⟨405599698, 9663676416⟩, 30, [], 30⟩

theorem line1349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 405599698 9663676416 :=
  path (face J) hinv route1349 (by decide +kernel)

/-- n = 352110 (mod 8388608): B = 405630802 (mod 9663676416), clock 30, endpoint 16261895 + 387420489 z. -/
def route1350 : Chain :=
  ⟨⟨405630802, 9663676416⟩, 30, [], 30⟩

theorem line1350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 405630802 9663676416 :=
  path (face J) hinv route1350 (by decide +kernel)

/-- n = 352147 (mod 8388608): B = 405673426 (mod 9663676416), clock 30, endpoint 16263605 + 387420489 z. -/
def route1351 : Chain :=
  ⟨⟨405673426, 9663676416⟩, 30, [], 30⟩

theorem line1351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 405673426 9663676416 :=
  path (face J) hinv route1351 (by decide +kernel)

/-- n = 352407 (mod 8388608): B = 405972946 (mod 9663676416), clock 30, endpoint 146480501 + 3486784401 z. -/
def route1352 : Chain :=
  ⟨⟨405972946, 9663676416⟩, 30, [], 30⟩

theorem line1352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 405972946 9663676416 :=
  path (face J) hinv route1352 (by decide +kernel)

/-- n = 352627 (mod 8388608): B = 406226386 (mod 9663676416), clock 30, endpoint 16285772 + 387420489 z. -/
def route1353 : Chain :=
  ⟨⟨406226386, 9663676416⟩, 30, [], 30⟩

theorem line1353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 406226386 9663676416 :=
  path (face J) hinv route1353 (by decide +kernel)

/-- n = 352892 (mod 8388608): B = 406531666 (mod 9663676416), clock 30, endpoint 48894032 + 1162261467 z. -/
def route1354 : Chain :=
  ⟨⟨406531666, 9663676416⟩, 30, [], 30⟩

theorem line1354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 406531666 9663676416 :=
  path (face J) hinv route1354 (by decide +kernel)

/-- n = 353022 (mod 8388608): B = 406681426 (mod 9663676416), clock 30, endpoint 16304015 + 387420489 z. -/
def route1355 : Chain :=
  ⟨⟨406681426, 9663676416⟩, 30, [], 30⟩

theorem line1355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 406681426 9663676416 :=
  path (face J) hinv route1355 (by decide +kernel)

/-- n = 354050 (mod 8388608): B = 407865682 (mod 9663676416), clock 30, endpoint 49054475 + 1162261467 z. -/
def route1356 : Chain :=
  ⟨⟨407865682, 9663676416⟩, 30, [], 30⟩

theorem line1356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 407865682 9663676416 :=
  path (face J) hinv route1356 (by decide +kernel)

/-- n = 354392 (mod 8388608): B = 408259666 (mod 9663676416), clock 30, endpoint 49101860 + 1162261467 z. -/
def route1357 : Chain :=
  ⟨⟨408259666, 9663676416⟩, 30, [], 30⟩

theorem line1357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 408259666 9663676416 :=
  path (face J) hinv route1357 (by decide +kernel)

/-- n = 355195 (mod 8388608): B = 409184722 (mod 9663676416), clock 30, endpoint 1822709 + 43046721 z. -/
def route1358 : Chain :=
  ⟨⟨409184722, 9663676416⟩, 30, [], 30⟩

theorem line1358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 409184722 9663676416 :=
  path (face J) hinv route1358 (by decide +kernel)

/-- n = 355945 (mod 8388608): B = 410048722 (mod 9663676416), clock 30, endpoint 443853290 + 10460353203 z. -/
def route1359 : Chain :=
  ⟨⟨410048722, 9663676416⟩, 30, [], 30⟩

theorem line1359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 410048722 9663676416 :=
  path (face J) hinv route1359 (by decide +kernel)

/-- n = 355951 (mod 8388608): B = 410055634 (mod 9663676416), clock 30, endpoint 1826588 + 43046721 z. -/
def route1360 : Chain :=
  ⟨⟨410055634, 9663676416⟩, 30, [], 30⟩

theorem line1360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 410055634 9663676416 :=
  path (face J) hinv route1360 (by decide +kernel)

/-- n = 356293 (mod 8388608): B = 410449618 (mod 9663676416), clock 30, endpoint 1828343 + 43046721 z. -/
def route1361 : Chain :=
  ⟨⟨410449618, 9663676416⟩, 30, [], 30⟩

theorem line1361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 410449618 9663676416 :=
  path (face J) hinv route1361 (by decide +kernel)

/-- n = 357279 (mod 8388608): B = 411585490 (mod 9663676416), clock 30, endpoint 148505582 + 3486784401 z. -/
def route1362 : Chain :=
  ⟨⟨411585490, 9663676416⟩, 30, [], 30⟩

theorem line1362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 411585490 9663676416 :=
  path (face J) hinv route1362 (by decide +kernel)

/-- n = 357446 (mod 8388608): B = 411777874 (mod 9663676416), clock 30, endpoint 148574999 + 3486784401 z. -/
def route1363 : Chain :=
  ⟨⟨411777874, 9663676416⟩, 30, [], 30⟩

theorem line1363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 411777874 9663676416 :=
  path (face J) hinv route1363 (by decide +kernel)

/-- n = 357807 (mod 8388608): B = 412193746 (mod 9663676416), clock 30, endpoint 49575017 + 1162261467 z. -/
def route1364 : Chain :=
  ⟨⟨412193746, 9663676416⟩, 30, [], 30⟩

theorem line1364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 412193746 9663676416 :=
  path (face J) hinv route1364 (by decide +kernel)

/-- n = 358035 (mod 8388608): B = 412456402 (mod 9663676416), clock 30, endpoint 49606607 + 1162261467 z. -/
def route1365 : Chain :=
  ⟨⟨412456402, 9663676416⟩, 30, [], 30⟩

theorem line1365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 412456402 9663676416 :=
  path (face J) hinv route1365 (by decide +kernel)

/-- n = 358552 (mod 8388608): B = 413051986 (mod 9663676416), clock 30, endpoint 49678238 + 1162261467 z. -/
def route1366 : Chain :=
  ⟨⟨413051986, 9663676416⟩, 30, [], 30⟩

theorem line1366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 413051986 9663676416 :=
  path (face J) hinv route1366 (by decide +kernel)

/-- n = 358563 (mod 8388608): B = 413064658 (mod 9663676416), clock 30, endpoint 16559921 + 387420489 z. -/
def route1367 : Chain :=
  ⟨⟨413064658, 9663676416⟩, 30, [], 30⟩

theorem line1367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 413064658 9663676416 :=
  path (face J) hinv route1367 (by decide +kernel)

/-- n = 358742 (mod 8388608): B = 413270866 (mod 9663676416), clock 30, endpoint 49704563 + 1162261467 z. -/
def route1368 : Chain :=
  ⟨⟨413270866, 9663676416⟩, 30, [], 30⟩

theorem line1368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 413270866 9663676416 :=
  path (face J) hinv route1368 (by decide +kernel)

/-- n = 358854 (mod 8388608): B = 413399890 (mod 9663676416), clock 30, endpoint 5524454 + 129140163 z. -/
def route1369 : Chain :=
  ⟨⟨413399890, 9663676416⟩, 30, [], 30⟩

theorem line1369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 413399890 9663676416 :=
  path (face J) hinv route1369 (by decide +kernel)

/-- n = 359209 (mod 8388608): B = 413808850 (mod 9663676416), clock 30, endpoint 16589756 + 387420489 z. -/
def route1370 : Chain :=
  ⟨⟨413808850, 9663676416⟩, 30, [], 30⟩

theorem line1370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 413808850 9663676416 :=
  path (face J) hinv route1370 (by decide +kernel)

/-- n = 359438 (mod 8388608): B = 414072658 (mod 9663676416), clock 30, endpoint 49800995 + 1162261467 z. -/
def route1371 : Chain :=
  ⟨⟨414072658, 9663676416⟩, 30, [], 30⟩

theorem line1371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 414072658 9663676416 :=
  path (face J) hinv route1371 (by decide +kernel)

/-- n = 359475 (mod 8388608): B = 414115282 (mod 9663676416), clock 30, endpoint 16602041 + 387420489 z. -/
def route1372 : Chain :=
  ⟨⟨414115282, 9663676416⟩, 30, [], 30⟩

theorem line1372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 414115282 9663676416 :=
  path (face J) hinv route1372 (by decide +kernel)

/-- n = 359479 (mod 8388608): B = 414119890 (mod 9663676416), clock 30, endpoint 49806677 + 1162261467 z. -/
def route1373 : Chain :=
  ⟨⟨414119890, 9663676416⟩, 30, [], 30⟩

theorem line1373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 414119890 9663676416 :=
  path (face J) hinv route1373 (by decide +kernel)

/-- n = 359551 (mod 8388608): B = 414202834 (mod 9663676416), clock 30, endpoint 16605551 + 387420489 z. -/
def route1374 : Chain :=
  ⟨⟨414202834, 9663676416⟩, 30, [], 30⟩

theorem line1374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 414202834 9663676416 :=
  path (face J) hinv route1374 (by decide +kernel)

/-- n = 360190 (mod 8388608): B = 414938962 (mod 9663676416), clock 30, endpoint 149715560 + 3486784401 z. -/
def route1375 : Chain :=
  ⟨⟨414938962, 9663676416⟩, 30, [], 30⟩

theorem line1375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 414938962 9663676416 :=
  path (face J) hinv route1375 (by decide +kernel)

/-- n = 360594 (mod 8388608): B = 415404370 (mod 9663676416), clock 30, endpoint 49961162 + 1162261467 z. -/
def route1376 : Chain :=
  ⟨⟨415404370, 9663676416⟩, 30, [], 30⟩

theorem line1376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 415404370 9663676416 :=
  path (face J) hinv route1376 (by decide +kernel)

/-- n = 360645 (mod 8388608): B = 415463122 (mod 9663676416), clock 30, endpoint 16656077 + 387420489 z. -/
def route1377 : Chain :=
  ⟨⟨415463122, 9663676416⟩, 30, [], 30⟩

theorem line1377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 415463122 9663676416 :=
  path (face J) hinv route1377 (by decide +kernel)

/-- n = 360798 (mod 8388608): B = 415639378 (mod 9663676416), clock 30, endpoint 149968280 + 3486784401 z. -/
def route1378 : Chain :=
  ⟨⟨415639378, 9663676416⟩, 30, [], 30⟩

theorem line1378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 415639378 9663676416 :=
  path (face J) hinv route1378 (by decide +kernel)

/-- n = 361423 (mod 8388608): B = 416359378 (mod 9663676416), clock 30, endpoint 1854668 + 43046721 z. -/
def route1379 : Chain :=
  ⟨⟨416359378, 9663676416⟩, 30, [], 30⟩

theorem line1379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 416359378 9663676416 :=
  path (face J) hinv route1379 (by decide +kernel)

/-- n = 362107 (mod 8388608): B = 417147346 (mod 9663676416), clock 30, endpoint 1858178 + 43046721 z. -/
def route1380 : Chain :=
  ⟨⟨417147346, 9663676416⟩, 30, [], 30⟩

theorem line1380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 417147346 9663676416 :=
  path (face J) hinv route1380 (by decide +kernel)

/-- n = 362329 (mod 8388608): B = 417403090 (mod 9663676416), clock 30, endpoint 50201552 + 1162261467 z. -/
def route1381 : Chain :=
  ⟨⟨417403090, 9663676416⟩, 30, [], 30⟩

theorem line1381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 417403090 9663676416 :=
  path (face J) hinv route1381 (by decide +kernel)

/-- n = 362457 (mod 8388608): B = 417550546 (mod 9663676416), clock 30, endpoint 5579921 + 129140163 z. -/
def route1382 : Chain :=
  ⟨⟨417550546, 9663676416⟩, 30, [], 30⟩

theorem line1382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 417550546 9663676416 :=
  path (face J) hinv route1382 (by decide +kernel)

/-- n = 362523 (mod 8388608): B = 417626578 (mod 9663676416), clock 30, endpoint 16742810 + 387420489 z. -/
def route1383 : Chain :=
  ⟨⟨417626578, 9663676416⟩, 30, [], 30⟩

theorem line1383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 417626578 9663676416 :=
  path (face J) hinv route1383 (by decide +kernel)

/-- n = 363141 (mod 8388608): B = 418338514 (mod 9663676416), clock 30, endpoint 5590451 + 129140163 z. -/
def route1384 : Chain :=
  ⟨⟨418338514, 9663676416⟩, 30, [], 30⟩

theorem line1384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 418338514 9663676416 :=
  path (face J) hinv route1384 (by decide +kernel)

/-- n = 364056 (mod 8388608): B = 419392594 (mod 9663676416), clock 30, endpoint 151322489 + 3486784401 z. -/
def route1385 : Chain :=
  ⟨⟨419392594, 9663676416⟩, 30, [], 30⟩

theorem line1385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 419392594 9663676416 :=
  path (face J) hinv route1385 (by decide +kernel)

/-- n = 364134 (mod 8388608): B = 419482450 (mod 9663676416), clock 30, endpoint 16817213 + 387420489 z. -/
def route1386 : Chain :=
  ⟨⟨419482450, 9663676416⟩, 30, [], 30⟩

theorem line1386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 419482450 9663676416 :=
  path (face J) hinv route1386 (by decide +kernel)

/-- n = 364433 (mod 8388608): B = 419826898 (mod 9663676416), clock 30, endpoint 5610341 + 129140163 z. -/
def route1387 : Chain :=
  ⟨⟨419826898, 9663676416⟩, 30, [], 30⟩

theorem line1387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 419826898 9663676416 :=
  path (face J) hinv route1387 (by decide +kernel)

/-- n = 364559 (mod 8388608): B = 419972050 (mod 9663676416), clock 30, endpoint 16836842 + 387420489 z. -/
def route1388 : Chain :=
  ⟨⟨419972050, 9663676416⟩, 30, [], 30⟩

theorem line1388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 419972050 9663676416 :=
  path (face J) hinv route1388 (by decide +kernel)

/-- n = 364775 (mod 8388608): B = 420220882 (mod 9663676416), clock 30, endpoint 5615606 + 129140163 z. -/
def route1389 : Chain :=
  ⟨⟨420220882, 9663676416⟩, 30, [], 30⟩

theorem line1389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 420220882 9663676416 :=
  path (face J) hinv route1389 (by decide +kernel)

/-- n = 364787 (mod 8388608): B = 420234706 (mod 9663676416), clock 30, endpoint 16847372 + 387420489 z. -/
def route1390 : Chain :=
  ⟨⟨420234706, 9663676416⟩, 30, [], 30⟩

theorem line1390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 420234706 9663676416 :=
  path (face J) hinv route1390 (by decide +kernel)

/-- n = 364948 (mod 8388608): B = 420420178 (mod 9663676416), clock 30, endpoint 151693256 + 3486784401 z. -/
def route1391 : Chain :=
  ⟨⟨420420178, 9663676416⟩, 30, [], 30⟩

theorem line1391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 420420178 9663676416 :=
  path (face J) hinv route1391 (by decide +kernel)

/-- n = 364965 (mod 8388608): B = 420439762 (mod 9663676416), clock 30, endpoint 5618531 + 129140163 z. -/
def route1392 : Chain :=
  ⟨⟨420439762, 9663676416⟩, 30, [], 30⟩

theorem line1392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 420439762 9663676416 :=
  path (face J) hinv route1392 (by decide +kernel)

/-- n = 365183 (mod 8388608): B = 420690898 (mod 9663676416), clock 30, endpoint 16865660 + 387420489 z. -/
def route1393 : Chain :=
  ⟨⟨420690898, 9663676416⟩, 30, [], 30⟩

theorem line1393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 420690898 9663676416 :=
  path (face J) hinv route1393 (by decide +kernel)

/-- n = 365198 (mod 8388608): B = 420708178 (mod 9663676416), clock 30, endpoint 16866353 + 387420489 z. -/
def route1394 : Chain :=
  ⟨⟨420708178, 9663676416⟩, 30, [], 30⟩

theorem line1394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 420708178 9663676416 :=
  path (face J) hinv route1394 (by decide +kernel)

/-- n = 365282 (mod 8388608): B = 420804946 (mod 9663676416), clock 30, endpoint 16870232 + 387420489 z. -/
def route1395 : Chain :=
  ⟨⟨420804946, 9663676416⟩, 30, [], 30⟩

theorem line1395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 420804946 9663676416 :=
  path (face J) hinv route1395 (by decide +kernel)

/-- n = 365328 (mod 8388608): B = 420857938 (mod 9663676416), clock 30, endpoint 151851206 + 3486784401 z. -/
def route1396 : Chain :=
  ⟨⟨420857938, 9663676416⟩, 30, [], 30⟩

theorem line1396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 420857938 9663676416 :=
  path (face J) hinv route1396 (by decide +kernel)

/-- n = 365602 (mod 8388608): B = 421173586 (mod 9663676416), clock 30, endpoint 50655032 + 1162261467 z. -/
def route1397 : Chain :=
  ⟨⟨421173586, 9663676416⟩, 30, [], 30⟩

theorem line1397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 421173586 9663676416 :=
  path (face J) hinv route1397 (by decide +kernel)

/-- n = 365700 (mod 8388608): B = 421286482 (mod 9663676416), clock 30, endpoint 16889537 + 387420489 z. -/
def route1398 : Chain :=
  ⟨⟨421286482, 9663676416⟩, 30, [], 30⟩

theorem line1398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 421286482 9663676416 :=
  path (face J) hinv route1398 (by decide +kernel)

/-- n = 365915 (mod 8388608): B = 421534162 (mod 9663676416), clock 30, endpoint 5633156 + 129140163 z. -/
def route1399 : Chain :=
  ⟨⟨421534162, 9663676416⟩, 30, [], 30⟩

theorem line1399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 421534162 9663676416 :=
  path (face J) hinv route1399 (by decide +kernel)

/-- n = 365928 (mod 8388608): B = 421549138 (mod 9663676416), clock 30, endpoint 16900067 + 387420489 z. -/
def route1400 : Chain :=
  ⟨⟨421549138, 9663676416⟩, 30, [], 30⟩

theorem line1400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 421549138 9663676416 :=
  path (face J) hinv route1400 (by decide +kernel)

/-- n = 365998 (mod 8388608): B = 421629778 (mod 9663676416), clock 30, endpoint 50709899 + 1162261467 z. -/
def route1401 : Chain :=
  ⟨⟨421629778, 9663676416⟩, 30, [], 30⟩

theorem line1401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 421629778 9663676416 :=
  path (face J) hinv route1401 (by decide +kernel)

/-- n = 366216 (mod 8388608): B = 421880914 (mod 9663676416), clock 30, endpoint 50740103 + 1162261467 z. -/
def route1402 : Chain :=
  ⟨⟨421880914, 9663676416⟩, 30, [], 30⟩

theorem line1402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 421880914 9663676416 :=
  path (face J) hinv route1402 (by decide +kernel)

/-- n = 366553 (mod 8388608): B = 422269138 (mod 9663676416), clock 30, endpoint 1880993 + 43046721 z. -/
def route1403 : Chain :=
  ⟨⟨422269138, 9663676416⟩, 30, [], 30⟩

theorem line1403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 422269138 9663676416 :=
  path (face J) hinv route1403 (by decide +kernel)

/-- n = 366776 (mod 8388608): B = 422526034 (mod 9663676416), clock 30, endpoint 457359230 + 10460353203 z. -/
def route1404 : Chain :=
  ⟨⟨422526034, 9663676416⟩, 30, [], 30⟩

theorem line1404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 422526034 9663676416 :=
  path (face J) hinv route1404 (by decide +kernel)

/-- n = 366802 (mod 8388608): B = 422555986 (mod 9663676416), clock 30, endpoint 16940432 + 387420489 z. -/
def route1405 : Chain :=
  ⟨⟨422555986, 9663676416⟩, 30, [], 30⟩

theorem line1405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 422555986 9663676416 :=
  path (face J) hinv route1405 (by decide +kernel)

/-- n = 366982 (mod 8388608): B = 422763346 (mod 9663676416), clock 30, endpoint 16948745 + 387420489 z. -/
def route1406 : Chain :=
  ⟨⟨422763346, 9663676416⟩, 30, [], 30⟩

theorem line1406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 422763346 9663676416 :=
  path (face J) hinv route1406 (by decide +kernel)

/-- n = 367030 (mod 8388608): B = 422818642 (mod 9663676416), clock 30, endpoint 16950962 + 387420489 z. -/
def route1407 : Chain :=
  ⟨⟨422818642, 9663676416⟩, 30, [], 30⟩

theorem line1407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 422818642 9663676416 :=
  path (face J) hinv route1407 (by decide +kernel)

/-- n = 367174 (mod 8388608): B = 422984530 (mod 9663676416), clock 30, endpoint 16957613 + 387420489 z. -/
def route1408 : Chain :=
  ⟨⟨422984530, 9663676416⟩, 30, [], 30⟩

theorem line1408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 422984530 9663676416 :=
  path (face J) hinv route1408 (by decide +kernel)

/-- n = 367280 (mod 8388608): B = 423106642 (mod 9663676416), clock 30, endpoint 50887523 + 1162261467 z. -/
def route1409 : Chain :=
  ⟨⟨423106642, 9663676416⟩, 30, [], 30⟩

theorem line1409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 423106642 9663676416 :=
  path (face J) hinv route1409 (by decide +kernel)

/-- n = 367935 (mod 8388608): B = 423861202 (mod 9663676416), clock 30, endpoint 152934824 + 3486784401 z. -/
def route1410 : Chain :=
  ⟨⟨423861202, 9663676416⟩, 30, [], 30⟩

theorem line1410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 423861202 9663676416 :=
  path (face J) hinv route1410 (by decide +kernel)

/-- n = 367967 (mod 8388608): B = 423898066 (mod 9663676416), clock 30, endpoint 5664746 + 129140163 z. -/
def route1411 : Chain :=
  ⟨⟨423898066, 9663676416⟩, 30, [], 30⟩

theorem line1411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 423898066 9663676416 :=
  path (face J) hinv route1411 (by decide +kernel)

/-- n = 368307 (mod 8388608): B = 424289746 (mod 9663676416), clock 30, endpoint 153089453 + 3486784401 z. -/
def route1412 : Chain :=
  ⟨⟨424289746, 9663676416⟩, 30, [], 30⟩

theorem line1412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 424289746 9663676416 :=
  path (face J) hinv route1412 (by decide +kernel)

/-- n = 368497 (mod 8388608): B = 424508626 (mod 9663676416), clock 30, endpoint 17018714 + 387420489 z. -/
def route1413 : Chain :=
  ⟨⟨424508626, 9663676416⟩, 30, [], 30⟩

theorem line1413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 424508626 9663676416 :=
  path (face J) hinv route1413 (by decide +kernel)

/-- n = 368504 (mod 8388608): B = 424516690 (mod 9663676416), clock 30, endpoint 17019038 + 387420489 z. -/
def route1414 : Chain :=
  ⟨⟨424516690, 9663676416⟩, 30, [], 30⟩

theorem line1414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 424516690 9663676416 :=
  path (face J) hinv route1414 (by decide +kernel)

/-- n = 368695 (mod 8388608): B = 424736722 (mod 9663676416), clock 30, endpoint 153250724 + 3486784401 z. -/
def route1415 : Chain :=
  ⟨⟨424736722, 9663676416⟩, 30, [], 30⟩

theorem line1415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 424736722 9663676416 :=
  path (face J) hinv route1415 (by decide +kernel)

/-- n = 368904 (mod 8388608): B = 424977490 (mod 9663676416), clock 30, endpoint 51112532 + 1162261467 z. -/
def route1416 : Chain :=
  ⟨⟨424977490, 9663676416⟩, 30, [], 30⟩

theorem line1416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 424977490 9663676416 :=
  path (face J) hinv route1416 (by decide +kernel)

/-- n = 369474 (mod 8388608): B = 425634130 (mod 9663676416), clock 30, endpoint 51191507 + 1162261467 z. -/
def route1417 : Chain :=
  ⟨⟨425634130, 9663676416⟩, 30, [], 30⟩

theorem line1417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 425634130 9663676416 :=
  path (face J) hinv route1417 (by decide +kernel)

/-- n = 369702 (mod 8388608): B = 425896786 (mod 9663676416), clock 30, endpoint 51223097 + 1162261467 z. -/
def route1418 : Chain :=
  ⟨⟨425896786, 9663676416⟩, 30, [], 30⟩

theorem line1418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 425896786 9663676416 :=
  path (face J) hinv route1418 (by decide +kernel)

/-- n = 370200 (mod 8388608): B = 426470482 (mod 9663676416), clock 30, endpoint 153876287 + 3486784401 z. -/
def route1419 : Chain :=
  ⟨⟨426470482, 9663676416⟩, 30, [], 30⟩

theorem line1419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 426470482 9663676416 :=
  path (face J) hinv route1419 (by decide +kernel)

/-- n = 370885 (mod 8388608): B = 427259602 (mod 9663676416), clock 30, endpoint 1903223 + 43046721 z. -/
def route1420 : Chain :=
  ⟨⟨427259602, 9663676416⟩, 30, [], 30⟩

theorem line1420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 427259602 9663676416 :=
  path (face J) hinv route1420 (by decide +kernel)

/-- n = 370998 (mod 8388608): B = 427389778 (mod 9663676416), clock 30, endpoint 154207982 + 3486784401 z. -/
def route1421 : Chain :=
  ⟨⟨427389778, 9663676416⟩, 30, [], 30⟩

theorem line1421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 427389778 9663676416 :=
  path (face J) hinv route1421 (by decide +kernel)

/-- n = 371000 (mod 8388608): B = 427392082 (mod 9663676416), clock 30, endpoint 5711438 + 129140163 z. -/
def route1422 : Chain :=
  ⟨⟨427392082, 9663676416⟩, 30, [], 30⟩

theorem line1422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 427392082 9663676416 :=
  path (face J) hinv route1422 (by decide +kernel)

/-- n = 371454 (mod 8388608): B = 427915090 (mod 9663676416), clock 30, endpoint 154397522 + 3486784401 z. -/
def route1423 : Chain :=
  ⟨⟨427915090, 9663676416⟩, 30, [], 30⟩

theorem line1423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 427915090 9663676416 :=
  path (face J) hinv route1423 (by decide +kernel)

/-- n = 371494 (mod 8388608): B = 427961170 (mod 9663676416), clock 30, endpoint 5719043 + 129140163 z. -/
def route1424 : Chain :=
  ⟨⟨427961170, 9663676416⟩, 30, [], 30⟩

theorem line1424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 427961170 9663676416 :=
  path (face J) hinv route1424 (by decide +kernel)

/-- n = 371710 (mod 8388608): B = 428210002 (mod 9663676416), clock 30, endpoint 154503929 + 3486784401 z. -/
def route1425 : Chain :=
  ⟨⟨428210002, 9663676416⟩, 30, [], 30⟩

theorem line1425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 428210002 9663676416 :=
  path (face J) hinv route1425 (by decide +kernel)

/-- n = 371783 (mod 8388608): B = 428294098 (mod 9663676416), clock 30, endpoint 1907831 + 43046721 z. -/
def route1426 : Chain :=
  ⟨⟨428294098, 9663676416⟩, 30, [], 30⟩

theorem line1426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 428294098 9663676416 :=
  path (face J) hinv route1426 (by decide +kernel)

/-- n = 371810 (mod 8388608): B = 428325202 (mod 9663676416), clock 30, endpoint 51515165 + 1162261467 z. -/
def route1427 : Chain :=
  ⟨⟨428325202, 9663676416⟩, 30, [], 30⟩

theorem line1427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 428325202 9663676416 :=
  path (face J) hinv route1427 (by decide +kernel)

/-- n = 372365 (mod 8388608): B = 428964562 (mod 9663676416), clock 30, endpoint 17197355 + 387420489 z. -/
def route1428 : Chain :=
  ⟨⟨428964562, 9663676416⟩, 30, [], 30⟩

theorem line1428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 428964562 9663676416 :=
  path (face J) hinv route1428 (by decide +kernel)

/-- n = 372456 (mod 8388608): B = 429069394 (mod 9663676416), clock 30, endpoint 51604670 + 1162261467 z. -/
def route1429 : Chain :=
  ⟨⟨429069394, 9663676416⟩, 30, [], 30⟩

theorem line1429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 429069394 9663676416 :=
  path (face J) hinv route1429 (by decide +kernel)

/-- n = 372874 (mod 8388608): B = 429550930 (mod 9663676416), clock 30, endpoint 17220863 + 387420489 z. -/
def route1430 : Chain :=
  ⟨⟨429550930, 9663676416⟩, 30, [], 30⟩

theorem line1430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 429550930 9663676416 :=
  path (face J) hinv route1430 (by decide +kernel)

/-- n = 372987 (mod 8388608): B = 429681106 (mod 9663676416), clock 30, endpoint 5742029 + 129140163 z. -/
def route1431 : Chain :=
  ⟨⟨429681106, 9663676416⟩, 30, [], 30⟩

theorem line1431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 429681106 9663676416 :=
  path (face J) hinv route1431 (by decide +kernel)

/-- n = 373057 (mod 8388608): B = 429761746 (mod 9663676416), clock 30, endpoint 17229314 + 387420489 z. -/
def route1432 : Chain :=
  ⟨⟨429761746, 9663676416⟩, 30, [], 30⟩

theorem line1432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 429761746 9663676416 :=
  path (face J) hinv route1432 (by decide +kernel)

/-- n = 373318 (mod 8388608): B = 430062418 (mod 9663676416), clock 30, endpoint 5747123 + 129140163 z. -/
def route1433 : Chain :=
  ⟨⟨430062418, 9663676416⟩, 30, [], 30⟩

theorem line1433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 430062418 9663676416 :=
  path (face J) hinv route1433 (by decide +kernel)

/-- n = 373971 (mod 8388608): B = 430814674 (mod 9663676416), clock 30, endpoint 5757176 + 129140163 z. -/
def route1434 : Chain :=
  ⟨⟨430814674, 9663676416⟩, 30, [], 30⟩

theorem line1434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 430814674 9663676416 :=
  path (face J) hinv route1434 (by decide +kernel)

/-- n = 374889 (mod 8388608): B = 431872210 (mod 9663676416), clock 30, endpoint 17313923 + 387420489 z. -/
def route1435 : Chain :=
  ⟨⟨431872210, 9663676416⟩, 30, [], 30⟩

theorem line1435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 431872210 9663676416 :=
  path (face J) hinv route1435 (by decide +kernel)

/-- n = 375030 (mod 8388608): B = 432034642 (mod 9663676416), clock 30, endpoint 51961304 + 1162261467 z. -/
def route1436 : Chain :=
  ⟨⟨432034642, 9663676416⟩, 30, [], 30⟩

theorem line1436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 432034642 9663676416 :=
  path (face J) hinv route1436 (by decide +kernel)

/-- n = 375144 (mod 8388608): B = 432165970 (mod 9663676416), clock 30, endpoint 51977099 + 1162261467 z. -/
def route1437 : Chain :=
  ⟨⟨432165970, 9663676416⟩, 30, [], 30⟩

theorem line1437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 432165970 9663676416 :=
  path (face J) hinv route1437 (by decide +kernel)

/-- n = 375182 (mod 8388608): B = 432209746 (mod 9663676416), clock 30, endpoint 51982364 + 1162261467 z. -/
def route1438 : Chain :=
  ⟨⟨432209746, 9663676416⟩, 30, [], 30⟩

theorem line1438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 432209746 9663676416 :=
  path (face J) hinv route1438 (by decide +kernel)

/-- n = 375314 (mod 8388608): B = 432361810 (mod 9663676416), clock 30, endpoint 468005870 + 10460353203 z. -/
def route1439 : Chain :=
  ⟨⟨432361810, 9663676416⟩, 30, [], 30⟩

theorem line1439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 432361810 9663676416 :=
  path (face J) hinv route1439 (by decide +kernel)

/-- n = 375443 (mod 8388608): B = 432510418 (mod 9663676416), clock 30, endpoint 52018526 + 1162261467 z. -/
def route1440 : Chain :=
  ⟨⟨432510418, 9663676416⟩, 30, [], 30⟩

theorem line1440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 432510418 9663676416 :=
  path (face J) hinv route1440 (by decide +kernel)

/-- n = 375767 (mod 8388608): B = 432883666 (mod 9663676416), clock 30, endpoint 52063418 + 1162261467 z. -/
def route1441 : Chain :=
  ⟨⟨432883666, 9663676416⟩, 30, [], 30⟩

theorem line1441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 432883666 9663676416 :=
  path (face J) hinv route1441 (by decide +kernel)

/-- n = 376143 (mod 8388608): B = 433316818 (mod 9663676416), clock 30, endpoint 17371838 + 387420489 z. -/
def route1442 : Chain :=
  ⟨⟨433316818, 9663676416⟩, 30, [], 30⟩

theorem line1442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 433316818 9663676416 :=
  path (face J) hinv route1442 (by decide +kernel)

/-- n = 376251 (mod 8388608): B = 433441234 (mod 9663676416), clock 30, endpoint 5792276 + 129140163 z. -/
def route1443 : Chain :=
  ⟨⟨433441234, 9663676416⟩, 30, [], 30⟩

theorem line1443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 433441234 9663676416 :=
  path (face J) hinv route1443 (by decide +kernel)

/-- n = 376318 (mod 8388608): B = 433518418 (mod 9663676416), clock 30, endpoint 17379920 + 387420489 z. -/
def route1444 : Chain :=
  ⟨⟨433518418, 9663676416⟩, 30, [], 30⟩

theorem line1444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 433518418 9663676416 :=
  path (face J) hinv route1444 (by decide +kernel)

/-- n = 376350 (mod 8388608): B = 433555282 (mod 9663676416), clock 30, endpoint 52144193 + 1162261467 z. -/
def route1445 : Chain :=
  ⟨⟨433555282, 9663676416⟩, 30, [], 30⟩

theorem line1445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 433555282 9663676416 :=
  path (face J) hinv route1445 (by decide +kernel)

/-- n = 376371 (mod 8388608): B = 433579474 (mod 9663676416), clock 30, endpoint 17382368 + 387420489 z. -/
def route1446 : Chain :=
  ⟨⟨433579474, 9663676416⟩, 30, [], 30⟩

theorem line1446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 433579474 9663676416 :=
  path (face J) hinv route1446 (by decide +kernel)

/-- n = 376477 (mod 8388608): B = 433701586 (mod 9663676416), clock 30, endpoint 17387264 + 387420489 z. -/
def route1447 : Chain :=
  ⟨⟨433701586, 9663676416⟩, 30, [], 30⟩

theorem line1447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 433701586 9663676416 :=
  path (face J) hinv route1447 (by decide +kernel)

/-- n = 376617 (mod 8388608): B = 433862866 (mod 9663676416), clock 30, endpoint 5797910 + 129140163 z. -/
def route1448 : Chain :=
  ⟨⟨433862866, 9663676416⟩, 30, [], 30⟩

theorem line1448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 433862866 9663676416 :=
  path (face J) hinv route1448 (by decide +kernel)

/-- n = 376630 (mod 8388608): B = 433877842 (mod 9663676416), clock 30, endpoint 156548963 + 3486784401 z. -/
def route1449 : Chain :=
  ⟨⟨433877842, 9663676416⟩, 30, [], 30⟩

theorem line1449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 433877842 9663676416 :=
  path (face J) hinv route1449 (by decide +kernel)

/-- n = 376991 (mod 8388608): B = 434293714 (mod 9663676416), clock 30, endpoint 52233005 + 1162261467 z. -/
def route1450 : Chain :=
  ⟨⟨434293714, 9663676416⟩, 30, [], 30⟩

theorem line1450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 434293714 9663676416 :=
  path (face J) hinv route1450 (by decide +kernel)

/-- n = 377035 (mod 8388608): B = 434344402 (mod 9663676416), clock 30, endpoint 5804345 + 129140163 z. -/
def route1451 : Chain :=
  ⟨⟨434344402, 9663676416⟩, 30, [], 30⟩

theorem line1451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 434344402 9663676416 :=
  path (face J) hinv route1451 (by decide +kernel)

/-- n = 377447 (mod 8388608): B = 434819026 (mod 9663676416), clock 30, endpoint 52296185 + 1162261467 z. -/
def route1452 : Chain :=
  ⟨⟨434819026, 9663676416⟩, 30, [], 30⟩

theorem line1452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 434819026 9663676416 :=
  path (face J) hinv route1452 (by decide +kernel)

/-- n = 377496 (mod 8388608): B = 434875474 (mod 9663676416), clock 30, endpoint 17434325 + 387420489 z. -/
def route1453 : Chain :=
  ⟨⟨434875474, 9663676416⟩, 30, [], 30⟩

theorem line1453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 434875474 9663676416 :=
  path (face J) hinv route1453 (by decide +kernel)

/-- n = 377541 (mod 8388608): B = 434927314 (mod 9663676416), clock 30, endpoint 156927638 + 3486784401 z. -/
def route1454 : Chain :=
  ⟨⟨434927314, 9663676416⟩, 30, [], 30⟩

theorem line1454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 434927314 9663676416 :=
  path (face J) hinv route1454 (by decide +kernel)

/-- n = 377643 (mod 8388608): B = 435044818 (mod 9663676416), clock 30, endpoint 5813705 + 129140163 z. -/
def route1455 : Chain :=
  ⟨⟨435044818, 9663676416⟩, 30, [], 30⟩

theorem line1455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 435044818 9663676416 :=
  path (face J) hinv route1455 (by decide +kernel)

/-- n = 377733 (mod 8388608): B = 435148498 (mod 9663676416), clock 30, endpoint 5815091 + 129140163 z. -/
def route1456 : Chain :=
  ⟨⟨435148498, 9663676416⟩, 30, [], 30⟩

theorem line1456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 435148498 9663676416 :=
  path (face J) hinv route1456 (by decide +kernel)

/-- n = 377904 (mod 8388608): B = 435345490 (mod 9663676416), clock 30, endpoint 17453171 + 387420489 z. -/
def route1457 : Chain :=
  ⟨⟨435345490, 9663676416⟩, 30, [], 30⟩

theorem line1457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 435345490 9663676416 :=
  path (face J) hinv route1457 (by decide +kernel)

/-- n = 378838 (mod 8388608): B = 436421458 (mod 9663676416), clock 30, endpoint 472400201 + 10460353203 z. -/
def route1458 : Chain :=
  ⟨⟨436421458, 9663676416⟩, 30, [], 30⟩

theorem line1458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 436421458 9663676416 :=
  path (face J) hinv route1458 (by decide +kernel)

/-- n = 378987 (mod 8388608): B = 436593106 (mod 9663676416), clock 30, endpoint 5834396 + 129140163 z. -/
def route1459 : Chain :=
  ⟨⟨436593106, 9663676416⟩, 30, [], 30⟩

theorem line1459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 436593106 9663676416 :=
  path (face J) hinv route1459 (by decide +kernel)

/-- n = 379023 (mod 8388608): B = 436634578 (mod 9663676416), clock 30, endpoint 17504849 + 387420489 z. -/
def route1460 : Chain :=
  ⟨⟨436634578, 9663676416⟩, 30, [], 30⟩

theorem line1460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 436634578 9663676416 :=
  path (face J) hinv route1460 (by decide +kernel)

/-- n = 379671 (mod 8388608): B = 437381074 (mod 9663676416), clock 30, endpoint 5844926 + 129140163 z. -/
def route1461 : Chain :=
  ⟨⟨437381074, 9663676416⟩, 30, [], 30⟩

theorem line1461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 437381074 9663676416 :=
  path (face J) hinv route1461 (by decide +kernel)

/-- n = 380159 (mod 8388608): B = 437943250 (mod 9663676416), clock 30, endpoint 158015816 + 3486784401 z. -/
def route1462 : Chain :=
  ⟨⟨437943250, 9663676416⟩, 30, [], 30⟩

theorem line1462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 437943250 9663676416 :=
  path (face J) hinv route1462 (by decide +kernel)

/-- n = 380249 (mod 8388608): B = 438046930 (mod 9663676416), clock 30, endpoint 52684409 + 1162261467 z. -/
def route1463 : Chain :=
  ⟨⟨438046930, 9663676416⟩, 30, [], 30⟩

theorem line1463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 438046930 9663676416 :=
  path (face J) hinv route1463 (by decide +kernel)

/-- n = 380353 (mod 8388608): B = 438166738 (mod 9663676416), clock 30, endpoint 52698818 + 1162261467 z. -/
def route1464 : Chain :=
  ⟨⟨438166738, 9663676416⟩, 30, [], 30⟩

theorem line1464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 438166738 9663676416 :=
  path (face J) hinv route1464 (by decide +kernel)

/-- n = 380455 (mod 8388608): B = 438284242 (mod 9663676416), clock 30, endpoint 5856995 + 129140163 z. -/
def route1465 : Chain :=
  ⟨⟨438284242, 9663676416⟩, 30, [], 30⟩

theorem line1465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 438284242 9663676416 :=
  path (face J) hinv route1465 (by decide +kernel)

/-- n = 380856 (mod 8388608): B = 438746194 (mod 9663676416), clock 30, endpoint 158305529 + 3486784401 z. -/
def route1466 : Chain :=
  ⟨⟨438746194, 9663676416⟩, 30, [], 30⟩

theorem line1466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 438746194 9663676416 :=
  path (face J) hinv route1466 (by decide +kernel)

/-- n = 381063 (mod 8388608): B = 438984658 (mod 9663676416), clock 30, endpoint 5866355 + 129140163 z. -/
def route1467 : Chain :=
  ⟨⟨438984658, 9663676416⟩, 30, [], 30⟩

theorem line1467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 438984658 9663676416 :=
  path (face J) hinv route1467 (by decide +kernel)

/-- n = 381494 (mod 8388608): B = 439481170 (mod 9663676416), clock 30, endpoint 17618969 + 387420489 z. -/
def route1468 : Chain :=
  ⟨⟨439481170, 9663676416⟩, 30, [], 30⟩

theorem line1468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 439481170 9663676416 :=
  path (face J) hinv route1468 (by decide +kernel)

/-- n = 381535 (mod 8388608): B = 439528402 (mod 9663676416), clock 30, endpoint 158587760 + 3486784401 z. -/
def route1469 : Chain :=
  ⟨⟨439528402, 9663676416⟩, 30, [], 30⟩

theorem line1469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 439528402 9663676416 :=
  path (face J) hinv route1469 (by decide +kernel)

/-- n = 381760 (mod 8388608): B = 439787602 (mod 9663676416), clock 30, endpoint 17631254 + 387420489 z. -/
def route1470 : Chain :=
  ⟨⟨439787602, 9663676416⟩, 30, [], 30⟩

theorem line1470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 439787602 9663676416 :=
  path (face J) hinv route1470 (by decide +kernel)

/-- n = 381798 (mod 8388608): B = 439831378 (mod 9663676416), clock 30, endpoint 17633009 + 387420489 z. -/
def route1471 : Chain :=
  ⟨⟨439831378, 9663676416⟩, 30, [], 30⟩

theorem line1471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 439831378 9663676416 :=
  path (face J) hinv route1471 (by decide +kernel)

/-- n = 382068 (mod 8388608): B = 440142418 (mod 9663676416), clock 30, endpoint 52936436 + 1162261467 z. -/
def route1472 : Chain :=
  ⟨⟨440142418, 9663676416⟩, 30, [], 30⟩

theorem line1472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 440142418 9663676416 :=
  path (face J) hinv route1472 (by decide +kernel)

/-- n = 382165 (mod 8388608): B = 440254162 (mod 9663676416), clock 30, endpoint 5883320 + 129140163 z. -/
def route1473 : Chain :=
  ⟨⟨440254162, 9663676416⟩, 30, [], 30⟩

theorem line1473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 440254162 9663676416 :=
  path (face J) hinv route1473 (by decide +kernel)

/-- n = 382178 (mod 8388608): B = 440269138 (mod 9663676416), clock 30, endpoint 17650559 + 387420489 z. -/
def route1474 : Chain :=
  ⟨⟨440269138, 9663676416⟩, 30, [], 30⟩

theorem line1474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 440269138 9663676416 :=
  path (face J) hinv route1474 (by decide +kernel)

/-- n = 382366 (mod 8388608): B = 440485714 (mod 9663676416), clock 30, endpoint 158933171 + 3486784401 z. -/
def route1475 : Chain :=
  ⟨⟨440485714, 9663676416⟩, 30, [], 30⟩

theorem line1475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 440485714 9663676416 :=
  path (face J) hinv route1475 (by decide +kernel)

/-- n = 382626 (mod 8388608): B = 440785234 (mod 9663676416), clock 30, endpoint 17671250 + 387420489 z. -/
def route1476 : Chain :=
  ⟨⟨440785234, 9663676416⟩, 30, [], 30⟩

theorem line1476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 440785234 9663676416 :=
  path (face J) hinv route1476 (by decide +kernel)

/-- n = 382900 (mod 8388608): B = 441100882 (mod 9663676416), clock 30, endpoint 17683904 + 387420489 z. -/
def route1477 : Chain :=
  ⟨⟨441100882, 9663676416⟩, 30, [], 30⟩

theorem line1477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 441100882 9663676416 :=
  path (face J) hinv route1477 (by decide +kernel)

/-- n = 383041 (mod 8388608): B = 441263314 (mod 9663676416), clock 30, endpoint 53071247 + 1162261467 z. -/
def route1478 : Chain :=
  ⟨⟨441263314, 9663676416⟩, 30, [], 30⟩

theorem line1478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 441263314 9663676416 :=
  path (face J) hinv route1478 (by decide +kernel)

/-- n = 383094 (mod 8388608): B = 441324370 (mod 9663676416), clock 30, endpoint 53078591 + 1162261467 z. -/
def route1479 : Chain :=
  ⟨⟨441324370, 9663676416⟩, 30, [], 30⟩

theorem line1479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 441324370 9663676416 :=
  path (face J) hinv route1479 (by decide +kernel)

/-- n = 383155 (mod 8388608): B = 441394642 (mod 9663676416), clock 30, endpoint 53087042 + 1162261467 z. -/
def route1480 : Chain :=
  ⟨⟨441394642, 9663676416⟩, 30, [], 30⟩

theorem line1480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 441394642 9663676416 :=
  path (face J) hinv route1480 (by decide +kernel)

/-- n = 383345 (mod 8388608): B = 441613522 (mod 9663676416), clock 30, endpoint 53113367 + 1162261467 z. -/
def route1481 : Chain :=
  ⟨⟨441613522, 9663676416⟩, 30, [], 30⟩

theorem line1481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 441613522 9663676416 :=
  path (face J) hinv route1481 (by decide +kernel)

/-- n = 383736 (mod 8388608): B = 442063954 (mod 9663676416), clock 30, endpoint 17722514 + 387420489 z. -/
def route1482 : Chain :=
  ⟨⟨442063954, 9663676416⟩, 30, [], 30⟩

theorem line1482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 442063954 9663676416 :=
  path (face J) hinv route1482 (by decide +kernel)

/-- n = 383774 (mod 8388608): B = 442107730 (mod 9663676416), clock 30, endpoint 17724269 + 387420489 z. -/
def route1483 : Chain :=
  ⟨⟨442107730, 9663676416⟩, 30, [], 30⟩

theorem line1483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 442107730 9663676416 :=
  path (face J) hinv route1483 (by decide +kernel)

/-- n = 384002 (mod 8388608): B = 442370386 (mod 9663676416), clock 30, endpoint 17734799 + 387420489 z. -/
def route1484 : Chain :=
  ⟨⟨442370386, 9663676416⟩, 30, [], 30⟩

theorem line1484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 442370386 9663676416 :=
  path (face J) hinv route1484 (by decide +kernel)

/-- n = 384382 (mod 8388608): B = 442808146 (mod 9663676416), clock 30, endpoint 17752349 + 387420489 z. -/
def route1485 : Chain :=
  ⟨⟨442808146, 9663676416⟩, 30, [], 30⟩

theorem line1485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 442808146 9663676416 :=
  path (face J) hinv route1485 (by decide +kernel)

/-- n = 384495 (mod 8388608): B = 442938322 (mod 9663676416), clock 30, endpoint 17757569 + 387420489 z. -/
def route1486 : Chain :=
  ⟨⟨442938322, 9663676416⟩, 30, [], 30⟩

theorem line1486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 442938322 9663676416 :=
  path (face J) hinv route1486 (by decide +kernel)

/-- n = 384519 (mod 8388608): B = 442965970 (mod 9663676416), clock 30, endpoint 17758676 + 387420489 z. -/
def route1487 : Chain :=
  ⟨⟨442965970, 9663676416⟩, 30, [], 30⟩

theorem line1487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 442965970 9663676416 :=
  path (face J) hinv route1487 (by decide +kernel)

/-- n = 385268 (mod 8388608): B = 443828818 (mod 9663676416), clock 30, endpoint 53379803 + 1162261467 z. -/
def route1488 : Chain :=
  ⟨⟨443828818, 9663676416⟩, 30, [], 30⟩

theorem line1488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 443828818 9663676416 :=
  path (face J) hinv route1488 (by decide +kernel)

/-- n = 385336 (mod 8388608): B = 443907154 (mod 9663676416), clock 30, endpoint 53389226 + 1162261467 z. -/
def route1489 : Chain :=
  ⟨⟨443907154, 9663676416⟩, 30, [], 30⟩

theorem line1489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 443907154 9663676416 :=
  path (face J) hinv route1489 (by decide +kernel)

/-- n = 385714 (mod 8388608): B = 444342610 (mod 9663676416), clock 30, endpoint 53441597 + 1162261467 z. -/
def route1490 : Chain :=
  ⟨⟨444342610, 9663676416⟩, 30, [], 30⟩

theorem line1490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 444342610 9663676416 :=
  path (face J) hinv route1490 (by decide +kernel)

/-- n = 385912 (mod 8388608): B = 444570706 (mod 9663676416), clock 30, endpoint 1980335 + 43046721 z. -/
def route1491 : Chain :=
  ⟨⟨444570706, 9663676416⟩, 30, [], 30⟩

theorem line1491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 444570706 9663676416 :=
  path (face J) hinv route1491 (by decide +kernel)

/-- n = 386298 (mod 8388608): B = 445015378 (mod 9663676416), clock 30, endpoint 160567535 + 3486784401 z. -/
def route1492 : Chain :=
  ⟨⟨445015378, 9663676416⟩, 30, [], 30⟩

theorem line1492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 445015378 9663676416 :=
  path (face J) hinv route1492 (by decide +kernel)

/-- n = 386398 (mod 8388608): B = 445130578 (mod 9663676416), clock 30, endpoint 53536367 + 1162261467 z. -/
def route1493 : Chain :=
  ⟨⟨445130578, 9663676416⟩, 30, [], 30⟩

theorem line1493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 445130578 9663676416 :=
  path (face J) hinv route1493 (by decide +kernel)

/-- n = 386456 (mod 8388608): B = 445197394 (mod 9663676416), clock 30, endpoint 160633208 + 3486784401 z. -/
def route1494 : Chain :=
  ⟨⟨445197394, 9663676416⟩, 30, [], 30⟩

theorem line1494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 445197394 9663676416 :=
  path (face J) hinv route1494 (by decide +kernel)

/-- n = 387058 (mod 8388608): B = 445890898 (mod 9663676416), clock 30, endpoint 160883435 + 3486784401 z. -/
def route1495 : Chain :=
  ⟨⟨445890898, 9663676416⟩, 30, [], 30⟩

theorem line1495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 445890898 9663676416 :=
  path (face J) hinv route1495 (by decide +kernel)

/-- n = 387110 (mod 8388608): B = 445950802 (mod 9663676416), clock 30, endpoint 17878340 + 387420489 z. -/
def route1496 : Chain :=
  ⟨⟨445950802, 9663676416⟩, 30, [], 30⟩

theorem line1496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 445950802 9663676416 :=
  path (face J) hinv route1496 (by decide +kernel)

/-- n = 387162 (mod 8388608): B = 446010706 (mod 9663676416), clock 30, endpoint 160926662 + 3486784401 z. -/
def route1497 : Chain :=
  ⟨⟨446010706, 9663676416⟩, 30, [], 30⟩

theorem line1497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 446010706 9663676416 :=
  path (face J) hinv route1497 (by decide +kernel)

/-- n = 387273 (mod 8388608): B = 446138578 (mod 9663676416), clock 30, endpoint 1987319 + 43046721 z. -/
def route1498 : Chain :=
  ⟨⟨446138578, 9663676416⟩, 30, [], 30⟩

theorem line1498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 446138578 9663676416 :=
  path (face J) hinv route1498 (by decide +kernel)

/-- n = 387542 (mod 8388608): B = 446448466 (mod 9663676416), clock 30, endpoint 161084612 + 3486784401 z. -/
def route1499 : Chain :=
  ⟨⟨446448466, 9663676416⟩, 30, [], 30⟩

theorem line1499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 446448466 9663676416 :=
  path (face J) hinv route1499 (by decide +kernel)

/-- n = 387602 (mod 8388608): B = 446517586 (mod 9663676416), clock 30, endpoint 161109551 + 3486784401 z. -/
def route1500 : Chain :=
  ⟨⟨446517586, 9663676416⟩, 30, [], 30⟩

theorem line1500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 446517586 9663676416 :=
  path (face J) hinv route1500 (by decide +kernel)

/-- n = 388466 (mod 8388608): B = 447512914 (mod 9663676416), clock 30, endpoint 5980322 + 129140163 z. -/
def route1501 : Chain :=
  ⟨⟨447512914, 9663676416⟩, 30, [], 30⟩

theorem line1501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 447512914 9663676416 :=
  path (face J) hinv route1501 (by decide +kernel)

/-- n = 388987 (mod 8388608): B = 448113106 (mod 9663676416), clock 30, endpoint 665372 + 14348907 z. -/
def route1502 : Chain :=
  ⟨⟨448113106, 9663676416⟩, 30, [], 30⟩

theorem line1502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 448113106 9663676416 :=
  path (face J) hinv route1502 (by decide +kernel)

/-- n = 389262 (mod 8388608): B = 448429906 (mod 9663676416), clock 30, endpoint 161799545 + 3486784401 z. -/
def route1503 : Chain :=
  ⟨⟨448429906, 9663676416⟩, 30, [], 30⟩

theorem line1503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 448429906 9663676416 :=
  path (face J) hinv route1503 (by decide +kernel)

/-- n = 389459 (mod 8388608): B = 448656850 (mod 9663676416), clock 30, endpoint 17986826 + 387420489 z. -/
def route1504 : Chain :=
  ⟨⟨448656850, 9663676416⟩, 30, [], 30⟩

theorem line1504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 448656850 9663676416 :=
  path (face J) hinv route1504 (by decide +kernel)

/-- n = 389511 (mod 8388608): B = 448716754 (mod 9663676416), clock 30, endpoint 17989229 + 387420489 z. -/
def route1505 : Chain :=
  ⟨⟨448716754, 9663676416⟩, 30, [], 30⟩

theorem line1505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 448716754 9663676416 :=
  path (face J) hinv route1505 (by decide +kernel)

/-- n = 389603 (mod 8388608): B = 448822738 (mod 9663676416), clock 30, endpoint 5997827 + 129140163 z. -/
def route1506 : Chain :=
  ⟨⟨448822738, 9663676416⟩, 30, [], 30⟩

theorem line1506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 448822738 9663676416 :=
  path (face J) hinv route1506 (by decide +kernel)

/-- n = 389931 (mod 8388608): B = 449200594 (mod 9663676416), clock 30, endpoint 162077618 + 3486784401 z. -/
def route1507 : Chain :=
  ⟨⟨449200594, 9663676416⟩, 30, [], 30⟩

theorem line1507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 449200594 9663676416 :=
  path (face J) hinv route1507 (by decide +kernel)

/-- n = 390482 (mod 8388608): B = 449835346 (mod 9663676416), clock 30, endpoint 54102215 + 1162261467 z. -/
def route1508 : Chain :=
  ⟨⟨449835346, 9663676416⟩, 30, [], 30⟩

theorem line1508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 449835346 9663676416 :=
  path (face J) hinv route1508 (by decide +kernel)

/-- n = 390611 (mod 8388608): B = 449983954 (mod 9663676416), clock 30, endpoint 54120089 + 1162261467 z. -/
def route1509 : Chain :=
  ⟨⟨449983954, 9663676416⟩, 30, [], 30⟩

theorem line1509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 449983954 9663676416 :=
  path (face J) hinv route1509 (by decide +kernel)

/-- n = 390710 (mod 8388608): B = 450098002 (mod 9663676416), clock 30, endpoint 54133805 + 1162261467 z. -/
def route1510 : Chain :=
  ⟨⟨450098002, 9663676416⟩, 30, [], 30⟩

theorem line1510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 450098002 9663676416 :=
  path (face J) hinv route1510 (by decide +kernel)

/-- n = 390976 (mod 8388608): B = 450404434 (mod 9663676416), clock 30, endpoint 54170660 + 1162261467 z. -/
def route1511 : Chain :=
  ⟨⟨450404434, 9663676416⟩, 30, [], 30⟩

theorem line1511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 450404434 9663676416 :=
  path (face J) hinv route1511 (by decide +kernel)

/-- n = 390981 (mod 8388608): B = 450410194 (mod 9663676416), clock 30, endpoint 668783 + 14348907 z. -/
def route1512 : Chain :=
  ⟨⟨450410194, 9663676416⟩, 30, [], 30⟩

theorem line1512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 450410194 9663676416 :=
  path (face J) hinv route1512 (by decide +kernel)

/-- n = 391409 (mod 8388608): B = 450903250 (mod 9663676416), clock 30, endpoint 54230654 + 1162261467 z. -/
def route1513 : Chain :=
  ⟨⟨450903250, 9663676416⟩, 30, [], 30⟩

theorem line1513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 450903250 9663676416 :=
  path (face J) hinv route1513 (by decide +kernel)

/-- n = 391519 (mod 8388608): B = 451029970 (mod 9663676416), clock 30, endpoint 18081965 + 387420489 z. -/
def route1514 : Chain :=
  ⟨⟨451029970, 9663676416⟩, 30, [], 30⟩

theorem line1514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 451029970 9663676416 :=
  path (face J) hinv route1514 (by decide +kernel)

/-- n = 391544 (mod 8388608): B = 451058770 (mod 9663676416), clock 30, endpoint 6027707 + 129140163 z. -/
def route1515 : Chain :=
  ⟨⟨451058770, 9663676416⟩, 30, [], 30⟩

theorem line1515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 451058770 9663676416 :=
  path (face J) hinv route1515 (by decide +kernel)

/-- n = 391742 (mod 8388608): B = 451286866 (mod 9663676416), clock 30, endpoint 6030755 + 129140163 z. -/
def route1516 : Chain :=
  ⟨⟨451286866, 9663676416⟩, 30, [], 30⟩

theorem line1516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 451286866 9663676416 :=
  path (face J) hinv route1516 (by decide +kernel)

/-- n = 392601 (mod 8388608): B = 452276434 (mod 9663676416), clock 30, endpoint 6043979 + 129140163 z. -/
def route1517 : Chain :=
  ⟨⟨452276434, 9663676416⟩, 30, [], 30⟩

theorem line1517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 452276434 9663676416 :=
  path (face J) hinv route1517 (by decide +kernel)

/-- n = 392606 (mod 8388608): B = 452282194 (mod 9663676416), clock 30, endpoint 18132167 + 387420489 z. -/
def route1518 : Chain :=
  ⟨⟨452282194, 9663676416⟩, 30, [], 30⟩

theorem line1518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 452282194 9663676416 :=
  path (face J) hinv route1518 (by decide +kernel)

/-- n = 392753 (mod 8388608): B = 452451538 (mod 9663676416), clock 30, endpoint 6046319 + 129140163 z. -/
def route1519 : Chain :=
  ⟨⟨452451538, 9663676416⟩, 30, [], 30⟩

theorem line1519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 452451538 9663676416 :=
  path (face J) hinv route1519 (by decide +kernel)

/-- n = 393393 (mod 8388608): B = 453188818 (mod 9663676416), clock 30, endpoint 54505541 + 1162261467 z. -/
def route1520 : Chain :=
  ⟨⟨453188818, 9663676416⟩, 30, [], 30⟩

theorem line1520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 453188818 9663676416 :=
  path (face J) hinv route1520 (by decide +kernel)

/-- n = 393475 (mod 8388608): B = 453283282 (mod 9663676416), clock 30, endpoint 6057434 + 129140163 z. -/
def route1521 : Chain :=
  ⟨⟨453283282, 9663676416⟩, 30, [], 30⟩

theorem line1521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 453283282 9663676416 :=
  path (face J) hinv route1521 (by decide +kernel)

/-- n = 393551 (mod 8388608): B = 453370834 (mod 9663676416), clock 30, endpoint 6058604 + 129140163 z. -/
def route1522 : Chain :=
  ⟨⟨453370834, 9663676416⟩, 30, [], 30⟩

theorem line1522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 453370834 9663676416 :=
  path (face J) hinv route1522 (by decide +kernel)

/-- n = 393993 (mod 8388608): B = 453880018 (mod 9663676416), clock 30, endpoint 54588674 + 1162261467 z. -/
def route1523 : Chain :=
  ⟨⟨453880018, 9663676416⟩, 30, [], 30⟩

theorem line1523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 453880018 9663676416 :=
  path (face J) hinv route1523 (by decide +kernel)

/-- n = 395152 (mod 8388608): B = 455215186 (mod 9663676416), clock 30, endpoint 18249752 + 387420489 z. -/
def route1524 : Chain :=
  ⟨⟨455215186, 9663676416⟩, 30, [], 30⟩

theorem line1524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 455215186 9663676416 :=
  path (face J) hinv route1524 (by decide +kernel)

/-- n = 395503 (mod 8388608): B = 455619538 (mod 9663676416), clock 30, endpoint 6088655 + 129140163 z. -/
def route1525 : Chain :=
  ⟨⟨455619538, 9663676416⟩, 30, [], 30⟩

theorem line1525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 455619538 9663676416 :=
  path (face J) hinv route1525 (by decide +kernel)

/-- n = 395743 (mod 8388608): B = 455896018 (mod 9663676416), clock 30, endpoint 164493416 + 3486784401 z. -/
def route1526 : Chain :=
  ⟨⟨455896018, 9663676416⟩, 30, [], 30⟩

theorem line1526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 455896018 9663676416 :=
  path (face J) hinv route1526 (by decide +kernel)

/-- n = 395834 (mod 8388608): B = 456000850 (mod 9663676416), clock 30, endpoint 164531240 + 3486784401 z. -/
def route1527 : Chain :=
  ⟨⟨456000850, 9663676416⟩, 30, [], 30⟩

theorem line1527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 456000850 9663676416 :=
  path (face J) hinv route1527 (by decide +kernel)

/-- n = 395845 (mod 8388608): B = 456013522 (mod 9663676416), clock 30, endpoint 6093920 + 129140163 z. -/
def route1528 : Chain :=
  ⟨⟨456013522, 9663676416⟩, 30, [], 30⟩

theorem line1528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 456013522 9663676416 :=
  path (face J) hinv route1528 (by decide +kernel)

/-- n = 395859 (mod 8388608): B = 456029650 (mod 9663676416), clock 30, endpoint 6094136 + 129140163 z. -/
def route1529 : Chain :=
  ⟨⟨456029650, 9663676416⟩, 30, [], 30⟩

theorem line1529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 456029650 9663676416 :=
  path (face J) hinv route1529 (by decide +kernel)

/-- n = 396406 (mod 8388608): B = 456659794 (mod 9663676416), clock 30, endpoint 18307667 + 387420489 z. -/
def route1530 : Chain :=
  ⟨⟨456659794, 9663676416⟩, 30, [], 30⟩

theorem line1530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 456659794 9663676416 :=
  path (face J) hinv route1530 (by decide +kernel)

/-- n = 396674 (mod 8388608): B = 456968530 (mod 9663676416), clock 30, endpoint 54960131 + 1162261467 z. -/
def route1531 : Chain :=
  ⟨⟨456968530, 9663676416⟩, 30, [], 30⟩

theorem line1531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 456968530 9663676416 :=
  path (face J) hinv route1531 (by decide +kernel)

/-- n = 397326 (mod 8388608): B = 457719634 (mod 9663676416), clock 30, endpoint 18350156 + 387420489 z. -/
def route1532 : Chain :=
  ⟨⟨457719634, 9663676416⟩, 30, [], 30⟩

theorem line1532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 457719634 9663676416 :=
  path (face J) hinv route1532 (by decide +kernel)

/-- n = 397591 (mod 8388608): B = 458024914 (mod 9663676416), clock 30, endpoint 18362396 + 387420489 z. -/
def route1533 : Chain :=
  ⟨⟨458024914, 9663676416⟩, 30, [], 30⟩

theorem line1533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 458024914 9663676416 :=
  path (face J) hinv route1533 (by decide +kernel)

/-- n = 397608 (mod 8388608): B = 458044498 (mod 9663676416), clock 30, endpoint 55089539 + 1162261467 z. -/
def route1534 : Chain :=
  ⟨⟨458044498, 9663676416⟩, 30, [], 30⟩

theorem line1534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 458044498 9663676416 :=
  path (face J) hinv route1534 (by decide +kernel)

/-- n = 397807 (mod 8388608): B = 458273746 (mod 9663676416), clock 30, endpoint 6124124 + 129140163 z. -/
def route1535 : Chain :=
  ⟨⟨458273746, 9663676416⟩, 30, [], 30⟩

theorem line1535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 458273746 9663676416 :=
  path (face J) hinv route1535 (by decide +kernel)

/-- n = 397970 (mod 8388608): B = 458461522 (mod 9663676416), clock 30, endpoint 165419084 + 3486784401 z. -/
def route1536 : Chain :=
  ⟨⟨458461522, 9663676416⟩, 30, [], 30⟩

theorem line1536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 458461522 9663676416 :=
  path (face J) hinv route1536 (by decide +kernel)

/-- n = 397976 (mod 8388608): B = 458468434 (mod 9663676416), clock 30, endpoint 55140527 + 1162261467 z. -/
def route1537 : Chain :=
  ⟨⟨458468434, 9663676416⟩, 30, [], 30⟩

theorem line1537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 458468434 9663676416 :=
  path (face J) hinv route1537 (by decide +kernel)

/-- n = 398222 (mod 8388608): B = 458751826 (mod 9663676416), clock 30, endpoint 55174610 + 1162261467 z. -/
def route1538 : Chain :=
  ⟨⟨458751826, 9663676416⟩, 30, [], 30⟩

theorem line1538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 458751826 9663676416 :=
  path (face J) hinv route1538 (by decide +kernel)

/-- n = 398275 (mod 8388608): B = 458812882 (mod 9663676416), clock 30, endpoint 18393986 + 387420489 z. -/
def route1539 : Chain :=
  ⟨⟨458812882, 9663676416⟩, 30, [], 30⟩

theorem line1539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 458812882 9663676416 :=
  path (face J) hinv route1539 (by decide +kernel)

/-- n = 398911 (mod 8388608): B = 459545554 (mod 9663676416), clock 30, endpoint 55270073 + 1162261467 z. -/
def route1540 : Chain :=
  ⟨⟨459545554, 9663676416⟩, 30, [], 30⟩

theorem line1540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 459545554 9663676416 :=
  path (face J) hinv route1540 (by decide +kernel)

/-- n = 399112 (mod 8388608): B = 459777106 (mod 9663676416), clock 30, endpoint 18432641 + 387420489 z. -/
def route1541 : Chain :=
  ⟨⟨459777106, 9663676416⟩, 30, [], 30⟩

theorem line1541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 459777106 9663676416 :=
  path (face J) hinv route1541 (by decide +kernel)

/-- n = 399302 (mod 8388608): B = 459995986 (mod 9663676416), clock 30, endpoint 18441416 + 387420489 z. -/
def route1542 : Chain :=
  ⟨⟨459995986, 9663676416⟩, 30, [], 30⟩

theorem line1542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 459995986 9663676416 :=
  path (face J) hinv route1542 (by decide +kernel)

/-- n = 399789 (mod 8388608): B = 460557010 (mod 9663676416), clock 30, endpoint 683849 + 14348907 z. -/
def route1543 : Chain :=
  ⟨⟨460557010, 9663676416⟩, 30, [], 30⟩

theorem line1543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 460557010 9663676416 :=
  path (face J) hinv route1543 (by decide +kernel)

/-- n = 399857 (mod 8388608): B = 460635346 (mod 9663676416), clock 30, endpoint 18467048 + 387420489 z. -/
def route1544 : Chain :=
  ⟨⟨460635346, 9663676416⟩, 30, [], 30⟩

theorem line1544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 460635346 9663676416 :=
  path (face J) hinv route1544 (by decide +kernel)

/-- n = 399910 (mod 8388608): B = 460696402 (mod 9663676416), clock 30, endpoint 18469496 + 387420489 z. -/
def route1545 : Chain :=
  ⟨⟨460696402, 9663676416⟩, 30, [], 30⟩

theorem line1545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 460696402 9663676416 :=
  path (face J) hinv route1545 (by decide +kernel)

/-- n = 399973 (mod 8388608): B = 460768978 (mod 9663676416), clock 30, endpoint 6157469 + 129140163 z. -/
def route1546 : Chain :=
  ⟨⟨460768978, 9663676416⟩, 30, [], 30⟩

theorem line1546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 460768978 9663676416 :=
  path (face J) hinv route1546 (by decide +kernel)

/-- n = 400127 (mod 8388608): B = 460946386 (mod 9663676416), clock 30, endpoint 55438553 + 1162261467 z. -/
def route1547 : Chain :=
  ⟨⟨460946386, 9663676416⟩, 30, [], 30⟩

theorem line1547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 460946386 9663676416 :=
  path (face J) hinv route1547 (by decide +kernel)

/-- n = 400263 (mod 8388608): B = 461103058 (mod 9663676416), clock 30, endpoint 55457399 + 1162261467 z. -/
def route1548 : Chain :=
  ⟨⟨461103058, 9663676416⟩, 30, [], 30⟩

theorem line1548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 461103058 9663676416 :=
  path (face J) hinv route1548 (by decide +kernel)

/-- n = 400351 (mod 8388608): B = 461204434 (mod 9663676416), clock 30, endpoint 18489863 + 387420489 z. -/
def route1549 : Chain :=
  ⟨⟨461204434, 9663676416⟩, 30, [], 30⟩

theorem line1549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 461204434 9663676416 :=
  path (face J) hinv route1549 (by decide +kernel)

/-- n = 400536 (mod 8388608): B = 461417554 (mod 9663676416), clock 30, endpoint 6166136 + 129140163 z. -/
def route1550 : Chain :=
  ⟨⟨461417554, 9663676416⟩, 30, [], 30⟩

theorem line1550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 461417554 9663676416 :=
  path (face J) hinv route1550 (by decide +kernel)

/-- n = 400807 (mod 8388608): B = 461729746 (mod 9663676416), clock 30, endpoint 18510923 + 387420489 z. -/
def route1551 : Chain :=
  ⟨⟨461729746, 9663676416⟩, 30, [], 30⟩

theorem line1551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 461729746 9663676416 :=
  path (face J) hinv route1551 (by decide +kernel)

/-- n = 401030 (mod 8388608): B = 461986642 (mod 9663676416), clock 30, endpoint 6173741 + 129140163 z. -/
def route1552 : Chain :=
  ⟨⟨461986642, 9663676416⟩, 30, [], 30⟩

theorem line1552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 461986642 9663676416 :=
  path (face J) hinv route1552 (by decide +kernel)

/-- n = 401366 (mod 8388608): B = 462373714 (mod 9663676416), clock 30, endpoint 55610219 + 1162261467 z. -/
def route1553 : Chain :=
  ⟨⟨462373714, 9663676416⟩, 30, [], 30⟩

theorem line1553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 462373714 9663676416 :=
  path (face J) hinv route1553 (by decide +kernel)

/-- n = 401637 (mod 8388608): B = 462685906 (mod 9663676416), clock 30, endpoint 55647767 + 1162261467 z. -/
def route1554 : Chain :=
  ⟨⟨462685906, 9663676416⟩, 30, [], 30⟩

theorem line1554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 462685906 9663676416 :=
  path (face J) hinv route1554 (by decide +kernel)

/-- n = 402035 (mod 8388608): B = 463144402 (mod 9663676416), clock 30, endpoint 501326192 + 10460353203 z. -/
def route1555 : Chain :=
  ⟨⟨463144402, 9663676416⟩, 30, [], 30⟩

theorem line1555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 463144402 9663676416 :=
  path (face J) hinv route1555 (by decide +kernel)

/-- n = 402078 (mod 8388608): B = 463193938 (mod 9663676416), clock 30, endpoint 55708868 + 1162261467 z. -/
def route1556 : Chain :=
  ⟨⟨463193938, 9663676416⟩, 30, [], 30⟩

theorem line1556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 463193938 9663676416 :=
  path (face J) hinv route1556 (by decide +kernel)

/-- n = 402230 (mod 8388608): B = 463369042 (mod 9663676416), clock 30, endpoint 55729928 + 1162261467 z. -/
def route1557 : Chain :=
  ⟨⟨463369042, 9663676416⟩, 30, [], 30⟩

theorem line1557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 463369042 9663676416 :=
  path (face J) hinv route1557 (by decide +kernel)

/-- n = 402890 (mod 8388608): B = 464129362 (mod 9663676416), clock 30, endpoint 167464118 + 3486784401 z. -/
def route1558 : Chain :=
  ⟨⟨464129362, 9663676416⟩, 30, [], 30⟩

theorem line1558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 464129362 9663676416 :=
  path (face J) hinv route1558 (by decide +kernel)

/-- n = 403816 (mod 8388608): B = 465196114 (mod 9663676416), clock 30, endpoint 55949672 + 1162261467 z. -/
def route1559 : Chain :=
  ⟨⟨465196114, 9663676416⟩, 30, [], 30⟩

theorem line1559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 465196114 9663676416 :=
  path (face J) hinv route1559 (by decide +kernel)

/-- n = 404265 (mod 8388608): B = 465713362 (mod 9663676416), clock 30, endpoint 18670628 + 387420489 z. -/
def route1560 : Chain :=
  ⟨⟨465713362, 9663676416⟩, 30, [], 30⟩

theorem line1560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 465713362 9663676416 :=
  path (face J) hinv route1560 (by decide +kernel)

/-- n = 404593 (mod 8388608): B = 466091218 (mod 9663676416), clock 30, endpoint 56057327 + 1162261467 z. -/
def route1561 : Chain :=
  ⟨⟨466091218, 9663676416⟩, 30, [], 30⟩

theorem line1561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 466091218 9663676416 :=
  path (face J) hinv route1561 (by decide +kernel)

/-- n = 404958 (mod 8388608): B = 466511698 (mod 9663676416), clock 30, endpoint 6234212 + 129140163 z. -/
def route1562 : Chain :=
  ⟨⟨466511698, 9663676416⟩, 30, [], 30⟩

theorem line1562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 466511698 9663676416 :=
  path (face J) hinv route1562 (by decide +kernel)

/-- n = 404994 (mod 8388608): B = 466553170 (mod 9663676416), clock 30, endpoint 18704297 + 387420489 z. -/
def route1563 : Chain :=
  ⟨⟨466553170, 9663676416⟩, 30, [], 30⟩

theorem line1563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 466553170 9663676416 :=
  path (face J) hinv route1563 (by decide +kernel)

/-- n = 405300 (mod 8388608): B = 466905682 (mod 9663676416), clock 30, endpoint 6239477 + 129140163 z. -/
def route1564 : Chain :=
  ⟨⟨466905682, 9663676416⟩, 30, [], 30⟩

theorem line1564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 466905682 9663676416 :=
  path (face J) hinv route1564 (by decide +kernel)

/-- n = 405353 (mod 8388608): B = 466966738 (mod 9663676416), clock 30, endpoint 56162627 + 1162261467 z. -/
def route1565 : Chain :=
  ⟨⟨466966738, 9663676416⟩, 30, [], 30⟩

theorem line1565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 466966738 9663676416 :=
  path (face J) hinv route1565 (by decide +kernel)

/-- n = 405873 (mod 8388608): B = 467565778 (mod 9663676416), clock 30, endpoint 56234675 + 1162261467 z. -/
def route1566 : Chain :=
  ⟨⟨467565778, 9663676416⟩, 30, [], 30⟩

theorem line1566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 467565778 9663676416 :=
  path (face J) hinv route1566 (by decide +kernel)

/-- n = 405975 (mod 8388608): B = 467683282 (mod 9663676416), clock 30, endpoint 18749603 + 387420489 z. -/
def route1567 : Chain :=
  ⟨⟨467683282, 9663676416⟩, 30, [], 30⟩

theorem line1567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 467683282 9663676416 :=
  path (face J) hinv route1567 (by decide +kernel)

/-- n = 406162 (mod 8388608): B = 467898706 (mod 9663676416), clock 30, endpoint 56274716 + 1162261467 z. -/
def route1568 : Chain :=
  ⟨⟨467898706, 9663676416⟩, 30, [], 30⟩

theorem line1568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 467898706 9663676416 :=
  path (face J) hinv route1568 (by decide +kernel)

/-- n = 406200 (mod 8388608): B = 467942482 (mod 9663676416), clock 30, endpoint 56279981 + 1162261467 z. -/
def route1569 : Chain :=
  ⟨⟨467942482, 9663676416⟩, 30, [], 30⟩

theorem line1569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 467942482 9663676416 :=
  path (face J) hinv route1569 (by decide +kernel)

/-- n = 406314 (mod 8388608): B = 468073810 (mod 9663676416), clock 30, endpoint 56295776 + 1162261467 z. -/
def route1570 : Chain :=
  ⟨⟨468073810, 9663676416⟩, 30, [], 30⟩

theorem line1570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 468073810 9663676416 :=
  path (face J) hinv route1570 (by decide +kernel)

/-- n = 406443 (mod 8388608): B = 468222418 (mod 9663676416), clock 30, endpoint 56313650 + 1162261467 z. -/
def route1571 : Chain :=
  ⟨⟨468222418, 9663676416⟩, 30, [], 30⟩

theorem line1571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 468222418 9663676416 :=
  path (face J) hinv route1571 (by decide +kernel)

/-- n = 406694 (mod 8388608): B = 468511570 (mod 9663676416), clock 30, endpoint 56348426 + 1162261467 z. -/
def route1572 : Chain :=
  ⟨⟨468511570, 9663676416⟩, 30, [], 30⟩

theorem line1572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 468511570 9663676416 :=
  path (face J) hinv route1572 (by decide +kernel)

/-- n = 406733 (mod 8388608): B = 468556498 (mod 9663676416), clock 30, endpoint 18784610 + 387420489 z. -/
def route1573 : Chain :=
  ⟨⟨468556498, 9663676416⟩, 30, [], 30⟩

theorem line1573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 468556498 9663676416 :=
  path (face J) hinv route1573 (by decide +kernel)

/-- n = 407095 (mod 8388608): B = 468973522 (mod 9663676416), clock 30, endpoint 2089037 + 43046721 z. -/
def route1574 : Chain :=
  ⟨⟨468973522, 9663676416⟩, 30, [], 30⟩

theorem line1574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 468973522 9663676416 :=
  path (face J) hinv route1574 (by decide +kernel)

/-- n = 407109 (mod 8388608): B = 468989650 (mod 9663676416), clock 30, endpoint 2089109 + 43046721 z. -/
def route1575 : Chain :=
  ⟨⟨468989650, 9663676416⟩, 30, [], 30⟩

theorem line1575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 468989650 9663676416 :=
  path (face J) hinv route1575 (by decide +kernel)

/-- n = 407192 (mod 8388608): B = 469085266 (mod 9663676416), clock 30, endpoint 169252274 + 3486784401 z. -/
def route1576 : Chain :=
  ⟨⟨469085266, 9663676416⟩, 30, [], 30⟩

theorem line1576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 469085266 9663676416 :=
  path (face J) hinv route1576 (by decide +kernel)

/-- n = 407366 (mod 8388608): B = 469285714 (mod 9663676416), clock 30, endpoint 6271283 + 129140163 z. -/
def route1577 : Chain :=
  ⟨⟨469285714, 9663676416⟩, 30, [], 30⟩

theorem line1577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 469285714 9663676416 :=
  path (face J) hinv route1577 (by decide +kernel)

/-- n = 407416 (mod 8388608): B = 469343314 (mod 9663676416), clock 30, endpoint 56448461 + 1162261467 z. -/
def route1578 : Chain :=
  ⟨⟨469343314, 9663676416⟩, 30, [], 30⟩

theorem line1578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 469343314 9663676416 :=
  path (face J) hinv route1578 (by decide +kernel)

/-- n = 407606 (mod 8388608): B = 469562194 (mod 9663676416), clock 30, endpoint 56474786 + 1162261467 z. -/
def route1579 : Chain :=
  ⟨⟨469562194, 9663676416⟩, 30, [], 30⟩

theorem line1579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 469562194 9663676416 :=
  path (face J) hinv route1579 (by decide +kernel)

/-- n = 407655 (mod 8388608): B = 469618642 (mod 9663676416), clock 30, endpoint 18827192 + 387420489 z. -/
def route1580 : Chain :=
  ⟨⟨469618642, 9663676416⟩, 30, [], 30⟩

theorem line1580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 469618642 9663676416 :=
  path (face J) hinv route1580 (by decide +kernel)

/-- n = 407959 (mod 8388608): B = 469968850 (mod 9663676416), clock 30, endpoint 508713248 + 10460353203 z. -/
def route1581 : Chain :=
  ⟨⟨469968850, 9663676416⟩, 30, [], 30⟩

theorem line1581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 469968850 9663676416 :=
  path (face J) hinv route1581 (by decide +kernel)

/-- n = 408031 (mod 8388608): B = 470051794 (mod 9663676416), clock 30, endpoint 56533670 + 1162261467 z. -/
def route1582 : Chain :=
  ⟨⟨470051794, 9663676416⟩, 30, [], 30⟩

theorem line1582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 470051794 9663676416 :=
  path (face J) hinv route1582 (by decide +kernel)

/-- n = 408210 (mod 8388608): B = 470258002 (mod 9663676416), clock 30, endpoint 18852824 + 387420489 z. -/
def route1583 : Chain :=
  ⟨⟨470258002, 9663676416⟩, 30, [], 30⟩

theorem line1583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 470258002 9663676416 :=
  path (face J) hinv route1583 (by decide +kernel)

/-- n = 408361 (mod 8388608): B = 470431954 (mod 9663676416), clock 30, endpoint 56579393 + 1162261467 z. -/
def route1584 : Chain :=
  ⟨⟨470431954, 9663676416⟩, 30, [], 30⟩

theorem line1584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 470431954 9663676416 :=
  path (face J) hinv route1584 (by decide +kernel)

/-- n = 408456 (mod 8388608): B = 470541394 (mod 9663676416), clock 30, endpoint 169777664 + 3486784401 z. -/
def route1585 : Chain :=
  ⟨⟨470541394, 9663676416⟩, 30, [], 30⟩

theorem line1585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 470541394 9663676416 :=
  path (face J) hinv route1585 (by decide +kernel)

/-- n = 408585 (mod 8388608): B = 470690002 (mod 9663676416), clock 30, endpoint 6290048 + 129140163 z. -/
def route1586 : Chain :=
  ⟨⟨470690002, 9663676416⟩, 30, [], 30⟩

theorem line1586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 470690002 9663676416 :=
  path (face J) hinv route1586 (by decide +kernel)

/-- n = 408613 (mod 8388608): B = 470722258 (mod 9663676416), clock 30, endpoint 6290480 + 129140163 z. -/
def route1587 : Chain :=
  ⟨⟨470722258, 9663676416⟩, 30, [], 30⟩

theorem line1587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 470722258 9663676416 :=
  path (face J) hinv route1587 (by decide +kernel)

/-- n = 408670 (mod 8388608): B = 470787922 (mod 9663676416), clock 30, endpoint 56622206 + 1162261467 z. -/
def route1588 : Chain :=
  ⟨⟨470787922, 9663676416⟩, 30, [], 30⟩

theorem line1588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 470787922 9663676416 :=
  path (face J) hinv route1588 (by decide +kernel)

/-- n = 408703 (mod 8388608): B = 470825938 (mod 9663676416), clock 30, endpoint 56626778 + 1162261467 z. -/
def route1589 : Chain :=
  ⟨⟨470825938, 9663676416⟩, 30, [], 30⟩

theorem line1589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 470825938 9663676416 :=
  path (face J) hinv route1589 (by decide +kernel)

/-- n = 408775 (mod 8388608): B = 470908882 (mod 9663676416), clock 30, endpoint 6292973 + 129140163 z. -/
def route1590 : Chain :=
  ⟨⟨470908882, 9663676416⟩, 30, [], 30⟩

theorem line1590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 470908882 9663676416 :=
  path (face J) hinv route1590 (by decide +kernel)

/-- n = 409050 (mod 8388608): B = 471225682 (mod 9663676416), clock 30, endpoint 170024564 + 3486784401 z. -/
def route1591 : Chain :=
  ⟨⟨471225682, 9663676416⟩, 30, [], 30⟩

theorem line1591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 471225682 9663676416 :=
  path (face J) hinv route1591 (by decide +kernel)

/-- n = 409134 (mod 8388608): B = 471322450 (mod 9663676416), clock 30, endpoint 4591605953 + 94143178827 z. -/
def route1592 : Chain :=
  ⟨⟨471322450, 9663676416⟩, 30, [], 30⟩

theorem line1592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 471322450 9663676416 :=
  path (face J) hinv route1592 (by decide +kernel)

/-- n = 410279 (mod 8388608): B = 472641490 (mod 9663676416), clock 30, endpoint 56845136 + 1162261467 z. -/
def route1593 : Chain :=
  ⟨⟨472641490, 9663676416⟩, 30, [], 30⟩

theorem line1593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 472641490 9663676416 :=
  path (face J) hinv route1593 (by decide +kernel)

/-- n = 410545 (mod 8388608): B = 472947922 (mod 9663676416), clock 30, endpoint 56881991 + 1162261467 z. -/
def route1594 : Chain :=
  ⟨⟨472947922, 9663676416⟩, 30, [], 30⟩

theorem line1594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 472947922 9663676416 :=
  path (face J) hinv route1594 (by decide +kernel)

/-- n = 410979 (mod 8388608): B = 473447890 (mod 9663676416), clock 30, endpoint 6326903 + 129140163 z. -/
def route1595 : Chain :=
  ⟨⟨473447890, 9663676416⟩, 30, [], 30⟩

theorem line1595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 473447890 9663676416 :=
  path (face J) hinv route1595 (by decide +kernel)

/-- n = 411007 (mod 8388608): B = 473480146 (mod 9663676416), clock 30, endpoint 6327335 + 129140163 z. -/
def route1596 : Chain :=
  ⟨⟨473480146, 9663676416⟩, 30, [], 30⟩

theorem line1596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 473480146 9663676416 :=
  path (face J) hinv route1596 (by decide +kernel)

/-- n = 411163 (mod 8388608): B = 473659858 (mod 9663676416), clock 30, endpoint 56967617 + 1162261467 z. -/
def route1597 : Chain :=
  ⟨⟨473659858, 9663676416⟩, 30, [], 30⟩

theorem line1597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 473659858 9663676416 :=
  path (face J) hinv route1597 (by decide +kernel)

/-- n = 411587 (mod 8388608): B = 474148306 (mod 9663676416), clock 30, endpoint 6336263 + 129140163 z. -/
def route1598 : Chain :=
  ⟨⟨474148306, 9663676416⟩, 30, [], 30⟩

theorem line1598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 474148306 9663676416 :=
  path (face J) hinv route1598 (by decide +kernel)

/-- n = 411599 (mod 8388608): B = 474162130 (mod 9663676416), clock 30, endpoint 19009343 + 387420489 z. -/
def route1599 : Chain :=
  ⟨⟨474162130, 9663676416⟩, 30, [], 30⟩

theorem line1599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 474162130 9663676416 :=
  path (face J) hinv route1599 (by decide +kernel)

/-- n = 411713 (mod 8388608): B = 474293458 (mod 9663676416), clock 30, endpoint 57043820 + 1162261467 z. -/
def route1600 : Chain :=
  ⟨⟨474293458, 9663676416⟩, 30, [], 30⟩

theorem line1600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 474293458 9663676416 :=
  path (face J) hinv route1600 (by decide +kernel)

/-- n = 412271 (mod 8388608): B = 474936274 (mod 9663676416), clock 30, endpoint 6346793 + 129140163 z. -/
def route1601 : Chain :=
  ⟨⟨474936274, 9663676416⟩, 30, [], 30⟩

theorem line1601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 474936274 9663676416 :=
  path (face J) hinv route1601 (by decide +kernel)

/-- n = 412390 (mod 8388608): B = 475073362 (mod 9663676416), clock 30, endpoint 19045874 + 387420489 z. -/
def route1602 : Chain :=
  ⟨⟨475073362, 9663676416⟩, 30, [], 30⟩

theorem line1602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 475073362 9663676416 :=
  path (face J) hinv route1602 (by decide +kernel)

/-- n = 412490 (mod 8388608): B = 475188562 (mod 9663676416), clock 30, endpoint 57151475 + 1162261467 z. -/
def route1603 : Chain :=
  ⟨⟨475188562, 9663676416⟩, 30, [], 30⟩

theorem line1603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 475188562 9663676416 :=
  path (face J) hinv route1603 (by decide +kernel)

/-- n = 412709 (mod 8388608): B = 475440850 (mod 9663676416), clock 30, endpoint 2117846 + 43046721 z. -/
def route1604 : Chain :=
  ⟨⟨475440850, 9663676416⟩, 30, [], 30⟩

theorem line1604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 475440850 9663676416 :=
  path (face J) hinv route1604 (by decide +kernel)

/-- n = 412782 (mod 8388608): B = 475524946 (mod 9663676416), clock 30, endpoint 57191933 + 1162261467 z. -/
def route1605 : Chain :=
  ⟨⟨475524946, 9663676416⟩, 30, [], 30⟩

theorem line1605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 475524946 9663676416 :=
  path (face J) hinv route1605 (by decide +kernel)

/-- n = 413440 (mod 8388608): B = 476282962 (mod 9663676416), clock 30, endpoint 57283100 + 1162261467 z. -/
def route1606 : Chain :=
  ⟨⟨476282962, 9663676416⟩, 30, [], 30⟩

theorem line1606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 476282962 9663676416 :=
  path (face J) hinv route1606 (by decide +kernel)

/-- n = 413554 (mod 8388608): B = 476414290 (mod 9663676416), clock 30, endpoint 57298895 + 1162261467 z. -/
def route1607 : Chain :=
  ⟨⟨476414290, 9663676416⟩, 30, [], 30⟩

theorem line1607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 476414290 9663676416 :=
  path (face J) hinv route1607 (by decide +kernel)

/-- n = 413618 (mod 8388608): B = 476488018 (mod 9663676416), clock 30, endpoint 57307763 + 1162261467 z. -/
def route1608 : Chain :=
  ⟨⟨476488018, 9663676416⟩, 30, [], 30⟩

theorem line1608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 476488018 9663676416 :=
  path (face J) hinv route1608 (by decide +kernel)

/-- n = 414030 (mod 8388608): B = 476962642 (mod 9663676416), clock 30, endpoint 172094537 + 3486784401 z. -/
def route1609 : Chain :=
  ⟨⟨476962642, 9663676416⟩, 30, [], 30⟩

theorem line1609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 476962642 9663676416 :=
  path (face J) hinv route1609 (by decide +kernel)

/-- n = 414168 (mod 8388608): B = 477121618 (mod 9663676416), clock 30, endpoint 57383966 + 1162261467 z. -/
def route1610 : Chain :=
  ⟨⟨477121618, 9663676416⟩, 30, [], 30⟩

theorem line1610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 477121618 9663676416 :=
  path (face J) hinv route1610 (by decide +kernel)

/-- n = 414328 (mod 8388608): B = 477305938 (mod 9663676416), clock 30, endpoint 19135379 + 387420489 z. -/
def route1611 : Chain :=
  ⟨⟨477305938, 9663676416⟩, 30, [], 30⟩

theorem line1611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 477305938 9663676416 :=
  path (face J) hinv route1611 (by decide +kernel)

/-- n = 414437 (mod 8388608): B = 477431506 (mod 9663676416), clock 30, endpoint 6380138 + 129140163 z. -/
def route1612 : Chain :=
  ⟨⟨477431506, 9663676416⟩, 30, [], 30⟩

theorem line1612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 477431506 9663676416 :=
  path (face J) hinv route1612 (by decide +kernel)

/-- n = 414632 (mod 8388608): B = 477656146 (mod 9663676416), clock 30, endpoint 19149419 + 387420489 z. -/
def route1613 : Chain :=
  ⟨⟨477656146, 9663676416⟩, 30, [], 30⟩

theorem line1613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 477656146 9663676416 :=
  path (face J) hinv route1613 (by decide +kernel)

/-- n = 414754 (mod 8388608): B = 477796690 (mod 9663676416), clock 30, endpoint 19155053 + 387420489 z. -/
def route1614 : Chain :=
  ⟨⟨477796690, 9663676416⟩, 30, [], 30⟩

theorem line1614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 477796690 9663676416 :=
  path (face J) hinv route1614 (by decide +kernel)

/-- n = 414974 (mod 8388608): B = 478050130 (mod 9663676416), clock 30, endpoint 19165214 + 387420489 z. -/
def route1615 : Chain :=
  ⟨⟨478050130, 9663676416⟩, 30, [], 30⟩

theorem line1615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 478050130 9663676416 :=
  path (face J) hinv route1615 (by decide +kernel)

/-- n = 415075 (mod 8388608): B = 478166482 (mod 9663676416), clock 30, endpoint 2129987 + 43046721 z. -/
def route1616 : Chain :=
  ⟨⟨478166482, 9663676416⟩, 30, [], 30⟩

theorem line1616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 478166482 9663676416 :=
  path (face J) hinv route1616 (by decide +kernel)

/-- n = 415090 (mod 8388608): B = 478183762 (mod 9663676416), clock 30, endpoint 6390191 + 129140163 z. -/
def route1617 : Chain :=
  ⟨⟨478183762, 9663676416⟩, 30, [], 30⟩

theorem line1617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 478183762 9663676416 :=
  path (face J) hinv route1617 (by decide +kernel)

/-- n = 415461 (mod 8388608): B = 478611154 (mod 9663676416), clock 30, endpoint 172689347 + 3486784401 z. -/
def route1618 : Chain :=
  ⟨⟨478611154, 9663676416⟩, 30, [], 30⟩

theorem line1618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 478611154 9663676416 :=
  path (face J) hinv route1618 (by decide +kernel)

/-- n = 415742 (mod 8388608): B = 478934866 (mod 9663676416), clock 30, endpoint 19200683 + 387420489 z. -/
def route1619 : Chain :=
  ⟨⟨478934866, 9663676416⟩, 30, [], 30⟩

theorem line1619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 478934866 9663676416 :=
  path (face J) hinv route1619 (by decide +kernel)

/-- n = 415860 (mod 8388608): B = 479070802 (mod 9663676416), clock 30, endpoint 57618398 + 1162261467 z. -/
def route1620 : Chain :=
  ⟨⟨479070802, 9663676416⟩, 30, [], 30⟩

theorem line1620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 479070802 9663676416 :=
  path (face J) hinv route1620 (by decide +kernel)

/-- n = 416215 (mod 8388608): B = 479479762 (mod 9663676416), clock 30, endpoint 57667583 + 1162261467 z. -/
def route1621 : Chain :=
  ⟨⟨479479762, 9663676416⟩, 30, [], 30⟩

theorem line1621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 479479762 9663676416 :=
  path (face J) hinv route1621 (by decide +kernel)

/-- n = 416350 (mod 8388608): B = 479635282 (mod 9663676416), clock 30, endpoint 19228763 + 387420489 z. -/
def route1622 : Chain :=
  ⟨⟨479635282, 9663676416⟩, 30, [], 30⟩

theorem line1622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 479635282 9663676416 :=
  path (face J) hinv route1622 (by decide +kernel)

/-- n = 416487 (mod 8388608): B = 479793106 (mod 9663676416), clock 30, endpoint 173115812 + 3486784401 z. -/
def route1623 : Chain :=
  ⟨⟨479793106, 9663676416⟩, 30, [], 30⟩

theorem line1623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 479793106 9663676416 :=
  path (face J) hinv route1623 (by decide +kernel)

/-- n = 416719 (mod 8388608): B = 480060370 (mod 9663676416), clock 30, endpoint 57737414 + 1162261467 z. -/
def route1624 : Chain :=
  ⟨⟨480060370, 9663676416⟩, 30, [], 30⟩

theorem line1624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 480060370 9663676416 :=
  path (face J) hinv route1624 (by decide +kernel)

/-- n = 417000 (mod 8388608): B = 480384082 (mod 9663676416), clock 30, endpoint 57776348 + 1162261467 z. -/
def route1625 : Chain :=
  ⟨⟨480384082, 9663676416⟩, 30, [], 30⟩

theorem line1625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 480384082 9663676416 :=
  path (face J) hinv route1625 (by decide +kernel)

/-- n = 417582 (mod 8388608): B = 481054546 (mod 9663676416), clock 30, endpoint 173570951 + 3486784401 z. -/
def route1626 : Chain :=
  ⟨⟨481054546, 9663676416⟩, 30, [], 30⟩

theorem line1626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 481054546 9663676416 :=
  path (face J) hinv route1626 (by decide +kernel)

/-- n = 417720 (mod 8388608): B = 481213522 (mod 9663676416), clock 30, endpoint 57876104 + 1162261467 z. -/
def route1627 : Chain :=
  ⟨⟨481213522, 9663676416⟩, 30, [], 30⟩

theorem line1627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 481213522 9663676416 :=
  path (face J) hinv route1627 (by decide +kernel)

/-- n = 417856 (mod 8388608): B = 481370194 (mod 9663676416), clock 30, endpoint 57894947 + 1162261467 z. -/
def route1628 : Chain :=
  ⟨⟨481370194, 9663676416⟩, 30, [], 30⟩

theorem line1628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 481370194 9663676416 :=
  path (face J) hinv route1628 (by decide +kernel)

/-- n = 417943 (mod 8388608): B = 481470418 (mod 9663676416), clock 30, endpoint 521163011 + 10460353203 z. -/
def route1629 : Chain :=
  ⟨⟨481470418, 9663676416⟩, 30, [], 30⟩

theorem line1629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 481470418 9663676416 :=
  path (face J) hinv route1629 (by decide +kernel)

/-- n = 417986 (mod 8388608): B = 481519954 (mod 9663676416), clock 30, endpoint 57912959 + 1162261467 z. -/
def route1630 : Chain :=
  ⟨⟨481519954, 9663676416⟩, 30, [], 30⟩

theorem line1630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 481519954 9663676416 :=
  path (face J) hinv route1630 (by decide +kernel)

/-- n = 418007 (mod 8388608): B = 481544146 (mod 9663676416), clock 30, endpoint 19305290 + 387420489 z. -/
def route1631 : Chain :=
  ⟨⟨481544146, 9663676416⟩, 30, [], 30⟩

theorem line1631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 481544146 9663676416 :=
  path (face J) hinv route1631 (by decide +kernel)

/-- n = 418054 (mod 8388608): B = 481598290 (mod 9663676416), clock 30, endpoint 6435821 + 129140163 z. -/
def route1632 : Chain :=
  ⟨⟨481598290, 9663676416⟩, 30, [], 30⟩

theorem line1632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 481598290 9663676416 :=
  path (face J) hinv route1632 (by decide +kernel)

/-- n = 418312 (mod 8388608): B = 481895506 (mod 9663676416), clock 30, endpoint 57958127 + 1162261467 z. -/
def route1633 : Chain :=
  ⟨⟨481895506, 9663676416⟩, 30, [], 30⟩

theorem line1633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 481895506 9663676416 :=
  path (face J) hinv route1633 (by decide +kernel)

/-- n = 418386 (mod 8388608): B = 481980754 (mod 9663676416), clock 30, endpoint 173905139 + 3486784401 z. -/
def route1634 : Chain :=
  ⟨⟨481980754, 9663676416⟩, 30, [], 30⟩

theorem line1634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 481980754 9663676416 :=
  path (face J) hinv route1634 (by decide +kernel)

/-- n = 418442 (mod 8388608): B = 482045266 (mod 9663676416), clock 30, endpoint 57976139 + 1162261467 z. -/
def route1635 : Chain :=
  ⟨⟨482045266, 9663676416⟩, 30, [], 30⟩

theorem line1635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 482045266 9663676416 :=
  path (face J) hinv route1635 (by decide +kernel)

/-- n = 418648 (mod 8388608): B = 482282578 (mod 9663676416), clock 30, endpoint 6444965 + 129140163 z. -/
def route1636 : Chain :=
  ⟨⟨482282578, 9663676416⟩, 30, [], 30⟩

theorem line1636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 482282578 9663676416 :=
  path (face J) hinv route1636 (by decide +kernel)

/-- n = 418931 (mod 8388608): B = 482608594 (mod 9663676416), clock 30, endpoint 522395021 + 10460353203 z. -/
def route1637 : Chain :=
  ⟨⟨482608594, 9663676416⟩, 30, [], 30⟩

theorem line1637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 482608594 9663676416 :=
  path (face J) hinv route1637 (by decide +kernel)

/-- n = 419287 (mod 8388608): B = 483018706 (mod 9663676416), clock 30, endpoint 174279647 + 3486784401 z. -/
def route1638 : Chain :=
  ⟨⟨483018706, 9663676416⟩, 30, [], 30⟩

theorem line1638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 483018706 9663676416 :=
  path (face J) hinv route1638 (by decide +kernel)

/-- n = 419648 (mod 8388608): B = 483434578 (mod 9663676416), clock 30, endpoint 58143233 + 1162261467 z. -/
def route1639 : Chain :=
  ⟨⟨483434578, 9663676416⟩, 30, [], 30⟩

theorem line1639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 483434578 9663676416 :=
  path (face J) hinv route1639 (by decide +kernel)

/-- n = 419811 (mod 8388608): B = 483622354 (mod 9663676416), clock 30, endpoint 239366 + 4782969 z. -/
def route1640 : Chain :=
  ⟨⟨483622354, 9663676416⟩, 30, [], 30⟩

theorem line1640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 483622354 9663676416 :=
  path (face J) hinv route1640 (by decide +kernel)

/-- n = 421465 (mod 8388608): B = 485527762 (mod 9663676416), clock 30, endpoint 19464995 + 387420489 z. -/
def route1641 : Chain :=
  ⟨⟨485527762, 9663676416⟩, 30, [], 30⟩

theorem line1641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 485527762 9663676416 :=
  path (face J) hinv route1641 (by decide +kernel)

/-- n = 421467 (mod 8388608): B = 485530066 (mod 9663676416), clock 30, endpoint 6488363 + 129140163 z. -/
def route1642 : Chain :=
  ⟨⟨485530066, 9663676416⟩, 30, [], 30⟩

theorem line1642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 485530066 9663676416 :=
  path (face J) hinv route1642 (by decide +kernel)

/-- n = 422151 (mod 8388608): B = 486318034 (mod 9663676416), clock 30, endpoint 6498893 + 129140163 z. -/
def route1643 : Chain :=
  ⟨⟨486318034, 9663676416⟩, 30, [], 30⟩

theorem line1643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 486318034 9663676416 :=
  path (face J) hinv route1643 (by decide +kernel)

/-- n = 422222 (mod 8388608): B = 486399826 (mod 9663676416), clock 30, endpoint 58499867 + 1162261467 z. -/
def route1644 : Chain :=
  ⟨⟨486399826, 9663676416⟩, 30, [], 30⟩

theorem line1644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 486399826 9663676416 :=
  path (face J) hinv route1644 (by decide +kernel)

/-- n = 422233 (mod 8388608): B = 486412498 (mod 9663676416), clock 30, endpoint 19500464 + 387420489 z. -/
def route1645 : Chain :=
  ⟨⟨486412498, 9663676416⟩, 30, [], 30⟩

theorem line1645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 486412498 9663676416 :=
  path (face J) hinv route1645 (by decide +kernel)

/-- n = 422385 (mod 8388608): B = 486587602 (mod 9663676416), clock 30, endpoint 19507484 + 387420489 z. -/
def route1646 : Chain :=
  ⟨⟨486587602, 9663676416⟩, 30, [], 30⟩

theorem line1646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 486587602 9663676416 :=
  path (face J) hinv route1646 (by decide +kernel)

/-- n = 422427 (mod 8388608): B = 486635986 (mod 9663676416), clock 30, endpoint 58528271 + 1162261467 z. -/
def route1647 : Chain :=
  ⟨⟨486635986, 9663676416⟩, 30, [], 30⟩

theorem line1647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 486635986 9663676416 :=
  path (face J) hinv route1647 (by decide +kernel)

/-- n = 422488 (mod 8388608): B = 486706258 (mod 9663676416), clock 30, endpoint 58536722 + 1162261467 z. -/
def route1648 : Chain :=
  ⟨⟨486706258, 9663676416⟩, 30, [], 30⟩

theorem line1648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 486706258 9663676416 :=
  path (face J) hinv route1648 (by decide +kernel)

/-- n = 422868 (mod 8388608): B = 487144018 (mod 9663676416), clock 30, endpoint 58589372 + 1162261467 z. -/
def route1649 : Chain :=
  ⟨⟨487144018, 9663676416⟩, 30, [], 30⟩

theorem line1649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 487144018 9663676416 :=
  path (face J) hinv route1649 (by decide +kernel)

/-- n = 423263 (mod 8388608): B = 487599058 (mod 9663676416), clock 30, endpoint 58644101 + 1162261467 z. -/
def route1650 : Chain :=
  ⟨⟨487599058, 9663676416⟩, 30, [], 30⟩

theorem line1650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 487599058 9663676416 :=
  path (face J) hinv route1650 (by decide +kernel)

/-- n = 423438 (mod 8388608): B = 487800658 (mod 9663676416), clock 30, endpoint 58668347 + 1162261467 z. -/
def route1651 : Chain :=
  ⟨⟨487800658, 9663676416⟩, 30, [], 30⟩

theorem line1651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 487800658 9663676416 :=
  path (face J) hinv route1651 (by decide +kernel)

/-- n = 424344 (mod 8388608): B = 488844370 (mod 9663676416), clock 30, endpoint 176381624 + 3486784401 z. -/
def route1652 : Chain :=
  ⟨⟨488844370, 9663676416⟩, 30, [], 30⟩

theorem line1652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 488844370 9663676416 :=
  path (face J) hinv route1652 (by decide +kernel)

/-- n = 424431 (mod 8388608): B = 488944594 (mod 9663676416), clock 30, endpoint 6533993 + 129140163 z. -/
def route1653 : Chain :=
  ⟨⟨488944594, 9663676416⟩, 30, [], 30⟩

theorem line1653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 488944594 9663676416 :=
  path (face J) hinv route1653 (by decide +kernel)

/-- n = 424551 (mod 8388608): B = 489082834 (mod 9663676416), clock 30, endpoint 19607519 + 387420489 z. -/
def route1654 : Chain :=
  ⟨⟨489082834, 9663676416⟩, 30, [], 30⟩

theorem line1654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 489082834 9663676416 :=
  path (face J) hinv route1654 (by decide +kernel)

/-- n = 425253 (mod 8388608): B = 489891538 (mod 9663676416), clock 30, endpoint 6546647 + 129140163 z. -/
def route1655 : Chain :=
  ⟨⟨489891538, 9663676416⟩, 30, [], 30⟩

theorem line1655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 489891538 9663676416 :=
  path (face J) hinv route1655 (by decide +kernel)

/-- n = 426035 (mod 8388608): B = 490792402 (mod 9663676416), clock 30, endpoint 59028167 + 1162261467 z. -/
def route1656 : Chain :=
  ⟨⟨490792402, 9663676416⟩, 30, [], 30⟩

theorem line1656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 490792402 9663676416 :=
  path (face J) hinv route1656 (by decide +kernel)

/-- n = 426341 (mod 8388608): B = 491144914 (mod 9663676416), clock 30, endpoint 59070566 + 1162261467 z. -/
def route1657 : Chain :=
  ⟨⟨491144914, 9663676416⟩, 30, [], 30⟩

theorem line1657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 491144914 9663676416 :=
  path (face J) hinv route1657 (by decide +kernel)

/-- n = 426345 (mod 8388608): B = 491149522 (mod 9663676416), clock 30, endpoint 19690373 + 387420489 z. -/
def route1658 : Chain :=
  ⟨⟨491149522, 9663676416⟩, 30, [], 30⟩

theorem line1658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 491149522 9663676416 :=
  path (face J) hinv route1658 (by decide +kernel)

/-- n = 427371 (mod 8388608): B = 492331474 (mod 9663676416), clock 30, endpoint 19737758 + 387420489 z. -/
def route1659 : Chain :=
  ⟨⟨492331474, 9663676416⟩, 30, [], 30⟩

theorem line1659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 492331474 9663676416 :=
  path (face J) hinv route1659 (by decide +kernel)

/-- n = 427761 (mod 8388608): B = 492780754 (mod 9663676416), clock 30, endpoint 6585257 + 129140163 z. -/
def route1660 : Chain :=
  ⟨⟨492780754, 9663676416⟩, 30, [], 30⟩

theorem line1660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 492780754 9663676416 :=
  path (face J) hinv route1660 (by decide +kernel)

/-- n = 427951 (mod 8388608): B = 492999634 (mod 9663676416), clock 30, endpoint 6588182 + 129140163 z. -/
def route1661 : Chain :=
  ⟨⟨492999634, 9663676416⟩, 30, [], 30⟩

theorem line1661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 492999634 9663676416 :=
  path (face J) hinv route1661 (by decide +kernel)

/-- n = 428141 (mod 8388608): B = 493218514 (mod 9663676416), clock 30, endpoint 6591107 + 129140163 z. -/
def route1662 : Chain :=
  ⟨⟨493218514, 9663676416⟩, 30, [], 30⟩

theorem line1662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 493218514 9663676416 :=
  path (face J) hinv route1662 (by decide +kernel)

/-- n = 428436 (mod 8388608): B = 493558354 (mod 9663676416), clock 30, endpoint 59360831 + 1162261467 z. -/
def route1663 : Chain :=
  ⟨⟨493558354, 9663676416⟩, 30, [], 30⟩

theorem line1663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 493558354 9663676416 :=
  path (face J) hinv route1663 (by decide +kernel)

/-- n = 428799 (mod 8388608): B = 493976530 (mod 9663676416), clock 30, endpoint 19803710 + 387420489 z. -/
def route1664 : Chain :=
  ⟨⟨493976530, 9663676416⟩, 30, [], 30⟩

theorem line1664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 493976530 9663676416 :=
  path (face J) hinv route1664 (by decide +kernel)

/-- n = 429333 (mod 8388608): B = 494591698 (mod 9663676416), clock 30, endpoint 6609458 + 129140163 z. -/
def route1665 : Chain :=
  ⟨⟨494591698, 9663676416⟩, 30, [], 30⟩

theorem line1665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 494591698 9663676416 :=
  path (face J) hinv route1665 (by decide +kernel)

/-- n = 429526 (mod 8388608): B = 494814034 (mod 9663676416), clock 30, endpoint 59511854 + 1162261467 z. -/
def route1666 : Chain :=
  ⟨⟨494814034, 9663676416⟩, 30, [], 30⟩

theorem line1666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 494814034 9663676416 :=
  path (face J) hinv route1666 (by decide +kernel)

/-- n = 429539 (mod 8388608): B = 494829010 (mod 9663676416), clock 30, endpoint 2204210 + 43046721 z. -/
def route1667 : Chain :=
  ⟨⟨494829010, 9663676416⟩, 30, [], 30⟩

theorem line1667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 494829010 9663676416 :=
  path (face J) hinv route1667 (by decide +kernel)

/-- n = 429906 (mod 8388608): B = 495251794 (mod 9663676416), clock 30, endpoint 59564504 + 1162261467 z. -/
def route1668 : Chain :=
  ⟨⟨495251794, 9663676416⟩, 30, [], 30⟩

theorem line1668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 495251794 9663676416 :=
  path (face J) hinv route1668 (by decide +kernel)

/-- n = 429940 (mod 8388608): B = 495290962 (mod 9663676416), clock 30, endpoint 19856405 + 387420489 z. -/
def route1669 : Chain :=
  ⟨⟨495290962, 9663676416⟩, 30, [], 30⟩

theorem line1669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 495290962 9663676416 :=
  path (face J) hinv route1669 (by decide +kernel)

/-- n = 430446 (mod 8388608): B = 495873874 (mod 9663676416), clock 30, endpoint 536753891 + 10460353203 z. -/
def route1670 : Chain :=
  ⟨⟨495873874, 9663676416⟩, 30, [], 30⟩

theorem line1670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 495873874 9663676416 :=
  path (face J) hinv route1670 (by decide +kernel)

/-- n = 430662 (mod 8388608): B = 496122706 (mod 9663676416), clock 30, endpoint 19889750 + 387420489 z. -/
def route1671 : Chain :=
  ⟨⟨496122706, 9663676416⟩, 30, [], 30⟩

theorem line1671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 496122706 9663676416 :=
  path (face J) hinv route1671 (by decide +kernel)

/-- n = 431262 (mod 8388608): B = 496813906 (mod 9663676416), clock 30, endpoint 19917461 + 387420489 z. -/
def route1672 : Chain :=
  ⟨⟨496813906, 9663676416⟩, 30, [], 30⟩

theorem line1672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 496813906 9663676416 :=
  path (face J) hinv route1672 (by decide +kernel)

/-- n = 431282 (mod 8388608): B = 496836946 (mod 9663676416), clock 30, endpoint 59755151 + 1162261467 z. -/
def route1673 : Chain :=
  ⟨⟨496836946, 9663676416⟩, 30, [], 30⟩

theorem line1673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 496836946 9663676416 :=
  path (face J) hinv route1673 (by decide +kernel)

/-- n = 431297 (mod 8388608): B = 496854226 (mod 9663676416), clock 30, endpoint 59757230 + 1162261467 z. -/
def route1674 : Chain :=
  ⟨⟨496854226, 9663676416⟩, 30, [], 30⟩

theorem line1674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 496854226 9663676416 :=
  path (face J) hinv route1674 (by decide +kernel)

/-- n = 431591 (mod 8388608): B = 497192914 (mod 9663676416), clock 30, endpoint 2214740 + 43046721 z. -/
def route1675 : Chain :=
  ⟨⟨497192914, 9663676416⟩, 30, [], 30⟩

theorem line1675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 497192914 9663676416 :=
  path (face J) hinv route1675 (by decide +kernel)

/-- n = 431835 (mod 8388608): B = 497474002 (mod 9663676416), clock 30, endpoint 6647975 + 129140163 z. -/
def route1676 : Chain :=
  ⟨⟨497474002, 9663676416⟩, 30, [], 30⟩

theorem line1676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 497474002 9663676416 :=
  path (face J) hinv route1676 (by decide +kernel)

/-- n = 432052 (mod 8388608): B = 497723986 (mod 9663676416), clock 30, endpoint 59861837 + 1162261467 z. -/
def route1677 : Chain :=
  ⟨⟨497723986, 9663676416⟩, 30, [], 30⟩

theorem line1677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 497723986 9663676416 :=
  path (face J) hinv route1677 (by decide +kernel)

/-- n = 432190 (mod 8388608): B = 497882962 (mod 9663676416), clock 30, endpoint 6653441 + 129140163 z. -/
def route1678 : Chain :=
  ⟨⟨497882962, 9663676416⟩, 30, [], 30⟩

theorem line1678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 497882962 9663676416 :=
  path (face J) hinv route1678 (by decide +kernel)

/-- n = 432269 (mod 8388608): B = 497973970 (mod 9663676416), clock 30, endpoint 59891906 + 1162261467 z. -/
def route1679 : Chain :=
  ⟨⟨497973970, 9663676416⟩, 30, [], 30⟩

theorem line1679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 497973970 9663676416 :=
  path (face J) hinv route1679 (by decide +kernel)

/-- n = 432631 (mod 8388608): B = 498390994 (mod 9663676416), clock 30, endpoint 179826176 + 3486784401 z. -/
def route1680 : Chain :=
  ⟨⟨498390994, 9663676416⟩, 30, [], 30⟩

theorem line1680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 498390994 9663676416 :=
  path (face J) hinv route1680 (by decide +kernel)

/-- n = 433818 (mod 8388608): B = 499758418 (mod 9663676416), clock 30, endpoint 60106520 + 1162261467 z. -/
def route1681 : Chain :=
  ⟨⟨499758418, 9663676416⟩, 30, [], 30⟩

theorem line1681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 499758418 9663676416 :=
  path (face J) hinv route1681 (by decide +kernel)

/-- n = 433829 (mod 8388608): B = 499771090 (mod 9663676416), clock 30, endpoint 20036018 + 387420489 z. -/
def route1682 : Chain :=
  ⟨⟨499771090, 9663676416⟩, 30, [], 30⟩

theorem line1682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 499771090 9663676416 :=
  path (face J) hinv route1682 (by decide +kernel)

/-- n = 433886 (mod 8388608): B = 499836754 (mod 9663676416), clock 30, endpoint 6679550 + 129140163 z. -/
def route1683 : Chain :=
  ⟨⟨499836754, 9663676416⟩, 30, [], 30⟩

theorem line1683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 499836754 9663676416 :=
  path (face J) hinv route1683 (by decide +kernel)

/-- n = 434218 (mod 8388608): B = 500219218 (mod 9663676416), clock 30, endpoint 180485822 + 3486784401 z. -/
def route1684 : Chain :=
  ⟨⟨500219218, 9663676416⟩, 30, [], 30⟩

theorem line1684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 500219218 9663676416 :=
  path (face J) hinv route1684 (by decide +kernel)

/-- n = 434231 (mod 8388608): B = 500234194 (mod 9663676416), clock 30, endpoint 541473680 + 10460353203 z. -/
def route1685 : Chain :=
  ⟨⟨500234194, 9663676416⟩, 30, [], 30⟩

theorem line1685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 500234194 9663676416 :=
  path (face J) hinv route1685 (by decide +kernel)

/-- n = 434370 (mod 8388608): B = 500394322 (mod 9663676416), clock 30, endpoint 180549002 + 3486784401 z. -/
def route1686 : Chain :=
  ⟨⟨500394322, 9663676416⟩, 30, [], 30⟩

theorem line1686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 500394322 9663676416 :=
  path (face J) hinv route1686 (by decide +kernel)

/-- n = 434706 (mod 8388608): B = 500781394 (mod 9663676416), clock 30, endpoint 180688664 + 3486784401 z. -/
def route1687 : Chain :=
  ⟨⟨500781394, 9663676416⟩, 30, [], 30⟩

theorem line1687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 500781394 9663676416 :=
  path (face J) hinv route1687 (by decide +kernel)

/-- n = 434782 (mod 8388608): B = 500868946 (mod 9663676416), clock 30, endpoint 180720254 + 3486784401 z. -/
def route1688 : Chain :=
  ⟨⟨500868946, 9663676416⟩, 30, [], 30⟩

theorem line1688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 500868946 9663676416 :=
  path (face J) hinv route1688 (by decide +kernel)

/-- n = 434936 (mod 8388608): B = 501046354 (mod 9663676416), clock 30, endpoint 6695714 + 129140163 z. -/
def route1689 : Chain :=
  ⟨⟨501046354, 9663676416⟩, 30, [], 30⟩

theorem line1689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 501046354 9663676416 :=
  path (face J) hinv route1689 (by decide +kernel)

/-- n = 436294 (mod 8388608): B = 502610770 (mod 9663676416), clock 30, endpoint 6716621 + 129140163 z. -/
def route1690 : Chain :=
  ⟨⟨502610770, 9663676416⟩, 30, [], 30⟩

theorem line1690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 502610770 9663676416 :=
  path (face J) hinv route1690 (by decide +kernel)

/-- n = 436610 (mod 8388608): B = 502974802 (mod 9663676416), clock 30, endpoint 60493358 + 1162261467 z. -/
def route1691 : Chain :=
  ⟨⟨502974802, 9663676416⟩, 30, [], 30⟩

theorem line1691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 502974802 9663676416 :=
  path (face J) hinv route1691 (by decide +kernel)

/-- n = 436686 (mod 8388608): B = 503062354 (mod 9663676416), clock 30, endpoint 60503888 + 1162261467 z. -/
def route1692 : Chain :=
  ⟨⟨503062354, 9663676416⟩, 30, [], 30⟩

theorem line1692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 503062354 9663676416 :=
  path (face J) hinv route1692 (by decide +kernel)

/-- n = 437297 (mod 8388608): B = 503766226 (mod 9663676416), clock 30, endpoint 20196182 + 387420489 z. -/
def route1693 : Chain :=
  ⟨⟨503766226, 9663676416⟩, 30, [], 30⟩

theorem line1693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 503766226 9663676416 :=
  path (face J) hinv route1693 (by decide +kernel)

/-- n = 437411 (mod 8388608): B = 503897554 (mod 9663676416), clock 30, endpoint 20201447 + 387420489 z. -/
def route1694 : Chain :=
  ⟨⟨503897554, 9663676416⟩, 30, [], 30⟩

theorem line1694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 503897554 9663676416 :=
  path (face J) hinv route1694 (by decide +kernel)

/-- n = 437571 (mod 8388608): B = 504081874 (mod 9663676416), clock 30, endpoint 20208836 + 387420489 z. -/
def route1695 : Chain :=
  ⟨⟨504081874, 9663676416⟩, 30, [], 30⟩

theorem line1695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 504081874 9663676416 :=
  path (face J) hinv route1695 (by decide +kernel)

/-- n = 437951 (mod 8388608): B = 504519634 (mod 9663676416), clock 30, endpoint 20226386 + 387420489 z. -/
def route1696 : Chain :=
  ⟨⟨504519634, 9663676416⟩, 30, [], 30⟩

theorem line1696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 504519634 9663676416 :=
  path (face J) hinv route1696 (by decide +kernel)

/-- n = 437978 (mod 8388608): B = 504550738 (mod 9663676416), clock 30, endpoint 60682898 + 1162261467 z. -/
def route1697 : Chain :=
  ⟨⟨504550738, 9663676416⟩, 30, [], 30⟩

theorem line1697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 504550738 9663676416 :=
  path (face J) hinv route1697 (by decide +kernel)

/-- n = 438065 (mod 8388608): B = 504650962 (mod 9663676416), clock 30, endpoint 20231651 + 387420489 z. -/
def route1698 : Chain :=
  ⟨⟨504650962, 9663676416⟩, 30, [], 30⟩

theorem line1698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 504650962 9663676416 :=
  path (face J) hinv route1698 (by decide +kernel)

/-- n = 438335 (mod 8388608): B = 504962002 (mod 9663676416), clock 30, endpoint 60732362 + 1162261467 z. -/
def route1699 : Chain :=
  ⟨⟨504962002, 9663676416⟩, 30, [], 30⟩

theorem line1699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 504962002 9663676416 :=
  path (face J) hinv route1699 (by decide +kernel)

/-- n = 438407 (mod 8388608): B = 505044946 (mod 9663676416), clock 30, endpoint 20247446 + 387420489 z. -/
def route1700 : Chain :=
  ⟨⟨505044946, 9663676416⟩, 30, [], 30⟩

theorem line1700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 505044946 9663676416 :=
  path (face J) hinv route1700 (by decide +kernel)

/-- n = 438483 (mod 8388608): B = 505132498 (mod 9663676416), clock 30, endpoint 20250956 + 387420489 z. -/
def route1701 : Chain :=
  ⟨⟨505132498, 9663676416⟩, 30, [], 30⟩

theorem line1701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 505132498 9663676416 :=
  path (face J) hinv route1701 (by decide +kernel)

/-- n = 438738 (mod 8388608): B = 505426258 (mod 9663676416), clock 30, endpoint 60788198 + 1162261467 z. -/
def route1702 : Chain :=
  ⟨⟨505426258, 9663676416⟩, 30, [], 30⟩

theorem line1702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 505426258 9663676416 :=
  path (face J) hinv route1702 (by decide +kernel)

/-- n = 438759 (mod 8388608): B = 505450450 (mod 9663676416), clock 30, endpoint 2251523 + 43046721 z. -/
def route1703 : Chain :=
  ⟨⟨505450450, 9663676416⟩, 30, [], 30⟩

theorem line1703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 505450450 9663676416 :=
  path (face J) hinv route1703 (by decide +kernel)

/-- n = 438814 (mod 8388608): B = 505513810 (mod 9663676416), clock 30, endpoint 60798728 + 1162261467 z. -/
def route1704 : Chain :=
  ⟨⟨505513810, 9663676416⟩, 30, [], 30⟩

theorem line1704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 505513810 9663676416 :=
  path (face J) hinv route1704 (by decide +kernel)

/-- n = 438895 (mod 8388608): B = 505607122 (mod 9663676416), clock 30, endpoint 6756662 + 129140163 z. -/
def route1705 : Chain :=
  ⟨⟨505607122, 9663676416⟩, 30, [], 30⟩

theorem line1705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 505607122 9663676416 :=
  path (face J) hinv route1705 (by decide +kernel)

/-- n = 438931 (mod 8388608): B = 505648594 (mod 9663676416), clock 30, endpoint 20271647 + 387420489 z. -/
def route1706 : Chain :=
  ⟨⟨505648594, 9663676416⟩, 30, [], 30⟩

theorem line1706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 505648594 9663676416 :=
  path (face J) hinv route1706 (by decide +kernel)

/-- n = 439247 (mod 8388608): B = 506012626 (mod 9663676416), clock 30, endpoint 60858722 + 1162261467 z. -/
def route1707 : Chain :=
  ⟨⟨506012626, 9663676416⟩, 30, [], 30⟩

theorem line1707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 506012626 9663676416 :=
  path (face J) hinv route1707 (by decide +kernel)

/-- n = 439319 (mod 8388608): B = 506095570 (mod 9663676416), clock 30, endpoint 20289566 + 387420489 z. -/
def route1708 : Chain :=
  ⟨⟨506095570, 9663676416⟩, 30, [], 30⟩

theorem line1708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 506095570 9663676416 :=
  path (face J) hinv route1708 (by decide +kernel)

/-- n = 439475 (mod 8388608): B = 506275282 (mod 9663676416), clock 30, endpoint 60890312 + 1162261467 z. -/
def route1709 : Chain :=
  ⟨⟨506275282, 9663676416⟩, 30, [], 30⟩

theorem line1709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 506275282 9663676416 :=
  path (face J) hinv route1709 (by decide +kernel)

/-- n = 439509 (mod 8388608): B = 506314450 (mod 9663676416), clock 30, endpoint 20298341 + 387420489 z. -/
def route1710 : Chain :=
  ⟨⟨506314450, 9663676416⟩, 30, [], 30⟩

theorem line1710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 506314450 9663676416 :=
  path (face J) hinv route1710 (by decide +kernel)

/-- n = 439672 (mod 8388608): B = 506502226 (mod 9663676416), clock 30, endpoint 60917609 + 1162261467 z. -/
def route1711 : Chain :=
  ⟨⟨506502226, 9663676416⟩, 30, [], 30⟩

theorem line1711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 506502226 9663676416 :=
  path (face J) hinv route1711 (by decide +kernel)

/-- n = 440085 (mod 8388608): B = 506978002 (mod 9663676416), clock 30, endpoint 20324945 + 387420489 z. -/
def route1712 : Chain :=
  ⟨⟨506978002, 9663676416⟩, 30, [], 30⟩

theorem line1712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 506978002 9663676416 :=
  path (face J) hinv route1712 (by decide +kernel)

/-- n = 440155 (mod 8388608): B = 507058642 (mod 9663676416), clock 30, endpoint 20328176 + 387420489 z. -/
def route1713 : Chain :=
  ⟨⟨507058642, 9663676416⟩, 30, [], 30⟩

theorem line1713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 507058642 9663676416 :=
  path (face J) hinv route1713 (by decide +kernel)

/-- n = 440469 (mod 8388608): B = 507420370 (mod 9663676416), clock 30, endpoint 2260298 + 43046721 z. -/
def route1714 : Chain :=
  ⟨⟨507420370, 9663676416⟩, 30, [], 30⟩

theorem line1714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 507420370 9663676416 :=
  path (face J) hinv route1714 (by decide +kernel)

/-- n = 440486 (mod 8388608): B = 507439954 (mod 9663676416), clock 30, endpoint 61030388 + 1162261467 z. -/
def route1715 : Chain :=
  ⟨⟨507439954, 9663676416⟩, 30, [], 30⟩

theorem line1715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 507439954 9663676416 :=
  path (face J) hinv route1715 (by decide +kernel)

/-- n = 440751 (mod 8388608): B = 507745234 (mod 9663676416), clock 30, endpoint 183201311 + 3486784401 z. -/
def route1716 : Chain :=
  ⟨⟨507745234, 9663676416⟩, 30, [], 30⟩

theorem line1716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 507745234 9663676416 :=
  path (face J) hinv route1716 (by decide +kernel)

/-- n = 441394 (mod 8388608): B = 508485970 (mod 9663676416), clock 30, endpoint 20385398 + 387420489 z. -/
def route1717 : Chain :=
  ⟨⟨508485970, 9663676416⟩, 30, [], 30⟩

theorem line1717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 508485970 9663676416 :=
  path (face J) hinv route1717 (by decide +kernel)

/-- n = 441459 (mod 8388608): B = 508560850 (mod 9663676416), clock 30, endpoint 61165199 + 1162261467 z. -/
def route1718 : Chain :=
  ⟨⟨508560850, 9663676416⟩, 30, [], 30⟩

theorem line1718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 508560850 9663676416 :=
  path (face J) hinv route1718 (by decide +kernel)

/-- n = 441710 (mod 8388608): B = 508850002 (mod 9663676416), clock 30, endpoint 550799777 + 10460353203 z. -/
def route1719 : Chain :=
  ⟨⟨508850002, 9663676416⟩, 30, [], 30⟩

theorem line1719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 508850002 9663676416 :=
  path (face J) hinv route1719 (by decide +kernel)

/-- n = 442123 (mod 8388608): B = 509325778 (mod 9663676416), clock 30, endpoint 20419067 + 387420489 z. -/
def route1720 : Chain :=
  ⟨⟨509325778, 9663676416⟩, 30, [], 30⟩

theorem line1720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 509325778 9663676416 :=
  path (face J) hinv route1720 (by decide +kernel)

/-- n = 442515 (mod 8388608): B = 509777362 (mod 9663676416), clock 30, endpoint 61311512 + 1162261467 z. -/
def route1721 : Chain :=
  ⟨⟨509777362, 9663676416⟩, 30, [], 30⟩

theorem line1721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 509777362 9663676416 :=
  path (face J) hinv route1721 (by decide +kernel)

/-- n = 442579 (mod 8388608): B = 509851090 (mod 9663676416), clock 30, endpoint 20440127 + 387420489 z. -/
def route1722 : Chain :=
  ⟨⟨509851090, 9663676416⟩, 30, [], 30⟩

theorem line1722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 509851090 9663676416 :=
  path (face J) hinv route1722 (by decide +kernel)

/-- n = 442983 (mod 8388608): B = 510316498 (mod 9663676416), clock 30, endpoint 184129058 + 3486784401 z. -/
def route1723 : Chain :=
  ⟨⟨510316498, 9663676416⟩, 30, [], 30⟩

theorem line1723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 510316498 9663676416 :=
  path (face J) hinv route1723 (by decide +kernel)

/-- n = 443192 (mod 8388608): B = 510557266 (mod 9663676416), clock 30, endpoint 552647792 + 10460353203 z. -/
def route1724 : Chain :=
  ⟨⟨510557266, 9663676416⟩, 30, [], 30⟩

theorem line1724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 510557266 9663676416 :=
  path (face J) hinv route1724 (by decide +kernel)

/-- n = 443310 (mod 8388608): B = 510693202 (mod 9663676416), clock 30, endpoint 1658384786 + 31381059609 z. -/
def route1725 : Chain :=
  ⟨⟨510693202, 9663676416⟩, 30, [], 30⟩

theorem line1725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 510693202 9663676416 :=
  path (face J) hinv route1725 (by decide +kernel)

/-- n = 443439 (mod 8388608): B = 510841810 (mod 9663676416), clock 30, endpoint 184318598 + 3486784401 z. -/
def route1726 : Chain :=
  ⟨⟨510841810, 9663676416⟩, 30, [], 30⟩

theorem line1726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 510841810 9663676416 :=
  path (face J) hinv route1726 (by decide +kernel)

/-- n = 443440 (mod 8388608): B = 510842962 (mod 9663676416), clock 30, endpoint 2275544 + 43046721 z. -/
def route1727 : Chain :=
  ⟨⟨510842962, 9663676416⟩, 30, [], 30⟩

theorem line1727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 510842962 9663676416 :=
  path (face J) hinv route1727 (by decide +kernel)

/-- n = 443441 (mod 8388608): B = 510844114 (mod 9663676416), clock 30, endpoint 6826646 + 129140163 z. -/
def route1728 : Chain :=
  ⟨⟨510844114, 9663676416⟩, 30, [], 30⟩

theorem line1728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 510844114 9663676416 :=
  path (face J) hinv route1728 (by decide +kernel)

/-- n = 443605 (mod 8388608): B = 511033042 (mod 9663676416), clock 30, endpoint 20487512 + 387420489 z. -/
def route1729 : Chain :=
  ⟨⟨511033042, 9663676416⟩, 30, [], 30⟩

theorem line1729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 511033042 9663676416 :=
  path (face J) hinv route1729 (by decide +kernel)

/-- n = 443669 (mod 8388608): B = 511106770 (mod 9663676416), clock 30, endpoint 6830156 + 129140163 z. -/
def route1730 : Chain :=
  ⟨⟨511106770, 9663676416⟩, 30, [], 30⟩

theorem line1730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 511106770 9663676416 :=
  path (face J) hinv route1730 (by decide +kernel)

/-- n = 443719 (mod 8388608): B = 511164370 (mod 9663676416), clock 30, endpoint 20492777 + 387420489 z. -/
def route1731 : Chain :=
  ⟨⟨511164370, 9663676416⟩, 30, [], 30⟩

theorem line1731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 511164370 9663676416 :=
  path (face J) hinv route1731 (by decide +kernel)

/-- n = 443783 (mod 8388608): B = 511238098 (mod 9663676416), clock 30, endpoint 6831911 + 129140163 z. -/
def route1732 : Chain :=
  ⟨⟨511238098, 9663676416⟩, 30, [], 30⟩

theorem line1732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 511238098 9663676416 :=
  path (face J) hinv route1732 (by decide +kernel)

/-- n = 443786 (mod 8388608): B = 511241554 (mod 9663676416), clock 30, endpoint 184462829 + 3486784401 z. -/
def route1733 : Chain :=
  ⟨⟨511241554, 9663676416⟩, 30, [], 30⟩

theorem line1733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 511241554 9663676416 :=
  path (face J) hinv route1733 (by decide +kernel)

/-- n = 443994 (mod 8388608): B = 511481170 (mod 9663676416), clock 30, endpoint 184549286 + 3486784401 z. -/
def route1734 : Chain :=
  ⟨⟨511481170, 9663676416⟩, 30, [], 30⟩

theorem line1734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 511481170 9663676416 :=
  path (face J) hinv route1734 (by decide +kernel)

/-- n = 444423 (mod 8388608): B = 511975378 (mod 9663676416), clock 30, endpoint 184727603 + 3486784401 z. -/
def route1735 : Chain :=
  ⟨⟨511975378, 9663676416⟩, 30, [], 30⟩

theorem line1735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 511975378 9663676416 :=
  path (face J) hinv route1735 (by decide +kernel)

/-- n = 444687 (mod 8388608): B = 512279506 (mod 9663676416), clock 30, endpoint 2281943 + 43046721 z. -/
def route1736 : Chain :=
  ⟨⟨512279506, 9663676416⟩, 30, [], 30⟩

theorem line1736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 512279506 9663676416 :=
  path (face J) hinv route1736 (by decide +kernel)

/-- n = 445316 (mod 8388608): B = 513004114 (mod 9663676416), clock 30, endpoint 20566532 + 387420489 z. -/
def route1737 : Chain :=
  ⟨⟨513004114, 9663676416⟩, 30, [], 30⟩

theorem line1737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 513004114 9663676416 :=
  path (face J) hinv route1737 (by decide +kernel)

/-- n = 445650 (mod 8388608): B = 513388882 (mod 9663676416), clock 30, endpoint 20581958 + 387420489 z. -/
def route1738 : Chain :=
  ⟨⟨513388882, 9663676416⟩, 30, [], 30⟩

theorem line1738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 513388882 9663676416 :=
  path (face J) hinv route1738 (by decide +kernel)

/-- n = 445696 (mod 8388608): B = 513441874 (mod 9663676416), clock 30, endpoint 20584082 + 387420489 z. -/
def route1739 : Chain :=
  ⟨⟨513441874, 9663676416⟩, 30, [], 30⟩

theorem line1739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 513441874 9663676416 :=
  path (face J) hinv route1739 (by decide +kernel)

/-- n = 445871 (mod 8388608): B = 513643474 (mod 9663676416), clock 30, endpoint 185329478 + 3486784401 z. -/
def route1740 : Chain :=
  ⟨⟨513643474, 9663676416⟩, 30, [], 30⟩

theorem line1740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 513643474 9663676416 :=
  path (face J) hinv route1740 (by decide +kernel)

/-- n = 446099 (mod 8388608): B = 513906130 (mod 9663676416), clock 30, endpoint 185424248 + 3486784401 z. -/
def route1741 : Chain :=
  ⟨⟨513906130, 9663676416⟩, 30, [], 30⟩

theorem line1741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 513906130 9663676416 :=
  path (face J) hinv route1741 (by decide +kernel)

/-- n = 446215 (mod 8388608): B = 514039762 (mod 9663676416), clock 30, endpoint 185472461 + 3486784401 z. -/
def route1742 : Chain :=
  ⟨⟨514039762, 9663676416⟩, 30, [], 30⟩

theorem line1742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 514039762 9663676416 :=
  path (face J) hinv route1742 (by decide +kernel)

/-- n = 446261 (mod 8388608): B = 514092754 (mod 9663676416), clock 30, endpoint 6870059 + 129140163 z. -/
def route1743 : Chain :=
  ⟨⟨514092754, 9663676416⟩, 30, [], 30⟩

theorem line1743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 514092754 9663676416 :=
  path (face J) hinv route1743 (by decide +kernel)

/-- n = 446559 (mod 8388608): B = 514436050 (mod 9663676416), clock 30, endpoint 61871816 + 1162261467 z. -/
def route1744 : Chain :=
  ⟨⟨514436050, 9663676416⟩, 30, [], 30⟩

theorem line1744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 514436050 9663676416 :=
  path (face J) hinv route1744 (by decide +kernel)

/-- n = 446722 (mod 8388608): B = 514623826 (mod 9663676416), clock 30, endpoint 20631467 + 387420489 z. -/
def route1745 : Chain :=
  ⟨⟨514623826, 9663676416⟩, 30, [], 30⟩

theorem line1745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 514623826 9663676416 :=
  path (face J) hinv route1745 (by decide +kernel)

/-- n = 447102 (mod 8388608): B = 515061586 (mod 9663676416), clock 30, endpoint 20649017 + 387420489 z. -/
def route1746 : Chain :=
  ⟨⟨515061586, 9663676416⟩, 30, [], 30⟩

theorem line1746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 515061586 9663676416 :=
  path (face J) hinv route1746 (by decide +kernel)

/-- n = 447444 (mod 8388608): B = 515455570 (mod 9663676416), clock 30, endpoint 20664812 + 387420489 z. -/
def route1747 : Chain :=
  ⟨⟨515455570, 9663676416⟩, 30, [], 30⟩

theorem line1747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 515455570 9663676416 :=
  path (face J) hinv route1747 (by decide +kernel)

/-- n = 447623 (mod 8388608): B = 515661778 (mod 9663676416), clock 30, endpoint 62019236 + 1162261467 z. -/
def route1748 : Chain :=
  ⟨⟨515661778, 9663676416⟩, 30, [], 30⟩

theorem line1748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 515661778 9663676416 :=
  path (face J) hinv route1748 (by decide +kernel)

/-- n = 447634 (mod 8388608): B = 515674450 (mod 9663676416), clock 30, endpoint 20673587 + 387420489 z. -/
def route1749 : Chain :=
  ⟨⟨515674450, 9663676416⟩, 30, [], 30⟩

theorem line1749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 515674450 9663676416 :=
  path (face J) hinv route1749 (by decide +kernel)

/-- n = 448350 (mod 8388608): B = 516499282 (mod 9663676416), clock 30, endpoint 6902219 + 129140163 z. -/
def route1750 : Chain :=
  ⟨⟨516499282, 9663676416⟩, 30, [], 30⟩

theorem line1750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 516499282 9663676416 :=
  path (face J) hinv route1750 (by decide +kernel)

/-- n = 448406 (mod 8388608): B = 516563794 (mod 9663676416), clock 30, endpoint 62127722 + 1162261467 z. -/
def route1751 : Chain :=
  ⟨⟨516563794, 9663676416⟩, 30, [], 30⟩

theorem line1751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 516563794 9663676416 :=
  path (face J) hinv route1751 (by decide +kernel)

/-- n = 448942 (mod 8388608): B = 517181266 (mod 9663676416), clock 30, endpoint 1679453615 + 31381059609 z. -/
def route1752 : Chain :=
  ⟨⟨517181266, 9663676416⟩, 30, [], 30⟩

theorem line1752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 517181266 9663676416 :=
  path (face J) hinv route1752 (by decide +kernel)

/-- n = 448944 (mod 8388608): B = 517183570 (mod 9663676416), clock 30, endpoint 6911363 + 129140163 z. -/
def route1753 : Chain :=
  ⟨⟨517183570, 9663676416⟩, 30, [], 30⟩

theorem line1753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 517183570 9663676416 :=
  path (face J) hinv route1753 (by decide +kernel)

/-- n = 449407 (mod 8388608): B = 517716946 (mod 9663676416), clock 30, endpoint 6918491 + 129140163 z. -/
def route1754 : Chain :=
  ⟨⟨517716946, 9663676416⟩, 30, [], 30⟩

theorem line1754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 517716946 9663676416 :=
  path (face J) hinv route1754 (by decide +kernel)

/-- n = 449628 (mod 8388608): B = 517971538 (mod 9663676416), clock 30, endpoint 6921893 + 129140163 z. -/
def route1755 : Chain :=
  ⟨⟨517971538, 9663676416⟩, 30, [], 30⟩

theorem line1755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 517971538 9663676416 :=
  path (face J) hinv route1755 (by decide +kernel)

/-- n = 449672 (mod 8388608): B = 518022226 (mod 9663676416), clock 30, endpoint 62303129 + 1162261467 z. -/
def route1756 : Chain :=
  ⟨⟨518022226, 9663676416⟩, 30, [], 30⟩

theorem line1756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 518022226 9663676416 :=
  path (face J) hinv route1756 (by decide +kernel)

/-- n = 449918 (mod 8388608): B = 518305618 (mod 9663676416), clock 30, endpoint 62337215 + 1162261467 z. -/
def route1757 : Chain :=
  ⟨⟨518305618, 9663676416⟩, 30, [], 30⟩

theorem line1757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 518305618 9663676416 :=
  path (face J) hinv route1757 (by decide +kernel)

/-- n = 450036 (mod 8388608): B = 518441554 (mod 9663676416), clock 30, endpoint 20784521 + 387420489 z. -/
def route1758 : Chain :=
  ⟨⟨518441554, 9663676416⟩, 30, [], 30⟩

theorem line1758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 518441554 9663676416 :=
  path (face J) hinv route1758 (by decide +kernel)

/-- n = 450126 (mod 8388608): B = 518545234 (mod 9663676416), clock 30, endpoint 187098095 + 3486784401 z. -/
def route1759 : Chain :=
  ⟨⟨518545234, 9663676416⟩, 30, [], 30⟩

theorem line1759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 518545234 9663676416 :=
  path (face J) hinv route1759 (by decide +kernel)

/-- n = 450837 (mod 8388608): B = 519364306 (mod 9663676416), clock 30, endpoint 62464547 + 1162261467 z. -/
def route1760 : Chain :=
  ⟨⟨519364306, 9663676416⟩, 30, [], 30⟩

theorem line1760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 519364306 9663676416 :=
  path (face J) hinv route1760 (by decide +kernel)

/-- n = 450946 (mod 8388608): B = 519489874 (mod 9663676416), clock 30, endpoint 187438934 + 3486784401 z. -/
def route1761 : Chain :=
  ⟨⟨519489874, 9663676416⟩, 30, [], 30⟩

theorem line1761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 519489874 9663676416 :=
  path (face J) hinv route1761 (by decide +kernel)

/-- n = 450996 (mod 8388608): B = 519547474 (mod 9663676416), clock 30, endpoint 6942953 + 129140163 z. -/
def route1762 : Chain :=
  ⟨⟨519547474, 9663676416⟩, 30, [], 30⟩

theorem line1762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 519547474 9663676416 :=
  path (face J) hinv route1762 (by decide +kernel)

/-- n = 451166 (mod 8388608): B = 519743314 (mod 9663676416), clock 30, endpoint 562591136 + 10460353203 z. -/
def route1763 : Chain :=
  ⟨⟨519743314, 9663676416⟩, 30, [], 30⟩

theorem line1763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 519743314 9663676416 :=
  path (face J) hinv route1763 (by decide +kernel)

/-- n = 451285 (mod 8388608): B = 519880402 (mod 9663676416), clock 30, endpoint 2315801 + 43046721 z. -/
def route1764 : Chain :=
  ⟨⟨519880402, 9663676416⟩, 30, [], 30⟩

theorem line1764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 519880402 9663676416 :=
  path (face J) hinv route1764 (by decide +kernel)

/-- n = 451457 (mod 8388608): B = 520078546 (mod 9663676416), clock 30, endpoint 20850149 + 387420489 z. -/
def route1765 : Chain :=
  ⟨⟨520078546, 9663676416⟩, 30, [], 30⟩

theorem line1765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 520078546 9663676416 :=
  path (face J) hinv route1765 (by decide +kernel)

/-- n = 451616 (mod 8388608): B = 520261714 (mod 9663676416), clock 30, endpoint 62572475 + 1162261467 z. -/
def route1766 : Chain :=
  ⟨⟨520261714, 9663676416⟩, 30, [], 30⟩

theorem line1766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 520261714 9663676416 :=
  path (face J) hinv route1766 (by decide +kernel)

/-- n = 451906 (mod 8388608): B = 520595794 (mod 9663676416), clock 30, endpoint 187837967 + 3486784401 z. -/
def route1767 : Chain :=
  ⟨⟨520595794, 9663676416⟩, 30, [], 30⟩

theorem line1767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 520595794 9663676416 :=
  path (face J) hinv route1767 (by decide +kernel)

/-- n = 451978 (mod 8388608): B = 520678738 (mod 9663676416), clock 30, endpoint 187867892 + 3486784401 z. -/
def route1768 : Chain :=
  ⟨⟨520678738, 9663676416⟩, 30, [], 30⟩

theorem line1768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 520678738 9663676416 :=
  path (face J) hinv route1768 (by decide +kernel)

/-- n = 452700 (mod 8388608): B = 521510482 (mod 9663676416), clock 30, endpoint 62722667 + 1162261467 z. -/
def route1769 : Chain :=
  ⟨⟨521510482, 9663676416⟩, 30, [], 30⟩

theorem line1769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 521510482 9663676416 :=
  path (face J) hinv route1769 (by decide +kernel)

/-- n = 453015 (mod 8388608): B = 521873362 (mod 9663676416), clock 30, endpoint 188298929 + 3486784401 z. -/
def route1770 : Chain :=
  ⟨⟨521873362, 9663676416⟩, 30, [], 30⟩

theorem line1770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 521873362 9663676416 :=
  path (face J) hinv route1770 (by decide +kernel)

/-- n = 453167 (mod 8388608): B = 522048466 (mod 9663676416), clock 30, endpoint 20929124 + 387420489 z. -/
def route1771 : Chain :=
  ⟨⟨522048466, 9663676416⟩, 30, [], 30⟩

theorem line1771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 522048466 9663676416 :=
  path (face J) hinv route1771 (by decide +kernel)

/-- n = 453487 (mod 8388608): B = 522417106 (mod 9663676416), clock 30, endpoint 188495120 + 3486784401 z. -/
def route1772 : Chain :=
  ⟨⟨522417106, 9663676416⟩, 30, [], 30⟩

theorem line1772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 522417106 9663676416 :=
  path (face J) hinv route1772 (by decide +kernel)

/-- n = 453957 (mod 8388608): B = 522958546 (mod 9663676416), clock 30, endpoint 6988538 + 129140163 z. -/
def route1773 : Chain :=
  ⟨⟨522958546, 9663676416⟩, 30, [], 30⟩

theorem line1773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 522958546 9663676416 :=
  path (face J) hinv route1773 (by decide +kernel)

/-- n = 454038 (mod 8388608): B = 523051858 (mod 9663676416), clock 30, endpoint 62908049 + 1162261467 z. -/
def route1774 : Chain :=
  ⟨⟨523051858, 9663676416⟩, 30, [], 30⟩

theorem line1774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 523051858 9663676416 :=
  path (face J) hinv route1774 (by decide +kernel)

/-- n = 454079 (mod 8388608): B = 523099090 (mod 9663676416), clock 30, endpoint 20971244 + 387420489 z. -/
def route1775 : Chain :=
  ⟨⟨523099090, 9663676416⟩, 30, [], 30⟩

theorem line1775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 523099090 9663676416 :=
  path (face J) hinv route1775 (by decide +kernel)

/-- n = 454383 (mod 8388608): B = 523449298 (mod 9663676416), clock 30, endpoint 20985284 + 387420489 z. -/
def route1776 : Chain :=
  ⟨⟨523449298, 9663676416⟩, 30, [], 30⟩

theorem line1776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 523449298 9663676416 :=
  path (face J) hinv route1776 (by decide +kernel)

/-- n = 454574 (mod 8388608): B = 523669330 (mod 9663676416), clock 30, endpoint 188946938 + 3486784401 z. -/
def route1777 : Chain :=
  ⟨⟨523669330, 9663676416⟩, 30, [], 30⟩

theorem line1777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 523669330 9663676416 :=
  path (face J) hinv route1777 (by decide +kernel)

/-- n = 454695 (mod 8388608): B = 523808722 (mod 9663676416), clock 30, endpoint 20999693 + 387420489 z. -/
def route1778 : Chain :=
  ⟨⟨523808722, 9663676416⟩, 30, [], 30⟩

theorem line1778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 523808722 9663676416 :=
  path (face J) hinv route1778 (by decide +kernel)

/-- n = 454707 (mod 8388608): B = 523822546 (mod 9663676416), clock 30, endpoint 567006662 + 10460353203 z. -/
def route1779 : Chain :=
  ⟨⟨523822546, 9663676416⟩, 30, [], 30⟩

theorem line1779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 523822546 9663676416 :=
  path (face J) hinv route1779 (by decide +kernel)

/-- n = 454727 (mod 8388608): B = 523845586 (mod 9663676416), clock 30, endpoint 7000391 + 129140163 z. -/
def route1780 : Chain :=
  ⟨⟨523845586, 9663676416⟩, 30, [], 30⟩

theorem line1780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 523845586 9663676416 :=
  path (face J) hinv route1780 (by decide +kernel)

/-- n = 455047 (mod 8388608): B = 524214226 (mod 9663676416), clock 30, endpoint 2335106 + 43046721 z. -/
def route1781 : Chain :=
  ⟨⟨524214226, 9663676416⟩, 30, [], 30⟩

theorem line1781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 524214226 9663676416 :=
  path (face J) hinv route1781 (by decide +kernel)

/-- n = 455069 (mod 8388608): B = 524239570 (mod 9663676416), clock 30, endpoint 7005656 + 129140163 z. -/
def route1782 : Chain :=
  ⟨⟨524239570, 9663676416⟩, 30, [], 30⟩

theorem line1782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 524239570 9663676416 :=
  path (face J) hinv route1782 (by decide +kernel)

/-- n = 455102 (mod 8388608): B = 524277586 (mod 9663676416), clock 30, endpoint 63055469 + 1162261467 z. -/
def route1783 : Chain :=
  ⟨⟨524277586, 9663676416⟩, 30, [], 30⟩

theorem line1783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 524277586 9663676416 :=
  path (face J) hinv route1783 (by decide +kernel)

/-- n = 455317 (mod 8388608): B = 524525266 (mod 9663676416), clock 30, endpoint 2336492 + 43046721 z. -/
def route1784 : Chain :=
  ⟨⟨524525266, 9663676416⟩, 30, [], 30⟩

theorem line1784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 524525266 9663676416 :=
  path (face J) hinv route1784 (by decide +kernel)

/-- n = 455440 (mod 8388608): B = 524666962 (mod 9663676416), clock 30, endpoint 21034100 + 387420489 z. -/
def route1785 : Chain :=
  ⟨⟨524666962, 9663676416⟩, 30, [], 30⟩

theorem line1785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 524666962 9663676416 :=
  path (face J) hinv route1785 (by decide +kernel)

/-- n = 455630 (mod 8388608): B = 524885842 (mod 9663676416), clock 30, endpoint 21042875 + 387420489 z. -/
def route1786 : Chain :=
  ⟨⟨524885842, 9663676416⟩, 30, [], 30⟩

theorem line1786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 524885842 9663676416 :=
  path (face J) hinv route1786 (by decide +kernel)

/-- n = 455744 (mod 8388608): B = 525017170 (mod 9663676416), clock 30, endpoint 21048140 + 387420489 z. -/
def route1787 : Chain :=
  ⟨⟨525017170, 9663676416⟩, 30, [], 30⟩

theorem line1787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 525017170 9663676416 :=
  path (face J) hinv route1787 (by decide +kernel)

/-- n = 456437 (mod 8388608): B = 525815506 (mod 9663676416), clock 30, endpoint 7026716 + 129140163 z. -/
def route1788 : Chain :=
  ⟨⟨525815506, 9663676416⟩, 30, [], 30⟩

theorem line1788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 525815506 9663676416 :=
  path (face J) hinv route1788 (by decide +kernel)

/-- n = 456955 (mod 8388608): B = 526412242 (mod 9663676416), clock 30, endpoint 7034690 + 129140163 z. -/
def route1789 : Chain :=
  ⟨⟨526412242, 9663676416⟩, 30, [], 30⟩

theorem line1789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 526412242 9663676416 :=
  path (face J) hinv route1789 (by decide +kernel)

/-- n = 457373 (mod 8388608): B = 526893778 (mod 9663676416), clock 30, endpoint 7041125 + 129140163 z. -/
def route1790 : Chain :=
  ⟨⟨526893778, 9663676416⟩, 30, [], 30⟩

theorem line1790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 526893778 9663676416 :=
  path (face J) hinv route1790 (by decide +kernel)

/-- n = 458051 (mod 8388608): B = 527674834 (mod 9663676416), clock 30, endpoint 63464060 + 1162261467 z. -/
def route1791 : Chain :=
  ⟨⟨527674834, 9663676416⟩, 30, [], 30⟩

theorem line1791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 527674834 9663676416 :=
  path (face J) hinv route1791 (by decide +kernel)

/-- n = 458147 (mod 8388608): B = 527785426 (mod 9663676416), clock 30, endpoint 7053041 + 129140163 z. -/
def route1792 : Chain :=
  ⟨⟨527785426, 9663676416⟩, 30, [], 30⟩

theorem line1792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 527785426 9663676416 :=
  path (face J) hinv route1792 (by decide +kernel)

/-- n = 458366 (mod 8388608): B = 528037714 (mod 9663676416), clock 30, endpoint 21169235 + 387420489 z. -/
def route1793 : Chain :=
  ⟨⟨528037714, 9663676416⟩, 30, [], 30⟩

theorem line1793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 528037714 9663676416 :=
  path (face J) hinv route1793 (by decide +kernel)

/-- n = 458399 (mod 8388608): B = 528075730 (mod 9663676416), clock 30, endpoint 7056920 + 129140163 z. -/
def route1794 : Chain :=
  ⟨⟨528075730, 9663676416⟩, 30, [], 30⟩

theorem line1794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 528075730 9663676416 :=
  path (face J) hinv route1794 (by decide +kernel)

/-- n = 458489 (mod 8388608): B = 528179410 (mod 9663676416), clock 30, endpoint 7058306 + 129140163 z. -/
def route1795 : Chain :=
  ⟨⟨528179410, 9663676416⟩, 30, [], 30⟩

theorem line1795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 528179410 9663676416 :=
  path (face J) hinv route1795 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow1Depth23A
