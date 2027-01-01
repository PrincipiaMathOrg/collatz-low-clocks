import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,11) depth 16: 76 merged classes

Row (2,11) is `B = 93970 + 1179648 n` (mali's V J map n-70e7a5cbda).
Depth <= 15 merged classes were formalized separately
(UnifiedMergedRow11Depth15 n-4c4de46276 and earlier batches); these are the
minimal equal-clock merged classes at depth 16, excluding largest
subclasses:
n = 307, 1155, 2155, 2795, 4274, 4787, 6131, 6221, 6706, 6969, 7218, 7757, 7771, 8835, 8841, 11625, 11945, 12146, 12841, 16178, 16233, 17417, 18953, 19884, 20946, 20955, 21193, 23637, 23922, 24913, 25535, 25610, 27147, 28523, 30258, 30502, 30898, 31145, 31219, 31499, 32745, 33499, 34827, 37353, 38249, 41707, 42163, 44139, 44651, 45987, 46653, 47273, 47409, 47579, 47785, 49257, 49763, 51537, 52159, 53611, 55290, 55590, 55671, 55987, 56626, 56834, 57577, 57609, 57939, 58453, 58587, 61177, 63043, 63826, 63977, 64825 (mod 65536).
Arms `B` and `9B-1` meet at equal clock 33, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 76/65536 of row parameter,
pairwise disjoint, disjoint from depth <= 15 classes and from
mali's largest paid row-11 class `n = 59 (mod 64)` (further
depth-16 minimal classes excluded as largest subclasses are listed
in the note). Ternary overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow11Depth16
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 307 (mod 65536): B = 362245906 (mod 77309411328), clock 33, endpoint 605108 + 129140163 z. -/
def route0 : Chain :=
  ⟨⟨362245906, 77309411328⟩, 33, [], 33⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 362245906 77309411328 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 1155 (mod 65536): B = 1362587410 (mod 77309411328), clock 33, endpoint 2276111 + 129140163 z. -/
def route1 : Chain :=
  ⟨⟨1362587410, 77309411328⟩, 33, [], 33⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1362587410 77309411328 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 2155 (mod 65536): B = 2542235410 (mod 77309411328), clock 33, endpoint 4246634 + 129140163 z. -/
def route2 : Chain :=
  ⟨⟨2542235410, 77309411328⟩, 33, [], 33⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2542235410 77309411328 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 2795 (mod 65536): B = 3297210130 (mod 77309411328), clock 33, endpoint 5507768 + 129140163 z. -/
def route3 : Chain :=
  ⟨⟨3297210130, 77309411328⟩, 33, [], 33⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3297210130 77309411328 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 4274 (mod 65536): B = 5041909522 (mod 77309411328), clock 33, endpoint 25266512 + 387420489 z. -/
def route4 : Chain :=
  ⟨⟨5041909522, 77309411328⟩, 33, [], 33⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5041909522 77309411328 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 4787 (mod 65536): B = 5647068946 (mod 77309411328), clock 33, endpoint 3144350 + 43046721 z. -/
def route5 : Chain :=
  ⟨⟨5647068946, 77309411328⟩, 33, [], 33⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5647068946 77309411328 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 6131 (mod 65536): B = 7232515858 (mod 77309411328), clock 33, endpoint 12081431 + 129140163 z. -/
def route6 : Chain :=
  ⟨⟨7232515858, 77309411328⟩, 33, [], 33⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7232515858 77309411328 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 6221 (mod 65536): B = 7338684178 (mod 77309411328), clock 33, endpoint 36776333 + 387420489 z. -/
def route7 : Chain :=
  ⟨⟨7338684178, 77309411328⟩, 33, [], 33⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7338684178 77309411328 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 6706 (mod 65536): B = 7910813458 (mod 77309411328), clock 33, endpoint 39643445 + 387420489 z. -/
def route8 : Chain :=
  ⟨⟨7910813458, 77309411328⟩, 33, [], 33⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7910813458 77309411328 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 6969 (mod 65536): B = 8221060882 (mod 77309411328), clock 33, endpoint 41198186 + 387420489 z. -/
def route9 : Chain :=
  ⟨⟨8221060882, 77309411328⟩, 33, [], 33⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8221060882 77309411328 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 7218 (mod 65536): B = 8514793234 (mod 77309411328), clock 33, endpoint 4741130 + 43046721 z. -/
def route10 : Chain :=
  ⟨⟨8514793234, 77309411328⟩, 33, [], 33⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8514793234 77309411328 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 7757 (mod 65536): B = 9150623506 (mod 77309411328), clock 33, endpoint 137569502 + 1162261467 z. -/
def route11 : Chain :=
  ⟨⟨9150623506, 77309411328⟩, 33, [], 33⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9150623506 77309411328 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 7771 (mod 65536): B = 9167138578 (mod 77309411328), clock 33, endpoint 15313088 + 129140163 z. -/
def route12 : Chain :=
  ⟨⟨9167138578, 77309411328⟩, 33, [], 33⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9167138578 77309411328 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 8835 (mod 65536): B = 10422284050 (mod 77309411328), clock 33, endpoint 52229171 + 387420489 z. -/
def route13 : Chain :=
  ⟨⟨10422284050, 77309411328⟩, 33, [], 33⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10422284050 77309411328 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 8841 (mod 65536): B = 10429361938 (mod 77309411328), clock 33, endpoint 52264640 + 387420489 z. -/
def route14 : Chain :=
  ⟨⟨10429361938, 77309411328⟩, 33, [], 33⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10429361938 77309411328 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 11625 (mod 65536): B = 13713501970 (mod 77309411328), clock 33, endpoint 68722445 + 387420489 z. -/
def route15 : Chain :=
  ⟨⟨13713501970, 77309411328⟩, 33, [], 33⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13713501970 77309411328 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 11945 (mod 65536): B = 14090989330 (mod 77309411328), clock 33, endpoint 70614146 + 387420489 z. -/
def route16 : Chain :=
  ⟨⟨14090989330, 77309411328⟩, 33, [], 33⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14090989330 77309411328 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 12146 (mod 65536): B = 14328098578 (mod 77309411328), clock 33, endpoint 71802371 + 387420489 z. -/
def route17 : Chain :=
  ⟨⟨14328098578, 77309411328⟩, 33, [], 33⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14328098578 77309411328 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 12841 (mod 65536): B = 15147953938 (mod 77309411328), clock 33, endpoint 25303637 + 129140163 z. -/
def route18 : Chain :=
  ⟨⟨15147953938, 77309411328⟩, 33, [], 33⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15147953938 77309411328 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 16178 (mod 65536): B = 19084439314 (mod 77309411328), clock 33, endpoint 31879271 + 129140163 z. -/
def route19 : Chain :=
  ⟨⟨19084439314, 77309411328⟩, 33, [], 33⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19084439314 77309411328 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 16233 (mod 65536): B = 19149319954 (mod 77309411328), clock 33, endpoint 287888843 + 1162261467 z. -/
def route20 : Chain :=
  ⟨⟨19149319954, 77309411328⟩, 33, [], 33⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19149319954 77309411328 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 17417 (mod 65536): B = 20546023186 (mod 77309411328), clock 33, endpoint 102962243 + 387420489 z. -/
def route21 : Chain :=
  ⟨⟨20546023186, 77309411328⟩, 33, [], 33⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20546023186 77309411328 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 18953 (mod 65536): B = 22357962514 (mod 77309411328), clock 33, endpoint 336127232 + 1162261467 z. -/
def route22 : Chain :=
  ⟨⟨22357962514, 77309411328⟩, 33, [], 33⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22357962514 77309411328 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 19884 (mod 65536): B = 23456214802 (mod 77309411328), clock 33, endpoint 13060676 + 43046721 z. -/
def route23 : Chain :=
  ⟨⟨23456214802, 77309411328⟩, 33, [], 33⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23456214802 77309411328 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 20946 (mod 65536): B = 24709000978 (mod 77309411328), clock 33, endpoint 41274722 + 129140163 z. -/
def route24 : Chain :=
  ⟨⟨24709000978, 77309411328⟩, 33, [], 33⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24709000978 77309411328 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 20955 (mod 65536): B = 24719617810 (mod 77309411328), clock 33, endpoint 123877370 + 387420489 z. -/
def route25 : Chain :=
  ⟨⟨24719617810, 77309411328⟩, 33, [], 33⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24719617810 77309411328 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 21193 (mod 65536): B = 25000374034 (mod 77309411328), clock 33, endpoint 125284322 + 387420489 z. -/
def route26 : Chain :=
  ⟨⟨25000374034, 77309411328⟩, 33, [], 33⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25000374034 77309411328 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 23637 (mod 65536): B = 27883433746 (mod 77309411328), clock 33, endpoint 139732193 + 387420489 z. -/
def route27 : Chain :=
  ⟨⟨27883433746, 77309411328⟩, 33, [], 33⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27883433746 77309411328 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 23922 (mod 65536): B = 28219633426 (mod 77309411328), clock 33, endpoint 141416990 + 387420489 z. -/
def route28 : Chain :=
  ⟨⟨28219633426, 77309411328⟩, 33, [], 33⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28219633426 77309411328 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 24913 (mod 65536): B = 29388664594 (mod 77309411328), clock 33, endpoint 147275354 + 387420489 z. -/
def route29 : Chain :=
  ⟨⟨29388664594, 77309411328⟩, 33, [], 33⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29388664594 77309411328 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 25535 (mod 65536): B = 30122405650 (mod 77309411328), clock 33, endpoint 150952349 + 387420489 z. -/
def route30 : Chain :=
  ⟨⟨30122405650, 77309411328⟩, 33, [], 33⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30122405650 77309411328 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 25610 (mod 65536): B = 30210879250 (mod 77309411328), clock 33, endpoint 151395716 + 387420489 z. -/
def route31 : Chain :=
  ⟨⟨30210879250, 77309411328⟩, 33, [], 33⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30210879250 77309411328 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 27147 (mod 65536): B = 32023998226 (mod 77309411328), clock 33, endpoint 53493932 + 129140163 z. -/
def route32 : Chain :=
  ⟨⟨32023998226, 77309411328⟩, 33, [], 33⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32023998226 77309411328 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 28523 (mod 65536): B = 33647193874 (mod 77309411328), clock 33, endpoint 56205371 + 129140163 z. -/
def route33 : Chain :=
  ⟨⟨33647193874, 77309411328⟩, 33, [], 33⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33647193874 77309411328 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 30258 (mod 65536): B = 35693883154 (mod 77309411328), clock 33, endpoint 59624228 + 129140163 z. -/
def route34 : Chain :=
  ⟨⟨35693883154, 77309411328⟩, 33, [], 33⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35693883154 77309411328 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 30502 (mod 65536): B = 35981717266 (mod 77309411328), clock 33, endpoint 60105035 + 129140163 z. -/
def route35 : Chain :=
  ⟨⟨35981717266, 77309411328⟩, 33, [], 33⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35981717266 77309411328 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 30898 (mod 65536): B = 36448857874 (mod 77309411328), clock 33, endpoint 60885362 + 129140163 z. -/
def route36 : Chain :=
  ⟨⟨36448857874, 77309411328⟩, 33, [], 33⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36448857874 77309411328 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 31145 (mod 65536): B = 36740230930 (mod 77309411328), clock 33, endpoint 184116242 + 387420489 z. -/
def route37 : Chain :=
  ⟨⟨36740230930, 77309411328⟩, 33, [], 33⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36740230930 77309411328 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 31219 (mod 65536): B = 36827524882 (mod 77309411328), clock 33, endpoint 61517900 + 129140163 z. -/
def route38 : Chain :=
  ⟨⟨36827524882, 77309411328⟩, 33, [], 33⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36827524882 77309411328 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 31499 (mod 65536): B = 37157826322 (mod 77309411328), clock 33, endpoint 186208937 + 387420489 z. -/
def route39 : Chain :=
  ⟨⟨37157826322, 77309411328⟩, 33, [], 33⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37157826322 77309411328 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 32745 (mod 65536): B = 38627667730 (mod 77309411328), clock 33, endpoint 64524917 + 129140163 z. -/
def route40 : Chain :=
  ⟨⟨38627667730, 77309411328⟩, 33, [], 33⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38627667730 77309411328 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 33499 (mod 65536): B = 39517122322 (mod 77309411328), clock 33, endpoint 66010691 + 129140163 z. -/
def route41 : Chain :=
  ⟨⟨39517122322, 77309411328⟩, 33, [], 33⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39517122322 77309411328 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 34827 (mod 65536): B = 41083694866 (mod 77309411328), clock 33, endpoint 205882634 + 387420489 z. -/
def route42 : Chain :=
  ⟨⟨41083694866, 77309411328⟩, 33, [], 33⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41083694866 77309411328 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 37353 (mod 65536): B = 44063485714 (mod 77309411328), clock 33, endpoint 220815254 + 387420489 z. -/
def route43 : Chain :=
  ⟨⟨44063485714, 77309411328⟩, 33, [], 33⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44063485714 77309411328 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 38249 (mod 65536): B = 45120450322 (mod 77309411328), clock 33, endpoint 75370673 + 129140163 z. -/
def route44 : Chain :=
  ⟨⟨45120450322, 77309411328⟩, 33, [], 33⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45120450322 77309411328 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 41707 (mod 65536): B = 49199673106 (mod 77309411328), clock 33, endpoint 246554219 + 387420489 z. -/
def route45 : Chain :=
  ⟨⟨49199673106, 77309411328⟩, 33, [], 33⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49199673106 77309411328 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 42163 (mod 65536): B = 49737592594 (mod 77309411328), clock 33, endpoint 27694433 + 43046721 z. -/
def route46 : Chain :=
  ⟨⟨49737592594, 77309411328⟩, 33, [], 33⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49737592594 77309411328 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 44139 (mod 65536): B = 52068577042 (mod 77309411328), clock 33, endpoint 260931152 + 387420489 z. -/
def route47 : Chain :=
  ⟨⟨52068577042, 77309411328⟩, 33, [], 33⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52068577042 77309411328 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 44651 (mod 65536): B = 52672556818 (mod 77309411328), clock 33, endpoint 29328653 + 43046721 z. -/
def route48 : Chain :=
  ⟨⟨52672556818, 77309411328⟩, 33, [], 33⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52672556818 77309411328 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 45987 (mod 65536): B = 54248566546 (mod 77309411328), clock 33, endpoint 271855727 + 387420489 z. -/
def route49 : Chain :=
  ⟨⟨54248566546, 77309411328⟩, 33, [], 33⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54248566546 77309411328 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 46653 (mod 65536): B = 55034212114 (mod 77309411328), clock 33, endpoint 275792831 + 387420489 z. -/
def route50 : Chain :=
  ⟨⟨55034212114, 77309411328⟩, 33, [], 33⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55034212114 77309411328 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 47273 (mod 65536): B = 55765593874 (mod 77309411328), clock 33, endpoint 279458003 + 387420489 z. -/
def route51 : Chain :=
  ⟨⟨55765593874, 77309411328⟩, 33, [], 33⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55765593874 77309411328 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 47409 (mod 65536): B = 55926026002 (mod 77309411328), clock 33, endpoint 93420659 + 129140163 z. -/
def route52 : Chain :=
  ⟨⟨55926026002, 77309411328⟩, 33, [], 33⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55926026002 77309411328 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 47579 (mod 65536): B = 56126566162 (mod 77309411328), clock 33, endpoint 93755648 + 129140163 z. -/
def route53 : Chain :=
  ⟨⟨56126566162, 77309411328⟩, 33, [], 33⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56126566162 77309411328 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 47785 (mod 65536): B = 56369573650 (mod 77309411328), clock 33, endpoint 847454177 + 1162261467 z. -/
def route54 : Chain :=
  ⟨⟨56369573650, 77309411328⟩, 33, [], 33⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56369573650 77309411328 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 49257 (mod 65536): B = 58106015506 (mod 77309411328), clock 33, endpoint 97062185 + 129140163 z. -/
def route55 : Chain :=
  ⟨⟨58106015506, 77309411328⟩, 33, [], 33⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58106015506 77309411328 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 49763 (mod 65536): B = 58702917394 (mod 77309411328), clock 33, endpoint 294177806 + 387420489 z. -/
def route56 : Chain :=
  ⟨⟨58702917394, 77309411328⟩, 33, [], 33⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58702917394 77309411328 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 51537 (mod 65536): B = 60795612946 (mod 77309411328), clock 33, endpoint 101554976 + 129140163 z. -/
def route57 : Chain :=
  ⟨⟨60795612946, 77309411328⟩, 33, [], 33⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60795612946 77309411328 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 52159 (mod 65536): B = 61529354002 (mod 77309411328), clock 33, endpoint 102780641 + 129140163 z. -/
def route58 : Chain :=
  ⟨⟨61529354002, 77309411328⟩, 33, [], 33⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61529354002 77309411328 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 53611 (mod 65536): B = 63242202898 (mod 77309411328), clock 33, endpoint 105641840 + 129140163 z. -/
def route59 : Chain :=
  ⟨⟨63242202898, 77309411328⟩, 33, [], 33⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63242202898 77309411328 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 55290 (mod 65536): B = 65222831890 (mod 77309411328), clock 33, endpoint 326851040 + 387420489 z. -/
def route60 : Chain :=
  ⟨⟨65222831890, 77309411328⟩, 33, [], 33⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65222831890 77309411328 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 55590 (mod 65536): B = 65576726290 (mod 77309411328), clock 33, endpoint 109541504 + 129140163 z. -/
def route61 : Chain :=
  ⟨⟨65576726290, 77309411328⟩, 33, [], 33⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65576726290 77309411328 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 55671 (mod 65536): B = 65672277778 (mod 77309411328), clock 33, endpoint 109701116 + 129140163 z. -/
def route62 : Chain :=
  ⟨⟨65672277778, 77309411328⟩, 33, [], 33⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65672277778 77309411328 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 55987 (mod 65536): B = 66045046546 (mod 77309411328), clock 33, endpoint 110323802 + 129140163 z. -/
def route63 : Chain :=
  ⟨⟨66045046546, 77309411328⟩, 33, [], 33⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66045046546 77309411328 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 56626 (mod 65536): B = 66798841618 (mod 77309411328), clock 33, endpoint 111582965 + 129140163 z. -/
def route64 : Chain :=
  ⟨⟨66798841618, 77309411328⟩, 33, [], 33⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66798841618 77309411328 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 56834 (mod 65536): B = 67044208402 (mod 77309411328), clock 33, endpoint 111992834 + 129140163 z. -/
def route65 : Chain :=
  ⟨⟨67044208402, 77309411328⟩, 33, [], 33⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67044208402 77309411328 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 57577 (mod 65536): B = 67920686866 (mod 77309411328), clock 33, endpoint 340370795 + 387420489 z. -/
def route66 : Chain :=
  ⟨⟨67920686866, 77309411328⟩, 33, [], 33⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67920686866 77309411328 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 57609 (mod 65536): B = 67958435602 (mod 77309411328), clock 33, endpoint 1021679894 + 1162261467 z. -/
def route67 : Chain :=
  ⟨⟨67958435602, 77309411328⟩, 33, [], 33⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67958435602 77309411328 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 57939 (mod 65536): B = 68347719442 (mod 77309411328), clock 33, endpoint 38056754 + 43046721 z. -/
def route68 : Chain :=
  ⟨⟨68347719442, 77309411328⟩, 33, [], 33⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68347719442 77309411328 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 58453 (mod 65536): B = 68954058514 (mod 77309411328), clock 33, endpoint 1036647983 + 1162261467 z. -/
def route69 : Chain :=
  ⟨⟨68954058514, 77309411328⟩, 33, [], 33⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68954058514 77309411328 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 58587 (mod 65536): B = 69112131346 (mod 77309411328), clock 33, endpoint 115447160 + 129140163 z. -/
def route70 : Chain :=
  ⟨⟨69112131346, 77309411328⟩, 33, [], 33⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69112131346 77309411328 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 61177 (mod 65536): B = 72167419666 (mod 77309411328), clock 33, endpoint 361652438 + 387420489 z. -/
def route71 : Chain :=
  ⟨⟨72167419666, 77309411328⟩, 33, [], 33⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72167419666 77309411328 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 63043 (mod 65536): B = 74368642834 (mod 77309411328), clock 33, endpoint 372683423 + 387420489 z. -/
def route72 : Chain :=
  ⟨⟨74368642834, 77309411328⟩, 33, [], 33⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74368642834 77309411328 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 63826 (mod 65536): B = 75292307218 (mod 77309411328), clock 33, endpoint 125770727 + 129140163 z. -/
def route73 : Chain :=
  ⟨⟨75292307218, 77309411328⟩, 33, [], 33⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75292307218 77309411328 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 63977 (mod 65536): B = 75470434066 (mod 77309411328), clock 33, endpoint 126068276 + 129140163 z. -/
def route74 : Chain :=
  ⟨⟨75470434066, 77309411328⟩, 33, [], 33⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75470434066 77309411328 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 64825 (mod 65536): B = 76470775570 (mod 77309411328), clock 33, endpoint 127739279 + 129140163 z. -/
def route75 : Chain :=
  ⟨⟨76470775570, 77309411328⟩, 33, [], 33⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76470775570 77309411328 :=
  path (face J) hinv route75 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow11Depth16
