import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,1) depth 23 J: 1796 of 32315 merged classes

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

namespace CollatzConjecture.UnifiedMergedRow1Depth23J
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 4195081 (mod 8388608): B = 4832733394 (mod 9663676416), clock 30, endpoint 193746134 + 387420489 z. -/
def route0 : Chain :=
  ⟨⟨4832733394, 9663676416⟩, 30, [], 30⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4832733394 9663676416 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 4195089 (mod 8388608): B = 4832742610 (mod 9663676416), clock 30, endpoint 193746503 + 387420489 z. -/
def route1 : Chain :=
  ⟨⟨4832742610, 9663676416⟩, 30, [], 30⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4832742610 9663676416 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 4195735 (mod 8388608): B = 4833486802 (mod 9663676416), clock 30, endpoint 193776338 + 387420489 z. -/
def route2 : Chain :=
  ⟨⟨4833486802, 9663676416⟩, 30, [], 30⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4833486802 9663676416 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 4196181 (mod 8388608): B = 4834000594 (mod 9663676416), clock 30, endpoint 193796936 + 387420489 z. -/
def route3 : Chain :=
  ⟨⟨4834000594, 9663676416⟩, 30, [], 30⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4834000594 9663676416 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 4196191 (mod 8388608): B = 4834012114 (mod 9663676416), clock 30, endpoint 193797398 + 387420489 z. -/
def route4 : Chain :=
  ⟨⟨4834012114, 9663676416⟩, 30, [], 30⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4834012114 9663676416 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 4196398 (mod 8388608): B = 4834250578 (mod 9663676416), clock 30, endpoint 581420873 + 1162261467 z. -/
def route5 : Chain :=
  ⟨⟨4834250578, 9663676416⟩, 30, [], 30⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4834250578 9663676416 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 4196746 (mod 8388608): B = 4834651474 (mod 9663676416), clock 30, endpoint 193823030 + 387420489 z. -/
def route6 : Chain :=
  ⟨⟨4834651474, 9663676416⟩, 30, [], 30⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4834651474 9663676416 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 4196968 (mod 8388608): B = 4834907218 (mod 9663676416), clock 30, endpoint 581499848 + 1162261467 z. -/
def route7 : Chain :=
  ⟨⟨4834907218, 9663676416⟩, 30, [], 30⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4834907218 9663676416 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 4197131 (mod 8388608): B = 4835094994 (mod 9663676416), clock 30, endpoint 193840811 + 387420489 z. -/
def route8 : Chain :=
  ⟨⟨4835094994, 9663676416⟩, 30, [], 30⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4835094994 9663676416 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 4197395 (mod 8388608): B = 4835399122 (mod 9663676416), clock 30, endpoint 1744677029 + 3486784401 z. -/
def route9 : Chain :=
  ⟨⟨4835399122, 9663676416⟩, 30, [], 30⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4835399122 9663676416 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 4198527 (mod 8388608): B = 4836703186 (mod 9663676416), clock 30, endpoint 64635095 + 129140163 z. -/
def route10 : Chain :=
  ⟨⟨4836703186, 9663676416⟩, 30, [], 30⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4836703186 9663676416 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 4198959 (mod 8388608): B = 4837200850 (mod 9663676416), clock 30, endpoint 64641746 + 129140163 z. -/
def route11 : Chain :=
  ⟨⟨4837200850, 9663676416⟩, 30, [], 30⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4837200850 9663676416 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 4199045 (mod 8388608): B = 4837299922 (mod 9663676416), clock 30, endpoint 581787623 + 1162261467 z. -/
def route12 : Chain :=
  ⟨⟨4837299922, 9663676416⟩, 30, [], 30⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4837299922 9663676416 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 4199173 (mod 8388608): B = 4837447378 (mod 9663676416), clock 30, endpoint 64645040 + 129140163 z. -/
def route13 : Chain :=
  ⟨⟨4837447378, 9663676416⟩, 30, [], 30⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4837447378 9663676416 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 4199380 (mod 8388608): B = 4837685842 (mod 9663676416), clock 30, endpoint 5236506326 + 10460353203 z. -/
def route14 : Chain :=
  ⟨⟨4837685842, 9663676416⟩, 30, [], 30⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4837685842 9663676416 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 4199507 (mod 8388608): B = 4837832146 (mod 9663676416), clock 30, endpoint 21550061 + 43046721 z. -/
def route15 : Chain :=
  ⟨⟨4837832146, 9663676416⟩, 30, [], 30⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4837832146 9663676416 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 4199855 (mod 8388608): B = 4838233042 (mod 9663676416), clock 30, endpoint 1745699546 + 3486784401 z. -/
def route16 : Chain :=
  ⟨⟨4838233042, 9663676416⟩, 30, [], 30⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4838233042 9663676416 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 4200083 (mod 8388608): B = 4838495698 (mod 9663676416), clock 30, endpoint 1745794316 + 3486784401 z. -/
def route17 : Chain :=
  ⟨⟨4838495698, 9663676416⟩, 30, [], 30⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4838495698 9663676416 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 4200166 (mod 8388608): B = 4838591314 (mod 9663676416), clock 30, endpoint 193980980 + 387420489 z. -/
def route18 : Chain :=
  ⟨⟨4838591314, 9663676416⟩, 30, [], 30⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4838591314 9663676416 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 4200213 (mod 8388608): B = 4838645458 (mod 9663676416), clock 30, endpoint 64661051 + 129140163 z. -/
def route19 : Chain :=
  ⟨⟨4838645458, 9663676416⟩, 30, [], 30⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4838645458 9663676416 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 4200249 (mod 8388608): B = 4838686930 (mod 9663676416), clock 30, endpoint 193984814 + 387420489 z. -/
def route20 : Chain :=
  ⟨⟨4838686930, 9663676416⟩, 30, [], 30⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4838686930 9663676416 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 4200470 (mod 8388608): B = 4838941522 (mod 9663676416), clock 30, endpoint 193995020 + 387420489 z. -/
def route21 : Chain :=
  ⟨⟨4838941522, 9663676416⟩, 30, [], 30⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4838941522 9663676416 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 4200472 (mod 8388608): B = 4838943826 (mod 9663676416), clock 30, endpoint 581985335 + 1162261467 z. -/
def route22 : Chain :=
  ⟨⟨4838943826, 9663676416⟩, 30, [], 30⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4838943826 9663676416 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 4200691 (mod 8388608): B = 4839196114 (mod 9663676416), clock 30, endpoint 1746047036 + 3486784401 z. -/
def route23 : Chain :=
  ⟨⟨4839196114, 9663676416⟩, 30, [], 30⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4839196114 9663676416 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 4200869 (mod 8388608): B = 4839401170 (mod 9663676416), clock 30, endpoint 582040343 + 1162261467 z. -/
def route24 : Chain :=
  ⟨⟨4839401170, 9663676416⟩, 30, [], 30⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4839401170 9663676416 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 4200888 (mod 8388608): B = 4839423058 (mod 9663676416), clock 30, endpoint 194014325 + 387420489 z. -/
def route25 : Chain :=
  ⟨⟨4839423058, 9663676416⟩, 30, [], 30⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4839423058 9663676416 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 4201042 (mod 8388608): B = 4839600466 (mod 9663676416), clock 30, endpoint 582064310 + 1162261467 z. -/
def route26 : Chain :=
  ⟨⟨4839600466, 9663676416⟩, 30, [], 30⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4839600466 9663676416 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 4201230 (mod 8388608): B = 4839817042 (mod 9663676416), clock 30, endpoint 194030120 + 387420489 z. -/
def route27 : Chain :=
  ⟨⟨4839817042, 9663676416⟩, 30, [], 30⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4839817042 9663676416 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 4201268 (mod 8388608): B = 4839860818 (mod 9663676416), clock 30, endpoint 194031875 + 387420489 z. -/
def route28 : Chain :=
  ⟨⟨4839860818, 9663676416⟩, 30, [], 30⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4839860818 9663676416 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 4201518 (mod 8388608): B = 4840148818 (mod 9663676416), clock 30, endpoint 1746390782 + 3486784401 z. -/
def route29 : Chain :=
  ⟨⟨4840148818, 9663676416⟩, 30, [], 30⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4840148818 9663676416 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 4201588 (mod 8388608): B = 4840229458 (mod 9663676416), clock 30, endpoint 1746419879 + 3486784401 z. -/
def route30 : Chain :=
  ⟨⟨4840229458, 9663676416⟩, 30, [], 30⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4840229458 9663676416 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 4201838 (mod 8388608): B = 4840517458 (mod 9663676416), clock 30, endpoint 194058200 + 387420489 z. -/
def route31 : Chain :=
  ⟨⟨4840517458, 9663676416⟩, 30, [], 30⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4840517458 9663676416 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 4202289 (mod 8388608): B = 4841037010 (mod 9663676416), clock 30, endpoint 64693010 + 129140163 z. -/
def route32 : Chain :=
  ⟨⟨4841037010, 9663676416⟩, 30, [], 30⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4841037010 9663676416 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 4202325 (mod 8388608): B = 4841078482 (mod 9663676416), clock 30, endpoint 1746726221 + 3486784401 z. -/
def route33 : Chain :=
  ⟨⟨4841078482, 9663676416⟩, 30, [], 30⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4841078482 9663676416 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 4202416 (mod 8388608): B = 4841183314 (mod 9663676416), clock 30, endpoint 194084894 + 387420489 z. -/
def route34 : Chain :=
  ⟨⟨4841183314, 9663676416⟩, 30, [], 30⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4841183314 9663676416 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 4202453 (mod 8388608): B = 4841225938 (mod 9663676416), clock 30, endpoint 582259808 + 1162261467 z. -/
def route35 : Chain :=
  ⟨⟨4841225938, 9663676416⟩, 30, [], 30⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4841225938 9663676416 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 4202610 (mod 8388608): B = 4841406802 (mod 9663676416), clock 30, endpoint 582281561 + 1162261467 z. -/
def route36 : Chain :=
  ⟨⟨4841406802, 9663676416⟩, 30, [], 30⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4841406802 9663676416 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 4202745 (mod 8388608): B = 4841562322 (mod 9663676416), clock 30, endpoint 64700030 + 129140163 z. -/
def route37 : Chain :=
  ⟨⟨4841562322, 9663676416⟩, 30, [], 30⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4841562322 9663676416 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 4202910 (mod 8388608): B = 4841752402 (mod 9663676416), clock 30, endpoint 194107709 + 387420489 z. -/
def route38 : Chain :=
  ⟨⟨4841752402, 9663676416⟩, 30, [], 30⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4841752402 9663676416 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 4203138 (mod 8388608): B = 4842015058 (mod 9663676416), clock 30, endpoint 194118239 + 387420489 z. -/
def route39 : Chain :=
  ⟨⟨4842015058, 9663676416⟩, 30, [], 30⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4842015058 9663676416 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 4203384 (mod 8388608): B = 4842298450 (mod 9663676416), clock 30, endpoint 582388805 + 1162261467 z. -/
def route40 : Chain :=
  ⟨⟨4842298450, 9663676416⟩, 30, [], 30⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4842298450 9663676416 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 4203480 (mod 8388608): B = 4842409042 (mod 9663676416), clock 30, endpoint 194134034 + 387420489 z. -/
def route41 : Chain :=
  ⟨⟨4842409042, 9663676416⟩, 30, [], 30⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4842409042 9663676416 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 4203760 (mod 8388608): B = 4842731602 (mod 9663676416), clock 30, endpoint 21571886 + 43046721 z. -/
def route42 : Chain :=
  ⟨⟨4842731602, 9663676416⟩, 30, [], 30⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4842731602 9663676416 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 4203864 (mod 8388608): B = 4842851410 (mod 9663676416), clock 30, endpoint 582455306 + 1162261467 z. -/
def route43 : Chain :=
  ⟨⟨4842851410, 9663676416⟩, 30, [], 30⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4842851410 9663676416 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 4204426 (mod 8388608): B = 4843498834 (mod 9663676416), clock 30, endpoint 582533171 + 1162261467 z. -/
def route44 : Chain :=
  ⟨⟨4843498834, 9663676416⟩, 30, [], 30⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4843498834 9663676416 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 4204979 (mod 8388608): B = 4844135890 (mod 9663676416), clock 30, endpoint 582609791 + 1162261467 z. -/
def route45 : Chain :=
  ⟨⟨4844135890, 9663676416⟩, 30, [], 30⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4844135890 9663676416 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 4205194 (mod 8388608): B = 4844383570 (mod 9663676416), clock 30, endpoint 582639581 + 1162261467 z. -/
def route46 : Chain :=
  ⟨⟨4844383570, 9663676416⟩, 30, [], 30⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4844383570 9663676416 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 4205322 (mod 8388608): B = 4844531026 (mod 9663676416), clock 30, endpoint 64739702 + 129140163 z. -/
def route47 : Chain :=
  ⟨⟨4844531026, 9663676416⟩, 30, [], 30⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4844531026 9663676416 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 4205734 (mod 8388608): B = 4845005650 (mod 9663676416), clock 30, endpoint 582714398 + 1162261467 z. -/
def route48 : Chain :=
  ⟨⟨4845005650, 9663676416⟩, 30, [], 30⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4845005650 9663676416 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 4205773 (mod 8388608): B = 4845050578 (mod 9663676416), clock 30, endpoint 194239934 + 387420489 z. -/
def route49 : Chain :=
  ⟨⟨4845050578, 9663676416⟩, 30, [], 30⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4845050578 9663676416 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 4205914 (mod 8388608): B = 4845213010 (mod 9663676416), clock 30, endpoint 582739337 + 1162261467 z. -/
def route50 : Chain :=
  ⟨⟨4845213010, 9663676416⟩, 30, [], 30⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4845213010 9663676416 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 4206512 (mod 8388608): B = 4845901906 (mod 9663676416), clock 30, endpoint 194274065 + 387420489 z. -/
def route51 : Chain :=
  ⟨⟨4845901906, 9663676416⟩, 30, [], 30⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4845901906 9663676416 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 4206576 (mod 8388608): B = 4845975634 (mod 9663676416), clock 30, endpoint 64759007 + 129140163 z. -/
def route52 : Chain :=
  ⟨⟨4845975634, 9663676416⟩, 30, [], 30⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4845975634 9663676416 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 4206922 (mod 8388608): B = 4846374226 (mod 9663676416), clock 30, endpoint 1748636993 + 3486784401 z. -/
def route53 : Chain :=
  ⟨⟨4846374226, 9663676416⟩, 30, [], 30⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4846374226 9663676416 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 4207417 (mod 8388608): B = 4846944466 (mod 9663676416), clock 30, endpoint 1748842751 + 3486784401 z. -/
def route54 : Chain :=
  ⟨⟨4846944466, 9663676416⟩, 30, [], 30⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4846944466 9663676416 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 4207815 (mod 8388608): B = 4847402962 (mod 9663676416), clock 30, endpoint 21592694 + 43046721 z. -/
def route55 : Chain :=
  ⟨⟨4847402962, 9663676416⟩, 30, [], 30⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4847402962 9663676416 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 4208778 (mod 8388608): B = 4848512338 (mod 9663676416), clock 30, endpoint 1749408455 + 3486784401 z. -/
def route56 : Chain :=
  ⟨⟨4848512338, 9663676416⟩, 30, [], 30⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4848512338 9663676416 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 4208899 (mod 8388608): B = 4848651730 (mod 9663676416), clock 30, endpoint 194384306 + 387420489 z. -/
def route57 : Chain :=
  ⟨⟨4848651730, 9663676416⟩, 30, [], 30⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4848651730 9663676416 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 4209048 (mod 8388608): B = 4848823378 (mod 9663676416), clock 30, endpoint 583173560 + 1162261467 z. -/
def route58 : Chain :=
  ⟨⟨4848823378, 9663676416⟩, 30, [], 30⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4848823378 9663676416 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 4209982 (mod 8388608): B = 4849899346 (mod 9663676416), clock 30, endpoint 583302971 + 1162261467 z. -/
def route59 : Chain :=
  ⟨⟨4849899346, 9663676416⟩, 30, [], 30⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4849899346 9663676416 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 4210025 (mod 8388608): B = 4849948882 (mod 9663676416), clock 30, endpoint 583308926 + 1162261467 z. -/
def route60 : Chain :=
  ⟨⟨4849948882, 9663676416⟩, 30, [], 30⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4849948882 9663676416 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 4210046 (mod 8388608): B = 4849973074 (mod 9663676416), clock 30, endpoint 194437280 + 387420489 z. -/
def route61 : Chain :=
  ⟨⟨4849973074, 9663676416⟩, 30, [], 30⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4849973074 9663676416 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 4210115 (mod 8388608): B = 4850052562 (mod 9663676416), clock 30, endpoint 194440466 + 387420489 z. -/
def route62 : Chain :=
  ⟨⟨4850052562, 9663676416⟩, 30, [], 30⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4850052562 9663676416 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 4210405 (mod 8388608): B = 4850386642 (mod 9663676416), clock 30, endpoint 583361576 + 1162261467 z. -/
def route63 : Chain :=
  ⟨⟨4850386642, 9663676416⟩, 30, [], 30⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4850386642 9663676416 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 4210495 (mod 8388608): B = 4850490322 (mod 9663676416), clock 30, endpoint 194458016 + 387420489 z. -/
def route64 : Chain :=
  ⟨⟨4850490322, 9663676416⟩, 30, [], 30⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4850490322 9663676416 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 4210568 (mod 8388608): B = 4850574418 (mod 9663676416), clock 30, endpoint 583384160 + 1162261467 z. -/
def route65 : Chain :=
  ⟨⟨4850574418, 9663676416⟩, 30, [], 30⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4850574418 9663676416 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 4210655 (mod 8388608): B = 4850674642 (mod 9663676416), clock 30, endpoint 194465405 + 387420489 z. -/
def route66 : Chain :=
  ⟨⟨4850674642, 9663676416⟩, 30, [], 30⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4850674642 9663676416 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 4210815 (mod 8388608): B = 4850858962 (mod 9663676416), clock 30, endpoint 1750255148 + 3486784401 z. -/
def route67 : Chain :=
  ⟨⟨4850858962, 9663676416⟩, 30, [], 30⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4850858962 9663676416 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 4211111 (mod 8388608): B = 4851199954 (mod 9663676416), clock 30, endpoint 194486465 + 387420489 z. -/
def route68 : Chain :=
  ⟨⟨4851199954, 9663676416⟩, 30, [], 30⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4851199954 9663676416 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 4211141 (mod 8388608): B = 4851234514 (mod 9663676416), clock 30, endpoint 194487851 + 387420489 z. -/
def route69 : Chain :=
  ⟨⟨4851234514, 9663676416⟩, 30, [], 30⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4851234514 9663676416 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 4211719 (mod 8388608): B = 4851900370 (mod 9663676416), clock 30, endpoint 194514545 + 387420489 z. -/
def route70 : Chain :=
  ⟨⟨4851900370, 9663676416⟩, 30, [], 30⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4851900370 9663676416 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 4211746 (mod 8388608): B = 4851931474 (mod 9663676416), clock 30, endpoint 583547375 + 1162261467 z. -/
def route71 : Chain :=
  ⟨⟨4851931474, 9663676416⟩, 30, [], 30⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4851931474 9663676416 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 4211779 (mod 8388608): B = 4851969490 (mod 9663676416), clock 30, endpoint 583551947 + 1162261467 z. -/
def route72 : Chain :=
  ⟨⟨4851969490, 9663676416⟩, 30, [], 30⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4851969490 9663676416 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 4211781 (mod 8388608): B = 4851971794 (mod 9663676416), clock 30, endpoint 7204349 + 14348907 z. -/
def route73 : Chain :=
  ⟨⟨4851971794, 9663676416⟩, 30, [], 30⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4851971794 9663676416 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 4211939 (mod 8388608): B = 4852153810 (mod 9663676416), clock 30, endpoint 194524706 + 387420489 z. -/
def route74 : Chain :=
  ⟨⟨4852153810, 9663676416⟩, 30, [], 30⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4852153810 9663676416 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 4212327 (mod 8388608): B = 4852600786 (mod 9663676416), clock 30, endpoint 5252650859 + 10460353203 z. -/
def route75 : Chain :=
  ⟨⟨4852600786, 9663676416⟩, 30, [], 30⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4852600786 9663676416 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 4212403 (mod 8388608): B = 4852688338 (mod 9663676416), clock 30, endpoint 194546135 + 387420489 z. -/
def route76 : Chain :=
  ⟨⟨4852688338, 9663676416⟩, 30, [], 30⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4852688338 9663676416 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 4212463 (mod 8388608): B = 4852757458 (mod 9663676416), clock 30, endpoint 583646717 + 1162261467 z. -/
def route77 : Chain :=
  ⟨⟨4852757458, 9663676416⟩, 30, [], 30⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4852757458 9663676416 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 4212631 (mod 8388608): B = 4852950994 (mod 9663676416), clock 30, endpoint 194556665 + 387420489 z. -/
def route78 : Chain :=
  ⟨⟨4852950994, 9663676416⟩, 30, [], 30⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4852950994 9663676416 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 4213071 (mod 8388608): B = 4853457874 (mod 9663676416), clock 30, endpoint 583730957 + 1162261467 z. -/
def route79 : Chain :=
  ⟨⟨4853457874, 9663676416⟩, 30, [], 30⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4853457874 9663676416 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 4213418 (mod 8388608): B = 4853857618 (mod 9663676416), clock 30, endpoint 1751337101 + 3486784401 z. -/
def route80 : Chain :=
  ⟨⟨4853857618, 9663676416⟩, 30, [], 30⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4853857618 9663676416 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 4213464 (mod 8388608): B = 4853910610 (mod 9663676416), clock 30, endpoint 5254068665 + 10460353203 z. -/
def route81 : Chain :=
  ⟨⟨4853910610, 9663676416⟩, 30, [], 30⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4853910610 9663676416 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 4213651 (mod 8388608): B = 4854126034 (mod 9663676416), clock 30, endpoint 64867925 + 129140163 z. -/
def route82 : Chain :=
  ⟨⟨4854126034, 9663676416⟩, 30, [], 30⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4854126034 9663676416 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 4213806 (mod 8388608): B = 4854304594 (mod 9663676416), clock 30, endpoint 5254495130 + 10460353203 z. -/
def route83 : Chain :=
  ⟨⟨4854304594, 9663676416⟩, 30, [], 30⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4854304594 9663676416 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 4214359 (mod 8388608): B = 4854941650 (mod 9663676416), clock 30, endpoint 64878824 + 129140163 z. -/
def route84 : Chain :=
  ⟨⟨4854941650, 9663676416⟩, 30, [], 30⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4854941650 9663676416 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 4215219 (mod 8388608): B = 4855932370 (mod 9663676416), clock 30, endpoint 584028569 + 1162261467 z. -/
def route85 : Chain :=
  ⟨⟨4855932370, 9663676416⟩, 30, [], 30⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4855932370 9663676416 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 4215267 (mod 8388608): B = 4855987666 (mod 9663676416), clock 30, endpoint 21630935 + 43046721 z. -/
def route86 : Chain :=
  ⟨⟨4855987666, 9663676416⟩, 30, [], 30⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4855987666 9663676416 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 4215531 (mod 8388608): B = 4856291794 (mod 9663676416), clock 30, endpoint 584071796 + 1162261467 z. -/
def route87 : Chain :=
  ⟨⟨4856291794, 9663676416⟩, 30, [], 30⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4856291794 9663676416 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 4215841 (mod 8388608): B = 4856648914 (mod 9663676416), clock 30, endpoint 64901639 + 129140163 z. -/
def route88 : Chain :=
  ⟨⟨4856648914, 9663676416⟩, 30, [], 30⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4856648914 9663676416 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 4216105 (mod 8388608): B = 4856953042 (mod 9663676416), clock 30, endpoint 1752453974 + 3486784401 z. -/
def route89 : Chain :=
  ⟨⟨4856953042, 9663676416⟩, 30, [], 30⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4856953042 9663676416 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 4216874 (mod 8388608): B = 4857838930 (mod 9663676416), clock 30, endpoint 584257871 + 1162261467 z. -/
def route90 : Chain :=
  ⟨⟨4857838930, 9663676416⟩, 30, [], 30⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4857838930 9663676416 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 4217095 (mod 8388608): B = 4858093522 (mod 9663676416), clock 30, endpoint 64920944 + 129140163 z. -/
def route91 : Chain :=
  ⟨⟨4858093522, 9663676416⟩, 30, [], 30⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4858093522 9663676416 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 4217427 (mod 8388608): B = 4858475986 (mod 9663676416), clock 30, endpoint 64926056 + 129140163 z. -/
def route92 : Chain :=
  ⟨⟨4858475986, 9663676416⟩, 30, [], 30⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4858475986 9663676416 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 4217488 (mod 8388608): B = 4858546258 (mod 9663676416), clock 30, endpoint 194780981 + 387420489 z. -/
def route93 : Chain :=
  ⟨⟨4858546258, 9663676416⟩, 30, [], 30⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4858546258 9663676416 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 4217779 (mod 8388608): B = 4858881490 (mod 9663676416), clock 30, endpoint 64931474 + 129140163 z. -/
def route94 : Chain :=
  ⟨⟨4858881490, 9663676416⟩, 30, [], 30⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4858881490 9663676416 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 4217808 (mod 8388608): B = 4858914898 (mod 9663676416), clock 30, endpoint 584387279 + 1162261467 z. -/
def route95 : Chain :=
  ⟨⟨4858914898, 9663676416⟩, 30, [], 30⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4858914898 9663676416 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 4217840 (mod 8388608): B = 4858951762 (mod 9663676416), clock 30, endpoint 21644138 + 43046721 z. -/
def route96 : Chain :=
  ⟨⟨4858951762, 9663676416⟩, 30, [], 30⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4858951762 9663676416 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 4217922 (mod 8388608): B = 4859046226 (mod 9663676416), clock 30, endpoint 584403074 + 1162261467 z. -/
def route97 : Chain :=
  ⟨⟨4859046226, 9663676416⟩, 30, [], 30⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4859046226 9663676416 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 4217986 (mod 8388608): B = 4859119954 (mod 9663676416), clock 30, endpoint 584411942 + 1162261467 z. -/
def route98 : Chain :=
  ⟨⟨4859119954, 9663676416⟩, 30, [], 30⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4859119954 9663676416 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 4218062 (mod 8388608): B = 4859207506 (mod 9663676416), clock 30, endpoint 584422472 + 1162261467 z. -/
def route99 : Chain :=
  ⟨⟨4859207506, 9663676416⟩, 30, [], 30⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4859207506 9663676416 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 4218088 (mod 8388608): B = 4859237458 (mod 9663676416), clock 30, endpoint 194808692 + 387420489 z. -/
def route100 : Chain :=
  ⟨⟨4859237458, 9663676416⟩, 30, [], 30⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4859237458 9663676416 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 4218214 (mod 8388608): B = 4859382610 (mod 9663676416), clock 30, endpoint 584443532 + 1162261467 z. -/
def route101 : Chain :=
  ⟨⟨4859382610, 9663676416⟩, 30, [], 30⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4859382610 9663676416 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 4218638 (mod 8388608): B = 4859871058 (mod 9663676416), clock 30, endpoint 21648233 + 43046721 z. -/
def route102 : Chain :=
  ⟨⟨4859871058, 9663676416⟩, 30, [], 30⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4859871058 9663676416 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 4218878 (mod 8388608): B = 4860147538 (mod 9663676416), clock 30, endpoint 584535530 + 1162261467 z. -/
def route103 : Chain :=
  ⟨⟨4860147538, 9663676416⟩, 30, [], 30⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4860147538 9663676416 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 4219106 (mod 8388608): B = 4860410194 (mod 9663676416), clock 30, endpoint 584567120 + 1162261467 z. -/
def route104 : Chain :=
  ⟨⟨4860410194, 9663676416⟩, 30, [], 30⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4860410194 9663676416 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 4219223 (mod 8388608): B = 4860544978 (mod 9663676416), clock 30, endpoint 64953704 + 129140163 z. -/
def route105 : Chain :=
  ⟨⟨4860544978, 9663676416⟩, 30, [], 30⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4860544978 9663676416 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 4219299 (mod 8388608): B = 4860632530 (mod 9663676416), clock 30, endpoint 64954874 + 129140163 z. -/
def route106 : Chain :=
  ⟨⟨4860632530, 9663676416⟩, 30, [], 30⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4860632530 9663676416 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 4219377 (mod 8388608): B = 4860722386 (mod 9663676416), clock 30, endpoint 584604668 + 1162261467 z. -/
def route107 : Chain :=
  ⟨⟨4860722386, 9663676416⟩, 30, [], 30⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4860722386 9663676416 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 4219699 (mod 8388608): B = 4861093330 (mod 9663676416), clock 30, endpoint 5261843531 + 10460353203 z. -/
def route108 : Chain :=
  ⟨⟨4861093330, 9663676416⟩, 30, [], 30⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4861093330 9663676416 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 4220887 (mod 8388608): B = 4862461906 (mod 9663676416), clock 30, endpoint 584813882 + 1162261467 z. -/
def route109 : Chain :=
  ⟨⟨4862461906, 9663676416⟩, 30, [], 30⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4862461906 9663676416 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 4221762 (mod 8388608): B = 4863469906 (mod 9663676416), clock 30, endpoint 64992791 + 129140163 z. -/
def route110 : Chain :=
  ⟨⟨4863469906, 9663676416⟩, 30, [], 30⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4863469906 9663676416 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 4221908 (mod 8388608): B = 4863638098 (mod 9663676416), clock 30, endpoint 584955344 + 1162261467 z. -/
def route111 : Chain :=
  ⟨⟨4863638098, 9663676416⟩, 30, [], 30⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4863638098 9663676416 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 4221997 (mod 8388608): B = 4863740626 (mod 9663676416), clock 30, endpoint 64996409 + 129140163 z. -/
def route112 : Chain :=
  ⟨⟨4863740626, 9663676416⟩, 30, [], 30⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4863740626 9663676416 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 4222194 (mod 8388608): B = 4863967570 (mod 9663676416), clock 30, endpoint 64999442 + 129140163 z. -/
def route113 : Chain :=
  ⟨⟨4863967570, 9663676416⟩, 30, [], 30⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4863967570 9663676416 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 4222202 (mod 8388608): B = 4863976786 (mod 9663676416), clock 30, endpoint 584996078 + 1162261467 z. -/
def route114 : Chain :=
  ⟨⟨4863976786, 9663676416⟩, 30, [], 30⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4863976786 9663676416 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 4222311 (mod 8388608): B = 4864102354 (mod 9663676416), clock 30, endpoint 5265100622 + 10460353203 z. -/
def route115 : Chain :=
  ⟨⟨4864102354, 9663676416⟩, 30, [], 30⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4864102354 9663676416 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 4222512 (mod 8388608): B = 4864333906 (mod 9663676416), clock 30, endpoint 195013010 + 387420489 z. -/
def route116 : Chain :=
  ⟨⟨4864333906, 9663676416⟩, 30, [], 30⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4864333906 9663676416 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 4222862 (mod 8388608): B = 4864737106 (mod 9663676416), clock 30, endpoint 1755262568 + 3486784401 z. -/
def route117 : Chain :=
  ⟨⟨4864737106, 9663676416⟩, 30, [], 30⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4864737106 9663676416 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 4222864 (mod 8388608): B = 4864739410 (mod 9663676416), clock 30, endpoint 65009756 + 129140163 z. -/
def route118 : Chain :=
  ⟨⟨4864739410, 9663676416⟩, 30, [], 30⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4864739410 9663676416 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 4222886 (mod 8388608): B = 4864764754 (mod 9663676416), clock 30, endpoint 585090848 + 1162261467 z. -/
def route119 : Chain :=
  ⟨⟨4864764754, 9663676416⟩, 30, [], 30⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4864764754 9663676416 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 4223142 (mod 8388608): B = 4865059666 (mod 9663676416), clock 30, endpoint 195042107 + 387420489 z. -/
def route120 : Chain :=
  ⟨⟨4865059666, 9663676416⟩, 30, [], 30⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4865059666 9663676416 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 4223358 (mod 8388608): B = 4865308498 (mod 9663676416), clock 30, endpoint 65017361 + 129140163 z. -/
def route121 : Chain :=
  ⟨⟨4865308498, 9663676416⟩, 30, [], 30⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4865308498 9663676416 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 4223826 (mod 8388608): B = 4865847634 (mod 9663676416), clock 30, endpoint 195073697 + 387420489 z. -/
def route122 : Chain :=
  ⟨⟨4865847634, 9663676416⟩, 30, [], 30⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4865847634 9663676416 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 4224040 (mod 8388608): B = 4866094162 (mod 9663676416), clock 30, endpoint 1755752213 + 3486784401 z. -/
def route123 : Chain :=
  ⟨⟨4866094162, 9663676416⟩, 30, [], 30⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4866094162 9663676416 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 4224232 (mod 8388608): B = 4866315346 (mod 9663676416), clock 30, endpoint 65030816 + 129140163 z. -/
def route124 : Chain :=
  ⟨⟨4866315346, 9663676416⟩, 30, [], 30⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4866315346 9663676416 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 4224275 (mod 8388608): B = 4866364882 (mod 9663676416), clock 30, endpoint 1755849899 + 3486784401 z. -/
def route125 : Chain :=
  ⟨⟨4866364882, 9663676416⟩, 30, [], 30⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4866364882 9663676416 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 4224610 (mod 8388608): B = 4866750802 (mod 9663676416), clock 30, endpoint 1755989138 + 3486784401 z. -/
def route126 : Chain :=
  ⟨⟨4866750802, 9663676416⟩, 30, [], 30⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4866750802 9663676416 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 4225015 (mod 8388608): B = 4867217362 (mod 9663676416), clock 30, endpoint 21680957 + 43046721 z. -/
def route127 : Chain :=
  ⟨⟨4867217362, 9663676416⟩, 30, [], 30⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4867217362 9663676416 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 4225426 (mod 8388608): B = 4867690834 (mod 9663676416), clock 30, endpoint 1756328312 + 3486784401 z. -/
def route128 : Chain :=
  ⟨⟨4867690834, 9663676416⟩, 30, [], 30⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4867690834 9663676416 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 4226099 (mod 8388608): B = 4868466130 (mod 9663676416), clock 30, endpoint 195178673 + 387420489 z. -/
def route129 : Chain :=
  ⟨⟨4868466130, 9663676416⟩, 30, [], 30⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4868466130 9663676416 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 4226590 (mod 8388608): B = 4869031762 (mod 9663676416), clock 30, endpoint 585604046 + 1162261467 z. -/
def route130 : Chain :=
  ⟨⟨4869031762, 9663676416⟩, 30, [], 30⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4869031762 9663676416 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 4226725 (mod 8388608): B = 4869187282 (mod 9663676416), clock 30, endpoint 21689732 + 43046721 z. -/
def route131 : Chain :=
  ⟨⟨4869187282, 9663676416⟩, 30, [], 30⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4869187282 9663676416 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 4226795 (mod 8388608): B = 4869267922 (mod 9663676416), clock 30, endpoint 585632450 + 1162261467 z. -/
def route132 : Chain :=
  ⟨⟨4869267922, 9663676416⟩, 30, [], 30⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4869267922 9663676416 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 4226861 (mod 8388608): B = 4869343954 (mod 9663676416), clock 30, endpoint 65071289 + 129140163 z. -/
def route133 : Chain :=
  ⟨⟨4869343954, 9663676416⟩, 30, [], 30⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4869343954 9663676416 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 4226981 (mod 8388608): B = 4869482194 (mod 9663676416), clock 30, endpoint 195219407 + 387420489 z. -/
def route134 : Chain :=
  ⟨⟨4869482194, 9663676416⟩, 30, [], 30⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4869482194 9663676416 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 4227198 (mod 8388608): B = 4869732178 (mod 9663676416), clock 30, endpoint 585688286 + 1162261467 z. -/
def route135 : Chain :=
  ⟨⟨4869732178, 9663676416⟩, 30, [], 30⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4869732178 9663676416 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 4227429 (mod 8388608): B = 4869998290 (mod 9663676416), clock 30, endpoint 195240098 + 387420489 z. -/
def route136 : Chain :=
  ⟨⟨4869998290, 9663676416⟩, 30, [], 30⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4869998290 9663676416 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 4227441 (mod 8388608): B = 4870012114 (mod 9663676416), clock 30, endpoint 585721955 + 1162261467 z. -/
def route137 : Chain :=
  ⟨⟨4870012114, 9663676416⟩, 30, [], 30⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4870012114 9663676416 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 4227544 (mod 8388608): B = 4870130770 (mod 9663676416), clock 30, endpoint 1757208674 + 3486784401 z. -/
def route138 : Chain :=
  ⟨⟨4870130770, 9663676416⟩, 30, [], 30⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4870130770 9663676416 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 4227887 (mod 8388608): B = 4870525906 (mod 9663676416), clock 30, endpoint 65087084 + 129140163 z. -/
def route139 : Chain :=
  ⟨⟨4870525906, 9663676416⟩, 30, [], 30⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4870525906 9663676416 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 4228182 (mod 8388608): B = 4870865746 (mod 9663676416), clock 30, endpoint 195274874 + 387420489 z. -/
def route140 : Chain :=
  ⟨⟨4870865746, 9663676416⟩, 30, [], 30⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4870865746 9663676416 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 4228296 (mod 8388608): B = 4870997074 (mod 9663676416), clock 30, endpoint 195280139 + 387420489 z. -/
def route141 : Chain :=
  ⟨⟨4870997074, 9663676416⟩, 30, [], 30⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4870997074 9663676416 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 4228677 (mod 8388608): B = 4871435986 (mod 9663676416), clock 30, endpoint 21699749 + 43046721 z. -/
def route142 : Chain :=
  ⟨⟨4871435986, 9663676416⟩, 30, [], 30⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4871435986 9663676416 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 4228767 (mod 8388608): B = 4871539666 (mod 9663676416), clock 30, endpoint 195301892 + 387420489 z. -/
def route143 : Chain :=
  ⟨⟨4871539666, 9663676416⟩, 30, [], 30⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4871539666 9663676416 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 4228911 (mod 8388608): B = 4871705554 (mod 9663676416), clock 30, endpoint 195308543 + 387420489 z. -/
def route144 : Chain :=
  ⟨⟨4871705554, 9663676416⟩, 30, [], 30⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4871705554 9663676416 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 4229702 (mod 8388608): B = 4872616786 (mod 9663676416), clock 30, endpoint 195345074 + 387420489 z. -/
def route145 : Chain :=
  ⟨⟨4872616786, 9663676416⟩, 30, [], 30⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4872616786 9663676416 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 4230577 (mod 8388608): B = 4873624786 (mod 9663676416), clock 30, endpoint 586156454 + 1162261467 z. -/
def route146 : Chain :=
  ⟨⟨4873624786, 9663676416⟩, 30, [], 30⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4873624786 9663676416 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 4230829 (mod 8388608): B = 4873915090 (mod 9663676416), clock 30, endpoint 21710792 + 43046721 z. -/
def route147 : Chain :=
  ⟨⟨4873915090, 9663676416⟩, 30, [], 30⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4873915090 9663676416 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 4231025 (mod 8388608): B = 4874140882 (mod 9663676416), clock 30, endpoint 1758655577 + 3486784401 z. -/
def route148 : Chain :=
  ⟨⟨4874140882, 9663676416⟩, 30, [], 30⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4874140882 9663676416 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 4231609 (mod 8388608): B = 4874813650 (mod 9663676416), clock 30, endpoint 195433148 + 387420489 z. -/
def route149 : Chain :=
  ⟨⟨4874813650, 9663676416⟩, 30, [], 30⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4874813650 9663676416 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 4231735 (mod 8388608): B = 4874958802 (mod 9663676416), clock 30, endpoint 586316900 + 1162261467 z. -/
def route150 : Chain :=
  ⟨⟨4874958802, 9663676416⟩, 30, [], 30⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4874958802 9663676416 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 4231787 (mod 8388608): B = 4875018706 (mod 9663676416), clock 30, endpoint 65147123 + 129140163 z. -/
def route151 : Chain :=
  ⟨⟨4875018706, 9663676416⟩, 30, [], 30⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4875018706 9663676416 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 4231877 (mod 8388608): B = 4875122386 (mod 9663676416), clock 30, endpoint 65148509 + 129140163 z. -/
def route152 : Chain :=
  ⟨⟨4875122386, 9663676416⟩, 30, [], 30⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4875122386 9663676416 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 4231906 (mod 8388608): B = 4875155794 (mod 9663676416), clock 30, endpoint 195446864 + 387420489 z. -/
def route153 : Chain :=
  ⟨⟨4875155794, 9663676416⟩, 30, [], 30⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4875155794 9663676416 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 4232195 (mod 8388608): B = 4875488722 (mod 9663676416), clock 30, endpoint 195460211 + 387420489 z. -/
def route154 : Chain :=
  ⟨⟨4875488722, 9663676416⟩, 30, [], 30⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4875488722 9663676416 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 4232307 (mod 8388608): B = 4875617746 (mod 9663676416), clock 30, endpoint 1759188449 + 3486784401 z. -/
def route155 : Chain :=
  ⟨⟨4875617746, 9663676416⟩, 30, [], 30⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4875617746 9663676416 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 4232324 (mod 8388608): B = 4875637330 (mod 9663676416), clock 30, endpoint 195466169 + 387420489 z. -/
def route156 : Chain :=
  ⟨⟨4875637330, 9663676416⟩, 30, [], 30⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4875637330 9663676416 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 4232419 (mod 8388608): B = 4875746770 (mod 9663676416), clock 30, endpoint 586411670 + 1162261467 z. -/
def route157 : Chain :=
  ⟨⟨4875746770, 9663676416⟩, 30, [], 30⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4875746770 9663676416 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 4232820 (mod 8388608): B = 4876208722 (mod 9663676416), clock 30, endpoint 586467227 + 1162261467 z. -/
def route158 : Chain :=
  ⟨⟨4876208722, 9663676416⟩, 30, [], 30⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4876208722 9663676416 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 4233155 (mod 8388608): B = 4876594642 (mod 9663676416), clock 30, endpoint 65168183 + 129140163 z. -/
def route159 : Chain :=
  ⟨⟨4876594642, 9663676416⟩, 30, [], 30⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4876594642 9663676416 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 4233738 (mod 8388608): B = 4877266258 (mod 9663676416), clock 30, endpoint 195531473 + 387420489 z. -/
def route160 : Chain :=
  ⟨⟨4877266258, 9663676416⟩, 30, [], 30⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4877266258 9663676416 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 4234042 (mod 8388608): B = 4877616466 (mod 9663676416), clock 30, endpoint 195545513 + 387420489 z. -/
def route161 : Chain :=
  ⟨⟨4877616466, 9663676416⟩, 30, [], 30⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4877616466 9663676416 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 4234080 (mod 8388608): B = 4877660242 (mod 9663676416), clock 30, endpoint 195547268 + 387420489 z. -/
def route162 : Chain :=
  ⟨⟨4877660242, 9663676416⟩, 30, [], 30⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4877660242 9663676416 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 4234232 (mod 8388608): B = 4877835346 (mod 9663676416), clock 30, endpoint 195554288 + 387420489 z. -/
def route163 : Chain :=
  ⟨⟨4877835346, 9663676416⟩, 30, [], 30⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4877835346 9663676416 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 4234619 (mod 8388608): B = 4878281170 (mod 9663676416), clock 30, endpoint 21730241 + 43046721 z. -/
def route164 : Chain :=
  ⟨⟨4878281170, 9663676416⟩, 30, [], 30⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4878281170 9663676416 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 4235055 (mod 8388608): B = 4878783442 (mod 9663676416), clock 30, endpoint 65197433 + 129140163 z. -/
def route165 : Chain :=
  ⟨⟨4878783442, 9663676416⟩, 30, [], 30⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4878783442 9663676416 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 4235486 (mod 8388608): B = 4879279954 (mod 9663676416), clock 30, endpoint 195612203 + 387420489 z. -/
def route166 : Chain :=
  ⟨⟨4879279954, 9663676416⟩, 30, [], 30⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4879279954 9663676416 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 4235611 (mod 8388608): B = 4879423954 (mod 9663676416), clock 30, endpoint 586853930 + 1162261467 z. -/
def route167 : Chain :=
  ⟨⟨4879423954, 9663676416⟩, 30, [], 30⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4879423954 9663676416 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 4235650 (mod 8388608): B = 4879468882 (mod 9663676416), clock 30, endpoint 586859330 + 1162261467 z. -/
def route168 : Chain :=
  ⟨⟨4879468882, 9663676416⟩, 30, [], 30⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4879468882 9663676416 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 4236094 (mod 8388608): B = 4879980370 (mod 9663676416), clock 30, endpoint 195640283 + 387420489 z. -/
def route169 : Chain :=
  ⟨⟨4879980370, 9663676416⟩, 30, [], 30⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4879980370 9663676416 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 4236506 (mod 8388608): B = 4880454994 (mod 9663676416), clock 30, endpoint 1760933792 + 3486784401 z. -/
def route170 : Chain :=
  ⟨⟨4880454994, 9663676416⟩, 30, [], 30⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4880454994 9663676416 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 4236839 (mod 8388608): B = 4880838610 (mod 9663676416), clock 30, endpoint 195674690 + 387420489 z. -/
def route171 : Chain :=
  ⟨⟨4880838610, 9663676416⟩, 30, [], 30⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4880838610 9663676416 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 4237200 (mod 8388608): B = 4881254482 (mod 9663676416), clock 30, endpoint 587074088 + 1162261467 z. -/
def route172 : Chain :=
  ⟨⟨4881254482, 9663676416⟩, 30, [], 30⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4881254482 9663676416 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 4237214 (mod 8388608): B = 4881270610 (mod 9663676416), clock 30, endpoint 65230670 + 129140163 z. -/
def route173 : Chain :=
  ⟨⟨4881270610, 9663676416⟩, 30, [], 30⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4881270610 9663676416 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 4238586 (mod 8388608): B = 4882851154 (mod 9663676416), clock 30, endpoint 1761798359 + 3486784401 z. -/
def route174 : Chain :=
  ⟨⟨4882851154, 9663676416⟩, 30, [], 30⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4882851154 9663676416 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 4238765 (mod 8388608): B = 4883057362 (mod 9663676416), clock 30, endpoint 21751517 + 43046721 z. -/
def route175 : Chain :=
  ⟨⟨4883057362, 9663676416⟩, 30, [], 30⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4883057362 9663676416 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 4239501 (mod 8388608): B = 4883905234 (mod 9663676416), clock 30, endpoint 65265878 + 129140163 z. -/
def route176 : Chain :=
  ⟨⟨4883905234, 9663676416⟩, 30, [], 30⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4883905234 9663676416 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 4241106 (mod 8388608): B = 4885754194 (mod 9663676416), clock 30, endpoint 1762845815 + 3486784401 z. -/
def route177 : Chain :=
  ⟨⟨4885754194, 9663676416⟩, 30, [], 30⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4885754194 9663676416 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 4241233 (mod 8388608): B = 4885900498 (mod 9663676416), clock 30, endpoint 587632868 + 1162261467 z. -/
def route178 : Chain :=
  ⟨⟨4885900498, 9663676416⟩, 30, [], 30⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4885900498 9663676416 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 4241275 (mod 8388608): B = 4885948882 (mod 9663676416), clock 30, endpoint 195879566 + 387420489 z. -/
def route179 : Chain :=
  ⟨⟨4885948882, 9663676416⟩, 30, [], 30⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4885948882 9663676416 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 4241323 (mod 8388608): B = 4886004178 (mod 9663676416), clock 30, endpoint 195881780 + 387420489 z. -/
def route180 : Chain :=
  ⟨⟨4886004178, 9663676416⟩, 30, [], 30⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4886004178 9663676416 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 4241338 (mod 8388608): B = 4886021458 (mod 9663676416), clock 30, endpoint 1762942247 + 3486784401 z. -/
def route181 : Chain :=
  ⟨⟨4886021458, 9663676416⟩, 30, [], 30⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4886021458 9663676416 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 4241392 (mod 8388608): B = 4886083666 (mod 9663676416), clock 30, endpoint 1762964696 + 3486784401 z. -/
def route182 : Chain :=
  ⟨⟨4886083666, 9663676416⟩, 30, [], 30⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4886083666 9663676416 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 4241601 (mod 8388608): B = 4886324434 (mod 9663676416), clock 30, endpoint 587683856 + 1162261467 z. -/
def route183 : Chain :=
  ⟨⟨4886324434, 9663676416⟩, 30, [], 30⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4886324434 9663676416 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 4241727 (mod 8388608): B = 4886469586 (mod 9663676416), clock 30, endpoint 587701313 + 1162261467 z. -/
def route184 : Chain :=
  ⟨⟨4886469586, 9663676416⟩, 30, [], 30⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4886469586 9663676416 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 4242545 (mod 8388608): B = 4887411922 (mod 9663676416), clock 30, endpoint 1763443946 + 3486784401 z. -/
def route185 : Chain :=
  ⟨⟨4887411922, 9663676416⟩, 30, [], 30⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4887411922 9663676416 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 4243014 (mod 8388608): B = 4887952210 (mod 9663676416), clock 30, endpoint 587879633 + 1162261467 z. -/
def route186 : Chain :=
  ⟨⟨4887952210, 9663676416⟩, 30, [], 30⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4887952210 9663676416 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 4243096 (mod 8388608): B = 4888046674 (mod 9663676416), clock 30, endpoint 587890991 + 1162261467 z. -/
def route187 : Chain :=
  ⟨⟨4888046674, 9663676416⟩, 30, [], 30⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4888046674 9663676416 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 4243182 (mod 8388608): B = 4888145746 (mod 9663676416), clock 30, endpoint 587902907 + 1162261467 z. -/
def route188 : Chain :=
  ⟨⟨4888145746, 9663676416⟩, 30, [], 30⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4888145746 9663676416 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 4243327 (mod 8388608): B = 4888312786 (mod 9663676416), clock 30, endpoint 195974336 + 387420489 z. -/
def route189 : Chain :=
  ⟨⟨4888312786, 9663676416⟩, 30, [], 30⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4888312786 9663676416 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 4243486 (mod 8388608): B = 4888495954 (mod 9663676416), clock 30, endpoint 587945027 + 1162261467 z. -/
def route190 : Chain :=
  ⟨⟨4888495954, 9663676416⟩, 30, [], 30⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4888495954 9663676416 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 4243603 (mod 8388608): B = 4888630738 (mod 9663676416), clock 30, endpoint 195987080 + 387420489 z. -/
def route191 : Chain :=
  ⟨⟨4888630738, 9663676416⟩, 30, [], 30⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4888630738 9663676416 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 4243687 (mod 8388608): B = 4888727506 (mod 9663676416), clock 30, endpoint 195990959 + 387420489 z. -/
def route192 : Chain :=
  ⟨⟨4888727506, 9663676416⟩, 30, [], 30⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4888727506 9663676416 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 4243976 (mod 8388608): B = 4889060434 (mod 9663676416), clock 30, endpoint 196004306 + 387420489 z. -/
def route193 : Chain :=
  ⟨⟨4889060434, 9663676416⟩, 30, [], 30⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4889060434 9663676416 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 4244983 (mod 8388608): B = 4890220498 (mod 9663676416), clock 30, endpoint 588152441 + 1162261467 z. -/
def route194 : Chain :=
  ⟨⟨4890220498, 9663676416⟩, 30, [], 30⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4890220498 9663676416 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 4244997 (mod 8388608): B = 4890236626 (mod 9663676416), clock 30, endpoint 65350487 + 129140163 z. -/
def route195 : Chain :=
  ⟨⟨4890236626, 9663676416⟩, 30, [], 30⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4890236626 9663676416 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 4245453 (mod 8388608): B = 4890761938 (mod 9663676416), clock 30, endpoint 65357507 + 129140163 z. -/
def route196 : Chain :=
  ⟨⟨4890761938, 9663676416⟩, 30, [], 30⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4890761938 9663676416 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 4245698 (mod 8388608): B = 4891044178 (mod 9663676416), clock 30, endpoint 5294263538 + 10460353203 z. -/
def route197 : Chain :=
  ⟨⟨4891044178, 9663676416⟩, 30, [], 30⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4891044178 9663676416 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 4245762 (mod 8388608): B = 4891117906 (mod 9663676416), clock 30, endpoint 196086791 + 387420489 z. -/
def route198 : Chain :=
  ⟨⟨4891117906, 9663676416⟩, 30, [], 30⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4891117906 9663676416 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 4246869 (mod 8388608): B = 4892393170 (mod 9663676416), clock 30, endpoint 196137917 + 387420489 z. -/
def route199 : Chain :=
  ⟨⟨4892393170, 9663676416⟩, 30, [], 30⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4892393170 9663676416 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 4247367 (mod 8388608): B = 4892966866 (mod 9663676416), clock 30, endpoint 65386973 + 129140163 z. -/
def route200 : Chain :=
  ⟨⟨4892966866, 9663676416⟩, 30, [], 30⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4892966866 9663676416 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 4247807 (mod 8388608): B = 4893473746 (mod 9663676416), clock 30, endpoint 1765631135 + 3486784401 z. -/
def route201 : Chain :=
  ⟨⟨4893473746, 9663676416⟩, 30, [], 30⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4893473746 9663676416 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 4247928 (mod 8388608): B = 4893613138 (mod 9663676416), clock 30, endpoint 196186826 + 387420489 z. -/
def route202 : Chain :=
  ⟨⟨4893613138, 9663676416⟩, 30, [], 30⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4893613138 9663676416 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 4248362 (mod 8388608): B = 4894113106 (mod 9663676416), clock 30, endpoint 1765861823 + 3486784401 z. -/
def route203 : Chain :=
  ⟨⟨4894113106, 9663676416⟩, 30, [], 30⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4894113106 9663676416 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 4248422 (mod 8388608): B = 4894182226 (mod 9663676416), clock 30, endpoint 196209641 + 387420489 z. -/
def route204 : Chain :=
  ⟨⟨4894182226, 9663676416⟩, 30, [], 30⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4894182226 9663676416 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 4248643 (mod 8388608): B = 4894436818 (mod 9663676416), clock 30, endpoint 1765978625 + 3486784401 z. -/
def route205 : Chain :=
  ⟨⟨4894436818, 9663676416⟩, 30, [], 30⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4894436818 9663676416 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 4248999 (mod 8388608): B = 4894846930 (mod 9663676416), clock 30, endpoint 196236290 + 387420489 z. -/
def route206 : Chain :=
  ⟨⟨4894846930, 9663676416⟩, 30, [], 30⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4894846930 9663676416 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 4249327 (mod 8388608): B = 4895224786 (mod 9663676416), clock 30, endpoint 1766262935 + 3486784401 z. -/
def route207 : Chain :=
  ⟨⟨4895224786, 9663676416⟩, 30, [], 30⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4895224786 9663676416 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 4249329 (mod 8388608): B = 4895227090 (mod 9663676416), clock 30, endpoint 65417177 + 129140163 z. -/
def route208 : Chain :=
  ⟨⟨4895227090, 9663676416⟩, 30, [], 30⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4895227090 9663676416 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 4249530 (mod 8388608): B = 4895458642 (mod 9663676416), clock 30, endpoint 1766347310 + 3486784401 z. -/
def route209 : Chain :=
  ⟨⟨4895458642, 9663676416⟩, 30, [], 30⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4895458642 9663676416 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 4249555 (mod 8388608): B = 4895487442 (mod 9663676416), clock 30, endpoint 1766357705 + 3486784401 z. -/
def route210 : Chain :=
  ⟨⟨4895487442, 9663676416⟩, 30, [], 30⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4895487442 9663676416 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 4250062 (mod 8388608): B = 4896071506 (mod 9663676416), clock 30, endpoint 1766568440 + 3486784401 z. -/
def route211 : Chain :=
  ⟨⟨4896071506, 9663676416⟩, 30, [], 30⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4896071506 9663676416 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 4250360 (mod 8388608): B = 4896414802 (mod 9663676416), clock 30, endpoint 196299146 + 387420489 z. -/
def route212 : Chain :=
  ⟨⟨4896414802, 9663676416⟩, 30, [], 30⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4896414802 9663676416 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 4250469 (mod 8388608): B = 4896540370 (mod 9663676416), clock 30, endpoint 65434727 + 129140163 z. -/
def route213 : Chain :=
  ⟨⟨4896540370, 9663676416⟩, 30, [], 30⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4896540370 9663676416 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 4250676 (mod 8388608): B = 4896778834 (mod 9663676416), clock 30, endpoint 588941219 + 1162261467 z. -/
def route214 : Chain :=
  ⟨⟨4896778834, 9663676416⟩, 30, [], 30⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4896778834 9663676416 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 4250765 (mod 8388608): B = 4896881362 (mod 9663676416), clock 30, endpoint 21813095 + 43046721 z. -/
def route215 : Chain :=
  ⟨⟨4896881362, 9663676416⟩, 30, [], 30⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4896881362 9663676416 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 4251006 (mod 8388608): B = 4897158994 (mod 9663676416), clock 30, endpoint 196328981 + 387420489 z. -/
def route216 : Chain :=
  ⟨⟨4897158994, 9663676416⟩, 30, [], 30⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4897158994 9663676416 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 4251090 (mod 8388608): B = 4897255762 (mod 9663676416), clock 30, endpoint 196332860 + 387420489 z. -/
def route217 : Chain :=
  ⟨⟨4897255762, 9663676416⟩, 30, [], 30⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4897255762 9663676416 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 4251246 (mod 8388608): B = 4897435474 (mod 9663676416), clock 30, endpoint 589020194 + 1162261467 z. -/
def route218 : Chain :=
  ⟨⟨4897435474, 9663676416⟩, 30, [], 30⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4897435474 9663676416 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 4251493 (mod 8388608): B = 4897720018 (mod 9663676416), clock 30, endpoint 1767163250 + 3486784401 z. -/
def route219 : Chain :=
  ⟨⟨4897720018, 9663676416⟩, 30, [], 30⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4897720018 9663676416 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 4251877 (mod 8388608): B = 4898162386 (mod 9663676416), clock 30, endpoint 589107620 + 1162261467 z. -/
def route220 : Chain :=
  ⟨⟨4898162386, 9663676416⟩, 30, [], 30⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4898162386 9663676416 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 4252823 (mod 8388608): B = 4899252178 (mod 9663676416), clock 30, endpoint 196412897 + 387420489 z. -/
def route221 : Chain :=
  ⟨⟨4899252178, 9663676416⟩, 30, [], 30⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4899252178 9663676416 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 4252903 (mod 8388608): B = 4899344338 (mod 9663676416), clock 30, endpoint 589249775 + 1162261467 z. -/
def route222 : Chain :=
  ⟨⟨4899344338, 9663676416⟩, 30, [], 30⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4899344338 9663676416 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 4253032 (mod 8388608): B = 4899492946 (mod 9663676416), clock 30, endpoint 589267649 + 1162261467 z. -/
def route223 : Chain :=
  ⟨⟨4899492946, 9663676416⟩, 30, [], 30⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4899492946 9663676416 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 4254021 (mod 8388608): B = 4900632274 (mod 9663676416), clock 30, endpoint 65489411 + 129140163 z. -/
def route224 : Chain :=
  ⟨⟨4900632274, 9663676416⟩, 30, [], 30⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4900632274 9663676416 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 4254094 (mod 8388608): B = 4900716370 (mod 9663676416), clock 30, endpoint 589414790 + 1162261467 z. -/
def route225 : Chain :=
  ⟨⟨4900716370, 9663676416⟩, 30, [], 30⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4900716370 9663676416 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 4255314 (mod 8388608): B = 4902121810 (mod 9663676416), clock 30, endpoint 1768751471 + 3486784401 z. -/
def route226 : Chain :=
  ⟨⟨4902121810, 9663676416⟩, 30, [], 30⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4902121810 9663676416 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 4256114 (mod 8388608): B = 4903043410 (mod 9663676416), clock 30, endpoint 196564889 + 387420489 z. -/
def route227 : Chain :=
  ⟨⟨4903043410, 9663676416⟩, 30, [], 30⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4903043410 9663676416 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 4256523 (mod 8388608): B = 4903514578 (mod 9663676416), clock 30, endpoint 196583780 + 387420489 z. -/
def route228 : Chain :=
  ⟨⟨4903514578, 9663676416⟩, 30, [], 30⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4903514578 9663676416 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 4256616 (mod 8388608): B = 4903621714 (mod 9663676416), clock 30, endpoint 1769292659 + 3486784401 z. -/
def route229 : Chain :=
  ⟨⟨4903621714, 9663676416⟩, 30, [], 30⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4903621714 9663676416 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 4256625 (mod 8388608): B = 4903632082 (mod 9663676416), clock 30, endpoint 589765466 + 1162261467 z. -/
def route230 : Chain :=
  ⟨⟨4903632082, 9663676416⟩, 30, [], 30⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4903632082 9663676416 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 4257201 (mod 8388608): B = 4904295634 (mod 9663676416), clock 30, endpoint 196615091 + 387420489 z. -/
def route231 : Chain :=
  ⟨⟨4904295634, 9663676416⟩, 30, [], 30⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4904295634 9663676416 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 4257383 (mod 8388608): B = 4904505298 (mod 9663676416), clock 30, endpoint 1769611466 + 3486784401 z. -/
def route232 : Chain :=
  ⟨⟨4904505298, 9663676416⟩, 30, [], 30⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4904505298 9663676416 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 4257705 (mod 8388608): B = 4904876242 (mod 9663676416), clock 30, endpoint 21848708 + 43046721 z. -/
def route233 : Chain :=
  ⟨⟨4904876242, 9663676416⟩, 30, [], 30⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4904876242 9663676416 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 4257771 (mod 8388608): B = 4904952274 (mod 9663676416), clock 30, endpoint 196641416 + 387420489 z. -/
def route234 : Chain :=
  ⟨⟨4904952274, 9663676416⟩, 30, [], 30⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4904952274 9663676416 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 4258100 (mod 8388608): B = 4905331282 (mod 9663676416), clock 30, endpoint 65552204 + 129140163 z. -/
def route235 : Chain :=
  ⟨⟨4905331282, 9663676416⟩, 30, [], 30⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4905331282 9663676416 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 4258181 (mod 8388608): B = 4905424594 (mod 9663676416), clock 30, endpoint 196660352 + 387420489 z. -/
def route236 : Chain :=
  ⟨⟨4905424594, 9663676416⟩, 30, [], 30⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4905424594 9663676416 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 4258520 (mod 8388608): B = 4905815122 (mod 9663676416), clock 30, endpoint 590028023 + 1162261467 z. -/
def route237 : Chain :=
  ⟨⟨4905815122, 9663676416⟩, 30, [], 30⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4905815122 9663676416 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 4258634 (mod 8388608): B = 4905946450 (mod 9663676416), clock 30, endpoint 590043818 + 1162261467 z. -/
def route238 : Chain :=
  ⟨⟨4905946450, 9663676416⟩, 30, [], 30⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4905946450 9663676416 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 4258949 (mod 8388608): B = 4906309330 (mod 9663676416), clock 30, endpoint 196695821 + 387420489 z. -/
def route239 : Chain :=
  ⟨⟨4906309330, 9663676416⟩, 30, [], 30⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4906309330 9663676416 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 4259118 (mod 8388608): B = 4906504018 (mod 9663676416), clock 30, endpoint 590110877 + 1162261467 z. -/
def route240 : Chain :=
  ⟨⟨4906504018, 9663676416⟩, 30, [], 30⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4906504018 9663676416 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 4259259 (mod 8388608): B = 4906666450 (mod 9663676416), clock 30, endpoint 196710140 + 387420489 z. -/
def route241 : Chain :=
  ⟨⟨4906666450, 9663676416⟩, 30, [], 30⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4906666450 9663676416 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 4259470 (mod 8388608): B = 4906909522 (mod 9663676416), clock 30, endpoint 590159648 + 1162261467 z. -/
def route242 : Chain :=
  ⟨⟨4906909522, 9663676416⟩, 30, [], 30⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4906909522 9663676416 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 4259474 (mod 8388608): B = 4906914130 (mod 9663676416), clock 30, endpoint 1770480605 + 3486784401 z. -/
def route243 : Chain :=
  ⟨⟨4906914130, 9663676416⟩, 30, [], 30⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4906914130 9663676416 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 4259481 (mod 8388608): B = 4906922194 (mod 9663676416), clock 30, endpoint 196720391 + 387420489 z. -/
def route244 : Chain :=
  ⟨⟨4906922194, 9663676416⟩, 30, [], 30⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4906922194 9663676416 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 4260119 (mod 8388608): B = 4907657170 (mod 9663676416), clock 30, endpoint 196749857 + 387420489 z. -/
def route245 : Chain :=
  ⟨⟨4907657170, 9663676416⟩, 30, [], 30⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4907657170 9663676416 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 4260463 (mod 8388608): B = 4908053458 (mod 9663676416), clock 30, endpoint 65588582 + 129140163 z. -/
def route246 : Chain :=
  ⟨⟨4908053458, 9663676416⟩, 30, [], 30⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4908053458 9663676416 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 4260647 (mod 8388608): B = 4908265426 (mod 9663676416), clock 30, endpoint 1770968171 + 3486784401 z. -/
def route247 : Chain :=
  ⟨⟨4908265426, 9663676416⟩, 30, [], 30⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4908265426 9663676416 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 4260729 (mod 8388608): B = 4908359890 (mod 9663676416), clock 30, endpoint 7288076 + 14348907 z. -/
def route248 : Chain :=
  ⟨⟨4908359890, 9663676416⟩, 30, [], 30⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4908359890 9663676416 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 4260773 (mod 8388608): B = 4908410578 (mod 9663676416), clock 30, endpoint 196780061 + 387420489 z. -/
def route249 : Chain :=
  ⟨⟨4908410578, 9663676416⟩, 30, [], 30⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4908410578 9663676416 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 4261019 (mod 8388608): B = 4908693970 (mod 9663676416), clock 30, endpoint 65597141 + 129140163 z. -/
def route250 : Chain :=
  ⟨⟨4908693970, 9663676416⟩, 30, [], 30⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4908693970 9663676416 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 4261503 (mod 8388608): B = 4909251538 (mod 9663676416), clock 30, endpoint 65604593 + 129140163 z. -/
def route251 : Chain :=
  ⟨⟨4909251538, 9663676416⟩, 30, [], 30⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4909251538 9663676416 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 4262377 (mod 8388608): B = 4910258386 (mod 9663676416), clock 30, endpoint 196854140 + 387420489 z. -/
def route252 : Chain :=
  ⟨⟨4910258386, 9663676416⟩, 30, [], 30⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4910258386 9663676416 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 4262501 (mod 8388608): B = 4910401234 (mod 9663676416), clock 30, endpoint 65619956 + 129140163 z. -/
def route253 : Chain :=
  ⟨⟨4910401234, 9663676416⟩, 30, [], 30⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4910401234 9663676416 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 4263577 (mod 8388608): B = 4911640786 (mod 9663676416), clock 30, endpoint 196909562 + 387420489 z. -/
def route254 : Chain :=
  ⟨⟨4911640786, 9663676416⟩, 30, [], 30⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4911640786 9663676416 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 4263745 (mod 8388608): B = 4911834322 (mod 9663676416), clock 30, endpoint 196917320 + 387420489 z. -/
def route255 : Chain :=
  ⟨⟨4911834322, 9663676416⟩, 30, [], 30⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4911834322 9663676416 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 4263986 (mod 8388608): B = 4912111954 (mod 9663676416), clock 30, endpoint 1772356049 + 3486784401 z. -/
def route256 : Chain :=
  ⟨⟨4912111954, 9663676416⟩, 30, [], 30⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4912111954 9663676416 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 4264536 (mod 8388608): B = 4912745554 (mod 9663676416), clock 30, endpoint 1772584661 + 3486784401 z. -/
def route257 : Chain :=
  ⟨⟨4912745554, 9663676416⟩, 30, [], 30⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4912745554 9663676416 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 4264551 (mod 8388608): B = 4912762834 (mod 9663676416), clock 30, endpoint 1772590898 + 3486784401 z. -/
def route258 : Chain :=
  ⟨⟨4912762834, 9663676416⟩, 30, [], 30⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4912762834 9663676416 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 4264603 (mod 8388608): B = 4912822738 (mod 9663676416), clock 30, endpoint 196956947 + 387420489 z. -/
def route259 : Chain :=
  ⟨⟨4912822738, 9663676416⟩, 30, [], 30⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4912822738 9663676416 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 4264703 (mod 8388608): B = 4912937938 (mod 9663676416), clock 30, endpoint 1772654078 + 3486784401 z. -/
def route260 : Chain :=
  ⟨⟨4912937938, 9663676416⟩, 30, [], 30⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4912937938 9663676416 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 4264832 (mod 8388608): B = 4913086546 (mod 9663676416), clock 30, endpoint 196967522 + 387420489 z. -/
def route261 : Chain :=
  ⟨⟨4913086546, 9663676416⟩, 30, [], 30⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4913086546 9663676416 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 4265174 (mod 8388608): B = 4913480530 (mod 9663676416), clock 30, endpoint 196983317 + 387420489 z. -/
def route262 : Chain :=
  ⟨⟨4913480530, 9663676416⟩, 30, [], 30⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4913480530 9663676416 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 4265336 (mod 8388608): B = 4913667154 (mod 9663676416), clock 30, endpoint 21887867 + 43046721 z. -/
def route263 : Chain :=
  ⟨⟨4913667154, 9663676416⟩, 30, [], 30⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4913667154 9663676416 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 4265736 (mod 8388608): B = 4914127954 (mod 9663676416), clock 30, endpoint 197009273 + 387420489 z. -/
def route264 : Chain :=
  ⟨⟨4914127954, 9663676416⟩, 30, [], 30⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4914127954 9663676416 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 4266390 (mod 8388608): B = 4914881362 (mod 9663676416), clock 30, endpoint 197039477 + 387420489 z. -/
def route265 : Chain :=
  ⟨⟨4914881362, 9663676416⟩, 30, [], 30⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4914881362 9663676416 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 4266415 (mod 8388608): B = 4914910162 (mod 9663676416), clock 30, endpoint 1773365681 + 3486784401 z. -/
def route266 : Chain :=
  ⟨⟨4914910162, 9663676416⟩, 30, [], 30⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4914910162 9663676416 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 4266534 (mod 8388608): B = 4915047250 (mod 9663676416), clock 30, endpoint 197046128 + 387420489 z. -/
def route267 : Chain :=
  ⟨⟨4915047250, 9663676416⟩, 30, [], 30⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4915047250 9663676416 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 4266808 (mod 8388608): B = 4915362898 (mod 9663676416), clock 30, endpoint 197058782 + 387420489 z. -/
def route268 : Chain :=
  ⟨⟨4915362898, 9663676416⟩, 30, [], 30⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4915362898 9663676416 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 4266840 (mod 8388608): B = 4915399762 (mod 9663676416), clock 30, endpoint 65686754 + 129140163 z. -/
def route269 : Chain :=
  ⟨⟨4915399762, 9663676416⟩, 30, [], 30⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4915399762 9663676416 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 4267150 (mod 8388608): B = 4915756882 (mod 9663676416), clock 30, endpoint 197074577 + 387420489 z. -/
def route270 : Chain :=
  ⟨⟨4915756882, 9663676416⟩, 30, [], 30⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4915756882 9663676416 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 4267443 (mod 8388608): B = 4916094418 (mod 9663676416), clock 30, endpoint 591264326 + 1162261467 z. -/
def route271 : Chain :=
  ⟨⟨4916094418, 9663676416⟩, 30, [], 30⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4916094418 9663676416 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 4267522 (mod 8388608): B = 4916185426 (mod 9663676416), clock 30, endpoint 197091758 + 387420489 z. -/
def route272 : Chain :=
  ⟨⟨4916185426, 9663676416⟩, 30, [], 30⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4916185426 9663676416 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 4267906 (mod 8388608): B = 4916627794 (mod 9663676416), clock 30, endpoint 591328475 + 1162261467 z. -/
def route273 : Chain :=
  ⟨⟨4916627794, 9663676416⟩, 30, [], 30⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4916627794 9663676416 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 4267909 (mod 8388608): B = 4916631250 (mod 9663676416), clock 30, endpoint 197109632 + 387420489 z. -/
def route274 : Chain :=
  ⟨⟨4916631250, 9663676416⟩, 30, [], 30⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4916631250 9663676416 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 4268222 (mod 8388608): B = 4916991826 (mod 9663676416), clock 30, endpoint 65708030 + 129140163 z. -/
def route275 : Chain :=
  ⟨⟨4916991826, 9663676416⟩, 30, [], 30⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4916991826 9663676416 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 4268864 (mod 8388608): B = 4917731410 (mod 9663676416), clock 30, endpoint 591461210 + 1162261467 z. -/
def route276 : Chain :=
  ⟨⟨4917731410, 9663676416⟩, 30, [], 30⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4917731410 9663676416 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 4269027 (mod 8388608): B = 4917919186 (mod 9663676416), clock 30, endpoint 65720423 + 129140163 z. -/
def route277 : Chain :=
  ⟨⟨4917919186, 9663676416⟩, 30, [], 30⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4917919186 9663676416 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 4269258 (mod 8388608): B = 4918185298 (mod 9663676416), clock 30, endpoint 65723978 + 129140163 z. -/
def route278 : Chain :=
  ⟨⟨4918185298, 9663676416⟩, 30, [], 30⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4918185298 9663676416 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 4269598 (mod 8388608): B = 4918576978 (mod 9663676416), clock 30, endpoint 15972198455 + 31381059609 z. -/
def route279 : Chain :=
  ⟨⟨4918576978, 9663676416⟩, 30, [], 30⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4918576978 9663676416 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 4269875 (mod 8388608): B = 4918896082 (mod 9663676416), clock 30, endpoint 1774803854 + 3486784401 z. -/
def route280 : Chain :=
  ⟨⟨4918896082, 9663676416⟩, 30, [], 30⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4918896082 9663676416 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 4270118 (mod 8388608): B = 4919176018 (mod 9663676416), clock 30, endpoint 591634955 + 1162261467 z. -/
def route281 : Chain :=
  ⟨⟨4919176018, 9663676416⟩, 30, [], 30⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4919176018 9663676416 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 4270702 (mod 8388608): B = 4919848786 (mod 9663676416), clock 30, endpoint 65746208 + 129140163 z. -/
def route282 : Chain :=
  ⟨⟨4919848786, 9663676416⟩, 30, [], 30⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4919848786 9663676416 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 4271146 (mod 8388608): B = 4920360274 (mod 9663676416), clock 30, endpoint 1775332154 + 3486784401 z. -/
def route283 : Chain :=
  ⟨⟨4920360274, 9663676416⟩, 30, [], 30⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4920360274 9663676416 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 4271196 (mod 8388608): B = 4920417874 (mod 9663676416), clock 30, endpoint 65753813 + 129140163 z. -/
def route284 : Chain :=
  ⟨⟨4920417874, 9663676416⟩, 30, [], 30⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4920417874 9663676416 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 4271816 (mod 8388608): B = 4921132114 (mod 9663676416), clock 30, endpoint 591870215 + 1162261467 z. -/
def route285 : Chain :=
  ⟨⟨4921132114, 9663676416⟩, 30, [], 30⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4921132114 9663676416 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 4272178 (mod 8388608): B = 4921549138 (mod 9663676416), clock 30, endpoint 1775761112 + 3486784401 z. -/
def route286 : Chain :=
  ⟨⟨4921549138, 9663676416⟩, 30, [], 30⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4921549138 9663676416 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 4272222 (mod 8388608): B = 4921599826 (mod 9663676416), clock 30, endpoint 65769608 + 129140163 z. -/
def route287 : Chain :=
  ⟨⟨4921599826, 9663676416⟩, 30, [], 30⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4921599826 9663676416 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 4272448 (mod 8388608): B = 4921860178 (mod 9663676416), clock 30, endpoint 1775873342 + 3486784401 z. -/
def route288 : Chain :=
  ⟨⟨4921860178, 9663676416⟩, 30, [], 30⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4921860178 9663676416 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 4272564 (mod 8388608): B = 4921993810 (mod 9663676416), clock 30, endpoint 65774873 + 129140163 z. -/
def route289 : Chain :=
  ⟨⟨4921993810, 9663676416⟩, 30, [], 30⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4921993810 9663676416 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 4272678 (mod 8388608): B = 4922125138 (mod 9663676416), clock 30, endpoint 65776628 + 129140163 z. -/
def route290 : Chain :=
  ⟨⟨4922125138, 9663676416⟩, 30, [], 30⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4922125138 9663676416 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 4272987 (mod 8388608): B = 4922481106 (mod 9663676416), clock 30, endpoint 197344154 + 387420489 z. -/
def route291 : Chain :=
  ⟨⟨4922481106, 9663676416⟩, 30, [], 30⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4922481106 9663676416 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 4273489 (mod 8388608): B = 4923059410 (mod 9663676416), clock 30, endpoint 197367338 + 387420489 z. -/
def route292 : Chain :=
  ⟨⟨4923059410, 9663676416⟩, 30, [], 30⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4923059410 9663676416 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 4274097 (mod 8388608): B = 4923759826 (mod 9663676416), clock 30, endpoint 197395418 + 387420489 z. -/
def route293 : Chain :=
  ⟨⟨4923759826, 9663676416⟩, 30, [], 30⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4923759826 9663676416 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 4274279 (mod 8388608): B = 4923969490 (mod 9663676416), clock 30, endpoint 197403824 + 387420489 z. -/
def route294 : Chain :=
  ⟨⟨4923969490, 9663676416⟩, 30, [], 30⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4923969490 9663676416 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 4274439 (mod 8388608): B = 4924153810 (mod 9663676416), clock 30, endpoint 197411213 + 387420489 z. -/
def route295 : Chain :=
  ⟨⟨4924153810, 9663676416⟩, 30, [], 30⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4924153810 9663676416 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 4274803 (mod 8388608): B = 4924573138 (mod 9663676416), clock 30, endpoint 592284071 + 1162261467 z. -/
def route296 : Chain :=
  ⟨⟨4924573138, 9663676416⟩, 30, [], 30⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4924573138 9663676416 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 4274808 (mod 8388608): B = 4924578898 (mod 9663676416), clock 30, endpoint 592284764 + 1162261467 z. -/
def route297 : Chain :=
  ⟨⟨4924578898, 9663676416⟩, 30, [], 30⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4924578898 9663676416 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 4274846 (mod 8388608): B = 4924622674 (mod 9663676416), clock 30, endpoint 592290029 + 1162261467 z. -/
def route298 : Chain :=
  ⟨⟨4924622674, 9663676416⟩, 30, [], 30⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4924622674 9663676416 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 4274927 (mod 8388608): B = 4924715986 (mod 9663676416), clock 30, endpoint 65811251 + 129140163 z. -/
def route299 : Chain :=
  ⟨⟨4924715986, 9663676416⟩, 30, [], 30⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4924715986 9663676416 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 4274960 (mod 8388608): B = 4924754002 (mod 9663676416), clock 30, endpoint 592305824 + 1162261467 z. -/
def route300 : Chain :=
  ⟨⟨4924754002, 9663676416⟩, 30, [], 30⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4924754002 9663676416 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 4275001 (mod 8388608): B = 4924801234 (mod 9663676416), clock 30, endpoint 197437169 + 387420489 z. -/
def route301 : Chain :=
  ⟨⟨4924801234, 9663676416⟩, 30, [], 30⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4924801234 9663676416 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 4275154 (mod 8388608): B = 4924977490 (mod 9663676416), clock 30, endpoint 1776998108 + 3486784401 z. -/
def route302 : Chain :=
  ⟨⟨4924977490, 9663676416⟩, 30, [], 30⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4924977490 9663676416 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 4275845 (mod 8388608): B = 4925773522 (mod 9663676416), clock 30, endpoint 197476148 + 387420489 z. -/
def route303 : Chain :=
  ⟨⟨4925773522, 9663676416⟩, 30, [], 30⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4925773522 9663676416 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 4275951 (mod 8388608): B = 4925895634 (mod 9663676416), clock 30, endpoint 197481044 + 387420489 z. -/
def route304 : Chain :=
  ⟨⟨4925895634, 9663676416⟩, 30, [], 30⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4925895634 9663676416 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 4276133 (mod 8388608): B = 4926105298 (mod 9663676416), clock 30, endpoint 592468346 + 1162261467 z. -/
def route305 : Chain :=
  ⟨⟨4926105298, 9663676416⟩, 30, [], 30⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4926105298 9663676416 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 4276242 (mod 8388608): B = 4926230866 (mod 9663676416), clock 30, endpoint 592483448 + 1162261467 z. -/
def route306 : Chain :=
  ⟨⟨4926230866, 9663676416⟩, 30, [], 30⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4926230866 9663676416 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 4276280 (mod 8388608): B = 4926274642 (mod 9663676416), clock 30, endpoint 592488713 + 1162261467 z. -/
def route307 : Chain :=
  ⟨⟨4926274642, 9663676416⟩, 30, [], 30⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4926274642 9663676416 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 4276293 (mod 8388608): B = 4926289618 (mod 9663676416), clock 30, endpoint 197496839 + 387420489 z. -/
def route308 : Chain :=
  ⟨⟨4926289618, 9663676416⟩, 30, [], 30⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4926289618 9663676416 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 4276295 (mod 8388608): B = 4926291922 (mod 9663676416), clock 30, endpoint 65832311 + 129140163 z. -/
def route309 : Chain :=
  ⟨⟨4926291922, 9663676416⟩, 30, [], 30⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4926291922 9663676416 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 4276399 (mod 8388608): B = 4926411730 (mod 9663676416), clock 30, endpoint 592505201 + 1162261467 z. -/
def route310 : Chain :=
  ⟨⟨4926411730, 9663676416⟩, 30, [], 30⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4926411730 9663676416 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 4276547 (mod 8388608): B = 4926582226 (mod 9663676416), clock 30, endpoint 65836190 + 129140163 z. -/
def route311 : Chain :=
  ⟨⟨4926582226, 9663676416⟩, 30, [], 30⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4926582226 9663676416 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 4276637 (mod 8388608): B = 4926685906 (mod 9663676416), clock 30, endpoint 65837576 + 129140163 z. -/
def route312 : Chain :=
  ⟨⟨4926685906, 9663676416⟩, 30, [], 30⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4926685906 9663676416 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 4277491 (mod 8388608): B = 4927669714 (mod 9663676416), clock 30, endpoint 592656500 + 1162261467 z. -/
def route313 : Chain :=
  ⟨⟨4927669714, 9663676416⟩, 30, [], 30⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4927669714 9663676416 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 4278105 (mod 8388608): B = 4928377042 (mod 9663676416), clock 30, endpoint 65860175 + 129140163 z. -/
def route314 : Chain :=
  ⟨⟨4928377042, 9663676416⟩, 30, [], 30⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4928377042 9663676416 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 4278251 (mod 8388608): B = 4928545234 (mod 9663676416), clock 30, endpoint 592761800 + 1162261467 z. -/
def route315 : Chain :=
  ⟨⟨4928545234, 9663676416⟩, 30, [], 30⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4928545234 9663676416 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 4278279 (mod 8388608): B = 4928577490 (mod 9663676416), clock 30, endpoint 592765679 + 1162261467 z. -/
def route316 : Chain :=
  ⟨⟨4928577490, 9663676416⟩, 30, [], 30⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4928577490 9663676416 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 4278437 (mod 8388608): B = 4928759506 (mod 9663676416), clock 30, endpoint 197595857 + 387420489 z. -/
def route317 : Chain :=
  ⟨⟨4928759506, 9663676416⟩, 30, [], 30⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4928759506 9663676416 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 4279295 (mod 8388608): B = 4929747922 (mod 9663676416), clock 30, endpoint 197635484 + 387420489 z. -/
def route318 : Chain :=
  ⟨⟨4929747922, 9663676416⟩, 30, [], 30⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4929747922 9663676416 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 4279621 (mod 8388608): B = 4930123474 (mod 9663676416), clock 30, endpoint 21961172 + 43046721 z. -/
def route319 : Chain :=
  ⟨⟨4930123474, 9663676416⟩, 30, [], 30⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4930123474 9663676416 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 4280057 (mod 8388608): B = 4930625746 (mod 9663676416), clock 30, endpoint 65890226 + 129140163 z. -/
def route320 : Chain :=
  ⟨⟨4930625746, 9663676416⟩, 30, [], 30⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4930625746 9663676416 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 4280663 (mod 8388608): B = 4931323858 (mod 9663676416), clock 30, endpoint 197698664 + 387420489 z. -/
def route321 : Chain :=
  ⟨⟨4931323858, 9663676416⟩, 30, [], 30⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4931323858 9663676416 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 4280719 (mod 8388608): B = 4931388370 (mod 9663676416), clock 30, endpoint 21966806 + 43046721 z. -/
def route322 : Chain :=
  ⟨⟨4931388370, 9663676416⟩, 30, [], 30⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4931388370 9663676416 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 4280862 (mod 8388608): B = 4931553106 (mod 9663676416), clock 30, endpoint 1779370679 + 3486784401 z. -/
def route323 : Chain :=
  ⟨⟨4931553106, 9663676416⟩, 30, [], 30⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4931553106 9663676416 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 4282112 (mod 8388608): B = 4932993106 (mod 9663676416), clock 30, endpoint 593296751 + 1162261467 z. -/
def route324 : Chain :=
  ⟨⟨4932993106, 9663676416⟩, 30, [], 30⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4932993106 9663676416 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 4282131 (mod 8388608): B = 4933014994 (mod 9663676416), clock 30, endpoint 1779898151 + 3486784401 z. -/
def route325 : Chain :=
  ⟨⟨4933014994, 9663676416⟩, 30, [], 30⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4933014994 9663676416 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 4282133 (mod 8388608): B = 4933017298 (mod 9663676416), clock 30, endpoint 65922185 + 129140163 z. -/
def route326 : Chain :=
  ⟨⟨4933017298, 9663676416⟩, 30, [], 30⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4933017298 9663676416 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 4282226 (mod 8388608): B = 4933124434 (mod 9663676416), clock 30, endpoint 593312546 + 1162261467 z. -/
def route327 : Chain :=
  ⟨⟨4933124434, 9663676416⟩, 30, [], 30⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4933124434 9663676416 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 4282451 (mod 8388608): B = 4933383634 (mod 9663676416), clock 30, endpoint 65927081 + 129140163 z. -/
def route328 : Chain :=
  ⟨⟨4933383634, 9663676416⟩, 30, [], 30⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4933383634 9663676416 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 4282475 (mod 8388608): B = 4933411282 (mod 9663676416), clock 30, endpoint 65927450 + 129140163 z. -/
def route329 : Chain :=
  ⟨⟨4933411282, 9663676416⟩, 30, [], 30⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4933411282 9663676416 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 4282526 (mod 8388608): B = 4933470034 (mod 9663676416), clock 30, endpoint 197784704 + 387420489 z. -/
def route330 : Chain :=
  ⟨⟨4933470034, 9663676416⟩, 30, [], 30⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4933470034 9663676416 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 4282910 (mod 8388608): B = 4933912402 (mod 9663676416), clock 30, endpoint 593407316 + 1162261467 z. -/
def route331 : Chain :=
  ⟨⟨4933912402, 9663676416⟩, 30, [], 30⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4933912402 9663676416 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 4283134 (mod 8388608): B = 4934170450 (mod 9663676416), clock 30, endpoint 197812784 + 387420489 z. -/
def route332 : Chain :=
  ⟨⟨4934170450, 9663676416⟩, 30, [], 30⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4934170450 9663676416 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 4283159 (mod 8388608): B = 4934199250 (mod 9663676416), clock 30, endpoint 65937980 + 129140163 z. -/
def route333 : Chain :=
  ⟨⟨4934199250, 9663676416⟩, 30, [], 30⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4934199250 9663676416 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 4283655 (mod 8388608): B = 4934770642 (mod 9663676416), clock 30, endpoint 593510537 + 1162261467 z. -/
def route334 : Chain :=
  ⟨⟨4934770642, 9663676416⟩, 30, [], 30⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4934770642 9663676416 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 4283731 (mod 8388608): B = 4934858194 (mod 9663676416), clock 30, endpoint 593521067 + 1162261467 z. -/
def route335 : Chain :=
  ⟨⟨4934858194, 9663676416⟩, 30, [], 30⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4934858194 9663676416 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 4284183 (mod 8388608): B = 4935378898 (mod 9663676416), clock 30, endpoint 1780751081 + 3486784401 z. -/
def route336 : Chain :=
  ⟨⟨4935378898, 9663676416⟩, 30, [], 30⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4935378898 9663676416 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 4284406 (mod 8388608): B = 4935635794 (mod 9663676416), clock 30, endpoint 65957177 + 129140163 z. -/
def route337 : Chain :=
  ⟨⟨4935635794, 9663676416⟩, 30, [], 30⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4935635794 9663676416 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 4284519 (mod 8388608): B = 4935765970 (mod 9663676416), clock 30, endpoint 593630246 + 1162261467 z. -/
def route338 : Chain :=
  ⟨⟨4935765970, 9663676416⟩, 30, [], 30⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4935765970 9663676416 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 4284552 (mod 8388608): B = 4935803986 (mod 9663676416), clock 30, endpoint 593634818 + 1162261467 z. -/
def route339 : Chain :=
  ⟨⟨4935803986, 9663676416⟩, 30, [], 30⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4935803986 9663676416 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 4284710 (mod 8388608): B = 4935986002 (mod 9663676416), clock 30, endpoint 65961857 + 129140163 z. -/
def route340 : Chain :=
  ⟨⟨4935986002, 9663676416⟩, 30, [], 30⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4935986002 9663676416 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 4285159 (mod 8388608): B = 4936503250 (mod 9663676416), clock 30, endpoint 593718923 + 1162261467 z. -/
def route341 : Chain :=
  ⟨⟨4936503250, 9663676416⟩, 30, [], 30⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4936503250 9663676416 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 4285350 (mod 8388608): B = 4936723282 (mod 9663676416), clock 30, endpoint 593745383 + 1162261467 z. -/
def route342 : Chain :=
  ⟨⟨4936723282, 9663676416⟩, 30, [], 30⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4936723282 9663676416 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 4285399 (mod 8388608): B = 4936779730 (mod 9663676416), clock 30, endpoint 197917391 + 387420489 z. -/
def route343 : Chain :=
  ⟨⟨4936779730, 9663676416⟩, 30, [], 30⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4936779730 9663676416 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 4285530 (mod 8388608): B = 4936930642 (mod 9663676416), clock 30, endpoint 593770322 + 1162261467 z. -/
def route344 : Chain :=
  ⟨⟨4936930642, 9663676416⟩, 30, [], 30⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4936930642 9663676416 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 4286008 (mod 8388608): B = 4937481298 (mod 9663676416), clock 30, endpoint 593836550 + 1162261467 z. -/
def route345 : Chain :=
  ⟨⟨4937481298, 9663676416⟩, 30, [], 30⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4937481298 9663676416 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 4286062 (mod 8388608): B = 4937543506 (mod 9663676416), clock 30, endpoint 593844032 + 1162261467 z. -/
def route346 : Chain :=
  ⟨⟨4937543506, 9663676416⟩, 30, [], 30⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4937543506 9663676416 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 4286424 (mod 8388608): B = 4937960530 (mod 9663676416), clock 30, endpoint 1781682563 + 3486784401 z. -/
def route347 : Chain :=
  ⟨⟨4937960530, 9663676416⟩, 30, [], 30⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4937960530 9663676416 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 4287002 (mod 8388608): B = 4938626386 (mod 9663676416), clock 30, endpoint 593974271 + 1162261467 z. -/
def route348 : Chain :=
  ⟨⟨4938626386, 9663676416⟩, 30, [], 30⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4938626386 9663676416 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 4287054 (mod 8388608): B = 4938686290 (mod 9663676416), clock 30, endpoint 1781944427 + 3486784401 z. -/
def route349 : Chain :=
  ⟨⟨4938686290, 9663676416⟩, 30, [], 30⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4938686290 9663676416 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 4287317 (mod 8388608): B = 4938989266 (mod 9663676416), clock 30, endpoint 22000664 + 43046721 z. -/
def route350 : Chain :=
  ⟨⟨4938989266, 9663676416⟩, 30, [], 30⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4938989266 9663676416 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 4288857 (mod 8388608): B = 4940763346 (mod 9663676416), clock 30, endpoint 198077096 + 387420489 z. -/
def route351 : Chain :=
  ⟨⟨4940763346, 9663676416⟩, 30, [], 30⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4940763346 9663676416 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 4289049 (mod 8388608): B = 4940984530 (mod 9663676416), clock 30, endpoint 66028655 + 129140163 z. -/
def route352 : Chain :=
  ⟨⟨4940984530, 9663676416⟩, 30, [], 30⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4940984530 9663676416 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 4289234 (mod 8388608): B = 4941197650 (mod 9663676416), clock 30, endpoint 594283520 + 1162261467 z. -/
def route353 : Chain :=
  ⟨⟨4941197650, 9663676416⟩, 30, [], 30⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4941197650 9663676416 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 4289503 (mod 8388608): B = 4941507538 (mod 9663676416), clock 30, endpoint 198106931 + 387420489 z. -/
def route354 : Chain :=
  ⟨⟨4941507538, 9663676416⟩, 30, [], 30⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4941507538 9663676416 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 4289857 (mod 8388608): B = 4941915346 (mod 9663676416), clock 30, endpoint 594369839 + 1162261467 z. -/
def route355 : Chain :=
  ⟨⟨4941915346, 9663676416⟩, 30, [], 30⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4941915346 9663676416 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 4290118 (mod 8388608): B = 4942216018 (mod 9663676416), clock 30, endpoint 198135335 + 387420489 z. -/
def route356 : Chain :=
  ⟨⟨4942216018, 9663676416⟩, 30, [], 30⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4942216018 9663676416 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 4290184 (mod 8388608): B = 4942292050 (mod 9663676416), clock 30, endpoint 594415145 + 1162261467 z. -/
def route357 : Chain :=
  ⟨⟨4942292050, 9663676416⟩, 30, [], 30⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4942292050 9663676416 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 4290227 (mod 8388608): B = 4942341586 (mod 9663676416), clock 30, endpoint 594421103 + 1162261467 z. -/
def route358 : Chain :=
  ⟨⟨4942341586, 9663676416⟩, 30, [], 30⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4942341586 9663676416 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 4290271 (mod 8388608): B = 4942392274 (mod 9663676416), clock 30, endpoint 198142400 + 387420489 z. -/
def route359 : Chain :=
  ⟨⟨4942392274, 9663676416⟩, 30, [], 30⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4942392274 9663676416 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 4290450 (mod 8388608): B = 4942598482 (mod 9663676416), clock 30, endpoint 594452000 + 1162261467 z. -/
def route360 : Chain :=
  ⟨⟨4942598482, 9663676416⟩, 30, [], 30⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4942598482 9663676416 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 4291562 (mod 8388608): B = 4943879506 (mod 9663676416), clock 30, endpoint 1783818209 + 3486784401 z. -/
def route361 : Chain :=
  ⟨⟨4943879506, 9663676416⟩, 30, [], 30⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4943879506 9663676416 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 4291639 (mod 8388608): B = 4943968210 (mod 9663676416), clock 30, endpoint 198205580 + 387420489 z. -/
def route362 : Chain :=
  ⟨⟨4943968210, 9663676416⟩, 30, [], 30⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4943968210 9663676416 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 4291700 (mod 8388608): B = 4944038482 (mod 9663676416), clock 30, endpoint 198208397 + 387420489 z. -/
def route363 : Chain :=
  ⟨⟨4944038482, 9663676416⟩, 30, [], 30⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4944038482 9663676416 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 4292226 (mod 8388608): B = 4944644434 (mod 9663676416), clock 30, endpoint 594698069 + 1162261467 z. -/
def route364 : Chain :=
  ⟨⟨4944644434, 9663676416⟩, 30, [], 30⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4944644434 9663676416 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 4292306 (mod 8388608): B = 4944736594 (mod 9663676416), clock 30, endpoint 1784127458 + 3486784401 z. -/
def route365 : Chain :=
  ⟨⟨4944736594, 9663676416⟩, 30, [], 30⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4944736594 9663676416 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 4293625 (mod 8388608): B = 4946256082 (mod 9663676416), clock 30, endpoint 22033034 + 43046721 z. -/
def route366 : Chain :=
  ⟨⟨4946256082, 9663676416⟩, 30, [], 30⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4946256082 9663676416 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 4294111 (mod 8388608): B = 4946815954 (mod 9663676416), clock 30, endpoint 594959240 + 1162261467 z. -/
def route367 : Chain :=
  ⟨⟨4946815954, 9663676416⟩, 30, [], 30⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4946815954 9663676416 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 4294398 (mod 8388608): B = 4947146578 (mod 9663676416), clock 30, endpoint 198333002 + 387420489 z. -/
def route368 : Chain :=
  ⟨⟨4947146578, 9663676416⟩, 30, [], 30⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4947146578 9663676416 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 4294663 (mod 8388608): B = 4947451858 (mod 9663676416), clock 30, endpoint 1785107162 + 3486784401 z. -/
def route369 : Chain :=
  ⟨⟨4947451858, 9663676416⟩, 30, [], 30⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4947451858 9663676416 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 4294835 (mod 8388608): B = 4947650002 (mod 9663676416), clock 30, endpoint 595059554 + 1162261467 z. -/
def route370 : Chain :=
  ⟨⟨4947650002, 9663676416⟩, 30, [], 30⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4947650002 9663676416 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 4294863 (mod 8388608): B = 4947682258 (mod 9663676416), clock 30, endpoint 66118160 + 129140163 z. -/
def route371 : Chain :=
  ⟨⟨4947682258, 9663676416⟩, 30, [], 30⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4947682258 9663676416 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 4294899 (mod 8388608): B = 4947723730 (mod 9663676416), clock 30, endpoint 198356141 + 387420489 z. -/
def route372 : Chain :=
  ⟨⟨4947723730, 9663676416⟩, 30, [], 30⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4947723730 9663676416 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 4294942 (mod 8388608): B = 4947773266 (mod 9663676416), clock 30, endpoint 5355669395 + 10460353203 z. -/
def route373 : Chain :=
  ⟨⟨4947773266, 9663676416⟩, 30, [], 30⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4947773266 9663676416 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 4295303 (mod 8388608): B = 4948189138 (mod 9663676416), clock 30, endpoint 1785373184 + 3486784401 z. -/
def route374 : Chain :=
  ⟨⟨4948189138, 9663676416⟩, 30, [], 30⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4948189138 9663676416 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 4295647 (mod 8388608): B = 4948585426 (mod 9663676416), clock 30, endpoint 66130229 + 129140163 z. -/
def route375 : Chain :=
  ⟨⟨4948585426, 9663676416⟩, 30, [], 30⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4948585426 9663676416 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 4296141 (mod 8388608): B = 4949154514 (mod 9663676416), clock 30, endpoint 66137834 + 129140163 z. -/
def route376 : Chain :=
  ⟨⟨4949154514, 9663676416⟩, 30, [], 30⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4949154514 9663676416 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 4296255 (mod 8388608): B = 4949285842 (mod 9663676416), clock 30, endpoint 66139589 + 129140163 z. -/
def route377 : Chain :=
  ⟨⟨4949285842, 9663676416⟩, 30, [], 30⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4949285842 9663676416 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 4296287 (mod 8388608): B = 4949322706 (mod 9663676416), clock 30, endpoint 1785782189 + 3486784401 z. -/
def route378 : Chain :=
  ⟨⟨4949322706, 9663676416⟩, 30, [], 30⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4949322706 9663676416 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 4296495 (mod 8388608): B = 4949562322 (mod 9663676416), clock 30, endpoint 198429851 + 387420489 z. -/
def route379 : Chain :=
  ⟨⟨4949562322, 9663676416⟩, 30, [], 30⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4949562322 9663676416 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 4296549 (mod 8388608): B = 4949624530 (mod 9663676416), clock 30, endpoint 198432344 + 387420489 z. -/
def route380 : Chain :=
  ⟨⟨4949624530, 9663676416⟩, 30, [], 30⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4949624530 9663676416 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 4296930 (mod 8388608): B = 4950063442 (mod 9663676416), clock 30, endpoint 595349819 + 1162261467 z. -/
def route381 : Chain :=
  ⟨⟨4950063442, 9663676416⟩, 30, [], 30⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4950063442 9663676416 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 4297098 (mod 8388608): B = 4950256978 (mod 9663676416), clock 30, endpoint 595373096 + 1162261467 z. -/
def route382 : Chain :=
  ⟨⟨4950256978, 9663676416⟩, 30, [], 30⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4950256978 9663676416 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 4297229 (mod 8388608): B = 4950407890 (mod 9663676416), clock 30, endpoint 595391249 + 1162261467 z. -/
def route383 : Chain :=
  ⟨⟨4950407890, 9663676416⟩, 30, [], 30⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4950407890 9663676416 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 4297286 (mod 8388608): B = 4950473554 (mod 9663676416), clock 30, endpoint 198466382 + 387420489 z. -/
def route384 : Chain :=
  ⟨⟨4950473554, 9663676416⟩, 30, [], 30⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4950473554 9663676416 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 4297446 (mod 8388608): B = 4950657874 (mod 9663676416), clock 30, endpoint 198473771 + 387420489 z. -/
def route385 : Chain :=
  ⟨⟨4950657874, 9663676416⟩, 30, [], 30⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4950657874 9663676416 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 4297450 (mod 8388608): B = 4950662482 (mod 9663676416), clock 30, endpoint 595421867 + 1162261467 z. -/
def route386 : Chain :=
  ⟨⟨4950662482, 9663676416⟩, 30, [], 30⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4950662482 9663676416 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 4297560 (mod 8388608): B = 4950789202 (mod 9663676416), clock 30, endpoint 198479036 + 387420489 z. -/
def route387 : Chain :=
  ⟨⟨4950789202, 9663676416⟩, 30, [], 30⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4950789202 9663676416 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 4297810 (mod 8388608): B = 4951077202 (mod 9663676416), clock 30, endpoint 595471745 + 1162261467 z. -/
def route388 : Chain :=
  ⟨⟨4951077202, 9663676416⟩, 30, [], 30⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4951077202 9663676416 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 4298079 (mod 8388608): B = 4951387090 (mod 9663676416), clock 30, endpoint 1786527047 + 3486784401 z. -/
def route389 : Chain :=
  ⟨⟨4951387090, 9663676416⟩, 30, [], 30⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4951387090 9663676416 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 4298125 (mod 8388608): B = 4951440082 (mod 9663676416), clock 30, endpoint 66168377 + 129140163 z. -/
def route390 : Chain :=
  ⟨⟨4951440082, 9663676416⟩, 30, [], 30⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4951440082 9663676416 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 4298356 (mod 8388608): B = 4951706194 (mod 9663676416), clock 30, endpoint 1786642184 + 3486784401 z. -/
def route391 : Chain :=
  ⟨⟨4951706194, 9663676416⟩, 30, [], 30⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4951706194 9663676416 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 4298500 (mod 8388608): B = 4951872082 (mod 9663676416), clock 30, endpoint 198522449 + 387420489 z. -/
def route392 : Chain :=
  ⟨⟨4951872082, 9663676416⟩, 30, [], 30⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4951872082 9663676416 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 4298628 (mod 8388608): B = 4952019538 (mod 9663676416), clock 30, endpoint 595585082 + 1162261467 z. -/
def route393 : Chain :=
  ⟨⟨4952019538, 9663676416⟩, 30, [], 30⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4952019538 9663676416 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 4298856 (mod 8388608): B = 4952282194 (mod 9663676416), clock 30, endpoint 595616672 + 1162261467 z. -/
def route394 : Chain :=
  ⟨⟨4952282194, 9663676416⟩, 30, [], 30⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4952282194 9663676416 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 4298991 (mod 8388608): B = 4952437714 (mod 9663676416), clock 30, endpoint 66181709 + 129140163 z. -/
def route395 : Chain :=
  ⟨⟨4952437714, 9663676416⟩, 30, [], 30⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4952437714 9663676416 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 4298993 (mod 8388608): B = 4952440018 (mod 9663676416), clock 30, endpoint 595635653 + 1162261467 z. -/
def route396 : Chain :=
  ⟨⟨4952440018, 9663676416⟩, 30, [], 30⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4952440018 9663676416 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 4299181 (mod 8388608): B = 4952656594 (mod 9663676416), clock 30, endpoint 595661708 + 1162261467 z. -/
def route397 : Chain :=
  ⟨⟨4952656594, 9663676416⟩, 30, [], 30⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4952656594 9663676416 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 4299198 (mod 8388608): B = 4952676178 (mod 9663676416), clock 30, endpoint 595664057 + 1162261467 z. -/
def route398 : Chain :=
  ⟨⟨4952676178, 9663676416⟩, 30, [], 30⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4952676178 9663676416 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 4299411 (mod 8388608): B = 4952921554 (mod 9663676416), clock 30, endpoint 595693568 + 1162261467 z. -/
def route399 : Chain :=
  ⟨⟨4952921554, 9663676416⟩, 30, [], 30⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4952921554 9663676416 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 4299623 (mod 8388608): B = 4953165778 (mod 9663676416), clock 30, endpoint 595722944 + 1162261467 z. -/
def route400 : Chain :=
  ⟨⟨4953165778, 9663676416⟩, 30, [], 30⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4953165778 9663676416 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 4299943 (mod 8388608): B = 4953534418 (mod 9663676416), clock 30, endpoint 595767278 + 1162261467 z. -/
def route401 : Chain :=
  ⟨⟨4953534418, 9663676416⟩, 30, [], 30⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4953534418 9663676416 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 4300551 (mod 8388608): B = 4954234834 (mod 9663676416), clock 30, endpoint 595851518 + 1162261467 z. -/
def route402 : Chain :=
  ⟨⟨4954234834, 9663676416⟩, 30, [], 30⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4954234834 9663676416 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 4301210 (mod 8388608): B = 4954994002 (mod 9663676416), clock 30, endpoint 595942823 + 1162261467 z. -/
def route403 : Chain :=
  ⟨⟨4954994002, 9663676416⟩, 30, [], 30⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4954994002 9663676416 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 4301625 (mod 8388608): B = 4955472082 (mod 9663676416), clock 30, endpoint 198666776 + 387420489 z. -/
def route404 : Chain :=
  ⟨⟨4955472082, 9663676416⟩, 30, [], 30⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4955472082 9663676416 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 4302143 (mod 8388608): B = 4956068818 (mod 9663676416), clock 30, endpoint 198690698 + 387420489 z. -/
def route405 : Chain :=
  ⟨⟨4956068818, 9663676416⟩, 30, [], 30⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4956068818 9663676416 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 4302827 (mod 8388608): B = 4956856786 (mod 9663676416), clock 30, endpoint 198722288 + 387420489 z. -/
def route406 : Chain :=
  ⟨⟨4956856786, 9663676416⟩, 30, [], 30⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4956856786 9663676416 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 4304195 (mod 8388608): B = 4958432722 (mod 9663676416), clock 30, endpoint 198785468 + 387420489 z. -/
def route407 : Chain :=
  ⟨⟨4958432722, 9663676416⟩, 30, [], 30⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4958432722 9663676416 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 4304453 (mod 8388608): B = 4958729938 (mod 9663676416), clock 30, endpoint 66265796 + 129140163 z. -/
def route408 : Chain :=
  ⟨⟨4958729938, 9663676416⟩, 30, [], 30⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4958729938 9663676416 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 4305009 (mod 8388608): B = 4959370450 (mod 9663676416), clock 30, endpoint 1789407551 + 3486784401 z. -/
def route409 : Chain :=
  ⟨⟨4959370450, 9663676416⟩, 30, [], 30⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4959370450 9663676416 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 4305031 (mod 8388608): B = 4959395794 (mod 9663676416), clock 30, endpoint 198824078 + 387420489 z. -/
def route410 : Chain :=
  ⟨⟨4959395794, 9663676416⟩, 30, [], 30⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4959395794 9663676416 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 4305107 (mod 8388608): B = 4959483346 (mod 9663676416), clock 30, endpoint 198827588 + 387420489 z. -/
def route411 : Chain :=
  ⟨⟨4959483346, 9663676416⟩, 30, [], 30⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4959483346 9663676416 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 4305343 (mod 8388608): B = 4959755218 (mod 9663676416), clock 30, endpoint 198838487 + 387420489 z. -/
def route412 : Chain :=
  ⟨⟨4959755218, 9663676416⟩, 30, [], 30⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4959755218 9663676416 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 4305351 (mod 8388608): B = 4959764434 (mod 9663676416), clock 30, endpoint 1789549706 + 3486784401 z. -/
def route413 : Chain :=
  ⟨⟨4959764434, 9663676416⟩, 30, [], 30⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4959764434 9663676416 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 4305618 (mod 8388608): B = 4960072018 (mod 9663676416), clock 30, endpoint 1789660685 + 3486784401 z. -/
def route414 : Chain :=
  ⟨⟨4960072018, 9663676416⟩, 30, [], 30⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4960072018 9663676416 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 4305943 (mod 8388608): B = 4960446418 (mod 9663676416), clock 30, endpoint 198866198 + 387420489 z. -/
def route415 : Chain :=
  ⟨⟨4960446418, 9663676416⟩, 30, [], 30⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4960446418 9663676416 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 4306130 (mod 8388608): B = 4960661842 (mod 9663676416), clock 30, endpoint 596624501 + 1162261467 z. -/
def route416 : Chain :=
  ⟨⟨4960661842, 9663676416⟩, 30, [], 30⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4960661842 9663676416 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 4306133 (mod 8388608): B = 4960665298 (mod 9663676416), clock 30, endpoint 198874973 + 387420489 z. -/
def route417 : Chain :=
  ⟨⟨4960665298, 9663676416⟩, 30, [], 30⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4960665298 9663676416 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 4306247 (mod 8388608): B = 4960796626 (mod 9663676416), clock 30, endpoint 198880238 + 387420489 z. -/
def route418 : Chain :=
  ⟨⟨4960796626, 9663676416⟩, 30, [], 30⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4960796626 9663676416 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 4306282 (mod 8388608): B = 4960836946 (mod 9663676416), clock 30, endpoint 596645561 + 1162261467 z. -/
def route419 : Chain :=
  ⟨⟨4960836946, 9663676416⟩, 30, [], 30⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4960836946 9663676416 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 4306363 (mod 8388608): B = 4960930258 (mod 9663676416), clock 30, endpoint 66295199 + 129140163 z. -/
def route420 : Chain :=
  ⟨⟨4960930258, 9663676416⟩, 30, [], 30⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4960930258 9663676416 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 4306589 (mod 8388608): B = 4961190610 (mod 9663676416), clock 30, endpoint 198896033 + 387420489 z. -/
def route421 : Chain :=
  ⟨⟨4961190610, 9663676416⟩, 30, [], 30⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4961190610 9663676416 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 4306738 (mod 8388608): B = 4961362258 (mod 9663676416), clock 30, endpoint 596708741 + 1162261467 z. -/
def route422 : Chain :=
  ⟨⟨4961362258, 9663676416⟩, 30, [], 30⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4961362258 9663676416 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 4306793 (mod 8388608): B = 4961425618 (mod 9663676416), clock 30, endpoint 596716361 + 1162261467 z. -/
def route423 : Chain :=
  ⟨⟨4961425618, 9663676416⟩, 30, [], 30⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4961425618 9663676416 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 4306811 (mod 8388608): B = 4961446354 (mod 9663676416), clock 30, endpoint 22100699 + 43046721 z. -/
def route424 : Chain :=
  ⟨⟨4961446354, 9663676416⟩, 30, [], 30⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4961446354 9663676416 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 4307455 (mod 8388608): B = 4962188242 (mod 9663676416), clock 30, endpoint 596808083 + 1162261467 z. -/
def route425 : Chain :=
  ⟨⟨4962188242, 9663676416⟩, 30, [], 30⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4962188242 9663676416 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 4307475 (mod 8388608): B = 4962211282 (mod 9663676416), clock 30, endpoint 596810855 + 1162261467 z. -/
def route426 : Chain :=
  ⟨⟨4962211282, 9663676416⟩, 30, [], 30⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4962211282 9663676416 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 4307539 (mod 8388608): B = 4962285010 (mod 9663676416), clock 30, endpoint 1790459174 + 3486784401 z. -/
def route427 : Chain :=
  ⟨⟨4962285010, 9663676416⟩, 30, [], 30⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4962285010 9663676416 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 4307731 (mod 8388608): B = 4962506194 (mod 9663676416), clock 30, endpoint 66316259 + 129140163 z. -/
def route428 : Chain :=
  ⟨⟨4962506194, 9663676416⟩, 30, [], 30⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4962506194 9663676416 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 4307798 (mod 8388608): B = 4962583378 (mod 9663676416), clock 30, endpoint 198951869 + 387420489 z. -/
def route429 : Chain :=
  ⟨⟨4962583378, 9663676416⟩, 30, [], 30⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4962583378 9663676416 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 4307927 (mod 8388608): B = 4962731986 (mod 9663676416), clock 30, endpoint 198957827 + 387420489 z. -/
def route430 : Chain :=
  ⟨⟨4962731986, 9663676416⟩, 30, [], 30⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4962731986 9663676416 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 4308003 (mod 8388608): B = 4962819538 (mod 9663676416), clock 30, endpoint 198961337 + 387420489 z. -/
def route431 : Chain :=
  ⟨⟨4962819538, 9663676416⟩, 30, [], 30⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4962819538 9663676416 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 4308138 (mod 8388608): B = 4962975058 (mod 9663676416), clock 30, endpoint 1790708141 + 3486784401 z. -/
def route432 : Chain :=
  ⟨⟨4962975058, 9663676416⟩, 30, [], 30⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4962975058 9663676416 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 4308311 (mod 8388608): B = 4963174354 (mod 9663676416), clock 30, endpoint 596926685 + 1162261467 z. -/
def route433 : Chain :=
  ⟨⟨4963174354, 9663676416⟩, 30, [], 30⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4963174354 9663676416 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 4308446 (mod 8388608): B = 4963329874 (mod 9663676416), clock 30, endpoint 66327266 + 129140163 z. -/
def route434 : Chain :=
  ⟨⟨4963329874, 9663676416⟩, 30, [], 30⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4963329874 9663676416 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 4308788 (mod 8388608): B = 4963723858 (mod 9663676416), clock 30, endpoint 66332531 + 129140163 z. -/
def route435 : Chain :=
  ⟨⟨4963723858, 9663676416⟩, 30, [], 30⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4963723858 9663676416 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 4308863 (mod 8388608): B = 4963810258 (mod 9663676416), clock 30, endpoint 22111229 + 43046721 z. -/
def route436 : Chain :=
  ⟨⟨4963810258, 9663676416⟩, 30, [], 30⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4963810258 9663676416 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 4309313 (mod 8388608): B = 4964328658 (mod 9663676416), clock 30, endpoint 66340613 + 129140163 z. -/
def route437 : Chain :=
  ⟨⟨4964328658, 9663676416⟩, 30, [], 30⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4964328658 9663676416 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 4309432 (mod 8388608): B = 4964465746 (mod 9663676416), clock 30, endpoint 199027334 + 387420489 z. -/
def route438 : Chain :=
  ⟨⟨4964465746, 9663676416⟩, 30, [], 30⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4964465746 9663676416 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 4309634 (mod 8388608): B = 4964698450 (mod 9663676416), clock 30, endpoint 5373989894 + 10460353203 z. -/
def route439 : Chain :=
  ⟨⟨4964698450, 9663676416⟩, 30, [], 30⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4964698450 9663676416 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 4309769 (mod 8388608): B = 4964853970 (mod 9663676416), clock 30, endpoint 66347633 + 129140163 z. -/
def route440 : Chain :=
  ⟨⟨4964853970, 9663676416⟩, 30, [], 30⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4964853970 9663676416 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 4309812 (mod 8388608): B = 4964903506 (mod 9663676416), clock 30, endpoint 1791403958 + 3486784401 z. -/
def route441 : Chain :=
  ⟨⟨4964903506, 9663676416⟩, 30, [], 30⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4964903506 9663676416 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 4310011 (mod 8388608): B = 4965132754 (mod 9663676416), clock 30, endpoint 66351359 + 129140163 z. -/
def route442 : Chain :=
  ⟨⟨4965132754, 9663676416⟩, 30, [], 30⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4965132754 9663676416 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 4310495 (mod 8388608): B = 4965690322 (mod 9663676416), clock 30, endpoint 1791687845 + 3486784401 z. -/
def route443 : Chain :=
  ⟨⟨4965690322, 9663676416⟩, 30, [], 30⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4965690322 9663676416 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 4310635 (mod 8388608): B = 4965851602 (mod 9663676416), clock 30, endpoint 7373441 + 14348907 z. -/
def route444 : Chain :=
  ⟨⟨4965851602, 9663676416⟩, 30, [], 30⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4965851602 9663676416 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 4310888 (mod 8388608): B = 4966143058 (mod 9663676416), clock 30, endpoint 5375553599 + 10460353203 z. -/
def route445 : Chain :=
  ⟨⟨4966143058, 9663676416⟩, 30, [], 30⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4966143058 9663676416 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 4311245 (mod 8388608): B = 4966554322 (mod 9663676416), clock 30, endpoint 597333197 + 1162261467 z. -/
def route446 : Chain :=
  ⟨⟨4966554322, 9663676416⟩, 30, [], 30⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4966554322 9663676416 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 4311289 (mod 8388608): B = 4966605010 (mod 9663676416), clock 30, endpoint 66371033 + 129140163 z. -/
def route447 : Chain :=
  ⟨⟨4966605010, 9663676416⟩, 30, [], 30⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4966605010 9663676416 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 4311484 (mod 8388608): B = 4966829650 (mod 9663676416), clock 30, endpoint 199122104 + 387420489 z. -/
def route448 : Chain :=
  ⟨⟨4966829650, 9663676416⟩, 30, [], 30⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4966829650 9663676416 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 4311591 (mod 8388608): B = 4966952914 (mod 9663676416), clock 30, endpoint 1792143407 + 3486784401 z. -/
def route449 : Chain :=
  ⟨⟨4966952914, 9663676416⟩, 30, [], 30⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4966952914 9663676416 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 4311940 (mod 8388608): B = 4967354962 (mod 9663676416), clock 30, endpoint 199143164 + 387420489 z. -/
def route450 : Chain :=
  ⟨⟨4967354962, 9663676416⟩, 30, [], 30⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4967354962 9663676416 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 4312156 (mod 8388608): B = 4967603794 (mod 9663676416), clock 30, endpoint 597459422 + 1162261467 z. -/
def route451 : Chain :=
  ⟨⟨4967603794, 9663676416⟩, 30, [], 30⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4967603794 9663676416 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 4312315 (mod 8388608): B = 4967786962 (mod 9663676416), clock 30, endpoint 66386828 + 129140163 z. -/
def route452 : Chain :=
  ⟨⟨4967786962, 9663676416⟩, 30, [], 30⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4967786962 9663676416 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 4312419 (mod 8388608): B = 4967906770 (mod 9663676416), clock 30, endpoint 66388430 + 129140163 z. -/
def route453 : Chain :=
  ⟨⟨4967906770, 9663676416⟩, 30, [], 30⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4967906770 9663676416 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 4312477 (mod 8388608): B = 4967973586 (mod 9663676416), clock 30, endpoint 199167965 + 387420489 z. -/
def route454 : Chain :=
  ⟨⟨4967973586, 9663676416⟩, 30, [], 30⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4967973586 9663676416 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 4313282 (mod 8388608): B = 4968900946 (mod 9663676416), clock 30, endpoint 597615428 + 1162261467 z. -/
def route455 : Chain :=
  ⟨⟨4968900946, 9663676416⟩, 30, [], 30⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4968900946 9663676416 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 4313346 (mod 8388608): B = 4968974674 (mod 9663676416), clock 30, endpoint 199208099 + 387420489 z. -/
def route456 : Chain :=
  ⟨⟨4968974674, 9663676416⟩, 30, [], 30⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4968974674 9663676416 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 4313354 (mod 8388608): B = 4968983890 (mod 9663676416), clock 30, endpoint 199208468 + 387420489 z. -/
def route457 : Chain :=
  ⟨⟨4968983890, 9663676416⟩, 30, [], 30⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4968983890 9663676416 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 4313358 (mod 8388608): B = 4968988498 (mod 9663676416), clock 30, endpoint 597625958 + 1162261467 z. -/
def route458 : Chain :=
  ⟨⟨4968988498, 9663676416⟩, 30, [], 30⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4968988498 9663676416 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 4313642 (mod 8388608): B = 4969315666 (mod 9663676416), clock 30, endpoint 597665306 + 1162261467 z. -/
def route459 : Chain :=
  ⟨⟨4969315666, 9663676416⟩, 30, [], 30⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4969315666 9663676416 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 4313738 (mod 8388608): B = 4969426258 (mod 9663676416), clock 30, endpoint 597678608 + 1162261467 z. -/
def route460 : Chain :=
  ⟨⟨4969426258, 9663676416⟩, 30, [], 30⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4969426258 9663676416 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 4313794 (mod 8388608): B = 4969490770 (mod 9663676416), clock 30, endpoint 597686366 + 1162261467 z. -/
def route461 : Chain :=
  ⟨⟨4969490770, 9663676416⟩, 30, [], 30⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4969490770 9663676416 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 4314228 (mod 8388608): B = 4969990738 (mod 9663676416), clock 30, endpoint 199248833 + 387420489 z. -/
def route462 : Chain :=
  ⟨⟨4969990738, 9663676416⟩, 30, [], 30⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4969990738 9663676416 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 4314232 (mod 8388608): B = 4969995346 (mod 9663676416), clock 30, endpoint 597747053 + 1162261467 z. -/
def route463 : Chain :=
  ⟨⟨4969995346, 9663676416⟩, 30, [], 30⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4969995346 9663676416 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 4314253 (mod 8388608): B = 4970019538 (mod 9663676416), clock 30, endpoint 66416663 + 129140163 z. -/
def route464 : Chain :=
  ⟨⟨4970019538, 9663676416⟩, 30, [], 30⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4970019538 9663676416 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 4314285 (mod 8388608): B = 4970056402 (mod 9663676416), clock 30, endpoint 597754397 + 1162261467 z. -/
def route465 : Chain :=
  ⟨⟨4970056402, 9663676416⟩, 30, [], 30⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4970056402 9663676416 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 4314896 (mod 8388608): B = 4970760274 (mod 9663676416), clock 30, endpoint 597839051 + 1162261467 z. -/
def route466 : Chain :=
  ⟨⟨4970760274, 9663676416⟩, 30, [], 30⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4970760274 9663676416 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 4315119 (mod 8388608): B = 4971017170 (mod 9663676416), clock 30, endpoint 22143332 + 43046721 z. -/
def route467 : Chain :=
  ⟨⟨4971017170, 9663676416⟩, 30, [], 30⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4971017170 9663676416 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 4315254 (mod 8388608): B = 4971172690 (mod 9663676416), clock 30, endpoint 199296218 + 387420489 z. -/
def route468 : Chain :=
  ⟨⟨4971172690, 9663676416⟩, 30, [], 30⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4971172690 9663676416 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 4315395 (mod 8388608): B = 4971335122 (mod 9663676416), clock 30, endpoint 597908189 + 1162261467 z. -/
def route469 : Chain :=
  ⟨⟨4971335122, 9663676416⟩, 30, [], 30⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4971335122 9663676416 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 4316607 (mod 8388608): B = 4972731346 (mod 9663676416), clock 30, endpoint 199358705 + 387420489 z. -/
def route470 : Chain :=
  ⟨⟨4972731346, 9663676416⟩, 30, [], 30⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4972731346 9663676416 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 4316900 (mod 8388608): B = 4973068882 (mod 9663676416), clock 30, endpoint 598116710 + 1162261467 z. -/
def route471 : Chain :=
  ⟨⟨4973068882, 9663676416⟩, 30, [], 30⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4973068882 9663676416 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 4317384 (mod 8388608): B = 4973626450 (mod 9663676416), clock 30, endpoint 598183769 + 1162261467 z. -/
def route472 : Chain :=
  ⟨⟨4973626450, 9663676416⟩, 30, [], 30⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4973626450 9663676416 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 4317438 (mod 8388608): B = 4973688658 (mod 9663676416), clock 30, endpoint 66465695 + 129140163 z. -/
def route473 : Chain :=
  ⟨⟨4973688658, 9663676416⟩, 30, [], 30⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4973688658 9663676416 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 4317592 (mod 8388608): B = 4973866066 (mod 9663676416), clock 30, endpoint 1794637763 + 3486784401 z. -/
def route474 : Chain :=
  ⟨⟨4973866066, 9663676416⟩, 30, [], 30⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4973866066 9663676416 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 4317650 (mod 8388608): B = 4973932882 (mod 9663676416), clock 30, endpoint 598220624 + 1162261467 z. -/
def route475 : Chain :=
  ⟨⟨4973932882, 9663676416⟩, 30, [], 30⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4973932882 9663676416 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 4317688 (mod 8388608): B = 4973976658 (mod 9663676416), clock 30, endpoint 598225889 + 1162261467 z. -/
def route476 : Chain :=
  ⟨⟨4973976658, 9663676416⟩, 30, [], 30⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4973976658 9663676416 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 4317747 (mod 8388608): B = 4974044626 (mod 9663676416), clock 30, endpoint 199411355 + 387420489 z. -/
def route477 : Chain :=
  ⟨⟨4974044626, 9663676416⟩, 30, [], 30⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4974044626 9663676416 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 4318008 (mod 8388608): B = 4974345298 (mod 9663676416), clock 30, endpoint 66474470 + 129140163 z. -/
def route478 : Chain :=
  ⟨⟨4974345298, 9663676416⟩, 30, [], 30⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4974345298 9663676416 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 4318242 (mod 8388608): B = 4974614866 (mod 9663676416), clock 30, endpoint 598302647 + 1162261467 z. -/
def route479 : Chain :=
  ⟨⟨4974614866, 9663676416⟩, 30, [], 30⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4974614866 9663676416 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 4318424 (mod 8388608): B = 4974824530 (mod 9663676416), clock 30, endpoint 1794983591 + 3486784401 z. -/
def route480 : Chain :=
  ⟨⟨4974824530, 9663676416⟩, 30, [], 30⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4974824530 9663676416 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 4319096 (mod 8388608): B = 4975598674 (mod 9663676416), clock 30, endpoint 598420973 + 1162261467 z. -/
def route481 : Chain :=
  ⟨⟨4975598674, 9663676416⟩, 30, [], 30⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4975598674 9663676416 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 4319654 (mod 8388608): B = 4976241490 (mod 9663676416), clock 30, endpoint 598498283 + 1162261467 z. -/
def route482 : Chain :=
  ⟨⟨4976241490, 9663676416⟩, 30, [], 30⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4976241490 9663676416 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 4321897 (mod 8388608): B = 4978825426 (mod 9663676416), clock 30, endpoint 199603019 + 387420489 z. -/
def route483 : Chain :=
  ⟨⟨4978825426, 9663676416⟩, 30, [], 30⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4978825426 9663676416 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 4322059 (mod 8388608): B = 4979012050 (mod 9663676416), clock 30, endpoint 22178945 + 43046721 z. -/
def route484 : Chain :=
  ⟨⟨4979012050, 9663676416⟩, 30, [], 30⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4979012050 9663676416 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 4322114 (mod 8388608): B = 4979075410 (mod 9663676416), clock 30, endpoint 598839122 + 1162261467 z. -/
def route485 : Chain :=
  ⟨⟨4979075410, 9663676416⟩, 30, [], 30⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4979075410 9663676416 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 4322161 (mod 8388608): B = 4979129554 (mod 9663676416), clock 30, endpoint 1796536901 + 3486784401 z. -/
def route486 : Chain :=
  ⟨⟨4979129554, 9663676416⟩, 30, [], 30⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4979129554 9663676416 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 4322190 (mod 8388608): B = 4979162962 (mod 9663676416), clock 30, endpoint 598849652 + 1162261467 z. -/
def route487 : Chain :=
  ⟨⟨4979162962, 9663676416⟩, 30, [], 30⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4979162962 9663676416 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 4322342 (mod 8388608): B = 4979338066 (mod 9663676416), clock 30, endpoint 598870712 + 1162261467 z. -/
def route488 : Chain :=
  ⟨⟨4979338066, 9663676416⟩, 30, [], 30⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4979338066 9663676416 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 4322771 (mod 8388608): B = 4979832274 (mod 9663676416), clock 30, endpoint 199643384 + 387420489 z. -/
def route489 : Chain :=
  ⟨⟨4979832274, 9663676416⟩, 30, [], 30⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4979832274 9663676416 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 4322778 (mod 8388608): B = 4979840338 (mod 9663676416), clock 30, endpoint 5390380082 + 10460353203 z. -/
def route490 : Chain :=
  ⟨⟨4979840338, 9663676416⟩, 30, [], 30⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4979840338 9663676416 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 4322840 (mod 8388608): B = 4979911762 (mod 9663676416), clock 30, endpoint 1796819132 + 3486784401 z. -/
def route491 : Chain :=
  ⟨⟨4979911762, 9663676416⟩, 30, [], 30⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4979911762 9663676416 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 4323064 (mod 8388608): B = 4980169810 (mod 9663676416), clock 30, endpoint 598970747 + 1162261467 z. -/
def route492 : Chain :=
  ⟨⟨4980169810, 9663676416⟩, 30, [], 30⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4980169810 9663676416 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 4323155 (mod 8388608): B = 4980274642 (mod 9663676416), clock 30, endpoint 598983356 + 1162261467 z. -/
def route493 : Chain :=
  ⟨⟨4980274642, 9663676416⟩, 30, [], 30⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4980274642 9663676416 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 4323179 (mod 8388608): B = 4980302290 (mod 9663676416), clock 30, endpoint 199662227 + 387420489 z. -/
def route494 : Chain :=
  ⟨⟨4980302290, 9663676416⟩, 30, [], 30⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4980302290 9663676416 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 4323569 (mod 8388608): B = 4980751570 (mod 9663676416), clock 30, endpoint 199680239 + 387420489 z. -/
def route495 : Chain :=
  ⟨⟨4980751570, 9663676416⟩, 30, [], 30⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4980751570 9663676416 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 4323672 (mod 8388608): B = 4980870226 (mod 9663676416), clock 30, endpoint 599054987 + 1162261467 z. -/
def route496 : Chain :=
  ⟨⟨4980870226, 9663676416⟩, 30, [], 30⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4980870226 9663676416 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 4323835 (mod 8388608): B = 4981058002 (mod 9663676416), clock 30, endpoint 199692524 + 387420489 z. -/
def route497 : Chain :=
  ⟨⟨4981058002, 9663676416⟩, 30, [], 30⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4981058002 9663676416 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 4323890 (mod 8388608): B = 4981121362 (mod 9663676416), clock 30, endpoint 599085191 + 1162261467 z. -/
def route498 : Chain :=
  ⟨⟨4981121362, 9663676416⟩, 30, [], 30⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4981121362 9663676416 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 4323896 (mod 8388608): B = 4981128274 (mod 9663676416), clock 30, endpoint 199695341 + 387420489 z. -/
def route499 : Chain :=
  ⟨⟨4981128274, 9663676416⟩, 30, [], 30⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4981128274 9663676416 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 4324795 (mod 8388608): B = 4982163922 (mod 9663676416), clock 30, endpoint 22192985 + 43046721 z. -/
def route500 : Chain :=
  ⟨⟨4982163922, 9663676416⟩, 30, [], 30⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4982163922 9663676416 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 4325003 (mod 8388608): B = 4982403538 (mod 9663676416), clock 30, endpoint 199746467 + 387420489 z. -/
def route501 : Chain :=
  ⟨⟨4982403538, 9663676416⟩, 30, [], 30⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4982403538 9663676416 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 4325378 (mod 8388608): B = 4982835538 (mod 9663676416), clock 30, endpoint 199763786 + 387420489 z. -/
def route502 : Chain :=
  ⟨⟨4982835538, 9663676416⟩, 30, [], 30⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4982835538 9663676416 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 4325471 (mod 8388608): B = 4982942674 (mod 9663676416), clock 30, endpoint 599304242 + 1162261467 z. -/
def route503 : Chain :=
  ⟨⟨4982942674, 9663676416⟩, 30, [], 30⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4982942674 9663676416 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 4325503 (mod 8388608): B = 4982979538 (mod 9663676416), clock 30, endpoint 599308676 + 1162261467 z. -/
def route504 : Chain :=
  ⟨⟨4982979538, 9663676416⟩, 30, [], 30⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4982979538 9663676416 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 4325873 (mod 8388608): B = 4983405778 (mod 9663676416), clock 30, endpoint 599359940 + 1162261467 z. -/
def route505 : Chain :=
  ⟨⟨4983405778, 9663676416⟩, 30, [], 30⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4983405778 9663676416 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 4326535 (mod 8388608): B = 4984168402 (mod 9663676416), clock 30, endpoint 599451662 + 1162261467 z. -/
def route506 : Chain :=
  ⟨⟨4984168402, 9663676416⟩, 30, [], 30⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4984168402 9663676416 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 4326563 (mod 8388608): B = 4984200658 (mod 9663676416), clock 30, endpoint 199818515 + 387420489 z. -/
def route507 : Chain :=
  ⟨⟨4984200658, 9663676416⟩, 30, [], 30⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4984200658 9663676416 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 4326720 (mod 8388608): B = 4984381522 (mod 9663676416), clock 30, endpoint 5395295648 + 10460353203 z. -/
def route508 : Chain :=
  ⟨⟨4984381522, 9663676416⟩, 30, [], 30⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4984381522 9663676416 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 4326727 (mod 8388608): B = 4984389586 (mod 9663676416), clock 30, endpoint 599478266 + 1162261467 z. -/
def route509 : Chain :=
  ⟨⟨4984389586, 9663676416⟩, 30, [], 30⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4984389586 9663676416 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 4327252 (mod 8388608): B = 4984994386 (mod 9663676416), clock 30, endpoint 599551004 + 1162261467 z. -/
def route510 : Chain :=
  ⟨⟨4984994386, 9663676416⟩, 30, [], 30⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4984994386 9663676416 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 4328154 (mod 8388608): B = 4986033490 (mod 9663676416), clock 30, endpoint 599675978 + 1162261467 z. -/
def route511 : Chain :=
  ⟨⟨4986033490, 9663676416⟩, 30, [], 30⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4986033490 9663676416 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 4328443 (mod 8388608): B = 4986366418 (mod 9663676416), clock 30, endpoint 22211705 + 43046721 z. -/
def route512 : Chain :=
  ⟨⟨4986366418, 9663676416⟩, 30, [], 30⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4986366418 9663676416 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 4328793 (mod 8388608): B = 4986769618 (mod 9663676416), clock 30, endpoint 66640502 + 129140163 z. -/
def route513 : Chain :=
  ⟨⟨4986769618, 9663676416⟩, 30, [], 30⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4986769618 9663676416 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 4328798 (mod 8388608): B = 4986775378 (mod 9663676416), clock 30, endpoint 199921736 + 387420489 z. -/
def route514 : Chain :=
  ⟨⟨4986775378, 9663676416⟩, 30, [], 30⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4986775378 9663676416 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 4328935 (mod 8388608): B = 4986933202 (mod 9663676416), clock 30, endpoint 66642689 + 129140163 z. -/
def route515 : Chain :=
  ⟨⟨4986933202, 9663676416⟩, 30, [], 30⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4986933202 9663676416 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 4328943 (mod 8388608): B = 4986942418 (mod 9663676416), clock 30, endpoint 16194203012 + 31381059609 z. -/
def route516 : Chain :=
  ⟨⟨4986942418, 9663676416⟩, 30, [], 30⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4986942418 9663676416 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 4329114 (mod 8388608): B = 4987139410 (mod 9663676416), clock 30, endpoint 599808989 + 1162261467 z. -/
def route517 : Chain :=
  ⟨⟨4987139410, 9663676416⟩, 30, [], 30⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4987139410 9663676416 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 4329178 (mod 8388608): B = 4987213138 (mod 9663676416), clock 30, endpoint 199939286 + 387420489 z. -/
def route518 : Chain :=
  ⟨⟨4987213138, 9663676416⟩, 30, [], 30⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4987213138 9663676416 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 4329299 (mod 8388608): B = 4987352530 (mod 9663676416), clock 30, endpoint 199944875 + 387420489 z. -/
def route519 : Chain :=
  ⟨⟨4987352530, 9663676416⟩, 30, [], 30⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4987352530 9663676416 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 4329300 (mod 8388608): B = 4987353682 (mod 9663676416), clock 30, endpoint 199944920 + 387420489 z. -/
def route520 : Chain :=
  ⟨⟨4987353682, 9663676416⟩, 30, [], 30⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4987353682 9663676416 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 4329433 (mod 8388608): B = 4987506898 (mod 9663676416), clock 30, endpoint 599853188 + 1162261467 z. -/
def route521 : Chain :=
  ⟨⟨4987506898, 9663676416⟩, 30, [], 30⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4987506898 9663676416 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 4329940 (mod 8388608): B = 4988090962 (mod 9663676416), clock 30, endpoint 66658160 + 129140163 z. -/
def route522 : Chain :=
  ⟨⟨4988090962, 9663676416⟩, 30, [], 30⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4988090962 9663676416 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 4330022 (mod 8388608): B = 4988185426 (mod 9663676416), clock 30, endpoint 199978265 + 387420489 z. -/
def route523 : Chain :=
  ⟨⟨4988185426, 9663676416⟩, 30, [], 30⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4988185426 9663676416 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 4330136 (mod 8388608): B = 4988316754 (mod 9663676416), clock 30, endpoint 199983530 + 387420489 z. -/
def route524 : Chain :=
  ⟨⟨4988316754, 9663676416⟩, 30, [], 30⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4988316754 9663676416 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 4330256 (mod 8388608): B = 4988454994 (mod 9663676416), clock 30, endpoint 599967215 + 1162261467 z. -/
def route525 : Chain :=
  ⟨⟨4988454994, 9663676416⟩, 30, [], 30⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4988454994 9663676416 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 4330478 (mod 8388608): B = 4988710738 (mod 9663676416), clock 30, endpoint 199999325 + 387420489 z. -/
def route526 : Chain :=
  ⟨⟨4988710738, 9663676416⟩, 30, [], 30⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4988710738 9663676416 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 4331693 (mod 8388608): B = 4990110418 (mod 9663676416), clock 30, endpoint 200055440 + 387420489 z. -/
def route527 : Chain :=
  ⟨⟨4990110418, 9663676416⟩, 30, [], 30⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4990110418 9663676416 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 4332192 (mod 8388608): B = 4990685266 (mod 9663676416), clock 30, endpoint 600235454 + 1162261467 z. -/
def route528 : Chain :=
  ⟨⟨4990685266, 9663676416⟩, 30, [], 30⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4990685266 9663676416 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 4333351 (mod 8388608): B = 4992020434 (mod 9663676416), clock 30, endpoint 200132012 + 387420489 z. -/
def route529 : Chain :=
  ⟨⟨4992020434, 9663676416⟩, 30, [], 30⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4992020434 9663676416 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 4333381 (mod 8388608): B = 4992054994 (mod 9663676416), clock 30, endpoint 66711134 + 129140163 z. -/
def route530 : Chain :=
  ⟨⟨4992054994, 9663676416⟩, 30, [], 30⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4992054994 9663676416 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 4333416 (mod 8388608): B = 4992095314 (mod 9663676416), clock 30, endpoint 600405041 + 1162261467 z. -/
def route531 : Chain :=
  ⟨⟨4992095314, 9663676416⟩, 30, [], 30⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4992095314 9663676416 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 4334631 (mod 8388608): B = 4993494994 (mod 9663676416), clock 30, endpoint 1801720145 + 3486784401 z. -/
def route532 : Chain :=
  ⟨⟨4993494994, 9663676416⟩, 30, [], 30⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4993494994 9663676416 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 4335444 (mod 8388608): B = 4994431570 (mod 9663676416), clock 30, endpoint 1802058074 + 3486784401 z. -/
def route533 : Chain :=
  ⟨⟨4994431570, 9663676416⟩, 30, [], 30⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4994431570 9663676416 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 4335550 (mod 8388608): B = 4994553682 (mod 9663676416), clock 30, endpoint 66744524 + 129140163 z. -/
def route534 : Chain :=
  ⟨⟨4994553682, 9663676416⟩, 30, [], 30⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4994553682 9663676416 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 4335725 (mod 8388608): B = 4994755282 (mod 9663676416), clock 30, endpoint 22249073 + 43046721 z. -/
def route535 : Chain :=
  ⟨⟨4994755282, 9663676416⟩, 30, [], 30⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4994755282 9663676416 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 4336702 (mod 8388608): B = 4995880786 (mod 9663676416), clock 30, endpoint 200286776 + 387420489 z. -/
def route536 : Chain :=
  ⟨⟨4995880786, 9663676416⟩, 30, [], 30⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4995880786 9663676416 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 4336935 (mod 8388608): B = 4996149202 (mod 9663676416), clock 30, endpoint 600892607 + 1162261467 z. -/
def route537 : Chain :=
  ⟨⟨4996149202, 9663676416⟩, 30, [], 30⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4996149202 9663676416 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 4337311 (mod 8388608): B = 4996582354 (mod 9663676416), clock 30, endpoint 200314901 + 387420489 z. -/
def route538 : Chain :=
  ⟨⟨4996582354, 9663676416⟩, 30, [], 30⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4996582354 9663676416 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 4337425 (mod 8388608): B = 4996713682 (mod 9663676416), clock 30, endpoint 200320166 + 387420489 z. -/
def route539 : Chain :=
  ⟨⟨4996713682, 9663676416⟩, 30, [], 30⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4996713682 9663676416 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 4337729 (mod 8388608): B = 4997063890 (mod 9663676416), clock 30, endpoint 200334206 + 387420489 z. -/
def route540 : Chain :=
  ⟨⟨4997063890, 9663676416⟩, 30, [], 30⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4997063890 9663676416 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 4337891 (mod 8388608): B = 4997250514 (mod 9663676416), clock 30, endpoint 22260188 + 43046721 z. -/
def route541 : Chain :=
  ⟨⟨4997250514, 9663676416⟩, 30, [], 30⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4997250514 9663676416 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 4338603 (mod 8388608): B = 4998070738 (mod 9663676416), clock 30, endpoint 200374571 + 387420489 z. -/
def route542 : Chain :=
  ⟨⟨4998070738, 9663676416⟩, 30, [], 30⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4998070738 9663676416 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 4338679 (mod 8388608): B = 4998158290 (mod 9663676416), clock 30, endpoint 200378081 + 387420489 z. -/
def route543 : Chain :=
  ⟨⟨4998158290, 9663676416⟩, 30, [], 30⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4998158290 9663676416 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 4338690 (mod 8388608): B = 4998170962 (mod 9663676416), clock 30, endpoint 601135769 + 1162261467 z. -/
def route544 : Chain :=
  ⟨⟨4998170962, 9663676416⟩, 30, [], 30⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4998170962 9663676416 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 4338734 (mod 8388608): B = 4998221650 (mod 9663676416), clock 30, endpoint 601141862 + 1162261467 z. -/
def route545 : Chain :=
  ⟨⟨4998221650, 9663676416⟩, 30, [], 30⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4998221650 9663676416 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 4339279 (mod 8388608): B = 4998849490 (mod 9663676416), clock 30, endpoint 200405792 + 387420489 z. -/
def route546 : Chain :=
  ⟨⟨4998849490, 9663676416⟩, 30, [], 30⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4998849490 9663676416 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 4339295 (mod 8388608): B = 4998867922 (mod 9663676416), clock 30, endpoint 1803658769 + 3486784401 z. -/
def route547 : Chain :=
  ⟨⟨4998867922, 9663676416⟩, 30, [], 30⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4998867922 9663676416 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 4339619 (mod 8388608): B = 4999241170 (mod 9663676416), clock 30, endpoint 200421494 + 387420489 z. -/
def route548 : Chain :=
  ⟨⟨4999241170, 9663676416⟩, 30, [], 30⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4999241170 9663676416 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 4340344 (mod 8388608): B = 5000076370 (mod 9663676416), clock 30, endpoint 1804094795 + 3486784401 z. -/
def route549 : Chain :=
  ⟨⟨5000076370, 9663676416⟩, 30, [], 30⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5000076370 9663676416 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 4340754 (mod 8388608): B = 5000548690 (mod 9663676416), clock 30, endpoint 200473913 + 387420489 z. -/
def route550 : Chain :=
  ⟨⟨5000548690, 9663676416⟩, 30, [], 30⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5000548690 9663676416 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 4341497 (mod 8388608): B = 5001404626 (mod 9663676416), clock 30, endpoint 200508230 + 387420489 z. -/
def route551 : Chain :=
  ⟨⟨5001404626, 9663676416⟩, 30, [], 30⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5001404626 9663676416 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 4341716 (mod 8388608): B = 5001656914 (mod 9663676416), clock 30, endpoint 5413995227 + 10460353203 z. -/
def route552 : Chain :=
  ⟨⟨5001656914, 9663676416⟩, 30, [], 30⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5001656914 9663676416 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 4342701 (mod 8388608): B = 5002791634 (mod 9663676416), clock 30, endpoint 66854612 + 129140163 z. -/
def route553 : Chain :=
  ⟨⟨5002791634, 9663676416⟩, 30, [], 30⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5002791634 9663676416 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 4343637 (mod 8388608): B = 5003869906 (mod 9663676416), clock 30, endpoint 66869021 + 129140163 z. -/
def route554 : Chain :=
  ⟨⟨5003869906, 9663676416⟩, 30, [], 30⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5003869906 9663676416 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 4343787 (mod 8388608): B = 5004042706 (mod 9663676416), clock 30, endpoint 1805525903 + 3486784401 z. -/
def route555 : Chain :=
  ⟨⟨5004042706, 9663676416⟩, 30, [], 30⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5004042706 9663676416 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 4343865 (mod 8388608): B = 5004132562 (mod 9663676416), clock 30, endpoint 66872531 + 129140163 z. -/
def route556 : Chain :=
  ⟨⟨5004132562, 9663676416⟩, 30, [], 30⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5004132562 9663676416 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 4343873 (mod 8388608): B = 5004141778 (mod 9663676416), clock 30, endpoint 1805561648 + 3486784401 z. -/
def route557 : Chain :=
  ⟨⟨5004141778, 9663676416⟩, 30, [], 30⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5004141778 9663676416 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 4343894 (mod 8388608): B = 5004165970 (mod 9663676416), clock 30, endpoint 601856792 + 1162261467 z. -/
def route558 : Chain :=
  ⟨⟨5004165970, 9663676416⟩, 30, [], 30⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5004165970 9663676416 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 4343941 (mod 8388608): B = 5004220114 (mod 9663676416), clock 30, endpoint 66873701 + 129140163 z. -/
def route559 : Chain :=
  ⟨⟨5004220114, 9663676416⟩, 30, [], 30⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5004220114 9663676416 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 4344055 (mod 8388608): B = 5004351442 (mod 9663676416), clock 30, endpoint 66875456 + 129140163 z. -/
def route560 : Chain :=
  ⟨⟨5004351442, 9663676416⟩, 30, [], 30⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5004351442 9663676416 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 4344121 (mod 8388608): B = 5004427474 (mod 9663676416), clock 30, endpoint 200629415 + 387420489 z. -/
def route561 : Chain :=
  ⟨⟨5004427474, 9663676416⟩, 30, [], 30⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5004427474 9663676416 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 4344319 (mod 8388608): B = 5004655570 (mod 9663676416), clock 30, endpoint 1805747033 + 3486784401 z. -/
def route562 : Chain :=
  ⟨⟨5004655570, 9663676416⟩, 30, [], 30⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5004655570 9663676416 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 4344538 (mod 8388608): B = 5004907858 (mod 9663676416), clock 30, endpoint 1805838059 + 3486784401 z. -/
def route563 : Chain :=
  ⟨⟨5004907858, 9663676416⟩, 30, [], 30⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5004907858 9663676416 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 4344676 (mod 8388608): B = 5005066834 (mod 9663676416), clock 30, endpoint 200655047 + 387420489 z. -/
def route564 : Chain :=
  ⟨⟨5005066834, 9663676416⟩, 30, [], 30⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5005066834 9663676416 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 4344744 (mod 8388608): B = 5005145170 (mod 9663676416), clock 30, endpoint 200658188 + 387420489 z. -/
def route565 : Chain :=
  ⟨⟨5005145170, 9663676416⟩, 30, [], 30⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5005145170 9663676416 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 4344936 (mod 8388608): B = 5005366354 (mod 9663676416), clock 30, endpoint 602001164 + 1162261467 z. -/
def route566 : Chain :=
  ⟨⟨5005366354, 9663676416⟩, 30, [], 30⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5005366354 9663676416 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 4345086 (mod 8388608): B = 5005539154 (mod 9663676416), clock 30, endpoint 200673983 + 387420489 z. -/
def route567 : Chain :=
  ⟨⟨5005539154, 9663676416⟩, 30, [], 30⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5005539154 9663676416 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 4345326 (mod 8388608): B = 5005815634 (mod 9663676416), clock 30, endpoint 602055200 + 1162261467 z. -/
def route568 : Chain :=
  ⟨⟨5005815634, 9663676416⟩, 30, [], 30⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5005815634 9663676416 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 4345459 (mod 8388608): B = 5005968850 (mod 9663676416), clock 30, endpoint 1806220883 + 3486784401 z. -/
def route569 : Chain :=
  ⟨⟨5005968850, 9663676416⟩, 30, [], 30⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5005968850 9663676416 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 4345656 (mod 8388608): B = 5006195794 (mod 9663676416), clock 30, endpoint 200700308 + 387420489 z. -/
def route570 : Chain :=
  ⟨⟨5006195794, 9663676416⟩, 30, [], 30⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5006195794 9663676416 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 4345686 (mod 8388608): B = 5006230354 (mod 9663676416), clock 30, endpoint 602105078 + 1162261467 z. -/
def route571 : Chain :=
  ⟨⟨5006230354, 9663676416⟩, 30, [], 30⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5006230354 9663676416 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 4345689 (mod 8388608): B = 5006233810 (mod 9663676416), clock 30, endpoint 66900611 + 129140163 z. -/
def route572 : Chain :=
  ⟨⟨5006233810, 9663676416⟩, 30, [], 30⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5006233810 9663676416 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 4345738 (mod 8388608): B = 5006290258 (mod 9663676416), clock 30, endpoint 1806336848 + 3486784401 z. -/
def route573 : Chain :=
  ⟨⟨5006290258, 9663676416⟩, 30, [], 30⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5006290258 9663676416 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 4345778 (mod 8388608): B = 5006336338 (mod 9663676416), clock 30, endpoint 200705942 + 387420489 z. -/
def route574 : Chain :=
  ⟨⟨5006336338, 9663676416⟩, 30, [], 30⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5006336338 9663676416 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 4345854 (mod 8388608): B = 5006423890 (mod 9663676416), clock 30, endpoint 200709452 + 387420489 z. -/
def route575 : Chain :=
  ⟨⟨5006423890, 9663676416⟩, 30, [], 30⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5006423890 9663676416 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 4345858 (mod 8388608): B = 5006428498 (mod 9663676416), clock 30, endpoint 602128910 + 1162261467 z. -/
def route576 : Chain :=
  ⟨⟨5006428498, 9663676416⟩, 30, [], 30⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5006428498 9663676416 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 4345998 (mod 8388608): B = 5006589778 (mod 9663676416), clock 30, endpoint 200716103 + 387420489 z. -/
def route577 : Chain :=
  ⟨⟨5006589778, 9663676416⟩, 30, [], 30⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5006589778 9663676416 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 4346088 (mod 8388608): B = 5006693458 (mod 9663676416), clock 30, endpoint 602160776 + 1162261467 z. -/
def route578 : Chain :=
  ⟨⟨5006693458, 9663676416⟩, 30, [], 30⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5006693458 9663676416 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 4346104 (mod 8388608): B = 5006711890 (mod 9663676416), clock 30, endpoint 602162993 + 1162261467 z. -/
def route579 : Chain :=
  ⟨⟨5006711890, 9663676416⟩, 30, [], 30⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5006711890 9663676416 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 4346375 (mod 8388608): B = 5007024082 (mod 9663676416), clock 30, endpoint 602200541 + 1162261467 z. -/
def route580 : Chain :=
  ⟨⟨5007024082, 9663676416⟩, 30, [], 30⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5007024082 9663676416 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 4346462 (mod 8388608): B = 5007124306 (mod 9663676416), clock 30, endpoint 200737532 + 387420489 z. -/
def route581 : Chain :=
  ⟨⟨5007124306, 9663676416⟩, 30, [], 30⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5007124306 9663676416 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 4347183 (mod 8388608): B = 5007954898 (mod 9663676416), clock 30, endpoint 200770832 + 387420489 z. -/
def route582 : Chain :=
  ⟨⟨5007954898, 9663676416⟩, 30, [], 30⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5007954898 9663676416 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 4347855 (mod 8388608): B = 5008729042 (mod 9663676416), clock 30, endpoint 66933956 + 129140163 z. -/
def route583 : Chain :=
  ⟨⟨5008729042, 9663676416⟩, 30, [], 30⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5008729042 9663676416 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 4348020 (mod 8388608): B = 5008919122 (mod 9663676416), clock 30, endpoint 200809487 + 387420489 z. -/
def route584 : Chain :=
  ⟨⟨5008919122, 9663676416⟩, 30, [], 30⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5008919122 9663676416 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 4349248 (mod 8388608): B = 5010333778 (mod 9663676416), clock 30, endpoint 602598602 + 1162261467 z. -/
def route585 : Chain :=
  ⟨⟨5010333778, 9663676416⟩, 30, [], 30⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5010333778 9663676416 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 4349278 (mod 8388608): B = 5010368338 (mod 9663676416), clock 30, endpoint 602602760 + 1162261467 z. -/
def route586 : Chain :=
  ⟨⟨5010368338, 9663676416⟩, 30, [], 30⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5010368338 9663676416 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 4349519 (mod 8388608): B = 5010645970 (mod 9663676416), clock 30, endpoint 602636150 + 1162261467 z. -/
def route587 : Chain :=
  ⟨⟨5010645970, 9663676416⟩, 30, [], 30⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5010645970 9663676416 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 4349547 (mod 8388608): B = 5010678226 (mod 9663676416), clock 30, endpoint 22320002 + 43046721 z. -/
def route588 : Chain :=
  ⟨⟨5010678226, 9663676416⟩, 30, [], 30⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5010678226 9663676416 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 4349656 (mod 8388608): B = 5010803794 (mod 9663676416), clock 30, endpoint 602655131 + 1162261467 z. -/
def route589 : Chain :=
  ⟨⟨5010803794, 9663676416⟩, 30, [], 30⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5010803794 9663676416 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 4349678 (mod 8388608): B = 5010829138 (mod 9663676416), clock 30, endpoint 602658179 + 1162261467 z. -/
def route590 : Chain :=
  ⟨⟨5010829138, 9663676416⟩, 30, [], 30⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5010829138 9663676416 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 4350201 (mod 8388608): B = 5011431634 (mod 9663676416), clock 30, endpoint 200910215 + 387420489 z. -/
def route591 : Chain :=
  ⟨⟨5011431634, 9663676416⟩, 30, [], 30⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5011431634 9663676416 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 4351501 (mod 8388608): B = 5012929234 (mod 9663676416), clock 30, endpoint 200970254 + 387420489 z. -/
def route592 : Chain :=
  ⟨⟨5012929234, 9663676416⟩, 30, [], 30⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5012929234 9663676416 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 4351798 (mod 8388608): B = 5013271378 (mod 9663676416), clock 30, endpoint 1808855732 + 3486784401 z. -/
def route593 : Chain :=
  ⟨⟨5013271378, 9663676416⟩, 30, [], 30⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5013271378 9663676416 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 4351814 (mod 8388608): B = 5013289810 (mod 9663676416), clock 30, endpoint 66994904 + 129140163 z. -/
def route594 : Chain :=
  ⟨⟨5013289810, 9663676416⟩, 30, [], 30⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5013289810 9663676416 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 4352162 (mod 8388608): B = 5013690706 (mod 9663676416), clock 30, endpoint 22333421 + 43046721 z. -/
def route595 : Chain :=
  ⟨⟨5013690706, 9663676416⟩, 30, [], 30⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5013690706 9663676416 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 4352249 (mod 8388608): B = 5013790930 (mod 9663676416), clock 30, endpoint 603014402 + 1162261467 z. -/
def route596 : Chain :=
  ⟨⟨5013790930, 9663676416⟩, 30, [], 30⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5013790930 9663676416 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 4353599 (mod 8388608): B = 5015346130 (mod 9663676416), clock 30, endpoint 201067148 + 387420489 z. -/
def route597 : Chain :=
  ⟨⟨5015346130, 9663676416⟩, 30, [], 30⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5015346130 9663676416 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 4353793 (mod 8388608): B = 5015569618 (mod 9663676416), clock 30, endpoint 603228323 + 1162261467 z. -/
def route598 : Chain :=
  ⟨⟨5015569618, 9663676416⟩, 30, [], 30⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5015569618 9663676416 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 4353903 (mod 8388608): B = 5015696338 (mod 9663676416), clock 30, endpoint 201081188 + 387420489 z. -/
def route599 : Chain :=
  ⟨⟨5015696338, 9663676416⟩, 30, [], 30⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5015696338 9663676416 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 4353930 (mod 8388608): B = 5015727442 (mod 9663676416), clock 30, endpoint 603247304 + 1162261467 z. -/
def route600 : Chain :=
  ⟨⟨5015727442, 9663676416⟩, 30, [], 30⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5015727442 9663676416 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 4353983 (mod 8388608): B = 5015788498 (mod 9663676416), clock 30, endpoint 603254648 + 1162261467 z. -/
def route601 : Chain :=
  ⟨⟨5015788498, 9663676416⟩, 30, [], 30⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5015788498 9663676416 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 4354097 (mod 8388608): B = 5015919826 (mod 9663676416), clock 30, endpoint 603270443 + 1162261467 z. -/
def route602 : Chain :=
  ⟨⟨5015919826, 9663676416⟩, 30, [], 30⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5015919826 9663676416 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 4354386 (mod 8388608): B = 5016252754 (mod 9663676416), clock 30, endpoint 603310484 + 1162261467 z. -/
def route603 : Chain :=
  ⟨⟨5016252754, 9663676416⟩, 30, [], 30⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5016252754 9663676416 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 4354587 (mod 8388608): B = 5016484306 (mod 9663676416), clock 30, endpoint 201112778 + 387420489 z. -/
def route604 : Chain :=
  ⟨⟨5016484306, 9663676416⟩, 30, [], 30⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5016484306 9663676416 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 4354967 (mod 8388608): B = 5016922066 (mod 9663676416), clock 30, endpoint 201130328 + 387420489 z. -/
def route605 : Chain :=
  ⟨⟨5016922066, 9663676416⟩, 30, [], 30⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5016922066 9663676416 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 4355070 (mod 8388608): B = 5017040722 (mod 9663676416), clock 30, endpoint 603405254 + 1162261467 z. -/
def route606 : Chain :=
  ⟨⟨5017040722, 9663676416⟩, 30, [], 30⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5017040722 9663676416 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 4355423 (mod 8388608): B = 5017447378 (mod 9663676416), clock 30, endpoint 201151388 + 387420489 z. -/
def route607 : Chain :=
  ⟨⟨5017447378, 9663676416⟩, 30, [], 30⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5017447378 9663676416 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 4355499 (mod 8388608): B = 5017534930 (mod 9663676416), clock 30, endpoint 201154898 + 387420489 z. -/
def route608 : Chain :=
  ⟨⟨5017534930, 9663676416⟩, 30, [], 30⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5017534930 9663676416 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 4355522 (mod 8388608): B = 5017561426 (mod 9663676416), clock 30, endpoint 201155960 + 387420489 z. -/
def route609 : Chain :=
  ⟨⟨5017561426, 9663676416⟩, 30, [], 30⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5017561426 9663676416 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 4355678 (mod 8388608): B = 5017741138 (mod 9663676416), clock 30, endpoint 603489494 + 1162261467 z. -/
def route610 : Chain :=
  ⟨⟨5017741138, 9663676416⟩, 30, [], 30⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5017741138 9663676416 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 4355896 (mod 8388608): B = 5017992274 (mod 9663676416), clock 30, endpoint 603519698 + 1162261467 z. -/
def route611 : Chain :=
  ⟨⟨5017992274, 9663676416⟩, 30, [], 30⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5017992274 9663676416 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 4356238 (mod 8388608): B = 5018386258 (mod 9663676416), clock 30, endpoint 603567083 + 1162261467 z. -/
def route612 : Chain :=
  ⟨⟨5018386258, 9663676416⟩, 30, [], 30⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5018386258 9663676416 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 4356456 (mod 8388608): B = 5018637394 (mod 9663676416), clock 30, endpoint 603597287 + 1162261467 z. -/
def route613 : Chain :=
  ⟨⟨5018637394, 9663676416⟩, 30, [], 30⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5018637394 9663676416 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 4356689 (mod 8388608): B = 5018905810 (mod 9663676416), clock 30, endpoint 603629570 + 1162261467 z. -/
def route614 : Chain :=
  ⟨⟨5018905810, 9663676416⟩, 30, [], 30⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5018905810 9663676416 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 4357586 (mod 8388608): B = 5019939154 (mod 9663676416), clock 30, endpoint 5433784661 + 10460353203 z. -/
def route615 : Chain :=
  ⟨⟨5019939154, 9663676416⟩, 30, [], 30⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5019939154 9663676416 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 4357755 (mod 8388608): B = 5020133842 (mod 9663676416), clock 30, endpoint 22362122 + 43046721 z. -/
def route616 : Chain :=
  ⟨⟨5020133842, 9663676416⟩, 30, [], 30⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5020133842 9663676416 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 4357825 (mod 8388608): B = 5020214482 (mod 9663676416), clock 30, endpoint 201262322 + 387420489 z. -/
def route617 : Chain :=
  ⟨⟨5020214482, 9663676416⟩, 30, [], 30⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5020214482 9663676416 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 4358291 (mod 8388608): B = 5020751314 (mod 9663676416), clock 30, endpoint 67094615 + 129140163 z. -/
def route618 : Chain :=
  ⟨⟨5020751314, 9663676416⟩, 30, [], 30⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5020751314 9663676416 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 4358911 (mod 8388608): B = 5021465554 (mod 9663676416), clock 30, endpoint 201312479 + 387420489 z. -/
def route619 : Chain :=
  ⟨⟨5021465554, 9663676416⟩, 30, [], 30⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5021465554 9663676416 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 4359089 (mod 8388608): B = 5021670610 (mod 9663676416), clock 30, endpoint 67106900 + 129140163 z. -/
def route620 : Chain :=
  ⟨⟨5021670610, 9663676416⟩, 30, [], 30⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5021670610 9663676416 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 4359315 (mod 8388608): B = 5021930962 (mod 9663676416), clock 30, endpoint 1811980226 + 3486784401 z. -/
def route621 : Chain :=
  ⟨⟨5021930962, 9663676416⟩, 30, [], 30⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5021930962 9663676416 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 4359790 (mod 8388608): B = 5022478162 (mod 9663676416), clock 30, endpoint 604059221 + 1162261467 z. -/
def route622 : Chain :=
  ⟨⟨5022478162, 9663676416⟩, 30, [], 30⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5022478162 9663676416 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 4359937 (mod 8388608): B = 5022647506 (mod 9663676416), clock 30, endpoint 201359864 + 387420489 z. -/
def route623 : Chain :=
  ⟨⟨5022647506, 9663676416⟩, 30, [], 30⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5022647506 9663676416 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 4360107 (mod 8388608): B = 5022843346 (mod 9663676416), clock 30, endpoint 22374191 + 43046721 z. -/
def route624 : Chain :=
  ⟨⟨5022843346, 9663676416⟩, 30, [], 30⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5022843346 9663676416 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 4360174 (mod 8388608): B = 5022920530 (mod 9663676416), clock 30, endpoint 1812337274 + 3486784401 z. -/
def route625 : Chain :=
  ⟨⟨5022920530, 9663676416⟩, 30, [], 30⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5022920530 9663676416 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 4360495 (mod 8388608): B = 5023290322 (mod 9663676416), clock 30, endpoint 67128545 + 129140163 z. -/
def route626 : Chain :=
  ⟨⟨5023290322, 9663676416⟩, 30, [], 30⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5023290322 9663676416 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 4360500 (mod 8388608): B = 5023296082 (mod 9663676416), clock 30, endpoint 201385865 + 387420489 z. -/
def route627 : Chain :=
  ⟨⟨5023296082, 9663676416⟩, 30, [], 30⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5023296082 9663676416 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 4360714 (mod 8388608): B = 5023542610 (mod 9663676416), clock 30, endpoint 604187243 + 1162261467 z. -/
def route628 : Chain :=
  ⟨⟨5023542610, 9663676416⟩, 30, [], 30⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5023542610 9663676416 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 4360837 (mod 8388608): B = 5023684306 (mod 9663676416), clock 30, endpoint 67133810 + 129140163 z. -/
def route629 : Chain :=
  ⟨⟨5023684306, 9663676416⟩, 30, [], 30⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5023684306 9663676416 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 4360918 (mod 8388608): B = 5023777618 (mod 9663676416), clock 30, endpoint 201405170 + 387420489 z. -/
def route630 : Chain :=
  ⟨⟨5023777618, 9663676416⟩, 30, [], 30⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5023777618 9663676416 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 4361056 (mod 8388608): B = 5023936594 (mod 9663676416), clock 30, endpoint 604234628 + 1162261467 z. -/
def route631 : Chain :=
  ⟨⟨5023936594, 9663676416⟩, 30, [], 30⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5023936594 9663676416 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 4361070 (mod 8388608): B = 5023952722 (mod 9663676416), clock 30, endpoint 201412190 + 387420489 z. -/
def route632 : Chain :=
  ⟨⟨5023952722, 9663676416⟩, 30, [], 30⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5023952722 9663676416 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 4361480 (mod 8388608): B = 5024425042 (mod 9663676416), clock 30, endpoint 604293374 + 1162261467 z. -/
def route633 : Chain :=
  ⟨⟨5024425042, 9663676416⟩, 30, [], 30⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5024425042 9663676416 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 4361572 (mod 8388608): B = 5024531026 (mod 9663676416), clock 30, endpoint 201435374 + 387420489 z. -/
def route634 : Chain :=
  ⟨⟨5024531026, 9663676416⟩, 30, [], 30⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5024531026 9663676416 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 4361686 (mod 8388608): B = 5024662354 (mod 9663676416), clock 30, endpoint 201440639 + 387420489 z. -/
def route635 : Chain :=
  ⟨⟨5024662354, 9663676416⟩, 30, [], 30⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5024662354 9663676416 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 4362066 (mod 8388608): B = 5025100114 (mod 9663676416), clock 30, endpoint 201458189 + 387420489 z. -/
def route636 : Chain :=
  ⟨⟨5025100114, 9663676416⟩, 30, [], 30⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5025100114 9663676416 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 4362159 (mod 8388608): B = 5025207250 (mod 9663676416), clock 30, endpoint 22384721 + 43046721 z. -/
def route637 : Chain :=
  ⟨⟨5025207250, 9663676416⟩, 30, [], 30⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5025207250 9663676416 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 4362663 (mod 8388608): B = 5025787858 (mod 9663676416), clock 30, endpoint 604457282 + 1162261467 z. -/
def route638 : Chain :=
  ⟨⟨5025787858, 9663676416⟩, 30, [], 30⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5025787858 9663676416 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 4363119 (mod 8388608): B = 5026313170 (mod 9663676416), clock 30, endpoint 604520462 + 1162261467 z. -/
def route639 : Chain :=
  ⟨⟨5026313170, 9663676416⟩, 30, [], 30⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5026313170 9663676416 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 4363271 (mod 8388608): B = 5026488274 (mod 9663676416), clock 30, endpoint 604541522 + 1162261467 z. -/
def route640 : Chain :=
  ⟨⟨5026488274, 9663676416⟩, 30, [], 30⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5026488274 9663676416 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 4363879 (mod 8388608): B = 5027188690 (mod 9663676416), clock 30, endpoint 604625762 + 1162261467 z. -/
def route641 : Chain :=
  ⟨⟨5027188690, 9663676416⟩, 30, [], 30⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5027188690 9663676416 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 4364168 (mod 8388608): B = 5027521618 (mod 9663676416), clock 30, endpoint 604665803 + 1162261467 z. -/
def route642 : Chain :=
  ⟨⟨5027521618, 9663676416⟩, 30, [], 30⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5027521618 9663676416 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 4364814 (mod 8388608): B = 5028265810 (mod 9663676416), clock 30, endpoint 604755308 + 1162261467 z. -/
def route643 : Chain :=
  ⟨⟨5028265810, 9663676416⟩, 30, [], 30⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5028265810 9663676416 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 4365526 (mod 8388608): B = 5029086034 (mod 9663676416), clock 30, endpoint 604853957 + 1162261467 z. -/
def route644 : Chain :=
  ⟨⟨5029086034, 9663676416⟩, 30, [], 30⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5029086034 9663676416 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 4365694 (mod 8388608): B = 5029279570 (mod 9663676416), clock 30, endpoint 67208582 + 129140163 z. -/
def route645 : Chain :=
  ⟨⟨5029279570, 9663676416⟩, 30, [], 30⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5029279570 9663676416 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 4365944 (mod 8388608): B = 5029567570 (mod 9663676416), clock 30, endpoint 604911872 + 1162261467 z. -/
def route646 : Chain :=
  ⟨⟨5029567570, 9663676416⟩, 30, [], 30⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5029567570 9663676416 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 4366040 (mod 8388608): B = 5029678162 (mod 9663676416), clock 30, endpoint 1814775518 + 3486784401 z. -/
def route647 : Chain :=
  ⟨⟨5029678162, 9663676416⟩, 30, [], 30⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5029678162 9663676416 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 4366136 (mod 8388608): B = 5029788754 (mod 9663676416), clock 30, endpoint 604938476 + 1162261467 z. -/
def route648 : Chain :=
  ⟨⟨5029788754, 9663676416⟩, 30, [], 30⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5029788754 9663676416 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 4366746 (mod 8388608): B = 5030491474 (mod 9663676416), clock 30, endpoint 1815068972 + 3486784401 z. -/
def route649 : Chain :=
  ⟨⟨5030491474, 9663676416⟩, 30, [], 30⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5030491474 9663676416 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 4367062 (mod 8388608): B = 5030855506 (mod 9663676416), clock 30, endpoint 67229642 + 129140163 z. -/
def route650 : Chain :=
  ⟨⟨5030855506, 9663676416⟩, 30, [], 30⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5030855506 9663676416 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 4367269 (mod 8388608): B = 5031093970 (mod 9663676416), clock 30, endpoint 5445859088 + 10460353203 z. -/
def route651 : Chain :=
  ⟨⟨5031093970, 9663676416⟩, 30, [], 30⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5031093970 9663676416 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 4367392 (mod 8388608): B = 5031235666 (mod 9663676416), clock 30, endpoint 1815337487 + 3486784401 z. -/
def route652 : Chain :=
  ⟨⟨5031235666, 9663676416⟩, 30, [], 30⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5031235666 9663676416 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 4368696 (mod 8388608): B = 5032737874 (mod 9663676416), clock 30, endpoint 67254797 + 129140163 z. -/
def route653 : Chain :=
  ⟨⟨5032737874, 9663676416⟩, 30, [], 30⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5032737874 9663676416 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 4368792 (mod 8388608): B = 5032848466 (mod 9663676416), clock 30, endpoint 1815919406 + 3486784401 z. -/
def route654 : Chain :=
  ⟨⟨5032848466, 9663676416⟩, 30, [], 30⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5032848466 9663676416 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 4368831 (mod 8388608): B = 5032893394 (mod 9663676416), clock 30, endpoint 1815935618 + 3486784401 z. -/
def route655 : Chain :=
  ⟨⟨5032893394, 9663676416⟩, 30, [], 30⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5032893394 9663676416 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 4368903 (mod 8388608): B = 5032976338 (mod 9663676416), clock 30, endpoint 605321849 + 1162261467 z. -/
def route656 : Chain :=
  ⟨⟨5032976338, 9663676416⟩, 30, [], 30⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5032976338 9663676416 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 4369067 (mod 8388608): B = 5033165266 (mod 9663676416), clock 30, endpoint 605344571 + 1162261467 z. -/
def route657 : Chain :=
  ⟨⟨5033165266, 9663676416⟩, 30, [], 30⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5033165266 9663676416 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 4369278 (mod 8388608): B = 5033408338 (mod 9663676416), clock 30, endpoint 201791270 + 387420489 z. -/
def route658 : Chain :=
  ⟨⟨5033408338, 9663676416⟩, 30, [], 30⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5033408338 9663676416 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 4369393 (mod 8388608): B = 5033540818 (mod 9663676416), clock 30, endpoint 201796580 + 387420489 z. -/
def route659 : Chain :=
  ⟨⟨5033540818, 9663676416⟩, 30, [], 30⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5033540818 9663676416 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 4369735 (mod 8388608): B = 5033934802 (mod 9663676416), clock 30, endpoint 201812375 + 387420489 z. -/
def route660 : Chain :=
  ⟨⟨5033934802, 9663676416⟩, 30, [], 30⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5033934802 9663676416 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 4370062 (mod 8388608): B = 5034311506 (mod 9663676416), clock 30, endpoint 1816447295 + 3486784401 z. -/
def route661 : Chain :=
  ⟨⟨5034311506, 9663676416⟩, 30, [], 30⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5034311506 9663676416 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 4370259 (mod 8388608): B = 5034538450 (mod 9663676416), clock 30, endpoint 201836576 + 387420489 z. -/
def route662 : Chain :=
  ⟨⟨5034538450, 9663676416⟩, 30, [], 30⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5034538450 9663676416 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 4370271 (mod 8388608): B = 5034552274 (mod 9663676416), clock 30, endpoint 605511389 + 1162261467 z. -/
def route663 : Chain :=
  ⟨⟨5034552274, 9663676416⟩, 30, [], 30⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5034552274 9663676416 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 4370495 (mod 8388608): B = 5034810322 (mod 9663676416), clock 30, endpoint 201847475 + 387420489 z. -/
def route664 : Chain :=
  ⟨⟨5034810322, 9663676416⟩, 30, [], 30⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5034810322 9663676416 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 4370581 (mod 8388608): B = 5034909394 (mod 9663676416), clock 30, endpoint 22427939 + 43046721 z. -/
def route665 : Chain :=
  ⟨⟨5034909394, 9663676416⟩, 30, [], 30⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5034909394 9663676416 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 4370616 (mod 8388608): B = 5034949714 (mod 9663676416), clock 30, endpoint 5450032694 + 10460353203 z. -/
def route666 : Chain :=
  ⟨⟨5034949714, 9663676416⟩, 30, [], 30⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5034949714 9663676416 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 4371506 (mod 8388608): B = 5035974994 (mod 9663676416), clock 30, endpoint 201894167 + 387420489 z. -/
def route667 : Chain :=
  ⟨⟨5035974994, 9663676416⟩, 30, [], 30⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5035974994 9663676416 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 4371635 (mod 8388608): B = 5036123602 (mod 9663676416), clock 30, endpoint 201900125 + 387420489 z. -/
def route668 : Chain :=
  ⟨⟨5036123602, 9663676416⟩, 30, [], 30⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5036123602 9663676416 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 4371666 (mod 8388608): B = 5036159314 (mod 9663676416), clock 30, endpoint 1817114006 + 3486784401 z. -/
def route669 : Chain :=
  ⟨⟨5036159314, 9663676416⟩, 30, [], 30⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5036159314 9663676416 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 4371835 (mod 8388608): B = 5036354002 (mod 9663676416), clock 30, endpoint 22434374 + 43046721 z. -/
def route670 : Chain :=
  ⟨⟨5036354002, 9663676416⟩, 30, [], 30⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5036354002 9663676416 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 4371918 (mod 8388608): B = 5036449618 (mod 9663676416), clock 30, endpoint 605739584 + 1162261467 z. -/
def route671 : Chain :=
  ⟨⟨5036449618, 9663676416⟩, 30, [], 30⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5036449618 9663676416 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 4371995 (mod 8388608): B = 5036538322 (mod 9663676416), clock 30, endpoint 67305584 + 129140163 z. -/
def route672 : Chain :=
  ⟨⟨5036538322, 9663676416⟩, 30, [], 30⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5036538322 9663676416 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 4372288 (mod 8388608): B = 5036875858 (mod 9663676416), clock 30, endpoint 605790848 + 1162261467 z. -/
def route673 : Chain :=
  ⟨⟨5036875858, 9663676416⟩, 30, [], 30⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5036875858 9663676416 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 4372653 (mod 8388608): B = 5037296338 (mod 9663676416), clock 30, endpoint 201947141 + 387420489 z. -/
def route674 : Chain :=
  ⟨⟨5037296338, 9663676416⟩, 30, [], 30⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5037296338 9663676416 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 4372874 (mod 8388608): B = 5037550930 (mod 9663676416), clock 30, endpoint 201957347 + 387420489 z. -/
def route675 : Chain :=
  ⟨⟨5037550930, 9663676416⟩, 30, [], 30⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5037550930 9663676416 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 4373061 (mod 8388608): B = 5037766354 (mod 9663676416), clock 30, endpoint 201965987 + 387420489 z. -/
def route676 : Chain :=
  ⟨⟨5037766354, 9663676416⟩, 30, [], 30⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5037766354 9663676416 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 4373363 (mod 8388608): B = 5038114258 (mod 9663676416), clock 30, endpoint 67326644 + 129140163 z. -/
def route677 : Chain :=
  ⟨⟨5038114258, 9663676416⟩, 30, [], 30⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5038114258 9663676416 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 4373539 (mod 8388608): B = 5038317010 (mod 9663676416), clock 30, endpoint 605964179 + 1162261467 z. -/
def route678 : Chain :=
  ⟨⟨5038317010, 9663676416⟩, 30, [], 30⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5038317010 9663676416 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 4373558 (mod 8388608): B = 5038338898 (mod 9663676416), clock 30, endpoint 201988937 + 387420489 z. -/
def route679 : Chain :=
  ⟨⟨5038338898, 9663676416⟩, 30, [], 30⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5038338898 9663676416 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 4373687 (mod 8388608): B = 5038487506 (mod 9663676416), clock 30, endpoint 1817954048 + 3486784401 z. -/
def route680 : Chain :=
  ⟨⟨5038487506, 9663676416⟩, 30, [], 30⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5038487506 9663676416 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 4373887 (mod 8388608): B = 5038717906 (mod 9663676416), clock 30, endpoint 22444904 + 43046721 z. -/
def route681 : Chain :=
  ⟨⟨5038717906, 9663676416⟩, 30, [], 30⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5038717906 9663676416 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 4374227 (mod 8388608): B = 5039109586 (mod 9663676416), clock 30, endpoint 202019834 + 387420489 z. -/
def route682 : Chain :=
  ⟨⟨5039109586, 9663676416⟩, 30, [], 30⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5039109586 9663676416 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 4374351 (mod 8388608): B = 5039252434 (mod 9663676416), clock 30, endpoint 67341854 + 129140163 z. -/
def route683 : Chain :=
  ⟨⟨5039252434, 9663676416⟩, 30, [], 30⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5039252434 9663676416 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 4374711 (mod 8388608): B = 5039667154 (mod 9663676416), clock 30, endpoint 5455139042 + 10460353203 z. -/
def route684 : Chain :=
  ⟨⟨5039667154, 9663676416⟩, 30, [], 30⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5039667154 9663676416 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 4374807 (mod 8388608): B = 5039777746 (mod 9663676416), clock 30, endpoint 67348874 + 129140163 z. -/
def route685 : Chain :=
  ⟨⟨5039777746, 9663676416⟩, 30, [], 30⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5039777746 9663676416 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 4375213 (mod 8388608): B = 5040245458 (mod 9663676416), clock 30, endpoint 202065374 + 387420489 z. -/
def route686 : Chain :=
  ⟨⟨5040245458, 9663676416⟩, 30, [], 30⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5040245458 9663676416 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 4375655 (mod 8388608): B = 5040754642 (mod 9663676416), clock 30, endpoint 202085786 + 387420489 z. -/
def route687 : Chain :=
  ⟨⟨5040754642, 9663676416⟩, 30, [], 30⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5040754642 9663676416 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 4375807 (mod 8388608): B = 5040929746 (mod 9663676416), clock 30, endpoint 606278414 + 1162261467 z. -/
def route688 : Chain :=
  ⟨⟨5040929746, 9663676416⟩, 30, [], 30⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5040929746 9663676416 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 4375854 (mod 8388608): B = 5040983890 (mod 9663676416), clock 30, endpoint 1818854777 + 3486784401 z. -/
def route689 : Chain :=
  ⟨⟨5040983890, 9663676416⟩, 30, [], 30⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5040983890 9663676416 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 4376211 (mod 8388608): B = 5041395154 (mod 9663676416), clock 30, endpoint 1819003169 + 3486784401 z. -/
def route690 : Chain :=
  ⟨⟨5041395154, 9663676416⟩, 30, [], 30⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5041395154 9663676416 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 4376408 (mod 8388608): B = 5041622098 (mod 9663676416), clock 30, endpoint 202120562 + 387420489 z. -/
def route691 : Chain :=
  ⟨⟨5041622098, 9663676416⟩, 30, [], 30⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5041622098 9663676416 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 4376584 (mod 8388608): B = 5041824850 (mod 9663676416), clock 30, endpoint 606386069 + 1162261467 z. -/
def route692 : Chain :=
  ⟨⟨5041824850, 9663676416⟩, 30, [], 30⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5041824850 9663676416 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 4376714 (mod 8388608): B = 5041974610 (mod 9663676416), clock 30, endpoint 606404081 + 1162261467 z. -/
def route693 : Chain :=
  ⟨⟨5041974610, 9663676416⟩, 30, [], 30⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5041974610 9663676416 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 4376773 (mod 8388608): B = 5042042578 (mod 9663676416), clock 30, endpoint 67379141 + 129140163 z. -/
def route694 : Chain :=
  ⟨⟨5042042578, 9663676416⟩, 30, [], 30⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5042042578 9663676416 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 4376783 (mod 8388608): B = 5042054098 (mod 9663676416), clock 30, endpoint 67379294 + 129140163 z. -/
def route695 : Chain :=
  ⟨⟨5042054098, 9663676416⟩, 30, [], 30⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5042054098 9663676416 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 4376952 (mod 8388608): B = 5042248786 (mod 9663676416), clock 30, endpoint 5457933515 + 10460353203 z. -/
def route696 : Chain :=
  ⟨⟨5042248786, 9663676416⟩, 30, [], 30⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5042248786 9663676416 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 4376965 (mod 8388608): B = 5042263762 (mod 9663676416), clock 30, endpoint 22460699 + 43046721 z. -/
def route697 : Chain :=
  ⟨⟨5042263762, 9663676416⟩, 30, [], 30⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5042263762 9663676416 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 4376984 (mod 8388608): B = 5042285650 (mod 9663676416), clock 30, endpoint 1819324469 + 3486784401 z. -/
def route698 : Chain :=
  ⟨⟨5042285650, 9663676416⟩, 30, [], 30⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5042285650 9663676416 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 4376990 (mod 8388608): B = 5042292562 (mod 9663676416), clock 30, endpoint 606442322 + 1162261467 z. -/
def route699 : Chain :=
  ⟨⟨5042292562, 9663676416⟩, 30, [], 30⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5042292562 9663676416 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 4377016 (mod 8388608): B = 5042322514 (mod 9663676416), clock 30, endpoint 202148642 + 387420489 z. -/
def route700 : Chain :=
  ⟨⟨5042322514, 9663676416⟩, 30, [], 30⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5042322514 9663676416 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 4377274 (mod 8388608): B = 5042619730 (mod 9663676416), clock 30, endpoint 606481670 + 1162261467 z. -/
def route701 : Chain :=
  ⟨⟨5042619730, 9663676416⟩, 30, [], 30⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5042619730 9663676416 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 4377353 (mod 8388608): B = 5042710738 (mod 9663676416), clock 30, endpoint 67388069 + 129140163 z. -/
def route702 : Chain :=
  ⟨⟨5042710738, 9663676416⟩, 30, [], 30⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5042710738 9663676416 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 4377446 (mod 8388608): B = 5042817874 (mod 9663676416), clock 30, endpoint 606505502 + 1162261467 z. -/
def route703 : Chain :=
  ⟨⟨5042817874, 9663676416⟩, 30, [], 30⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5042817874 9663676416 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 4377592 (mod 8388608): B = 5042986066 (mod 9663676416), clock 30, endpoint 1819577189 + 3486784401 z. -/
def route704 : Chain :=
  ⟨⟨5042986066, 9663676416⟩, 30, [], 30⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5042986066 9663676416 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 4377902 (mod 8388608): B = 5043343186 (mod 9663676416), clock 30, endpoint 606568682 + 1162261467 z. -/
def route705 : Chain :=
  ⟨⟨5043343186, 9663676416⟩, 30, [], 30⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5043343186 9663676416 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 4377986 (mod 8388608): B = 5043439954 (mod 9663676416), clock 30, endpoint 5459222873 + 10460353203 z. -/
def route706 : Chain :=
  ⟨⟨5043439954, 9663676416⟩, 30, [], 30⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5043439954 9663676416 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 4378609 (mod 8388608): B = 5044157650 (mod 9663676416), clock 30, endpoint 606666638 + 1162261467 z. -/
def route707 : Chain :=
  ⟨⟨5044157650, 9663676416⟩, 30, [], 30⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5044157650 9663676416 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 4378643 (mod 8388608): B = 5044196818 (mod 9663676416), clock 30, endpoint 5460042134 + 10460353203 z. -/
def route708 : Chain :=
  ⟨⟨5044196818, 9663676416⟩, 30, [], 30⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5044196818 9663676416 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 4379815 (mod 8388608): B = 5045546962 (mod 9663676416), clock 30, endpoint 606833732 + 1162261467 z. -/
def route709 : Chain :=
  ⟨⟨5045546962, 9663676416⟩, 30, [], 30⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5045546962 9663676416 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 4380742 (mod 8388608): B = 5046614866 (mod 9663676416), clock 30, endpoint 67440242 + 129140163 z. -/
def route710 : Chain :=
  ⟨⟨5046614866, 9663676416⟩, 30, [], 30⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5046614866 9663676416 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 4380826 (mod 8388608): B = 5046711634 (mod 9663676416), clock 30, endpoint 606973808 + 1162261467 z. -/
def route711 : Chain :=
  ⟨⟨5046711634, 9663676416⟩, 30, [], 30⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5046711634 9663676416 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 4380994 (mod 8388608): B = 5046905170 (mod 9663676416), clock 30, endpoint 67444121 + 129140163 z. -/
def route712 : Chain :=
  ⟨⟨5046905170, 9663676416⟩, 30, [], 30⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5046905170 9663676416 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 4381108 (mod 8388608): B = 5047036498 (mod 9663676416), clock 30, endpoint 67445876 + 129140163 z. -/
def route713 : Chain :=
  ⟨⟨5047036498, 9663676416⟩, 30, [], 30⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5047036498 9663676416 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 4381847 (mod 8388608): B = 5047887826 (mod 9663676416), clock 30, endpoint 5464037432 + 10460353203 z. -/
def route714 : Chain :=
  ⟨⟨5047887826, 9663676416⟩, 30, [], 30⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5047887826 9663676416 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 4382032 (mod 8388608): B = 5048100946 (mod 9663676416), clock 30, endpoint 202380302 + 387420489 z. -/
def route715 : Chain :=
  ⟨⟨5048100946, 9663676416⟩, 30, [], 30⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5048100946 9663676416 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 4382210 (mod 8388608): B = 5048306002 (mod 9663676416), clock 30, endpoint 67462841 + 129140163 z. -/
def route716 : Chain :=
  ⟨⟨5048306002, 9663676416⟩, 30, [], 30⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5048306002 9663676416 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 4382651 (mod 8388608): B = 5048814034 (mod 9663676416), clock 30, endpoint 22489877 + 43046721 z. -/
def route717 : Chain :=
  ⟨⟨5048814034, 9663676416⟩, 30, [], 30⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5048814034 9663676416 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 4382704 (mod 8388608): B = 5048875090 (mod 9663676416), clock 30, endpoint 67470446 + 129140163 z. -/
def route718 : Chain :=
  ⟨⟨5048875090, 9663676416⟩, 30, [], 30⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5048875090 9663676416 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 4382920 (mod 8388608): B = 5049123922 (mod 9663676416), clock 30, endpoint 1821791810 + 3486784401 z. -/
def route719 : Chain :=
  ⟨⟨5049123922, 9663676416⟩, 30, [], 30⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5049123922 9663676416 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 4383018 (mod 8388608): B = 5049236818 (mod 9663676416), clock 30, endpoint 1821832544 + 3486784401 z. -/
def route720 : Chain :=
  ⟨⟨5049236818, 9663676416⟩, 30, [], 30⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5049236818 9663676416 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 4383046 (mod 8388608): B = 5049269074 (mod 9663676416), clock 30, endpoint 67475711 + 129140163 z. -/
def route721 : Chain :=
  ⟨⟨5049269074, 9663676416⟩, 30, [], 30⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5049269074 9663676416 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 4383224 (mod 8388608): B = 5049474130 (mod 9663676416), clock 30, endpoint 1821918170 + 3486784401 z. -/
def route722 : Chain :=
  ⟨⟨5049474130, 9663676416⟩, 30, [], 30⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5049474130 9663676416 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 4383621 (mod 8388608): B = 5049931474 (mod 9663676416), clock 30, endpoint 1822083194 + 3486784401 z. -/
def route723 : Chain :=
  ⟨⟨5049931474, 9663676416⟩, 30, [], 30⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5049931474 9663676416 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 4383849 (mod 8388608): B = 5050194130 (mod 9663676416), clock 30, endpoint 202464218 + 387420489 z. -/
def route724 : Chain :=
  ⟨⟨5050194130, 9663676416⟩, 30, [], 30⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5050194130 9663676416 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 4384191 (mod 8388608): B = 5050588114 (mod 9663676416), clock 30, endpoint 202480013 + 387420489 z. -/
def route725 : Chain :=
  ⟨⟨5050588114, 9663676416⟩, 30, [], 30⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5050588114 9663676416 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 4384198 (mod 8388608): B = 5050596178 (mod 9663676416), clock 30, endpoint 202480337 + 387420489 z. -/
def route726 : Chain :=
  ⟨⟨5050596178, 9663676416⟩, 30, [], 30⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5050596178 9663676416 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 4384365 (mod 8388608): B = 5050788562 (mod 9663676416), clock 30, endpoint 7499558 + 14348907 z. -/
def route727 : Chain :=
  ⟨⟨5050788562, 9663676416⟩, 30, [], 30⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5050788562 9663676416 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 4384625 (mod 8388608): B = 5051088082 (mod 9663676416), clock 30, endpoint 1822500506 + 3486784401 z. -/
def route728 : Chain :=
  ⟨⟨5051088082, 9663676416⟩, 30, [], 30⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5051088082 9663676416 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 4384671 (mod 8388608): B = 5051141074 (mod 9663676416), clock 30, endpoint 607506542 + 1162261467 z. -/
def route729 : Chain :=
  ⟨⟨5051141074, 9663676416⟩, 30, [], 30⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5051141074 9663676416 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 4384735 (mod 8388608): B = 5051214802 (mod 9663676416), clock 30, endpoint 607515410 + 1162261467 z. -/
def route730 : Chain :=
  ⟨⟨5051214802, 9663676416⟩, 30, [], 30⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5051214802 9663676416 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 4384899 (mod 8388608): B = 5051403730 (mod 9663676416), clock 30, endpoint 607538132 + 1162261467 z. -/
def route731 : Chain :=
  ⟨⟨5051403730, 9663676416⟩, 30, [], 30⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5051403730 9663676416 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 4385326 (mod 8388608): B = 5051895634 (mod 9663676416), clock 30, endpoint 1822791881 + 3486784401 z. -/
def route732 : Chain :=
  ⟨⟨5051895634, 9663676416⟩, 30, [], 30⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5051895634 9663676416 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 4385387 (mod 8388608): B = 5051965906 (mod 9663676416), clock 30, endpoint 22503917 + 43046721 z. -/
def route733 : Chain :=
  ⟨⟨5051965906, 9663676416⟩, 30, [], 30⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5051965906 9663676416 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 4385480 (mod 8388608): B = 5052073042 (mod 9663676416), clock 30, endpoint 607618631 + 1162261467 z. -/
def route734 : Chain :=
  ⟨⟨5052073042, 9663676416⟩, 30, [], 30⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5052073042 9663676416 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 4385521 (mod 8388608): B = 5052120274 (mod 9663676416), clock 30, endpoint 202541438 + 387420489 z. -/
def route735 : Chain :=
  ⟨⟨5052120274, 9663676416⟩, 30, [], 30⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5052120274 9663676416 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 4385615 (mod 8388608): B = 5052228562 (mod 9663676416), clock 30, endpoint 22505087 + 43046721 z. -/
def route736 : Chain :=
  ⟨⟨5052228562, 9663676416⟩, 30, [], 30⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5052228562 9663676416 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 4386240 (mod 8388608): B = 5052948562 (mod 9663676416), clock 30, endpoint 607723931 + 1162261467 z. -/
def route737 : Chain :=
  ⟨⟨5052948562, 9663676416⟩, 30, [], 30⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5052948562 9663676416 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 4386275 (mod 8388608): B = 5052988882 (mod 9663676416), clock 30, endpoint 7502825 + 14348907 z. -/
def route738 : Chain :=
  ⟨⟨5052988882, 9663676416⟩, 30, [], 30⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5052988882 9663676416 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 4386354 (mod 8388608): B = 5053079890 (mod 9663676416), clock 30, endpoint 607739726 + 1162261467 z. -/
def route739 : Chain :=
  ⟨⟨5053079890, 9663676416⟩, 30, [], 30⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5053079890 9663676416 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 4386392 (mod 8388608): B = 5053123666 (mod 9663676416), clock 30, endpoint 607744991 + 1162261467 z. -/
def route740 : Chain :=
  ⟨⟨5053123666, 9663676416⟩, 30, [], 30⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5053123666 9663676416 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 4386514 (mod 8388608): B = 5053264210 (mod 9663676416), clock 30, endpoint 1823285681 + 3486784401 z. -/
def route741 : Chain :=
  ⟨⟨5053264210, 9663676416⟩, 30, [], 30⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5053264210 9663676416 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 4386776 (mod 8388608): B = 5053566034 (mod 9663676416), clock 30, endpoint 1823394584 + 3486784401 z. -/
def route742 : Chain :=
  ⟨⟨5053566034, 9663676416⟩, 30, [], 30⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5053566034 9663676416 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 4387114 (mod 8388608): B = 5053955410 (mod 9663676416), clock 30, endpoint 607845026 + 1162261467 z. -/
def route743 : Chain :=
  ⟨⟨5053955410, 9663676416⟩, 30, [], 30⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5053955410 9663676416 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 4387163 (mod 8388608): B = 5054011858 (mod 9663676416), clock 30, endpoint 202617272 + 387420489 z. -/
def route744 : Chain :=
  ⟨⟨5054011858, 9663676416⟩, 30, [], 30⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5054011858 9663676416 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 4387566 (mod 8388608): B = 5054476114 (mod 9663676416), clock 30, endpoint 202635884 + 387420489 z. -/
def route745 : Chain :=
  ⟨⟨5054476114, 9663676416⟩, 30, [], 30⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5054476114 9663676416 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 4387667 (mod 8388608): B = 5054592466 (mod 9663676416), clock 30, endpoint 22515617 + 43046721 z. -/
def route746 : Chain :=
  ⟨⟨5054592466, 9663676416⟩, 30, [], 30⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5054592466 9663676416 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 4387978 (mod 8388608): B = 5054950738 (mod 9663676416), clock 30, endpoint 607964735 + 1162261467 z. -/
def route747 : Chain :=
  ⟨⟨5054950738, 9663676416⟩, 30, [], 30⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5054950738 9663676416 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 4388143 (mod 8388608): B = 5055140818 (mod 9663676416), clock 30, endpoint 202662533 + 387420489 z. -/
def route748 : Chain :=
  ⟨⟨5055140818, 9663676416⟩, 30, [], 30⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5055140818 9663676416 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 4389143 (mod 8388608): B = 5056292818 (mod 9663676416), clock 30, endpoint 608126150 + 1162261467 z. -/
def route749 : Chain :=
  ⟨⟨5056292818, 9663676416⟩, 30, [], 30⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5056292818 9663676416 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 4389809 (mod 8388608): B = 5057060050 (mod 9663676416), clock 30, endpoint 608218424 + 1162261467 z. -/
def route750 : Chain :=
  ⟨⟨5057060050, 9663676416⟩, 30, [], 30⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5057060050 9663676416 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 4390257 (mod 8388608): B = 5057576146 (mod 9663676416), clock 30, endpoint 1824841487 + 3486784401 z. -/
def route751 : Chain :=
  ⟨⟨5057576146, 9663676416⟩, 30, [], 30⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5057576146 9663676416 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 4390639 (mod 8388608): B = 5058016210 (mod 9663676416), clock 30, endpoint 67592603 + 129140163 z. -/
def route752 : Chain :=
  ⟨⟨5058016210, 9663676416⟩, 30, [], 30⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5058016210 9663676416 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 4390751 (mod 8388608): B = 5058145234 (mod 9663676416), clock 30, endpoint 1825046822 + 3486784401 z. -/
def route753 : Chain :=
  ⟨⟨5058145234, 9663676416⟩, 30, [], 30⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5058145234 9663676416 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 4391007 (mod 8388608): B = 5058440146 (mod 9663676416), clock 30, endpoint 1825153229 + 3486784401 z. -/
def route754 : Chain :=
  ⟨⟨5058440146, 9663676416⟩, 30, [], 30⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5058440146 9663676416 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 4391259 (mod 8388608): B = 5058730450 (mod 9663676416), clock 30, endpoint 202806443 + 387420489 z. -/
def route755 : Chain :=
  ⟨⟨5058730450, 9663676416⟩, 30, [], 30⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5058730450 9663676416 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 4391665 (mod 8388608): B = 5059198162 (mod 9663676416), clock 30, endpoint 67608398 + 129140163 z. -/
def route756 : Chain :=
  ⟨⟨5059198162, 9663676416⟩, 30, [], 30⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5059198162 9663676416 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 4391784 (mod 8388608): B = 5059335250 (mod 9663676416), clock 30, endpoint 202830689 + 387420489 z. -/
def route757 : Chain :=
  ⟨⟨5059335250, 9663676416⟩, 30, [], 30⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5059335250 9663676416 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 4392052 (mod 8388608): B = 5059643986 (mod 9663676416), clock 30, endpoint 608529197 + 1162261467 z. -/
def route758 : Chain :=
  ⟨⟨5059643986, 9663676416⟩, 30, [], 30⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5059643986 9663676416 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 4392066 (mod 8388608): B = 5059660114 (mod 9663676416), clock 30, endpoint 1825593410 + 3486784401 z. -/
def route759 : Chain :=
  ⟨⟨5059660114, 9663676416⟩, 30, [], 30⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5059660114 9663676416 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 4392090 (mod 8388608): B = 5059687762 (mod 9663676416), clock 30, endpoint 608534462 + 1162261467 z. -/
def route760 : Chain :=
  ⟨⟨5059687762, 9663676416⟩, 30, [], 30⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5059687762 9663676416 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 4392338 (mod 8388608): B = 5059973458 (mod 9663676416), clock 30, endpoint 1825706468 + 3486784401 z. -/
def route761 : Chain :=
  ⟨⟨5059973458, 9663676416⟩, 30, [], 30⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5059973458 9663676416 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 4392366 (mod 8388608): B = 5060005714 (mod 9663676416), clock 30, endpoint 608572703 + 1162261467 z. -/
def route762 : Chain :=
  ⟨⟨5060005714, 9663676416⟩, 30, [], 30⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5060005714 9663676416 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 4392514 (mod 8388608): B = 5060176210 (mod 9663676416), clock 30, endpoint 202864403 + 387420489 z. -/
def route763 : Chain :=
  ⟨⟨5060176210, 9663676416⟩, 30, [], 30⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5060176210 9663676416 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 4392605 (mod 8388608): B = 5060281042 (mod 9663676416), clock 30, endpoint 202868606 + 387420489 z. -/
def route764 : Chain :=
  ⟨⟨5060281042, 9663676416⟩, 30, [], 30⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5060281042 9663676416 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 4393354 (mod 8388608): B = 5061143890 (mod 9663676416), clock 30, endpoint 608709593 + 1162261467 z. -/
def route765 : Chain :=
  ⟨⟨5061143890, 9663676416⟩, 30, [], 30⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5061143890 9663676416 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 4393962 (mod 8388608): B = 5061844306 (mod 9663676416), clock 30, endpoint 1826381495 + 3486784401 z. -/
def route766 : Chain :=
  ⟨⟨5061844306, 9663676416⟩, 30, [], 30⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5061844306 9663676416 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 4393970 (mod 8388608): B = 5061853522 (mod 9663676416), clock 30, endpoint 5479154462 + 10460353203 z. -/
def route767 : Chain :=
  ⟨⟨5061853522, 9663676416⟩, 30, [], 30⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5061853522 9663676416 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 4393983 (mod 8388608): B = 5061868498 (mod 9663676416), clock 30, endpoint 67644083 + 129140163 z. -/
def route768 : Chain :=
  ⟨⟨5061868498, 9663676416⟩, 30, [], 30⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5061868498 9663676416 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 4394023 (mod 8388608): B = 5061914578 (mod 9663676416), clock 30, endpoint 608802284 + 1162261467 z. -/
def route769 : Chain :=
  ⟨⟨5061914578, 9663676416⟩, 30, [], 30⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5061914578 9663676416 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 4394190 (mod 8388608): B = 5062106962 (mod 9663676416), clock 30, endpoint 608825423 + 1162261467 z. -/
def route770 : Chain :=
  ⟨⟨5062106962, 9663676416⟩, 30, [], 30⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5062106962 9663676416 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 4395087 (mod 8388608): B = 5063140306 (mod 9663676416), clock 30, endpoint 608949704 + 1162261467 z. -/
def route771 : Chain :=
  ⟨⟨5063140306, 9663676416⟩, 30, [], 30⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5063140306 9663676416 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 4395102 (mod 8388608): B = 5063157586 (mod 9663676416), clock 30, endpoint 608951783 + 1162261467 z. -/
def route772 : Chain :=
  ⟨⟨5063157586, 9663676416⟩, 30, [], 30⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5063157586 9663676416 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 4395121 (mod 8388608): B = 5063179474 (mod 9663676416), clock 30, endpoint 202984805 + 387420489 z. -/
def route773 : Chain :=
  ⟨⟨5063179474, 9663676416⟩, 30, [], 30⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5063179474 9663676416 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 4395326 (mod 8388608): B = 5063415634 (mod 9663676416), clock 30, endpoint 202994273 + 387420489 z. -/
def route774 : Chain :=
  ⟨⟨5063415634, 9663676416⟩, 30, [], 30⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5063415634 9663676416 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 4395351 (mod 8388608): B = 5063444434 (mod 9663676416), clock 30, endpoint 67665143 + 129140163 z. -/
def route775 : Chain :=
  ⟨⟨5063444434, 9663676416⟩, 30, [], 30⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5063444434 9663676416 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 4395463 (mod 8388608): B = 5063573458 (mod 9663676416), clock 30, endpoint 203000600 + 387420489 z. -/
def route776 : Chain :=
  ⟨⟨5063573458, 9663676416⟩, 30, [], 30⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5063573458 9663676416 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 4395738 (mod 8388608): B = 5063890258 (mod 9663676416), clock 30, endpoint 1827119702 + 3486784401 z. -/
def route777 : Chain :=
  ⟨⟨5063890258, 9663676416⟩, 30, [], 30⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5063890258 9663676416 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 4395914 (mod 8388608): B = 5064093010 (mod 9663676416), clock 30, endpoint 67673810 + 129140163 z. -/
def route778 : Chain :=
  ⟨⟨5064093010, 9663676416⟩, 30, [], 30⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5064093010 9663676416 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 4395927 (mod 8388608): B = 5064107986 (mod 9663676416), clock 30, endpoint 1827198263 + 3486784401 z. -/
def route779 : Chain :=
  ⟨⟨5064107986, 9663676416⟩, 30, [], 30⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5064107986 9663676416 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 4396546 (mod 8388608): B = 5064821074 (mod 9663676416), clock 30, endpoint 609151853 + 1162261467 z. -/
def route780 : Chain :=
  ⟨⟨5064821074, 9663676416⟩, 30, [], 30⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5064821074 9663676416 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 4396886 (mod 8388608): B = 5065212754 (mod 9663676416), clock 30, endpoint 609198959 + 1162261467 z. -/
def route781 : Chain :=
  ⟨⟨5065212754, 9663676416⟩, 30, [], 30⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5065212754 9663676416 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 4397576 (mod 8388608): B = 5066007634 (mod 9663676416), clock 30, endpoint 203098187 + 387420489 z. -/
def route782 : Chain :=
  ⟨⟨5066007634, 9663676416⟩, 30, [], 30⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5066007634 9663676416 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 4398002 (mod 8388608): B = 5066498386 (mod 9663676416), clock 30, endpoint 1828060751 + 3486784401 z. -/
def route783 : Chain :=
  ⟨⟨5066498386, 9663676416⟩, 30, [], 30⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5066498386 9663676416 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 4398040 (mod 8388608): B = 5066542162 (mod 9663676416), clock 30, endpoint 1828076546 + 3486784401 z. -/
def route784 : Chain :=
  ⟨⟨5066542162, 9663676416⟩, 30, [], 30⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5066542162 9663676416 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 4399218 (mod 8388608): B = 5067899218 (mod 9663676416), clock 30, endpoint 1828566191 + 3486784401 z. -/
def route785 : Chain :=
  ⟨⟨5067899218, 9663676416⟩, 30, [], 30⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5067899218 9663676416 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 4399643 (mod 8388608): B = 5068388818 (mod 9663676416), clock 30, endpoint 203193650 + 387420489 z. -/
def route786 : Chain :=
  ⟨⟨5068388818, 9663676416⟩, 30, [], 30⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5068388818 9663676416 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 4400441 (mod 8388608): B = 5069308114 (mod 9663676416), clock 30, endpoint 203230505 + 387420489 z. -/
def route787 : Chain :=
  ⟨⟨5069308114, 9663676416⟩, 30, [], 30⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5069308114 9663676416 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 4400465 (mod 8388608): B = 5069335762 (mod 9663676416), clock 30, endpoint 609694838 + 1162261467 z. -/
def route788 : Chain :=
  ⟨⟨5069335762, 9663676416⟩, 30, [], 30⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5069335762 9663676416 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 4400472 (mod 8388608): B = 5069343826 (mod 9663676416), clock 30, endpoint 1829087426 + 3486784401 z. -/
def route789 : Chain :=
  ⟨⟨5069343826, 9663676416⟩, 30, [], 30⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5069343826 9663676416 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 4400678 (mod 8388608): B = 5069581138 (mod 9663676416), clock 30, endpoint 67747151 + 129140163 z. -/
def route790 : Chain :=
  ⟨⟨5069581138, 9663676416⟩, 30, [], 30⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5069581138 9663676416 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 4400778 (mod 8388608): B = 5069696338 (mod 9663676416), clock 30, endpoint 67748690 + 129140163 z. -/
def route791 : Chain :=
  ⟨⟨5069696338, 9663676416⟩, 30, [], 30⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5069696338 9663676416 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 4400897 (mod 8388608): B = 5069833426 (mod 9663676416), clock 30, endpoint 203251565 + 387420489 z. -/
def route792 : Chain :=
  ⟨⟨5069833426, 9663676416⟩, 30, [], 30⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5069833426 9663676416 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 4401011 (mod 8388608): B = 5069964754 (mod 9663676416), clock 30, endpoint 203256830 + 387420489 z. -/
def route793 : Chain :=
  ⟨⟨5069964754, 9663676416⟩, 30, [], 30⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5069964754 9663676416 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 4401415 (mod 8388608): B = 5070430162 (mod 9663676416), clock 30, endpoint 609826463 + 1162261467 z. -/
def route794 : Chain :=
  ⟨⟨5070430162, 9663676416⟩, 30, [], 30⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5070430162 9663676416 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 4401513 (mod 8388608): B = 5070543058 (mod 9663676416), clock 30, endpoint 203280014 + 387420489 z. -/
def route795 : Chain :=
  ⟨⟨5070543058, 9663676416⟩, 30, [], 30⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5070543058 9663676416 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 4401583 (mod 8388608): B = 5070623698 (mod 9663676416), clock 30, endpoint 609849740 + 1162261467 z. -/
def route796 : Chain :=
  ⟨⟨5070623698, 9663676416⟩, 30, [], 30⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5070623698 9663676416 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 4401779 (mod 8388608): B = 5070849490 (mod 9663676416), clock 30, endpoint 203292299 + 387420489 z. -/
def route797 : Chain :=
  ⟨⟨5070849490, 9663676416⟩, 30, [], 30⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5070849490 9663676416 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 4401920 (mod 8388608): B = 5071011922 (mod 9663676416), clock 30, endpoint 609896432 + 1162261467 z. -/
def route798 : Chain :=
  ⟨⟨5071011922, 9663676416⟩, 30, [], 30⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5071011922 9663676416 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 4402219 (mod 8388608): B = 5071356370 (mod 9663676416), clock 30, endpoint 609937859 + 1162261467 z. -/
def route799 : Chain :=
  ⟨⟨5071356370, 9663676416⟩, 30, [], 30⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5071356370 9663676416 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 4402394 (mod 8388608): B = 5071557970 (mod 9663676416), clock 30, endpoint 5489658947 + 10460353203 z. -/
def route800 : Chain :=
  ⟨⟨5071557970, 9663676416⟩, 30, [], 30⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5071557970 9663676416 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 4402531 (mod 8388608): B = 5071715794 (mod 9663676416), clock 30, endpoint 1829943272 + 3486784401 z. -/
def route801 : Chain :=
  ⟨⟨5071715794, 9663676416⟩, 30, [], 30⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5071715794 9663676416 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 4402570 (mod 8388608): B = 5071760722 (mod 9663676416), clock 30, endpoint 1829959472 + 3486784401 z. -/
def route802 : Chain :=
  ⟨⟨5071760722, 9663676416⟩, 30, [], 30⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5071760722 9663676416 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 4402798 (mod 8388608): B = 5072023378 (mod 9663676416), clock 30, endpoint 1830054242 + 3486784401 z. -/
def route803 : Chain :=
  ⟨⟨5072023378, 9663676416⟩, 30, [], 30⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5072023378 9663676416 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 4403375 (mod 8388608): B = 5072688082 (mod 9663676416), clock 30, endpoint 203366009 + 387420489 z. -/
def route804 : Chain :=
  ⟨⟨5072688082, 9663676416⟩, 30, [], 30⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5072688082 9663676416 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 4403635 (mod 8388608): B = 5072987602 (mod 9663676416), clock 30, endpoint 67792673 + 129140163 z. -/
def route805 : Chain :=
  ⟨⟨5072987602, 9663676416⟩, 30, [], 30⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5072987602 9663676416 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 4403739 (mod 8388608): B = 5073107410 (mod 9663676416), clock 30, endpoint 610148459 + 1162261467 z. -/
def route806 : Chain :=
  ⟨⟨5073107410, 9663676416⟩, 30, [], 30⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5073107410 9663676416 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 4403854 (mod 8388608): B = 5073239890 (mod 9663676416), clock 30, endpoint 203388131 + 387420489 z. -/
def route807 : Chain :=
  ⟨⟨5073239890, 9663676416⟩, 30, [], 30⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5073239890 9663676416 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 4403973 (mod 8388608): B = 5073376978 (mod 9663676416), clock 30, endpoint 203393627 + 387420489 z. -/
def route808 : Chain :=
  ⟨⟨5073376978, 9663676416⟩, 30, [], 30⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5073376978 9663676416 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 4404153 (mod 8388608): B = 5073584338 (mod 9663676416), clock 30, endpoint 67800647 + 129140163 z. -/
def route809 : Chain :=
  ⟨⟨5073584338, 9663676416⟩, 30, [], 30⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5073584338 9663676416 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 4404291 (mod 8388608): B = 5073743314 (mod 9663676416), clock 30, endpoint 610224941 + 1162261467 z. -/
def route810 : Chain :=
  ⟨⟨5073743314, 9663676416⟩, 30, [], 30⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5073743314 9663676416 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 4404766 (mod 8388608): B = 5074290514 (mod 9663676416), clock 30, endpoint 203430251 + 387420489 z. -/
def route811 : Chain :=
  ⟨⟨5074290514, 9663676416⟩, 30, [], 30⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5074290514 9663676416 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 4404975 (mod 8388608): B = 5074531282 (mod 9663676416), clock 30, endpoint 610319711 + 1162261467 z. -/
def route812 : Chain :=
  ⟨⟨5074531282, 9663676416⟩, 30, [], 30⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5074531282 9663676416 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 4405551 (mod 8388608): B = 5075194834 (mod 9663676416), clock 30, endpoint 22607390 + 43046721 z. -/
def route813 : Chain :=
  ⟨⟨5075194834, 9663676416⟩, 30, [], 30⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5075194834 9663676416 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 4405619 (mod 8388608): B = 5075273170 (mod 9663676416), clock 30, endpoint 610408937 + 1162261467 z. -/
def route814 : Chain :=
  ⟨⟨5075273170, 9663676416⟩, 30, [], 30⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5075273170 9663676416 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 4405695 (mod 8388608): B = 5075360722 (mod 9663676416), clock 30, endpoint 610419467 + 1162261467 z. -/
def route815 : Chain :=
  ⟨⟨5075360722, 9663676416⟩, 30, [], 30⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5075360722 9663676416 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 4405887 (mod 8388608): B = 5075581906 (mod 9663676416), clock 30, endpoint 610446071 + 1162261467 z. -/
def route816 : Chain :=
  ⟨⟨5075581906, 9663676416⟩, 30, [], 30⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5075581906 9663676416 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 4406007 (mod 8388608): B = 5075720146 (mod 9663676416), clock 30, endpoint 22609730 + 43046721 z. -/
def route817 : Chain :=
  ⟨⟨5075720146, 9663676416⟩, 30, [], 30⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5075720146 9663676416 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 4406623 (mod 8388608): B = 5076429778 (mod 9663676416), clock 30, endpoint 67838672 + 129140163 z. -/
def route818 : Chain :=
  ⟨⟨5076429778, 9663676416⟩, 30, [], 30⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5076429778 9663676416 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 4407033 (mod 8388608): B = 5076902098 (mod 9663676416), clock 30, endpoint 22614995 + 43046721 z. -/
def route819 : Chain :=
  ⟨⟨5076902098, 9663676416⟩, 30, [], 30⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5076902098 9663676416 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 4407061 (mod 8388608): B = 5076934354 (mod 9663676416), clock 30, endpoint 22615139 + 43046721 z. -/
def route820 : Chain :=
  ⟨⟨5076934354, 9663676416⟩, 30, [], 30⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5076934354 9663676416 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 4407155 (mod 8388608): B = 5077042642 (mod 9663676416), clock 30, endpoint 67846862 + 129140163 z. -/
def route821 : Chain :=
  ⟨⟨5077042642, 9663676416⟩, 30, [], 30⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5077042642 9663676416 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 4407616 (mod 8388608): B = 5077573714 (mod 9663676416), clock 30, endpoint 203561876 + 387420489 z. -/
def route822 : Chain :=
  ⟨⟨5077573714, 9663676416⟩, 30, [], 30⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5077573714 9663676416 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 4408072 (mod 8388608): B = 5078099026 (mod 9663676416), clock 30, endpoint 203582936 + 387420489 z. -/
def route823 : Chain :=
  ⟨⟨5078099026, 9663676416⟩, 30, [], 30⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5078099026 9663676416 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 4408536 (mod 8388608): B = 5078633554 (mod 9663676416), clock 30, endpoint 203604365 + 387420489 z. -/
def route824 : Chain :=
  ⟨⟨5078633554, 9663676416⟩, 30, [], 30⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5078633554 9663676416 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 4408692 (mod 8388608): B = 5078813266 (mod 9663676416), clock 30, endpoint 610834709 + 1162261467 z. -/
def route825 : Chain :=
  ⟨⟨5078813266, 9663676416⟩, 30, [], 30⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5078813266 9663676416 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 4409098 (mod 8388608): B = 5079280978 (mod 9663676416), clock 30, endpoint 203630321 + 387420489 z. -/
def route826 : Chain :=
  ⟨⟨5079280978, 9663676416⟩, 30, [], 30⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5079280978 9663676416 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 4409150 (mod 8388608): B = 5079340882 (mod 9663676416), clock 30, endpoint 203632724 + 387420489 z. -/
def route827 : Chain :=
  ⟨⟨5079340882, 9663676416⟩, 30, [], 30⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5079340882 9663676416 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 4409410 (mod 8388608): B = 5079640402 (mod 9663676416), clock 30, endpoint 203644730 + 387420489 z. -/
def route828 : Chain :=
  ⟨⟨5079640402, 9663676416⟩, 30, [], 30⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5079640402 9663676416 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 4409432 (mod 8388608): B = 5079665746 (mod 9663676416), clock 30, endpoint 610937237 + 1162261467 z. -/
def route829 : Chain :=
  ⟨⟨5079665746, 9663676416⟩, 30, [], 30⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5079665746 9663676416 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 4409782 (mod 8388608): B = 5080068946 (mod 9663676416), clock 30, endpoint 203661911 + 387420489 z. -/
def route830 : Chain :=
  ⟨⟨5080068946, 9663676416⟩, 30, [], 30⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5080068946 9663676416 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 4409802 (mod 8388608): B = 5080091986 (mod 9663676416), clock 30, endpoint 5498896511 + 10460353203 z. -/
def route831 : Chain :=
  ⟨⟨5080091986, 9663676416⟩, 30, [], 30⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5080091986 9663676416 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 4410789 (mod 8388608): B = 5081229010 (mod 9663676416), clock 30, endpoint 611125256 + 1162261467 z. -/
def route832 : Chain :=
  ⟨⟨5081229010, 9663676416⟩, 30, [], 30⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5081229010 9663676416 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 4411183 (mod 8388608): B = 5081682898 (mod 9663676416), clock 30, endpoint 67908872 + 129140163 z. -/
def route833 : Chain :=
  ⟨⟨5081682898, 9663676416⟩, 30, [], 30⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5081682898 9663676416 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 4411238 (mod 8388608): B = 5081746258 (mod 9663676416), clock 30, endpoint 611187464 + 1162261467 z. -/
def route834 : Chain :=
  ⟨⟨5081746258, 9663676416⟩, 30, [], 30⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5081746258 9663676416 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 4411462 (mod 8388608): B = 5082004306 (mod 9663676416), clock 30, endpoint 203739500 + 387420489 z. -/
def route835 : Chain :=
  ⟨⟨5082004306, 9663676416⟩, 30, [], 30⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5082004306 9663676416 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 4411879 (mod 8388608): B = 5082484690 (mod 9663676416), clock 30, endpoint 203758760 + 387420489 z. -/
def route836 : Chain :=
  ⟨⟨5082484690, 9663676416⟩, 30, [], 30⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5082484690 9663676416 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 4412264 (mod 8388608): B = 5082928210 (mod 9663676416), clock 30, endpoint 611329619 + 1162261467 z. -/
def route837 : Chain :=
  ⟨⟨5082928210, 9663676416⟩, 30, [], 30⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5082928210 9663676416 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 4413234 (mod 8388608): B = 5084045650 (mod 9663676416), clock 30, endpoint 611464013 + 1162261467 z. -/
def route838 : Chain :=
  ⟨⟨5084045650, 9663676416⟩, 30, [], 30⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5084045650 9663676416 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 4413498 (mod 8388608): B = 5084349778 (mod 9663676416), clock 30, endpoint 1834501772 + 3486784401 z. -/
def route839 : Chain :=
  ⟨⟨5084349778, 9663676416⟩, 30, [], 30⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5084349778 9663676416 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 4414791 (mod 8388608): B = 5085839314 (mod 9663676416), clock 30, endpoint 203893247 + 387420489 z. -/
def route840 : Chain :=
  ⟨⟨5085839314, 9663676416⟩, 30, [], 30⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5085839314 9663676416 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 4415019 (mod 8388608): B = 5086101970 (mod 9663676416), clock 30, endpoint 203903777 + 387420489 z. -/
def route841 : Chain :=
  ⟨⟨5086101970, 9663676416⟩, 30, [], 30⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5086101970 9663676416 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 4415274 (mod 8388608): B = 5086395730 (mod 9663676416), clock 30, endpoint 1835239979 + 3486784401 z. -/
def route842 : Chain :=
  ⟨⟨5086395730, 9663676416⟩, 30, [], 30⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5086395730 9663676416 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 4415335 (mod 8388608): B = 5086466002 (mod 9663676416), clock 30, endpoint 5505796010 + 10460353203 z. -/
def route843 : Chain :=
  ⟨⟨5086466002, 9663676416⟩, 30, [], 30⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5086466002 9663676416 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 4415861 (mod 8388608): B = 5087071954 (mod 9663676416), clock 30, endpoint 67980890 + 129140163 z. -/
def route844 : Chain :=
  ⟨⟨5087071954, 9663676416⟩, 30, [], 30⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5087071954 9663676416 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 4416019 (mod 8388608): B = 5087253970 (mod 9663676416), clock 30, endpoint 5506648940 + 10460353203 z. -/
def route845 : Chain :=
  ⟨⟨5087253970, 9663676416⟩, 30, [], 30⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5087253970 9663676416 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 4416351 (mod 8388608): B = 5087636434 (mod 9663676416), clock 30, endpoint 611895881 + 1162261467 z. -/
def route846 : Chain :=
  ⟨⟨5087636434, 9663676416⟩, 30, [], 30⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5087636434 9663676416 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 4416888 (mod 8388608): B = 5088255058 (mod 9663676416), clock 30, endpoint 203990096 + 387420489 z. -/
def route847 : Chain :=
  ⟨⟨5088255058, 9663676416⟩, 30, [], 30⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5088255058 9663676416 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 4416895 (mod 8388608): B = 5088263122 (mod 9663676416), clock 30, endpoint 203990420 + 387420489 z. -/
def route848 : Chain :=
  ⟨⟨5088263122, 9663676416⟩, 30, [], 30⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5088263122 9663676416 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 4417166 (mod 8388608): B = 5088575314 (mod 9663676416), clock 30, endpoint 612008804 + 1162261467 z. -/
def route849 : Chain :=
  ⟨⟨5088575314, 9663676416⟩, 30, [], 30⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5088575314 9663676416 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 4417410 (mod 8388608): B = 5088856402 (mod 9663676416), clock 30, endpoint 612042608 + 1162261467 z. -/
def route850 : Chain :=
  ⟨⟨5088856402, 9663676416⟩, 30, [], 30⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5088856402 9663676416 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 4417649 (mod 8388608): B = 5089131730 (mod 9663676416), clock 30, endpoint 204025241 + 387420489 z. -/
def route851 : Chain :=
  ⟨⟨5089131730, 9663676416⟩, 30, [], 30⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5089131730 9663676416 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 4417866 (mod 8388608): B = 5089381714 (mod 9663676416), clock 30, endpoint 612105788 + 1162261467 z. -/
def route852 : Chain :=
  ⟨⟨5089381714, 9663676416⟩, 30, [], 30⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5089381714 9663676416 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 4417881 (mod 8388608): B = 5089398994 (mod 9663676416), clock 30, endpoint 612107867 + 1162261467 z. -/
def route853 : Chain :=
  ⟨⟨5089398994, 9663676416⟩, 30, [], 30⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5089398994 9663676416 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 4417991 (mod 8388608): B = 5089525714 (mod 9663676416), clock 30, endpoint 204041036 + 387420489 z. -/
def route854 : Chain :=
  ⟨⟨5089525714, 9663676416⟩, 30, [], 30⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5089525714 9663676416 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 4418147 (mod 8388608): B = 5089705426 (mod 9663676416), clock 30, endpoint 612144722 + 1162261467 z. -/
def route855 : Chain :=
  ⟨⟨5089705426, 9663676416⟩, 30, [], 30⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5089705426 9663676416 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 4418360 (mod 8388608): B = 5089950802 (mod 9663676416), clock 30, endpoint 612174233 + 1162261467 z. -/
def route856 : Chain :=
  ⟨⟨5089950802, 9663676416⟩, 30, [], 30⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5089950802 9663676416 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 4418478 (mod 8388608): B = 5090086738 (mod 9663676416), clock 30, endpoint 1836571745 + 3486784401 z. -/
def route857 : Chain :=
  ⟨⟨5090086738, 9663676416⟩, 30, [], 30⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5090086738 9663676416 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 4418555 (mod 8388608): B = 5090175442 (mod 9663676416), clock 30, endpoint 68022362 + 129140163 z. -/
def route858 : Chain :=
  ⟨⟨5090175442, 9663676416⟩, 30, [], 30⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5090175442 9663676416 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 4418565 (mod 8388608): B = 5090186962 (mod 9663676416), clock 30, endpoint 612202637 + 1162261467 z. -/
def route859 : Chain :=
  ⟨⟨5090186962, 9663676416⟩, 30, [], 30⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5090186962 9663676416 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 4418605 (mod 8388608): B = 5090233042 (mod 9663676416), clock 30, endpoint 204069395 + 387420489 z. -/
def route860 : Chain :=
  ⟨⟨5090233042, 9663676416⟩, 30, [], 30⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5090233042 9663676416 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 4419207 (mod 8388608): B = 5090926546 (mod 9663676416), clock 30, endpoint 204097196 + 387420489 z. -/
def route861 : Chain :=
  ⟨⟨5090926546, 9663676416⟩, 30, [], 30⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5090926546 9663676416 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 4419305 (mod 8388608): B = 5091039442 (mod 9663676416), clock 30, endpoint 612305165 + 1162261467 z. -/
def route862 : Chain :=
  ⟨⟨5091039442, 9663676416⟩, 30, [], 30⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5091039442 9663676416 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 4419306 (mod 8388608): B = 5091040594 (mod 9663676416), clock 30, endpoint 204101768 + 387420489 z. -/
def route863 : Chain :=
  ⟨⟨5091040594, 9663676416⟩, 30, [], 30⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5091040594 9663676416 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 4420142 (mod 8388608): B = 5092003666 (mod 9663676416), clock 30, endpoint 204140378 + 387420489 z. -/
def route864 : Chain :=
  ⟨⟨5092003666, 9663676416⟩, 30, [], 30⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5092003666 9663676416 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 4420499 (mod 8388608): B = 5092414930 (mod 9663676416), clock 30, endpoint 204156866 + 387420489 z. -/
def route865 : Chain :=
  ⟨⟨5092414930, 9663676416⟩, 30, [], 30⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5092414930 9663676416 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 4420678 (mod 8388608): B = 5092621138 (mod 9663676416), clock 30, endpoint 612495398 + 1162261467 z. -/
def route866 : Chain :=
  ⟨⟨5092621138, 9663676416⟩, 30, [], 30⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5092621138 9663676416 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 4420835 (mod 8388608): B = 5092802002 (mod 9663676416), clock 30, endpoint 68057462 + 129140163 z. -/
def route867 : Chain :=
  ⟨⟨5092802002, 9663676416⟩, 30, [], 30⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5092802002 9663676416 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 4421035 (mod 8388608): B = 5093032402 (mod 9663676416), clock 30, endpoint 612544862 + 1162261467 z. -/
def route868 : Chain :=
  ⟨⟨5093032402, 9663676416⟩, 30, [], 30⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5093032402 9663676416 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 4421663 (mod 8388608): B = 5093755858 (mod 9663676416), clock 30, endpoint 612631871 + 1162261467 z. -/
def route869 : Chain :=
  ⟨⟨5093755858, 9663676416⟩, 30, [], 30⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5093755858 9663676416 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 4421897 (mod 8388608): B = 5094025426 (mod 9663676416), clock 30, endpoint 204221432 + 387420489 z. -/
def route870 : Chain :=
  ⟨⟨5094025426, 9663676416⟩, 30, [], 30⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5094025426 9663676416 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 4422249 (mod 8388608): B = 5094430930 (mod 9663676416), clock 30, endpoint 612713063 + 1162261467 z. -/
def route871 : Chain :=
  ⟨⟨5094430930, 9663676416⟩, 30, [], 30⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5094430930 9663676416 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 4423087 (mod 8388608): B = 5095396306 (mod 9663676416), clock 30, endpoint 612829172 + 1162261467 z. -/
def route872 : Chain :=
  ⟨⟨5095396306, 9663676416⟩, 30, [], 30⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5095396306 9663676416 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 4423089 (mod 8388608): B = 5095398610 (mod 9663676416), clock 30, endpoint 1838488340 + 3486784401 z. -/
def route873 : Chain :=
  ⟨⟨5095398610, 9663676416⟩, 30, [], 30⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5095398610 9663676416 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 4423600 (mod 8388608): B = 5095987282 (mod 9663676416), clock 30, endpoint 204300083 + 387420489 z. -/
def route874 : Chain :=
  ⟨⟨5095987282, 9663676416⟩, 30, [], 30⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5095987282 9663676416 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 4423783 (mod 8388608): B = 5096198098 (mod 9663676416), clock 30, endpoint 1838776808 + 3486784401 z. -/
def route875 : Chain :=
  ⟨⟨5096198098, 9663676416⟩, 30, [], 30⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5096198098 9663676416 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 4423850 (mod 8388608): B = 5096275282 (mod 9663676416), clock 30, endpoint 1838804654 + 3486784401 z. -/
def route876 : Chain :=
  ⟨⟨5096275282, 9663676416⟩, 30, [], 30⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5096275282 9663676416 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 4423982 (mod 8388608): B = 5096427346 (mod 9663676416), clock 30, endpoint 612953174 + 1162261467 z. -/
def route877 : Chain :=
  ⟨⟨5096427346, 9663676416⟩, 30, [], 30⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5096427346 9663676416 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 4424049 (mod 8388608): B = 5096504530 (mod 9663676416), clock 30, endpoint 1838887373 + 3486784401 z. -/
def route878 : Chain :=
  ⟨⟨5096504530, 9663676416⟩, 30, [], 30⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5096504530 9663676416 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 4424210 (mod 8388608): B = 5096690002 (mod 9663676416), clock 30, endpoint 612984764 + 1162261467 z. -/
def route879 : Chain :=
  ⟨⟨5096690002, 9663676416⟩, 30, [], 30⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5096690002 9663676416 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 4424291 (mod 8388608): B = 5096783314 (mod 9663676416), clock 30, endpoint 204331997 + 387420489 z. -/
def route880 : Chain :=
  ⟨⟨5096783314, 9663676416⟩, 30, [], 30⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5096783314 9663676416 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 4424621 (mod 8388608): B = 5097163474 (mod 9663676416), clock 30, endpoint 68115746 + 129140163 z. -/
def route881 : Chain :=
  ⟨⟨5097163474, 9663676416⟩, 30, [], 30⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5097163474 9663676416 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 4424756 (mod 8388608): B = 5097318994 (mod 9663676416), clock 30, endpoint 1839181241 + 3486784401 z. -/
def route882 : Chain :=
  ⟨⟨5097318994, 9663676416⟩, 30, [], 30⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5097318994 9663676416 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 4424790 (mod 8388608): B = 5097358162 (mod 9663676416), clock 30, endpoint 613065125 + 1162261467 z. -/
def route883 : Chain :=
  ⟨⟨5097358162, 9663676416⟩, 30, [], 30⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5097358162 9663676416 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 4424904 (mod 8388608): B = 5097489490 (mod 9663676416), clock 30, endpoint 613080920 + 1162261467 z. -/
def route884 : Chain :=
  ⟨⟨5097489490, 9663676416⟩, 30, [], 30⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5097489490 9663676416 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 4425014 (mod 8388608): B = 5097616210 (mod 9663676416), clock 30, endpoint 204365387 + 387420489 z. -/
def route885 : Chain :=
  ⟨⟨5097616210, 9663676416⟩, 30, [], 30⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5097616210 9663676416 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 4425039 (mod 8388608): B = 5097645010 (mod 9663676416), clock 30, endpoint 68122181 + 129140163 z. -/
def route886 : Chain :=
  ⟨⟨5097645010, 9663676416⟩, 30, [], 30⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5097645010 9663676416 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 4425108 (mod 8388608): B = 5097724498 (mod 9663676416), clock 30, endpoint 1839327551 + 3486784401 z. -/
def route887 : Chain :=
  ⟨⟨5097724498, 9663676416⟩, 30, [], 30⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5097724498 9663676416 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 4425112 (mod 8388608): B = 5097729106 (mod 9663676416), clock 30, endpoint 613109738 + 1162261467 z. -/
def route888 : Chain :=
  ⟨⟨5097729106, 9663676416⟩, 30, [], 30⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5097729106 9663676416 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 4425187 (mod 8388608): B = 5097815506 (mod 9663676416), clock 30, endpoint 22708154 + 43046721 z. -/
def route889 : Chain :=
  ⟨⟨5097815506, 9663676416⟩, 30, [], 30⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5097815506 9663676416 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 4425626 (mod 8388608): B = 5098321234 (mod 9663676416), clock 30, endpoint 1839542861 + 3486784401 z. -/
def route890 : Chain :=
  ⟨⟨5098321234, 9663676416⟩, 30, [], 30⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5098321234 9663676416 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 4425647 (mod 8388608): B = 5098345426 (mod 9663676416), clock 30, endpoint 68131541 + 129140163 z. -/
def route891 : Chain :=
  ⟨⟨5098345426, 9663676416⟩, 30, [], 30⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5098345426 9663676416 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 4425687 (mod 8388608): B = 5098391506 (mod 9663676416), clock 30, endpoint 613189406 + 1162261467 z. -/
def route892 : Chain :=
  ⟨⟨5098391506, 9663676416⟩, 30, [], 30⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5098391506 9663676416 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 4425720 (mod 8388608): B = 5098429522 (mod 9663676416), clock 30, endpoint 613193978 + 1162261467 z. -/
def route893 : Chain :=
  ⟨⟨5098429522, 9663676416⟩, 30, [], 30⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5098429522 9663676416 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 4425875 (mod 8388608): B = 5098608082 (mod 9663676416), clock 30, endpoint 68135051 + 129140163 z. -/
def route894 : Chain :=
  ⟨⟨5098608082, 9663676416⟩, 30, [], 30⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5098608082 9663676416 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 4426141 (mod 8388608): B = 5098914514 (mod 9663676416), clock 30, endpoint 68139146 + 129140163 z. -/
def route895 : Chain :=
  ⟨⟨5098914514, 9663676416⟩, 30, [], 30⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5098914514 9663676416 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 4426158 (mod 8388608): B = 5098934098 (mod 9663676416), clock 30, endpoint 613254665 + 1162261467 z. -/
def route896 : Chain :=
  ⟨⟨5098934098, 9663676416⟩, 30, [], 30⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5098934098 9663676416 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 4426310 (mod 8388608): B = 5099109202 (mod 9663676416), clock 30, endpoint 613275725 + 1162261467 z. -/
def route897 : Chain :=
  ⟨⟨5099109202, 9663676416⟩, 30, [], 30⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5099109202 9663676416 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 4426329 (mod 8388608): B = 5099131090 (mod 9663676416), clock 30, endpoint 1839835073 + 3486784401 z. -/
def route898 : Chain :=
  ⟨⟨5099131090, 9663676416⟩, 30, [], 30⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5099131090 9663676416 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 4427055 (mod 8388608): B = 5099967442 (mod 9663676416), clock 30, endpoint 613378946 + 1162261467 z. -/
def route899 : Chain :=
  ⟨⟨5099967442, 9663676416⟩, 30, [], 30⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5099967442 9663676416 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 4427347 (mod 8388608): B = 5100303826 (mod 9663676416), clock 30, endpoint 68157713 + 129140163 z. -/
def route900 : Chain :=
  ⟨⟨5100303826, 9663676416⟩, 30, [], 30⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5100303826 9663676416 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 4428096 (mod 8388608): B = 5101166674 (mod 9663676416), clock 30, endpoint 613523180 + 1162261467 z. -/
def route901 : Chain :=
  ⟨⟨5101166674, 9663676416⟩, 30, [], 30⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5101166674 9663676416 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 4428679 (mod 8388608): B = 5101838290 (mod 9663676416), clock 30, endpoint 613603955 + 1162261467 z. -/
def route902 : Chain :=
  ⟨⟨5101838290, 9663676416⟩, 30, [], 30⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5101838290 9663676416 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 4428778 (mod 8388608): B = 5101952338 (mod 9663676416), clock 30, endpoint 613617671 + 1162261467 z. -/
def route903 : Chain :=
  ⟨⟨5101952338, 9663676416⟩, 30, [], 30⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5101952338 9663676416 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 4428930 (mod 8388608): B = 5102127442 (mod 9663676416), clock 30, endpoint 613638731 + 1162261467 z. -/
def route904 : Chain :=
  ⟨⟨5102127442, 9663676416⟩, 30, [], 30⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5102127442 9663676416 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 4429122 (mod 8388608): B = 5102348626 (mod 9663676416), clock 30, endpoint 613665335 + 1162261467 z. -/
def route905 : Chain :=
  ⟨⟨5102348626, 9663676416⟩, 30, [], 30⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5102348626 9663676416 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 4429145 (mod 8388608): B = 5102375122 (mod 9663676416), clock 30, endpoint 613668521 + 1162261467 z. -/
def route906 : Chain :=
  ⟨⟨5102375122, 9663676416⟩, 30, [], 30⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5102375122 9663676416 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 4429272 (mod 8388608): B = 5102521426 (mod 9663676416), clock 30, endpoint 613686116 + 1162261467 z. -/
def route907 : Chain :=
  ⟨⟨5102521426, 9663676416⟩, 30, [], 30⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5102521426 9663676416 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 4429310 (mod 8388608): B = 5102565202 (mod 9663676416), clock 30, endpoint 613691381 + 1162261467 z. -/
def route908 : Chain :=
  ⟨⟨5102565202, 9663676416⟩, 30, [], 30⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5102565202 9663676416 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 4429482 (mod 8388608): B = 5102763346 (mod 9663676416), clock 30, endpoint 1841145635 + 3486784401 z. -/
def route909 : Chain :=
  ⟨⟨5102763346, 9663676416⟩, 30, [], 30⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5102763346 9663676416 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 4429620 (mod 8388608): B = 5102922322 (mod 9663676416), clock 30, endpoint 68192705 + 129140163 z. -/
def route910 : Chain :=
  ⟨⟨5102922322, 9663676416⟩, 30, [], 30⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5102922322 9663676416 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 4430086 (mod 8388608): B = 5103459154 (mod 9663676416), clock 30, endpoint 68199878 + 129140163 z. -/
def route911 : Chain :=
  ⟨⟨5103459154, 9663676416⟩, 30, [], 30⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5103459154 9663676416 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 4430200 (mod 8388608): B = 5103590482 (mod 9663676416), clock 30, endpoint 68201633 + 129140163 z. -/
def route912 : Chain :=
  ⟨⟨5103590482, 9663676416⟩, 30, [], 30⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5103590482 9663676416 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 4430212 (mod 8388608): B = 5103604306 (mod 9663676416), clock 30, endpoint 204605453 + 387420489 z. -/
def route913 : Chain :=
  ⟨⟨5103604306, 9663676416⟩, 30, [], 30⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5103604306 9663676416 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 4430489 (mod 8388608): B = 5103923410 (mod 9663676416), clock 30, endpoint 22735361 + 43046721 z. -/
def route914 : Chain :=
  ⟨⟨5103923410, 9663676416⟩, 30, [], 30⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5103923410 9663676416 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 4430673 (mod 8388608): B = 5104135378 (mod 9663676416), clock 30, endpoint 613880228 + 1162261467 z. -/
def route915 : Chain :=
  ⟨⟨5104135378, 9663676416⟩, 30, [], 30⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5104135378 9663676416 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 4430858 (mod 8388608): B = 5104348498 (mod 9663676416), clock 30, endpoint 613905860 + 1162261467 z. -/
def route916 : Chain :=
  ⟨⟨5104348498, 9663676416⟩, 30, [], 30⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5104348498 9663676416 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 4431062 (mod 8388608): B = 5104583506 (mod 9663676416), clock 30, endpoint 1841802374 + 3486784401 z. -/
def route917 : Chain :=
  ⟨⟨5104583506, 9663676416⟩, 30, [], 30⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5104583506 9663676416 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 4431193 (mod 8388608): B = 5104734418 (mod 9663676416), clock 30, endpoint 204650759 + 387420489 z. -/
def route918 : Chain :=
  ⟨⟨5104734418, 9663676416⟩, 30, [], 30⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5104734418 9663676416 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 4431307 (mod 8388608): B = 5104865746 (mod 9663676416), clock 30, endpoint 204656024 + 387420489 z. -/
def route919 : Chain :=
  ⟨⟨5104865746, 9663676416⟩, 30, [], 30⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5104865746 9663676416 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 4431504 (mod 8388608): B = 5105092690 (mod 9663676416), clock 30, endpoint 613995365 + 1162261467 z. -/
def route920 : Chain :=
  ⟨⟨5105092690, 9663676416⟩, 30, [], 30⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5105092690 9663676416 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 4432064 (mod 8388608): B = 5105737810 (mod 9663676416), clock 30, endpoint 614072954 + 1162261467 z. -/
def route921 : Chain :=
  ⟨⟨5105737810, 9663676416⟩, 30, [], 30⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5105737810 9663676416 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 4432105 (mod 8388608): B = 5105785042 (mod 9663676416), clock 30, endpoint 204692879 + 387420489 z. -/
def route922 : Chain :=
  ⟨⟨5105785042, 9663676416⟩, 30, [], 30⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5105785042 9663676416 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 4432333 (mod 8388608): B = 5106047698 (mod 9663676416), clock 30, endpoint 204703409 + 387420489 z. -/
def route923 : Chain :=
  ⟨⟨5106047698, 9663676416⟩, 30, [], 30⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5106047698 9663676416 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 4432677 (mod 8388608): B = 5106443986 (mod 9663676416), clock 30, endpoint 68239766 + 129140163 z. -/
def route924 : Chain :=
  ⟨⟨5106443986, 9663676416⟩, 30, [], 30⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5106443986 9663676416 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 4433247 (mod 8388608): B = 5107100626 (mod 9663676416), clock 30, endpoint 614236862 + 1162261467 z. -/
def route925 : Chain :=
  ⟨⟨5107100626, 9663676416⟩, 30, [], 30⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5107100626 9663676416 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 4433318 (mod 8388608): B = 5107182418 (mod 9663676416), clock 30, endpoint 614246699 + 1162261467 z. -/
def route926 : Chain :=
  ⟨⟨5107182418, 9663676416⟩, 30, [], 30⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5107182418 9663676416 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 4433359 (mod 8388608): B = 5107229650 (mod 9663676416), clock 30, endpoint 204750794 + 387420489 z. -/
def route927 : Chain :=
  ⟨⟨5107229650, 9663676416⟩, 30, [], 30⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5107229650 9663676416 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 4433443 (mod 8388608): B = 5107326418 (mod 9663676416), clock 30, endpoint 204754673 + 387420489 z. -/
def route928 : Chain :=
  ⟨⟨5107326418, 9663676416⟩, 30, [], 30⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5107326418 9663676416 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 4433447 (mod 8388608): B = 5107331026 (mod 9663676416), clock 30, endpoint 614264573 + 1162261467 z. -/
def route929 : Chain :=
  ⟨⟨5107331026, 9663676416⟩, 30, [], 30⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5107331026 9663676416 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 4433774 (mod 8388608): B = 5107707730 (mod 9663676416), clock 30, endpoint 614309879 + 1162261467 z. -/
def route930 : Chain :=
  ⟨⟨5107707730, 9663676416⟩, 30, [], 30⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5107707730 9663676416 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 4433967 (mod 8388608): B = 5107930066 (mod 9663676416), clock 30, endpoint 204778874 + 387420489 z. -/
def route931 : Chain :=
  ⟨⟨5107930066, 9663676416⟩, 30, [], 30⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5107930066 9663676416 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 4434030 (mod 8388608): B = 5108002642 (mod 9663676416), clock 30, endpoint 614345348 + 1162261467 z. -/
def route932 : Chain :=
  ⟨⟨5108002642, 9663676416⟩, 30, [], 30⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5108002642 9663676416 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 4434040 (mod 8388608): B = 5108014162 (mod 9663676416), clock 30, endpoint 614346734 + 1162261467 z. -/
def route933 : Chain :=
  ⟨⟨5108014162, 9663676416⟩, 30, [], 30⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5108014162 9663676416 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 4434051 (mod 8388608): B = 5108026834 (mod 9663676416), clock 30, endpoint 204782753 + 387420489 z. -/
def route934 : Chain :=
  ⟨⟨5108026834, 9663676416⟩, 30, [], 30⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5108026834 9663676416 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 4434230 (mod 8388608): B = 5108233042 (mod 9663676416), clock 30, endpoint 614373059 + 1162261467 z. -/
def route935 : Chain :=
  ⟨⟨5108233042, 9663676416⟩, 30, [], 30⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5108233042 9663676416 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 4434386 (mod 8388608): B = 5108412754 (mod 9663676416), clock 30, endpoint 1843184018 + 3486784401 z. -/
def route936 : Chain :=
  ⟨⟨5108412754, 9663676416⟩, 30, [], 30⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5108412754 9663676416 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 4434682 (mod 8388608): B = 5108753746 (mod 9663676416), clock 30, endpoint 204811895 + 387420489 z. -/
def route937 : Chain :=
  ⟨⟨5108753746, 9663676416⟩, 30, [], 30⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5108753746 9663676416 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 4434821 (mod 8388608): B = 5108913874 (mod 9663676416), clock 30, endpoint 22757591 + 43046721 z. -/
def route938 : Chain :=
  ⟨⟨5108913874, 9663676416⟩, 30, [], 30⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5108913874 9663676416 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 4434967 (mod 8388608): B = 5109082066 (mod 9663676416), clock 30, endpoint 614475173 + 1162261467 z. -/
def route939 : Chain :=
  ⟨⟨5109082066, 9663676416⟩, 30, [], 30⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5109082066 9663676416 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 4435102 (mod 8388608): B = 5109237586 (mod 9663676416), clock 30, endpoint 68277098 + 129140163 z. -/
def route940 : Chain :=
  ⟨⟨5109237586, 9663676416⟩, 30, [], 30⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5109237586 9663676416 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 4435127 (mod 8388608): B = 5109266386 (mod 9663676416), clock 30, endpoint 16591428173 + 31381059609 z. -/
def route941 : Chain :=
  ⟨⟨5109266386, 9663676416⟩, 30, [], 30⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5109266386 9663676416 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 4435138 (mod 8388608): B = 5109279058 (mod 9663676416), clock 30, endpoint 204832955 + 387420489 z. -/
def route942 : Chain :=
  ⟨⟨5109279058, 9663676416⟩, 30, [], 30⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5109279058 9663676416 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 4435335 (mod 8388608): B = 5109506002 (mod 9663676416), clock 30, endpoint 204842054 + 387420489 z. -/
def route943 : Chain :=
  ⟨⟨5109506002, 9663676416⟩, 30, [], 30⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5109506002 9663676416 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 4435594 (mod 8388608): B = 5109804370 (mod 9663676416), clock 30, endpoint 204854015 + 387420489 z. -/
def route944 : Chain :=
  ⟨⟨5109804370, 9663676416⟩, 30, [], 30⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5109804370 9663676416 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 4436430 (mod 8388608): B = 5110767442 (mod 9663676416), clock 30, endpoint 204892625 + 387420489 z. -/
def route945 : Chain :=
  ⟨⟨5110767442, 9663676416⟩, 30, [], 30⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5110767442 9663676416 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 4436575 (mod 8388608): B = 5110934482 (mod 9663676416), clock 30, endpoint 16596845021 + 31381059609 z. -/
def route946 : Chain :=
  ⟨⟨5110934482, 9663676416⟩, 30, [], 30⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5110934482 9663676416 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 4436974 (mod 8388608): B = 5111394130 (mod 9663676416), clock 30, endpoint 5532779216 + 10460353203 z. -/
def route947 : Chain :=
  ⟨⟨5111394130, 9663676416⟩, 30, [], 30⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5111394130 9663676416 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 4436995 (mod 8388608): B = 5111418322 (mod 9663676416), clock 30, endpoint 68306240 + 129140163 z. -/
def route948 : Chain :=
  ⟨⟨5111418322, 9663676416⟩, 30, [], 30⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5111418322 9663676416 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 4437050 (mod 8388608): B = 5111481682 (mod 9663676416), clock 30, endpoint 614763776 + 1162261467 z. -/
def route949 : Chain :=
  ⟨⟨5111481682, 9663676416⟩, 30, [], 30⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5111481682 9663676416 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 4438597 (mod 8388608): B = 5113263826 (mod 9663676416), clock 30, endpoint 22776968 + 43046721 z. -/
def route950 : Chain :=
  ⟨⟨5113263826, 9663676416⟩, 30, [], 30⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5113263826 9663676416 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 4438629 (mod 8388608): B = 5113300690 (mod 9663676416), clock 30, endpoint 68331395 + 129140163 z. -/
def route951 : Chain :=
  ⟨⟨5113300690, 9663676416⟩, 30, [], 30⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5113300690 9663676416 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 4438743 (mod 8388608): B = 5113432018 (mod 9663676416), clock 30, endpoint 68333150 + 129140163 z. -/
def route952 : Chain :=
  ⟨⟨5113432018, 9663676416⟩, 30, [], 30⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5113432018 9663676416 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 4438865 (mod 8388608): B = 5113572562 (mod 9663676416), clock 30, endpoint 1845045746 + 3486784401 z. -/
def route953 : Chain :=
  ⟨⟨5113572562, 9663676416⟩, 30, [], 30⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5113572562 9663676416 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 4438919 (mod 8388608): B = 5113634770 (mod 9663676416), clock 30, endpoint 615022733 + 1162261467 z. -/
def route954 : Chain :=
  ⟨⟨5113634770, 9663676416⟩, 30, [], 30⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5113634770 9663676416 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 4440749 (mod 8388608): B = 5115742930 (mod 9663676416), clock 30, endpoint 22788011 + 43046721 z. -/
def route955 : Chain :=
  ⟨⟨5115742930, 9663676416⟩, 30, [], 30⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5115742930 9663676416 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 4440846 (mod 8388608): B = 5115854674 (mod 9663676416), clock 30, endpoint 205096574 + 387420489 z. -/
def route956 : Chain :=
  ⟨⟨5115854674, 9663676416⟩, 30, [], 30⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5115854674 9663676416 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 4441036 (mod 8388608): B = 5116073554 (mod 9663676416), clock 30, endpoint 205105349 + 387420489 z. -/
def route957 : Chain :=
  ⟨⟨5116073554, 9663676416⟩, 30, [], 30⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5116073554 9663676416 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 4441074 (mod 8388608): B = 5116117330 (mod 9663676416), clock 30, endpoint 205107104 + 387420489 z. -/
def route958 : Chain :=
  ⟨⟨5116117330, 9663676416⟩, 30, [], 30⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5116117330 9663676416 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 4441188 (mod 8388608): B = 5116248658 (mod 9663676416), clock 30, endpoint 205112369 + 387420489 z. -/
def route959 : Chain :=
  ⟨⟨5116248658, 9663676416⟩, 30, [], 30⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5116248658 9663676416 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 4441365 (mod 8388608): B = 5116452562 (mod 9663676416), clock 30, endpoint 68373515 + 129140163 z. -/
def route960 : Chain :=
  ⟨⟨5116452562, 9663676416⟩, 30, [], 30⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5116452562 9663676416 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 4441479 (mod 8388608): B = 5116583890 (mod 9663676416), clock 30, endpoint 68375270 + 129140163 z. -/
def route961 : Chain :=
  ⟨⟨5116583890, 9663676416⟩, 30, [], 30⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5116583890 9663676416 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 4441491 (mod 8388608): B = 5116597714 (mod 9663676416), clock 30, endpoint 205126364 + 387420489 z. -/
def route962 : Chain :=
  ⟨⟨5116597714, 9663676416⟩, 30, [], 30⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5116597714 9663676416 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 4441591 (mod 8388608): B = 5116712914 (mod 9663676416), clock 30, endpoint 1846178831 + 3486784401 z. -/
def route963 : Chain :=
  ⟨⟨5116712914, 9663676416⟩, 30, [], 30⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5116712914 9663676416 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 4442024 (mod 8388608): B = 5117211730 (mod 9663676416), clock 30, endpoint 205150979 + 387420489 z. -/
def route964 : Chain :=
  ⟨⟨5117211730, 9663676416⟩, 30, [], 30⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5117211730 9663676416 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 4442130 (mod 8388608): B = 5117333842 (mod 9663676416), clock 30, endpoint 205155875 + 387420489 z. -/
def route965 : Chain :=
  ⟨⟨5117333842, 9663676416⟩, 30, [], 30⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5117333842 9663676416 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 4442535 (mod 8388608): B = 5117800402 (mod 9663676416), clock 30, endpoint 615523736 + 1162261467 z. -/
def route966 : Chain :=
  ⟨⟨5117800402, 9663676416⟩, 30, [], 30⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5117800402 9663676416 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 4442670 (mod 8388608): B = 5117955922 (mod 9663676416), clock 30, endpoint 205180814 + 387420489 z. -/
def route967 : Chain :=
  ⟨⟨5117955922, 9663676416⟩, 30, [], 30⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5117955922 9663676416 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 4443784 (mod 8388608): B = 5119239250 (mod 9663676416), clock 30, endpoint 615696788 + 1162261467 z. -/
def route968 : Chain :=
  ⟨⟨5119239250, 9663676416⟩, 30, [], 30⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5119239250 9663676416 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 4445132 (mod 8388608): B = 5120792146 (mod 9663676416), clock 30, endpoint 205294520 + 387420489 z. -/
def route969 : Chain :=
  ⟨⟨5120792146, 9663676416⟩, 30, [], 30⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5120792146 9663676416 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 4445142 (mod 8388608): B = 5120803666 (mod 9663676416), clock 30, endpoint 615884942 + 1162261467 z. -/
def route970 : Chain :=
  ⟨⟨5120803666, 9663676416⟩, 30, [], 30⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5120803666 9663676416 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 4446362 (mod 8388608): B = 5122209106 (mod 9663676416), clock 30, endpoint 1848161927 + 3486784401 z. -/
def route971 : Chain :=
  ⟨⟨5122209106, 9663676416⟩, 30, [], 30⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5122209106 9663676416 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 4446400 (mod 8388608): B = 5122252882 (mod 9663676416), clock 30, endpoint 1848177722 + 3486784401 z. -/
def route972 : Chain :=
  ⟨⟨5122252882, 9663676416⟩, 30, [], 30⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5122252882 9663676416 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 4447284 (mod 8388608): B = 5123271250 (mod 9663676416), clock 30, endpoint 1848545165 + 3486784401 z. -/
def route973 : Chain :=
  ⟨⟨5123271250, 9663676416⟩, 30, [], 30⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5123271250 9663676416 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 4447896 (mod 8388608): B = 5123976274 (mod 9663676416), clock 30, endpoint 616266515 + 1162261467 z. -/
def route974 : Chain :=
  ⟨⟨5123976274, 9663676416⟩, 30, [], 30⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5123976274 9663676416 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 4448198 (mod 8388608): B = 5124324178 (mod 9663676416), clock 30, endpoint 68478707 + 129140163 z. -/
def route975 : Chain :=
  ⟨⟨5124324178, 9663676416⟩, 30, [], 30⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5124324178 9663676416 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 4448747 (mod 8388608): B = 5124956626 (mod 9663676416), clock 30, endpoint 616384424 + 1162261467 z. -/
def route976 : Chain :=
  ⟨⟨5124956626, 9663676416⟩, 30, [], 30⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5124956626 9663676416 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 4449191 (mod 8388608): B = 5125468114 (mod 9663676416), clock 30, endpoint 205481981 + 387420489 z. -/
def route977 : Chain :=
  ⟨⟨5125468114, 9663676416⟩, 30, [], 30⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5125468114 9663676416 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 4449237 (mod 8388608): B = 5125521106 (mod 9663676416), clock 30, endpoint 205484105 + 387420489 z. -/
def route978 : Chain :=
  ⟨⟨5125521106, 9663676416⟩, 30, [], 30⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5125521106 9663676416 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 4449530 (mod 8388608): B = 5125858642 (mod 9663676416), clock 30, endpoint 616492910 + 1162261467 z. -/
def route979 : Chain :=
  ⟨⟨5125858642, 9663676416⟩, 30, [], 30⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5125858642 9663676416 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 4450105 (mod 8388608): B = 5126521042 (mod 9663676416), clock 30, endpoint 68508065 + 129140163 z. -/
def route980 : Chain :=
  ⟨⟨5126521042, 9663676416⟩, 30, [], 30⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5126521042 9663676416 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 4450219 (mod 8388608): B = 5126652370 (mod 9663676416), clock 30, endpoint 68509820 + 129140163 z. -/
def route981 : Chain :=
  ⟨⟨5126652370, 9663676416⟩, 30, [], 30⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5126652370 9663676416 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 4450567 (mod 8388608): B = 5127053266 (mod 9663676416), clock 30, endpoint 205545530 + 387420489 z. -/
def route982 : Chain :=
  ⟨⟨5127053266, 9663676416⟩, 30, [], 30⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5127053266 9663676416 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 4450629 (mod 8388608): B = 5127124690 (mod 9663676416), clock 30, endpoint 7612904 + 14348907 z. -/
def route983 : Chain :=
  ⟨⟨5127124690, 9663676416⟩, 30, [], 30⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5127124690 9663676416 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 4450871 (mod 8388608): B = 5127403474 (mod 9663676416), clock 30, endpoint 205559570 + 387420489 z. -/
def route984 : Chain :=
  ⟨⟨5127403474, 9663676416⟩, 30, [], 30⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5127403474 9663676416 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 4451008 (mod 8388608): B = 5127561298 (mod 9663676416), clock 30, endpoint 205565897 + 387420489 z. -/
def route985 : Chain :=
  ⟨⟨5127561298, 9663676416⟩, 30, [], 30⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5127561298 9663676416 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 4451126 (mod 8388608): B = 5127697234 (mod 9663676416), clock 30, endpoint 616714040 + 1162261467 z. -/
def route986 : Chain :=
  ⟨⟨5127697234, 9663676416⟩, 30, [], 30⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5127697234 9663676416 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 4451386 (mod 8388608): B = 5127996754 (mod 9663676416), clock 30, endpoint 1850250188 + 3486784401 z. -/
def route987 : Chain :=
  ⟨⟨5127996754, 9663676416⟩, 30, [], 30⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5127996754 9663676416 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 4451783 (mod 8388608): B = 5128454098 (mod 9663676416), clock 30, endpoint 205601690 + 387420489 z. -/
def route988 : Chain :=
  ⟨⟨5128454098, 9663676416⟩, 30, [], 30⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5128454098 9663676416 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 4451839 (mod 8388608): B = 5128518610 (mod 9663676416), clock 30, endpoint 68534759 + 129140163 z. -/
def route989 : Chain :=
  ⟨⟨5128518610, 9663676416⟩, 30, [], 30⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5128518610 9663676416 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 4452271 (mod 8388608): B = 5129016274 (mod 9663676416), clock 30, endpoint 68541410 + 129140163 z. -/
def route990 : Chain :=
  ⟨⟨5129016274, 9663676416⟩, 30, [], 30⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5129016274 9663676416 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 4452751 (mod 8388608): B = 5129569234 (mod 9663676416), clock 30, endpoint 68548799 + 129140163 z. -/
def route991 : Chain :=
  ⟨⟨5129569234, 9663676416⟩, 30, [], 30⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5129569234 9663676416 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 4452958 (mod 8388608): B = 5129807698 (mod 9663676416), clock 30, endpoint 5552710805 + 10460353203 z. -/
def route992 : Chain :=
  ⟨⟨5129807698, 9663676416⟩, 30, [], 30⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5129807698 9663676416 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 4453485 (mod 8388608): B = 5130414802 (mod 9663676416), clock 30, endpoint 205680296 + 387420489 z. -/
def route993 : Chain :=
  ⟨⟨5130414802, 9663676416⟩, 30, [], 30⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5130414802 9663676416 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 4453546 (mod 8388608): B = 5130485074 (mod 9663676416), clock 30, endpoint 1851148007 + 3486784401 z. -/
def route994 : Chain :=
  ⟨⟨5130485074, 9663676416⟩, 30, [], 30⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5130485074 9663676416 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 4453549 (mod 8388608): B = 5130488530 (mod 9663676416), clock 30, endpoint 68561084 + 129140163 z. -/
def route995 : Chain :=
  ⟨⟨5130488530, 9663676416⟩, 30, [], 30⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5130488530 9663676416 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 4453967 (mod 8388608): B = 5130970066 (mod 9663676416), clock 30, endpoint 68567519 + 129140163 z. -/
def route996 : Chain :=
  ⟨⟨5130970066, 9663676416⟩, 30, [], 30⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5130970066 9663676416 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 4454245 (mod 8388608): B = 5131290322 (mod 9663676416), clock 30, endpoint 205715396 + 387420489 z. -/
def route997 : Chain :=
  ⟨⟨5131290322, 9663676416⟩, 30, [], 30⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5131290322 9663676416 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 4454255 (mod 8388608): B = 5131301842 (mod 9663676416), clock 30, endpoint 617147570 + 1162261467 z. -/
def route998 : Chain :=
  ⟨⟨5131301842, 9663676416⟩, 30, [], 30⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5131301842 9663676416 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 4454402 (mod 8388608): B = 5131471186 (mod 9663676416), clock 30, endpoint 5554511435 + 10460353203 z. -/
def route999 : Chain :=
  ⟨⟨5131471186, 9663676416⟩, 30, [], 30⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5131471186 9663676416 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 4454575 (mod 8388608): B = 5131670482 (mod 9663676416), clock 30, endpoint 68576879 + 129140163 z. -/
def route1000 : Chain :=
  ⟨⟨5131670482, 9663676416⟩, 30, [], 30⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5131670482 9663676416 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 4454803 (mod 8388608): B = 5131933138 (mod 9663676416), clock 30, endpoint 68580389 + 129140163 z. -/
def route1001 : Chain :=
  ⟨⟨5131933138, 9663676416⟩, 30, [], 30⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5131933138 9663676416 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 4454869 (mod 8388608): B = 5132009170 (mod 9663676416), clock 30, endpoint 205744214 + 387420489 z. -/
def route1002 : Chain :=
  ⟨⟨5132009170, 9663676416⟩, 30, [], 30⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5132009170 9663676416 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 4454878 (mod 8388608): B = 5132019538 (mod 9663676416), clock 30, endpoint 22860515 + 43046721 z. -/
def route1003 : Chain :=
  ⟨⟨5132019538, 9663676416⟩, 30, [], 30⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5132019538 9663676416 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 4454922 (mod 8388608): B = 5132070226 (mod 9663676416), clock 30, endpoint 205746662 + 387420489 z. -/
def route1004 : Chain :=
  ⟨⟨5132070226, 9663676416⟩, 30, [], 30⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5132070226 9663676416 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 4455934 (mod 8388608): B = 5133236050 (mod 9663676416), clock 30, endpoint 617380199 + 1162261467 z. -/
def route1005 : Chain :=
  ⟨⟨5133236050, 9663676416⟩, 30, [], 30⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5133236050 9663676416 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 4455955 (mod 8388608): B = 5133260242 (mod 9663676416), clock 30, endpoint 205794371 + 387420489 z. -/
def route1006 : Chain :=
  ⟨⟨5133260242, 9663676416⟩, 30, [], 30⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5133260242 9663676416 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 4456089 (mod 8388608): B = 5133414610 (mod 9663676416), clock 30, endpoint 617401676 + 1162261467 z. -/
def route1007 : Chain :=
  ⟨⟨5133414610, 9663676416⟩, 30, [], 30⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5133414610 9663676416 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 4456411 (mod 8388608): B = 5133785554 (mod 9663676416), clock 30, endpoint 205815431 + 387420489 z. -/
def route1008 : Chain :=
  ⟨⟨5133785554, 9663676416⟩, 30, [], 30⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5133785554 9663676416 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 4456564 (mod 8388608): B = 5133961810 (mod 9663676416), clock 30, endpoint 205822496 + 387420489 z. -/
def route1009 : Chain :=
  ⟨⟨5133961810, 9663676416⟩, 30, [], 30⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5133961810 9663676416 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 4456710 (mod 8388608): B = 5134130002 (mod 9663676416), clock 30, endpoint 68609747 + 129140163 z. -/
def route1010 : Chain :=
  ⟨⟨5134130002, 9663676416⟩, 30, [], 30⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5134130002 9663676416 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 4456906 (mod 8388608): B = 5134355794 (mod 9663676416), clock 30, endpoint 205838291 + 387420489 z. -/
def route1011 : Chain :=
  ⟨⟨5134355794, 9663676416⟩, 30, [], 30⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5134355794 9663676416 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 4456917 (mod 8388608): B = 5134368466 (mod 9663676416), clock 30, endpoint 617516399 + 1162261467 z. -/
def route1012 : Chain :=
  ⟨⟨5134368466, 9663676416⟩, 30, [], 30⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5134368466 9663676416 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 4456998 (mod 8388608): B = 5134461778 (mod 9663676416), clock 30, endpoint 617527619 + 1162261467 z. -/
def route1013 : Chain :=
  ⟨⟨5134461778, 9663676416⟩, 30, [], 30⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5134461778 9663676416 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 4457202 (mod 8388608): B = 5134696786 (mod 9663676416), clock 30, endpoint 205851962 + 387420489 z. -/
def route1014 : Chain :=
  ⟨⟨5134696786, 9663676416⟩, 30, [], 30⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5134696786 9663676416 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 4457287 (mod 8388608): B = 5134794706 (mod 9663676416), clock 30, endpoint 68618630 + 129140163 z. -/
def route1015 : Chain :=
  ⟨⟨5134794706, 9663676416⟩, 30, [], 30⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5134794706 9663676416 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 4457362 (mod 8388608): B = 5134881106 (mod 9663676416), clock 30, endpoint 205859351 + 387420489 z. -/
def route1016 : Chain :=
  ⟨⟨5134881106, 9663676416⟩, 30, [], 30⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5134881106 9663676416 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 4457588 (mod 8388608): B = 5135141458 (mod 9663676416), clock 30, endpoint 1852828094 + 3486784401 z. -/
def route1017 : Chain :=
  ⟨⟨5135141458, 9663676416⟩, 30, [], 30⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5135141458 9663676416 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 4457848 (mod 8388608): B = 5135440978 (mod 9663676416), clock 30, endpoint 205881797 + 387420489 z. -/
def route1018 : Chain :=
  ⟨⟨5135440978, 9663676416⟩, 30, [], 30⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5135440978 9663676416 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 4457982 (mod 8388608): B = 5135595346 (mod 9663676416), clock 30, endpoint 5558975588 + 10460353203 z. -/
def route1019 : Chain :=
  ⟨⟨5135595346, 9663676416⟩, 30, [], 30⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5135595346 9663676416 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 4458035 (mod 8388608): B = 5135656402 (mod 9663676416), clock 30, endpoint 617671298 + 1162261467 z. -/
def route1020 : Chain :=
  ⟨⟨5135656402, 9663676416⟩, 30, [], 30⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5135656402 9663676416 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 4458291 (mod 8388608): B = 5135951314 (mod 9663676416), clock 30, endpoint 617706767 + 1162261467 z. -/
def route1021 : Chain :=
  ⟨⟨5135951314, 9663676416⟩, 30, [], 30⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5135951314 9663676416 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 4458372 (mod 8388608): B = 5136044626 (mod 9663676416), clock 30, endpoint 617717990 + 1162261467 z. -/
def route1022 : Chain :=
  ⟨⟨5136044626, 9663676416⟩, 30, [], 30⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5136044626 9663676416 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 4458669 (mod 8388608): B = 5136386770 (mod 9663676416), clock 30, endpoint 68639906 + 129140163 z. -/
def route1023 : Chain :=
  ⟨⟨5136386770, 9663676416⟩, 30, [], 30⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5136386770 9663676416 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 4458794 (mod 8388608): B = 5136530770 (mod 9663676416), clock 30, endpoint 1853329376 + 3486784401 z. -/
def route1024 : Chain :=
  ⟨⟨5136530770, 9663676416⟩, 30, [], 30⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5136530770 9663676416 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 4458920 (mod 8388608): B = 5136675922 (mod 9663676416), clock 30, endpoint 205931306 + 387420489 z. -/
def route1025 : Chain :=
  ⟨⟨5136675922, 9663676416⟩, 30, [], 30⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5136675922 9663676416 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 4459311 (mod 8388608): B = 5137126354 (mod 9663676416), clock 30, endpoint 617848094 + 1162261467 z. -/
def route1026 : Chain :=
  ⟨⟨5137126354, 9663676416⟩, 30, [], 30⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5137126354 9663676416 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 4459735 (mod 8388608): B = 5137614802 (mod 9663676416), clock 30, endpoint 617906837 + 1162261467 z. -/
def route1027 : Chain :=
  ⟨⟨5137614802, 9663676416⟩, 30, [], 30⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5137614802 9663676416 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 4459779 (mod 8388608): B = 5137665490 (mod 9663676416), clock 30, endpoint 205970978 + 387420489 z. -/
def route1028 : Chain :=
  ⟨⟨5137665490, 9663676416⟩, 30, [], 30⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5137665490 9663676416 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 4459902 (mod 8388608): B = 5137807186 (mod 9663676416), clock 30, endpoint 68658887 + 129140163 z. -/
def route1029 : Chain :=
  ⟨⟨5137807186, 9663676416⟩, 30, [], 30⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5137807186 9663676416 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 4460190 (mod 8388608): B = 5138138962 (mod 9663676416), clock 30, endpoint 16685186699 + 31381059609 z. -/
def route1030 : Chain :=
  ⟨⟨5138138962, 9663676416⟩, 30, [], 30⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5138138962 9663676416 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 4460623 (mod 8388608): B = 5138637778 (mod 9663676416), clock 30, endpoint 1854089615 + 3486784401 z. -/
def route1031 : Chain :=
  ⟨⟨5138637778, 9663676416⟩, 30, [], 30⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5138637778 9663676416 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 4460686 (mod 8388608): B = 5138710354 (mod 9663676416), clock 30, endpoint 68670956 + 129140163 z. -/
def route1032 : Chain :=
  ⟨⟨5138710354, 9663676416⟩, 30, [], 30⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5138710354 9663676416 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 4460746 (mod 8388608): B = 5138779474 (mod 9663676416), clock 30, endpoint 618046913 + 1162261467 z. -/
def route1033 : Chain :=
  ⟨⟨5138779474, 9663676416⟩, 30, [], 30⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5138779474 9663676416 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 4460914 (mod 8388608): B = 5138973010 (mod 9663676416), clock 30, endpoint 68674466 + 129140163 z. -/
def route1034 : Chain :=
  ⟨⟨5138973010, 9663676416⟩, 30, [], 30⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5138973010 9663676416 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 4461709 (mod 8388608): B = 5139888850 (mod 9663676416), clock 30, endpoint 206060114 + 387420489 z. -/
def route1035 : Chain :=
  ⟨⟨5139888850, 9663676416⟩, 30, [], 30⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5139888850 9663676416 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 4461734 (mod 8388608): B = 5139917650 (mod 9663676416), clock 30, endpoint 618183803 + 1162261467 z. -/
def route1036 : Chain :=
  ⟨⟨5139917650, 9663676416⟩, 30, [], 30⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5139917650 9663676416 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 4461876 (mod 8388608): B = 5140081234 (mod 9663676416), clock 30, endpoint 206067827 + 387420489 z. -/
def route1037 : Chain :=
  ⟨⟨5140081234, 9663676416⟩, 30, [], 30⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5140081234 9663676416 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 4462014 (mod 8388608): B = 5140240210 (mod 9663676416), clock 30, endpoint 1854667793 + 3486784401 z. -/
def route1038 : Chain :=
  ⟨⟨5140240210, 9663676416⟩, 30, [], 30⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5140240210 9663676416 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 4462218 (mod 8388608): B = 5140475218 (mod 9663676416), clock 30, endpoint 206083622 + 387420489 z. -/
def route1039 : Chain :=
  ⟨⟨5140475218, 9663676416⟩, 30, [], 30⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5140475218 9663676416 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 4462422 (mod 8388608): B = 5140710226 (mod 9663676416), clock 30, endpoint 1854837380 + 3486784401 z. -/
def route1040 : Chain :=
  ⟨⟨5140710226, 9663676416⟩, 30, [], 30⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5140710226 9663676416 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 4462826 (mod 8388608): B = 5141175634 (mod 9663676416), clock 30, endpoint 618335102 + 1162261467 z. -/
def route1041 : Chain :=
  ⟨⟨5141175634, 9663676416⟩, 30, [], 30⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5141175634 9663676416 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 4462933 (mod 8388608): B = 5141298898 (mod 9663676416), clock 30, endpoint 206116643 + 387420489 z. -/
def route1042 : Chain :=
  ⟨⟨5141298898, 9663676416⟩, 30, [], 30⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5141298898 9663676416 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 4463365 (mod 8388608): B = 5141796562 (mod 9663676416), clock 30, endpoint 206136596 + 387420489 z. -/
def route1043 : Chain :=
  ⟨⟨5141796562, 9663676416⟩, 30, [], 30⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5141796562 9663676416 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 4463528 (mod 8388608): B = 5141984338 (mod 9663676416), clock 30, endpoint 22904903 + 43046721 z. -/
def route1044 : Chain :=
  ⟨⟨5141984338, 9663676416⟩, 30, [], 30⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5141984338 9663676416 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 4463769 (mod 8388608): B = 5142261970 (mod 9663676416), clock 30, endpoint 206155253 + 387420489 z. -/
def route1045 : Chain :=
  ⟨⟨5142261970, 9663676416⟩, 30, [], 30⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5142261970 9663676416 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 4464081 (mod 8388608): B = 5142621394 (mod 9663676416), clock 30, endpoint 206169662 + 387420489 z. -/
def route1046 : Chain :=
  ⟨⟨5142621394, 9663676416⟩, 30, [], 30⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5142621394 9663676416 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 4464274 (mod 8388608): B = 5142843730 (mod 9663676416), clock 30, endpoint 1855607177 + 3486784401 z. -/
def route1047 : Chain :=
  ⟨⟨5142843730, 9663676416⟩, 30, [], 30⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5142843730 9663676416 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 4464705 (mod 8388608): B = 5143340242 (mod 9663676416), clock 30, endpoint 618595442 + 1162261467 z. -/
def route1048 : Chain :=
  ⟨⟨5143340242, 9663676416⟩, 30, [], 30⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5143340242 9663676416 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 4465161 (mod 8388608): B = 5143865554 (mod 9663676416), clock 30, endpoint 618658622 + 1162261467 z. -/
def route1049 : Chain :=
  ⟨⟨5143865554, 9663676416⟩, 30, [], 30⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5143865554 9663676416 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 4465251 (mod 8388608): B = 5143969234 (mod 9663676416), clock 30, endpoint 206223698 + 387420489 z. -/
def route1050 : Chain :=
  ⟨⟨5143969234, 9663676416⟩, 30, [], 30⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5143969234 9663676416 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 4465265 (mod 8388608): B = 5143985362 (mod 9663676416), clock 30, endpoint 618673031 + 1162261467 z. -/
def route1051 : Chain :=
  ⟨⟨5143985362, 9663676416⟩, 30, [], 30⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5143985362 9663676416 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 4465943 (mod 8388608): B = 5144766418 (mod 9663676416), clock 30, endpoint 206255657 + 387420489 z. -/
def route1052 : Chain :=
  ⟨⟨5144766418, 9663676416⟩, 30, [], 30⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5144766418 9663676416 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 4466011 (mod 8388608): B = 5144844754 (mod 9663676416), clock 30, endpoint 206258798 + 387420489 z. -/
def route1053 : Chain :=
  ⟨⟨5144844754, 9663676416⟩, 30, [], 30⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5144844754 9663676416 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 4466399 (mod 8388608): B = 5145291730 (mod 9663676416), clock 30, endpoint 206276717 + 387420489 z. -/
def route1054 : Chain :=
  ⟨⟨5145291730, 9663676416⟩, 30, [], 30⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5145291730 9663676416 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 4466693 (mod 8388608): B = 5145630418 (mod 9663676416), clock 30, endpoint 206290295 + 387420489 z. -/
def route1055 : Chain :=
  ⟨⟨5145630418, 9663676416⟩, 30, [], 30⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5145630418 9663676416 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 4466840 (mod 8388608): B = 5145799762 (mod 9663676416), clock 30, endpoint 206297084 + 387420489 z. -/
def route1056 : Chain :=
  ⟨⟨5145799762, 9663676416⟩, 30, [], 30⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5145799762 9663676416 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 4466885 (mod 8388608): B = 5145851602 (mod 9663676416), clock 30, endpoint 1856692469 + 3486784401 z. -/
def route1057 : Chain :=
  ⟨⟨5145851602, 9663676416⟩, 30, [], 30⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5145851602 9663676416 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 4466893 (mod 8388608): B = 5145860818 (mod 9663676416), clock 30, endpoint 206299532 + 387420489 z. -/
def route1058 : Chain :=
  ⟨⟨5145860818, 9663676416⟩, 30, [], 30⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5145860818 9663676416 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 4466996 (mod 8388608): B = 5145979474 (mod 9663676416), clock 30, endpoint 618912866 + 1162261467 z. -/
def route1059 : Chain :=
  ⟨⟨5145979474, 9663676416⟩, 30, [], 30⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5145979474 9663676416 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 4467038 (mod 8388608): B = 5146027858 (mod 9663676416), clock 30, endpoint 1856756054 + 3486784401 z. -/
def route1060 : Chain :=
  ⟨⟨5146027858, 9663676416⟩, 30, [], 30⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5146027858 9663676416 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 4467077 (mod 8388608): B = 5146072786 (mod 9663676416), clock 30, endpoint 68769344 + 129140163 z. -/
def route1061 : Chain :=
  ⟨⟨5146072786, 9663676416⟩, 30, [], 30⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5146072786 9663676416 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 4467283 (mod 8388608): B = 5146310098 (mod 9663676416), clock 30, endpoint 22924172 + 43046721 z. -/
def route1062 : Chain :=
  ⟨⟨5146310098, 9663676416⟩, 30, [], 30⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5146310098 9663676416 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 4467303 (mod 8388608): B = 5146333138 (mod 9663676416), clock 30, endpoint 206318468 + 387420489 z. -/
def route1063 : Chain :=
  ⟨⟨5146333138, 9663676416⟩, 30, [], 30⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5146333138 9663676416 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 4467440 (mod 8388608): B = 5146490962 (mod 9663676416), clock 30, endpoint 68774933 + 129140163 z. -/
def route1064 : Chain :=
  ⟨⟨5146490962, 9663676416⟩, 30, [], 30⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5146490962 9663676416 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 4468317 (mod 8388608): B = 5147501266 (mod 9663676416), clock 30, endpoint 68788433 + 129140163 z. -/
def route1065 : Chain :=
  ⟨⟨5147501266, 9663676416⟩, 30, [], 30⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5147501266 9663676416 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 4468331 (mod 8388608): B = 5147517394 (mod 9663676416), clock 30, endpoint 68788649 + 129140163 z. -/
def route1066 : Chain :=
  ⟨⟨5147517394, 9663676416⟩, 30, [], 30⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5147517394 9663676416 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 4468697 (mod 8388608): B = 5147939026 (mod 9663676416), clock 30, endpoint 68794283 + 129140163 z. -/
def route1067 : Chain :=
  ⟨⟨5147939026, 9663676416⟩, 30, [], 30⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5147939026 9663676416 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 4469279 (mod 8388608): B = 5148609490 (mod 9663676416), clock 30, endpoint 206409728 + 387420489 z. -/
def route1068 : Chain :=
  ⟨⟨5148609490, 9663676416⟩, 30, [], 30⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5148609490 9663676416 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 4469311 (mod 8388608): B = 5148646354 (mod 9663676416), clock 30, endpoint 619233614 + 1162261467 z. -/
def route1069 : Chain :=
  ⟨⟨5148646354, 9663676416⟩, 30, [], 30⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5148646354 9663676416 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 4469357 (mod 8388608): B = 5148699346 (mod 9663676416), clock 30, endpoint 68804444 + 129140163 z. -/
def route1070 : Chain :=
  ⟨⟨5148699346, 9663676416⟩, 30, [], 30⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5148699346 9663676416 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 4469615 (mod 8388608): B = 5148996562 (mod 9663676416), clock 30, endpoint 619275734 + 1162261467 z. -/
def route1071 : Chain :=
  ⟨⟨5148996562, 9663676416⟩, 30, [], 30⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5148996562 9663676416 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 4469745 (mod 8388608): B = 5149146322 (mod 9663676416), clock 30, endpoint 619293746 + 1162261467 z. -/
def route1072 : Chain :=
  ⟨⟨5149146322, 9663676416⟩, 30, [], 30⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5149146322 9663676416 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 4470179 (mod 8388608): B = 5149646290 (mod 9663676416), clock 30, endpoint 68817098 + 129140163 z. -/
def route1073 : Chain :=
  ⟨⟨5149646290, 9663676416⟩, 30, [], 30⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5149646290 9663676416 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 4470407 (mod 8388608): B = 5149908946 (mod 9663676416), clock 30, endpoint 68820608 + 129140163 z. -/
def route1074 : Chain :=
  ⟨⟨5149908946, 9663676416⟩, 30, [], 30⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5149908946 9663676416 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 4470714 (mod 8388608): B = 5150262610 (mod 9663676416), clock 30, endpoint 1858284008 + 3486784401 z. -/
def route1075 : Chain :=
  ⟨⟨5150262610, 9663676416⟩, 30, [], 30⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5150262610 9663676416 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 4471013 (mod 8388608): B = 5150607058 (mod 9663676416), clock 30, endpoint 1858408292 + 3486784401 z. -/
def route1076 : Chain :=
  ⟨⟨5150607058, 9663676416⟩, 30, [], 30⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5150607058 9663676416 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 4471155 (mod 8388608): B = 5150770642 (mod 9663676416), clock 30, endpoint 1858467314 + 3486784401 z. -/
def route1077 : Chain :=
  ⟨⟨5150770642, 9663676416⟩, 30, [], 30⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5150770642 9663676416 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 4471378 (mod 8388608): B = 5151027538 (mod 9663676416), clock 30, endpoint 1858560005 + 3486784401 z. -/
def route1078 : Chain :=
  ⟨⟨5151027538, 9663676416⟩, 30, [], 30⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5151027538 9663676416 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 4471385 (mod 8388608): B = 5151035602 (mod 9663676416), clock 30, endpoint 206506991 + 387420489 z. -/
def route1079 : Chain :=
  ⟨⟨5151035602, 9663676416⟩, 30, [], 30⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5151035602 9663676416 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 4471438 (mod 8388608): B = 5151096658 (mod 9663676416), clock 30, endpoint 206509439 + 387420489 z. -/
def route1080 : Chain :=
  ⟨⟨5151096658, 9663676416⟩, 30, [], 30⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5151096658 9663676416 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 4472852 (mod 8388608): B = 5152725586 (mod 9663676416), clock 30, endpoint 206574743 + 387420489 z. -/
def route1081 : Chain :=
  ⟨⟨5152725586, 9663676416⟩, 30, [], 30⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5152725586 9663676416 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 4473026 (mod 8388608): B = 5152926034 (mod 9663676416), clock 30, endpoint 619748336 + 1162261467 z. -/
def route1082 : Chain :=
  ⟨⟨5152926034, 9663676416⟩, 30, [], 30⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5152926034 9663676416 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 4473122 (mod 8388608): B = 5153036626 (mod 9663676416), clock 30, endpoint 619761638 + 1162261467 z. -/
def route1083 : Chain :=
  ⟨⟨5153036626, 9663676416⟩, 30, [], 30⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5153036626 9663676416 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 4473346 (mod 8388608): B = 5153294674 (mod 9663676416), clock 30, endpoint 206597558 + 387420489 z. -/
def route1084 : Chain :=
  ⟨⟨5153294674, 9663676416⟩, 30, [], 30⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5153294674 9663676416 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 4473682 (mod 8388608): B = 5153681746 (mod 9663676416), clock 30, endpoint 68871026 + 129140163 z. -/
def route1085 : Chain :=
  ⟨⟨5153681746, 9663676416⟩, 30, [], 30⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5153681746 9663676416 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 4473688 (mod 8388608): B = 5153688658 (mod 9663676416), clock 30, endpoint 206613353 + 387420489 z. -/
def route1086 : Chain :=
  ⟨⟨5153688658, 9663676416⟩, 30, [], 30⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5153688658 9663676416 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 4473814 (mod 8388608): B = 5153833810 (mod 9663676416), clock 30, endpoint 5578717637 + 10460353203 z. -/
def route1087 : Chain :=
  ⟨⟨5153833810, 9663676416⟩, 30, [], 30⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5153833810 9663676416 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 4474182 (mod 8388608): B = 5154257746 (mod 9663676416), clock 30, endpoint 206636168 + 387420489 z. -/
def route1088 : Chain :=
  ⟨⟨5154257746, 9663676416⟩, 30, [], 30⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5154257746 9663676416 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 4474686 (mod 8388608): B = 5154838354 (mod 9663676416), clock 30, endpoint 22962161 + 43046721 z. -/
def route1089 : Chain :=
  ⟨⟨5154838354, 9663676416⟩, 30, [], 30⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5154838354 9663676416 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 4474737 (mod 8388608): B = 5154897106 (mod 9663676416), clock 30, endpoint 206661800 + 387420489 z. -/
def route1090 : Chain :=
  ⟨⟨5154897106, 9663676416⟩, 30, [], 30⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5154897106 9663676416 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 4474751 (mod 8388608): B = 5154913234 (mod 9663676416), clock 30, endpoint 206662448 + 387420489 z. -/
def route1091 : Chain :=
  ⟨⟨5154913234, 9663676416⟩, 30, [], 30⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5154913234 9663676416 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 4475309 (mod 8388608): B = 5155556050 (mod 9663676416), clock 30, endpoint 68896073 + 129140163 z. -/
def route1092 : Chain :=
  ⟨⟨5155556050, 9663676416⟩, 30, [], 30⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5155556050 9663676416 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 4475310 (mod 8388608): B = 5155557202 (mod 9663676416), clock 30, endpoint 1860194369 + 3486784401 z. -/
def route1093 : Chain :=
  ⟨⟨5155557202, 9663676416⟩, 30, [], 30⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5155557202 9663676416 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 4475923 (mod 8388608): B = 5156263378 (mod 9663676416), clock 30, endpoint 1860449168 + 3486784401 z. -/
def route1094 : Chain :=
  ⟨⟨5156263378, 9663676416⟩, 30, [], 30⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5156263378 9663676416 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 4476782 (mod 8388608): B = 5157252946 (mod 9663676416), clock 30, endpoint 16747255946 + 31381059609 z. -/
def route1095 : Chain :=
  ⟨⟨5157252946, 9663676416⟩, 30, [], 30⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5157252946 9663676416 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 4477074 (mod 8388608): B = 5157589330 (mod 9663676416), clock 30, endpoint 620309198 + 1162261467 z. -/
def route1096 : Chain :=
  ⟨⟨5157589330, 9663676416⟩, 30, [], 30⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5157589330 9663676416 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 4477314 (mod 8388608): B = 5157865810 (mod 9663676416), clock 30, endpoint 1861027346 + 3486784401 z. -/
def route1097 : Chain :=
  ⟨⟨5157865810, 9663676416⟩, 30, [], 30⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5157865810 9663676416 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 4477998 (mod 8388608): B = 5158653778 (mod 9663676416), clock 30, endpoint 1861311656 + 3486784401 z. -/
def route1098 : Chain :=
  ⟨⟨5158653778, 9663676416⟩, 30, [], 30⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5158653778 9663676416 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 4478720 (mod 8388608): B = 5159485522 (mod 9663676416), clock 30, endpoint 1861611761 + 3486784401 z. -/
def route1099 : Chain :=
  ⟨⟨5159485522, 9663676416⟩, 30, [], 30⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5159485522 9663676416 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 4478886 (mod 8388608): B = 5159676754 (mod 9663676416), clock 30, endpoint 620560253 + 1162261467 z. -/
def route1100 : Chain :=
  ⟨⟨5159676754, 9663676416⟩, 30, [], 30⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5159676754 9663676416 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 4478906 (mod 8388608): B = 5159699794 (mod 9663676416), clock 30, endpoint 1861689071 + 3486784401 z. -/
def route1101 : Chain :=
  ⟨⟨5159699794, 9663676416⟩, 30, [], 30⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5159699794 9663676416 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 4478955 (mod 8388608): B = 5159756242 (mod 9663676416), clock 30, endpoint 206856605 + 387420489 z. -/
def route1102 : Chain :=
  ⟨⟨5159756242, 9663676416⟩, 30, [], 30⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5159756242 9663676416 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 4479253 (mod 8388608): B = 5160099538 (mod 9663676416), clock 30, endpoint 620611103 + 1162261467 z. -/
def route1103 : Chain :=
  ⟨⟨5160099538, 9663676416⟩, 30, [], 30⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5160099538 9663676416 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 4479518 (mod 8388608): B = 5160404818 (mod 9663676416), clock 30, endpoint 1861943456 + 3486784401 z. -/
def route1104 : Chain :=
  ⟨⟨5160404818, 9663676416⟩, 30, [], 30⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5160404818 9663676416 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 4479814 (mod 8388608): B = 5160745810 (mod 9663676416), clock 30, endpoint 206896277 + 387420489 z. -/
def route1105 : Chain :=
  ⟨⟨5160745810, 9663676416⟩, 30, [], 30⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5160745810 9663676416 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 4479829 (mod 8388608): B = 5160763090 (mod 9663676416), clock 30, endpoint 206896970 + 387420489 z. -/
def route1106 : Chain :=
  ⟨⟨5160763090, 9663676416⟩, 30, [], 30⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5160763090 9663676416 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 4480043 (mod 8388608): B = 5161009618 (mod 9663676416), clock 30, endpoint 620720558 + 1162261467 z. -/
def route1107 : Chain :=
  ⟨⟨5161009618, 9663676416⟩, 30, [], 30⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5161009618 9663676416 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 4480575 (mod 8388608): B = 5161622482 (mod 9663676416), clock 30, endpoint 620794268 + 1162261467 z. -/
def route1108 : Chain :=
  ⟨⟨5161622482, 9663676416⟩, 30, [], 30⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5161622482 9663676416 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 4480855 (mod 8388608): B = 5161945042 (mod 9663676416), clock 30, endpoint 206944355 + 387420489 z. -/
def route1109 : Chain :=
  ⟨⟨5161945042, 9663676416⟩, 30, [], 30⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5161945042 9663676416 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 4480939 (mod 8388608): B = 5162041810 (mod 9663676416), clock 30, endpoint 206948234 + 387420489 z. -/
def route1110 : Chain :=
  ⟨⟨5162041810, 9663676416⟩, 30, [], 30⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5162041810 9663676416 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 4480977 (mod 8388608): B = 5162085586 (mod 9663676416), clock 30, endpoint 206949989 + 387420489 z. -/
def route1111 : Chain :=
  ⟨⟨5162085586, 9663676416⟩, 30, [], 30⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5162085586 9663676416 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 4481042 (mod 8388608): B = 5162160466 (mod 9663676416), clock 30, endpoint 620858972 + 1162261467 z. -/
def route1112 : Chain :=
  ⟨⟨5162160466, 9663676416⟩, 30, [], 30⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5162160466 9663676416 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 4481422 (mod 8388608): B = 5162598226 (mod 9663676416), clock 30, endpoint 620911622 + 1162261467 z. -/
def route1113 : Chain :=
  ⟨⟨5162598226, 9663676416⟩, 30, [], 30⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5162598226 9663676416 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 4481688 (mod 8388608): B = 5162904658 (mod 9663676416), clock 30, endpoint 620948477 + 1162261467 z. -/
def route1114 : Chain :=
  ⟨⟨5162904658, 9663676416⟩, 30, [], 30⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5162904658 9663676416 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 4482007 (mod 8388608): B = 5163272146 (mod 9663676416), clock 30, endpoint 620992676 + 1162261467 z. -/
def route1115 : Chain :=
  ⟨⟨5163272146, 9663676416⟩, 30, [], 30⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5163272146 9663676416 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 4482155 (mod 8388608): B = 5163442642 (mod 9663676416), clock 30, endpoint 207004394 + 387420489 z. -/
def route1116 : Chain :=
  ⟨⟨5163442642, 9663676416⟩, 30, [], 30⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5163442642 9663676416 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 4482223 (mod 8388608): B = 5163520978 (mod 9663676416), clock 30, endpoint 207007535 + 387420489 z. -/
def route1117 : Chain :=
  ⟨⟨5163520978, 9663676416⟩, 30, [], 30⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5163520978 9663676416 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 4482431 (mod 8388608): B = 5163760594 (mod 9663676416), clock 30, endpoint 23001905 + 43046721 z. -/
def route1118 : Chain :=
  ⟨⟨5163760594, 9663676416⟩, 30, [], 30⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5163760594 9663676416 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 4482501 (mod 8388608): B = 5163841234 (mod 9663676416), clock 30, endpoint 621061121 + 1162261467 z. -/
def route1119 : Chain :=
  ⟨⟨5163841234, 9663676416⟩, 30, [], 30⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5163841234 9663676416 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 4482598 (mod 8388608): B = 5163952978 (mod 9663676416), clock 30, endpoint 69008285 + 129140163 z. -/
def route1120 : Chain :=
  ⟨⟨5163952978, 9663676416⟩, 30, [], 30⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5163952978 9663676416 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 4482991 (mod 8388608): B = 5164405714 (mod 9663676416), clock 30, endpoint 207043004 + 387420489 z. -/
def route1121 : Chain :=
  ⟨⟨5164405714, 9663676416⟩, 30, [], 30⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5164405714 9663676416 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 4483122 (mod 8388608): B = 5164556626 (mod 9663676416), clock 30, endpoint 621147161 + 1162261467 z. -/
def route1122 : Chain :=
  ⟨⟨5164556626, 9663676416⟩, 30, [], 30⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5164556626 9663676416 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 4483796 (mod 8388608): B = 5165333074 (mod 9663676416), clock 30, endpoint 621240545 + 1162261467 z. -/
def route1123 : Chain :=
  ⟨⟨5165333074, 9663676416⟩, 30, [], 30⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5165333074 9663676416 :=
  path (face J) hinv route1123 (by decide +kernel)

/-- n = 4483966 (mod 8388608): B = 5165528914 (mod 9663676416), clock 30, endpoint 69029345 + 129140163 z. -/
def route1124 : Chain :=
  ⟨⟨5165528914, 9663676416⟩, 30, [], 30⟩

theorem line1124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5165528914 9663676416 :=
  path (face J) hinv route1124 (by decide +kernel)

/-- n = 4484675 (mod 8388608): B = 5166345682 (mod 9663676416), clock 30, endpoint 621362333 + 1162261467 z. -/
def route1125 : Chain :=
  ⟨⟨5166345682, 9663676416⟩, 30, [], 30⟩

theorem line1125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5166345682 9663676416 :=
  path (face J) hinv route1125 (by decide +kernel)

/-- n = 4484703 (mod 8388608): B = 5166377938 (mod 9663676416), clock 30, endpoint 621366212 + 1162261467 z. -/
def route1126 : Chain :=
  ⟨⟨5166377938, 9663676416⟩, 30, [], 30⟩

theorem line1126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5166377938 9663676416 :=
  path (face J) hinv route1126 (by decide +kernel)

/-- n = 4484888 (mod 8388608): B = 5166591058 (mod 9663676416), clock 30, endpoint 621391844 + 1162261467 z. -/
def route1127 : Chain :=
  ⟨⟨5166591058, 9663676416⟩, 30, [], 30⟩

theorem line1127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5166591058 9663676416 :=
  path (face J) hinv route1127 (by decide +kernel)

/-- n = 4484947 (mod 8388608): B = 5166659026 (mod 9663676416), clock 30, endpoint 69044447 + 129140163 z. -/
def route1128 : Chain :=
  ⟨⟨5166659026, 9663676416⟩, 30, [], 30⟩

theorem line1128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5166659026 9663676416 :=
  path (face J) hinv route1128 (by decide +kernel)

/-- n = 4485011 (mod 8388608): B = 5166732754 (mod 9663676416), clock 30, endpoint 207136298 + 387420489 z. -/
def route1129 : Chain :=
  ⟨⟨5166732754, 9663676416⟩, 30, [], 30⟩

theorem line1129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5166732754 9663676416 :=
  path (face J) hinv route1129 (by decide +kernel)

/-- n = 4485105 (mod 8388608): B = 5166841042 (mod 9663676416), clock 30, endpoint 621421910 + 1162261467 z. -/
def route1130 : Chain :=
  ⟨⟨5166841042, 9663676416⟩, 30, [], 30⟩

theorem line1130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5166841042 9663676416 :=
  path (face J) hinv route1130 (by decide +kernel)

/-- n = 4485203 (mod 8388608): B = 5166953938 (mod 9663676416), clock 30, endpoint 69048389 + 129140163 z. -/
def route1131 : Chain :=
  ⟨⟨5166953938, 9663676416⟩, 30, [], 30⟩

theorem line1131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5166953938 9663676416 :=
  path (face J) hinv route1131 (by decide +kernel)

/-- n = 4485235 (mod 8388608): B = 5166990802 (mod 9663676416), clock 30, endpoint 621439922 + 1162261467 z. -/
def route1132 : Chain :=
  ⟨⟨5166990802, 9663676416⟩, 30, [], 30⟩

theorem line1132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5166990802 9663676416 :=
  path (face J) hinv route1132 (by decide +kernel)

/-- n = 4485395 (mod 8388608): B = 5167175122 (mod 9663676416), clock 30, endpoint 23017115 + 43046721 z. -/
def route1133 : Chain :=
  ⟨⟨5167175122, 9663676416⟩, 30, [], 30⟩

theorem line1133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5167175122 9663676416 :=
  path (face J) hinv route1133 (by decide +kernel)

/-- n = 4485441 (mod 8388608): B = 5167228114 (mod 9663676416), clock 30, endpoint 69052052 + 129140163 z. -/
def route1134 : Chain :=
  ⟨⟨5167228114, 9663676416⟩, 30, [], 30⟩

theorem line1134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5167228114 9663676416 :=
  path (face J) hinv route1134 (by decide +kernel)

/-- n = 4485731 (mod 8388608): B = 5167562194 (mod 9663676416), clock 30, endpoint 621508646 + 1162261467 z. -/
def route1135 : Chain :=
  ⟨⟨5167562194, 9663676416⟩, 30, [], 30⟩

theorem line1135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5167562194 9663676416 :=
  path (face J) hinv route1135 (by decide +kernel)

/-- n = 4485783 (mod 8388608): B = 5167622098 (mod 9663676416), clock 30, endpoint 69057317 + 129140163 z. -/
def route1136 : Chain :=
  ⟨⟨5167622098, 9663676416⟩, 30, [], 30⟩

theorem line1136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5167622098 9663676416 :=
  path (face J) hinv route1136 (by decide +kernel)

/-- n = 4485879 (mod 8388608): B = 5167732690 (mod 9663676416), clock 30, endpoint 23019599 + 43046721 z. -/
def route1137 : Chain :=
  ⟨⟨5167732690, 9663676416⟩, 30, [], 30⟩

theorem line1137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5167732690 9663676416 :=
  path (face J) hinv route1137 (by decide +kernel)

/-- n = 4487210 (mod 8388608): B = 5169266002 (mod 9663676416), clock 30, endpoint 1865140688 + 3486784401 z. -/
def route1138 : Chain :=
  ⟨⟨5169266002, 9663676416⟩, 30, [], 30⟩

theorem line1138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5169266002 9663676416 :=
  path (face J) hinv route1138 (by decide +kernel)

/-- n = 4487341 (mod 8388608): B = 5169416914 (mod 9663676416), clock 30, endpoint 69081302 + 129140163 z. -/
def route1139 : Chain :=
  ⟨⟨5169416914, 9663676416⟩, 30, [], 30⟩

theorem line1139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5169416914 9663676416 :=
  path (face J) hinv route1139 (by decide +kernel)

/-- n = 4487370 (mod 8388608): B = 5169450322 (mod 9663676416), clock 30, endpoint 621735731 + 1162261467 z. -/
def route1140 : Chain :=
  ⟨⟨5169450322, 9663676416⟩, 30, [], 30⟩

theorem line1140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5169450322 9663676416 :=
  path (face J) hinv route1140 (by decide +kernel)

/-- n = 4487417 (mod 8388608): B = 5169504466 (mod 9663676416), clock 30, endpoint 69082472 + 129140163 z. -/
def route1141 : Chain :=
  ⟨⟨5169504466, 9663676416⟩, 30, [], 30⟩

theorem line1141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5169504466 9663676416 :=
  path (face J) hinv route1141 (by decide +kernel)

/-- n = 4487574 (mod 8388608): B = 5169685330 (mod 9663676416), clock 30, endpoint 207254666 + 387420489 z. -/
def route1142 : Chain :=
  ⟨⟨5169685330, 9663676416⟩, 30, [], 30⟩

theorem line1142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5169685330 9663676416 :=
  path (face J) hinv route1142 (by decide +kernel)

/-- n = 4487619 (mod 8388608): B = 5169737170 (mod 9663676416), clock 30, endpoint 207256745 + 387420489 z. -/
def route1143 : Chain :=
  ⟨⟨5169737170, 9663676416⟩, 30, [], 30⟩

theorem line1143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5169737170 9663676416 :=
  path (face J) hinv route1143 (by decide +kernel)

/-- n = 4487931 (mod 8388608): B = 5170096594 (mod 9663676416), clock 30, endpoint 23030129 + 43046721 z. -/
def route1144 : Chain :=
  ⟨⟨5170096594, 9663676416⟩, 30, [], 30⟩

theorem line1144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5170096594 9663676416 :=
  path (face J) hinv route1144 (by decide +kernel)

/-- n = 4488258 (mod 8388608): B = 5170473298 (mod 9663676416), clock 30, endpoint 207286256 + 387420489 z. -/
def route1145 : Chain :=
  ⟨⟨5170473298, 9663676416⟩, 30, [], 30⟩

theorem line1145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5170473298 9663676416 :=
  path (face J) hinv route1145 (by decide +kernel)

/-- n = 4488645 (mod 8388608): B = 5170919122 (mod 9663676416), clock 30, endpoint 207304130 + 387420489 z. -/
def route1146 : Chain :=
  ⟨⟨5170919122, 9663676416⟩, 30, [], 30⟩

theorem line1146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5170919122 9663676416 :=
  path (face J) hinv route1146 (by decide +kernel)

/-- n = 4488663 (mod 8388608): B = 5170939858 (mod 9663676416), clock 30, endpoint 5597233913 + 10460353203 z. -/
def route1147 : Chain :=
  ⟨⟨5170939858, 9663676416⟩, 30, [], 30⟩

theorem line1147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5170939858 9663676416 :=
  path (face J) hinv route1147 (by decide +kernel)

/-- n = 4488782 (mod 8388608): B = 5171076946 (mod 9663676416), clock 30, endpoint 621931367 + 1162261467 z. -/
def route1148 : Chain :=
  ⟨⟨5171076946, 9663676416⟩, 30, [], 30⟩

theorem line1148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5171076946 9663676416 :=
  path (face J) hinv route1148 (by decide +kernel)

/-- n = 4489399 (mod 8388608): B = 5171787730 (mod 9663676416), clock 30, endpoint 16794455051 + 31381059609 z. -/
def route1149 : Chain :=
  ⟨⟨5171787730, 9663676416⟩, 30, [], 30⟩

theorem line1149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5171787730 9663676416 :=
  path (face J) hinv route1149 (by decide +kernel)

/-- n = 4489493 (mod 8388608): B = 5171896018 (mod 9663676416), clock 30, endpoint 622029881 + 1162261467 z. -/
def route1150 : Chain :=
  ⟨⟨5171896018, 9663676416⟩, 30, [], 30⟩

theorem line1150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5171896018 9663676416 :=
  path (face J) hinv route1150 (by decide +kernel)

/-- n = 4489541 (mod 8388608): B = 5171951314 (mod 9663676416), clock 30, endpoint 23038391 + 43046721 z. -/
def route1151 : Chain :=
  ⟨⟨5171951314, 9663676416⟩, 30, [], 30⟩

theorem line1151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5171951314 9663676416 :=
  path (face J) hinv route1151 (by decide +kernel)

/-- n = 4489607 (mod 8388608): B = 5172027346 (mod 9663676416), clock 30, endpoint 622045676 + 1162261467 z. -/
def route1152 : Chain :=
  ⟨⟨5172027346, 9663676416⟩, 30, [], 30⟩

theorem line1152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5172027346 9663676416 :=
  path (face J) hinv route1152 (by decide +kernel)

/-- n = 4489866 (mod 8388608): B = 5172325714 (mod 9663676416), clock 30, endpoint 622081559 + 1162261467 z. -/
def route1153 : Chain :=
  ⟨⟨5172325714, 9663676416⟩, 30, [], 30⟩

theorem line1153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5172325714 9663676416 :=
  path (face J) hinv route1153 (by decide +kernel)

/-- n = 4489976 (mod 8388608): B = 5172452434 (mod 9663676416), clock 30, endpoint 207365600 + 387420489 z. -/
def route1154 : Chain :=
  ⟨⟨5172452434, 9663676416⟩, 30, [], 30⟩

theorem line1154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5172452434 9663676416 :=
  path (face J) hinv route1154 (by decide +kernel)

/-- n = 4490398 (mod 8388608): B = 5172938578 (mod 9663676416), clock 30, endpoint 622155269 + 1162261467 z. -/
def route1155 : Chain :=
  ⟨⟨5172938578, 9663676416⟩, 30, [], 30⟩

theorem line1155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5172938578 9663676416 :=
  path (face J) hinv route1155 (by decide +kernel)

/-- n = 4490541 (mod 8388608): B = 5173103314 (mod 9663676416), clock 30, endpoint 69130565 + 129140163 z. -/
def route1156 : Chain :=
  ⟨⟨5173103314, 9663676416⟩, 30, [], 30⟩

theorem line1156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5173103314 9663676416 :=
  path (face J) hinv route1156 (by decide +kernel)

/-- n = 4491519 (mod 8388608): B = 5174229970 (mod 9663676416), clock 30, endpoint 207436862 + 387420489 z. -/
def route1157 : Chain :=
  ⟨⟨5174229970, 9663676416⟩, 30, [], 30⟩

theorem line1157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5174229970 9663676416 :=
  path (face J) hinv route1157 (by decide +kernel)

/-- n = 4492051 (mod 8388608): B = 5174842834 (mod 9663676416), clock 30, endpoint 1867152890 + 3486784401 z. -/
def route1158 : Chain :=
  ⟨⟨5174842834, 9663676416⟩, 30, [], 30⟩

theorem line1158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5174842834 9663676416 :=
  path (face J) hinv route1158 (by decide +kernel)

/-- n = 4492410 (mod 8388608): B = 5175256402 (mod 9663676416), clock 30, endpoint 622434035 + 1162261467 z. -/
def route1159 : Chain :=
  ⟨⟨5175256402, 9663676416⟩, 30, [], 30⟩

theorem line1159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5175256402 9663676416 :=
  path (face J) hinv route1159 (by decide +kernel)

/-- n = 4492583 (mod 8388608): B = 5175455698 (mod 9663676416), clock 30, endpoint 207486002 + 387420489 z. -/
def route1160 : Chain :=
  ⟨⟨5175455698, 9663676416⟩, 30, [], 30⟩

theorem line1160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5175455698 9663676416 :=
  path (face J) hinv route1160 (by decide +kernel)

/-- n = 4492736 (mod 8388608): B = 5175631954 (mod 9663676416), clock 30, endpoint 622479203 + 1162261467 z. -/
def route1161 : Chain :=
  ⟨⟨5175631954, 9663676416⟩, 30, [], 30⟩

theorem line1161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5175631954 9663676416 :=
  path (face J) hinv route1161 (by decide +kernel)

/-- n = 4492850 (mod 8388608): B = 5175763282 (mod 9663676416), clock 30, endpoint 622494998 + 1162261467 z. -/
def route1162 : Chain :=
  ⟨⟨5175763282, 9663676416⟩, 30, [], 30⟩

theorem line1162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5175763282 9663676416 :=
  path (face J) hinv route1162 (by decide +kernel)

/-- n = 4494167 (mod 8388608): B = 5177280466 (mod 9663676416), clock 30, endpoint 1868032415 + 3486784401 z. -/
def route1163 : Chain :=
  ⟨⟨5177280466, 9663676416⟩, 30, [], 30⟩

theorem line1163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5177280466 9663676416 :=
  path (face J) hinv route1163 (by decide +kernel)

/-- n = 4494402 (mod 8388608): B = 5177551186 (mod 9663676416), clock 30, endpoint 69190004 + 129140163 z. -/
def route1164 : Chain :=
  ⟨⟨5177551186, 9663676416⟩, 30, [], 30⟩

theorem line1164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5177551186 9663676416 :=
  path (face J) hinv route1164 (by decide +kernel)

/-- n = 4494635 (mod 8388608): B = 5177819602 (mod 9663676416), clock 30, endpoint 207580772 + 387420489 z. -/
def route1165 : Chain :=
  ⟨⟨5177819602, 9663676416⟩, 30, [], 30⟩

theorem line1165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5177819602 9663676416 :=
  path (face J) hinv route1165 (by decide +kernel)

/-- n = 4495010 (mod 8388608): B = 5178251602 (mod 9663676416), clock 30, endpoint 69199364 + 129140163 z. -/
def route1166 : Chain :=
  ⟨⟨5178251602, 9663676416⟩, 30, [], 30⟩

theorem line1166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5178251602 9663676416 :=
  path (face J) hinv route1166 (by decide +kernel)

/-- n = 4495236 (mod 8388608): B = 5178511954 (mod 9663676416), clock 30, endpoint 1868476754 + 3486784401 z. -/
def route1167 : Chain :=
  ⟨⟨5178511954, 9663676416⟩, 30, [], 30⟩

theorem line1167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5178511954 9663676416 :=
  path (face J) hinv route1167 (by decide +kernel)

/-- n = 4495413 (mod 8388608): B = 5178715858 (mod 9663676416), clock 30, endpoint 23068523 + 43046721 z. -/
def route1168 : Chain :=
  ⟨⟨5178715858, 9663676416⟩, 30, [], 30⟩

theorem line1168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5178715858 9663676416 :=
  path (face J) hinv route1168 (by decide +kernel)

/-- n = 4495464 (mod 8388608): B = 5178774610 (mod 9663676416), clock 30, endpoint 1868571524 + 3486784401 z. -/
def route1169 : Chain :=
  ⟨⟨5178774610, 9663676416⟩, 30, [], 30⟩

theorem line1169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5178774610 9663676416 :=
  path (face J) hinv route1169 (by decide +kernel)

/-- n = 4495473 (mod 8388608): B = 5178784978 (mod 9663676416), clock 30, endpoint 622858421 + 1162261467 z. -/
def route1170 : Chain :=
  ⟨⟨5178784978, 9663676416⟩, 30, [], 30⟩

theorem line1170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5178784978 9663676416 :=
  path (face J) hinv route1170 (by decide +kernel)

/-- n = 4495699 (mod 8388608): B = 5179045330 (mod 9663676416), clock 30, endpoint 207629912 + 387420489 z. -/
def route1171 : Chain :=
  ⟨⟨5179045330, 9663676416⟩, 30, [], 30⟩

theorem line1171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5179045330 9663676416 :=
  path (face J) hinv route1171 (by decide +kernel)

/-- n = 4495806 (mod 8388608): B = 5179168594 (mod 9663676416), clock 30, endpoint 1868713679 + 3486784401 z. -/
def route1172 : Chain :=
  ⟨⟨5179168594, 9663676416⟩, 30, [], 30⟩

theorem line1172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5179168594 9663676416 :=
  path (face J) hinv route1172 (by decide +kernel)

/-- n = 4495815 (mod 8388608): B = 5179178962 (mod 9663676416), clock 30, endpoint 622905806 + 1162261467 z. -/
def route1173 : Chain :=
  ⟨⟨5179178962, 9663676416⟩, 30, [], 30⟩

theorem line1173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5179178962 9663676416 :=
  path (face J) hinv route1173 (by decide +kernel)

/-- n = 4496390 (mod 8388608): B = 5179841362 (mod 9663676416), clock 30, endpoint 207661826 + 387420489 z. -/
def route1174 : Chain :=
  ⟨⟨5179841362, 9663676416⟩, 30, [], 30⟩

theorem line1174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5179841362 9663676416 :=
  path (face J) hinv route1174 (by decide +kernel)

/-- n = 4496720 (mod 8388608): B = 5180221522 (mod 9663676416), clock 30, endpoint 69225689 + 129140163 z. -/
def route1175 : Chain :=
  ⟨⟨5180221522, 9663676416⟩, 30, [], 30⟩

theorem line1175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5180221522 9663676416 :=
  path (face J) hinv route1175 (by decide +kernel)

/-- n = 4497265 (mod 8388608): B = 5180849362 (mod 9663676416), clock 30, endpoint 207702236 + 387420489 z. -/
def route1176 : Chain :=
  ⟨⟨5180849362, 9663676416⟩, 30, [], 30⟩

theorem line1176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5180849362 9663676416 :=
  path (face J) hinv route1176 (by decide +kernel)

/-- n = 4497368 (mod 8388608): B = 5180968018 (mod 9663676416), clock 30, endpoint 623120978 + 1162261467 z. -/
def route1177 : Chain :=
  ⟨⟨5180968018, 9663676416⟩, 30, [], 30⟩

theorem line1177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5180968018 9663676416 :=
  path (face J) hinv route1177 (by decide +kernel)

/-- n = 4497797 (mod 8388608): B = 5181462226 (mod 9663676416), clock 30, endpoint 207726806 + 387420489 z. -/
def route1178 : Chain :=
  ⟨⟨5181462226, 9663676416⟩, 30, [], 30⟩

theorem line1178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5181462226 9663676416 :=
  path (face J) hinv route1178 (by decide +kernel)

/-- n = 4497938 (mod 8388608): B = 5181624658 (mod 9663676416), clock 30, endpoint 623199953 + 1162261467 z. -/
def route1179 : Chain :=
  ⟨⟨5181624658, 9663676416⟩, 30, [], 30⟩

theorem line1179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5181624658 9663676416 :=
  path (face J) hinv route1179 (by decide +kernel)

/-- n = 4497987 (mod 8388608): B = 5181681106 (mod 9663676416), clock 30, endpoint 207735581 + 387420489 z. -/
def route1180 : Chain :=
  ⟨⟨5181681106, 9663676416⟩, 30, [], 30⟩

theorem line1180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5181681106 9663676416 :=
  path (face J) hinv route1180 (by decide +kernel)

/-- n = 4498055 (mod 8388608): B = 5181759442 (mod 9663676416), clock 30, endpoint 207738722 + 387420489 z. -/
def route1181 : Chain :=
  ⟨⟨5181759442, 9663676416⟩, 30, [], 30⟩

theorem line1181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5181759442 9663676416 :=
  path (face J) hinv route1181 (by decide +kernel)

/-- n = 4499207 (mod 8388608): B = 5183086546 (mod 9663676416), clock 30, endpoint 623375777 + 1162261467 z. -/
def route1182 : Chain :=
  ⟨⟨5183086546, 9663676416⟩, 30, [], 30⟩

theorem line1182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5183086546 9663676416 :=
  path (face J) hinv route1182 (by decide +kernel)

/-- n = 4499321 (mod 8388608): B = 5183217874 (mod 9663676416), clock 30, endpoint 2565398 + 4782969 z. -/
def route1183 : Chain :=
  ⟨⟨5183217874, 9663676416⟩, 30, [], 30⟩

theorem line1183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5183217874 9663676416 :=
  path (face J) hinv route1183 (by decide +kernel)

/-- n = 4499689 (mod 8388608): B = 5183641810 (mod 9663676416), clock 30, endpoint 207814187 + 387420489 z. -/
def route1184 : Chain :=
  ⟨⟨5183641810, 9663676416⟩, 30, [], 30⟩

theorem line1184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5183641810 9663676416 :=
  path (face J) hinv route1184 (by decide +kernel)

/-- n = 4499967 (mod 8388608): B = 5183962066 (mod 9663676416), clock 30, endpoint 623481077 + 1162261467 z. -/
def route1185 : Chain :=
  ⟨⟨5183962066, 9663676416⟩, 30, [], 30⟩

theorem line1185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5183962066 9663676416 :=
  path (face J) hinv route1185 (by decide +kernel)

/-- n = 4501043 (mod 8388608): B = 5185201618 (mod 9663676416), clock 30, endpoint 16838014259 + 31381059609 z. -/
def route1186 : Chain :=
  ⟨⟨5185201618, 9663676416⟩, 30, [], 30⟩

theorem line1186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5185201618 9663676416 :=
  path (face J) hinv route1186 (by decide +kernel)

/-- n = 4501225 (mod 8388608): B = 5185411282 (mod 9663676416), clock 30, endpoint 207885125 + 387420489 z. -/
def route1187 : Chain :=
  ⟨⟨5185411282, 9663676416⟩, 30, [], 30⟩

theorem line1187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5185411282 9663676416 :=
  path (face J) hinv route1187 (by decide +kernel)

/-- n = 4501240 (mod 8388608): B = 5185428562 (mod 9663676416), clock 30, endpoint 207885818 + 387420489 z. -/
def route1188 : Chain :=
  ⟨⟨5185428562, 9663676416⟩, 30, [], 30⟩

theorem line1188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5185428562 9663676416 :=
  path (face J) hinv route1188 (by decide +kernel)

/-- n = 4501349 (mod 8388608): B = 5185554130 (mod 9663676416), clock 30, endpoint 69296951 + 129140163 z. -/
def route1189 : Chain :=
  ⟨⟨5185554130, 9663676416⟩, 30, [], 30⟩

theorem line1189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5185554130 9663676416 :=
  path (face J) hinv route1189 (by decide +kernel)

/-- n = 4502071 (mod 8388608): B = 5186385874 (mod 9663676416), clock 30, endpoint 69308066 + 129140163 z. -/
def route1190 : Chain :=
  ⟨⟨5186385874, 9663676416⟩, 30, [], 30⟩

theorem line1190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5186385874 9663676416 :=
  path (face J) hinv route1190 (by decide +kernel)

/-- n = 4502251 (mod 8388608): B = 5186593234 (mod 9663676416), clock 30, endpoint 207932510 + 387420489 z. -/
def route1191 : Chain :=
  ⟨⟨5186593234, 9663676416⟩, 30, [], 30⟩

theorem line1191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5186593234 9663676416 :=
  path (face J) hinv route1191 (by decide +kernel)

/-- n = 4502831 (mod 8388608): B = 5187261394 (mod 9663676416), clock 30, endpoint 69319766 + 129140163 z. -/
def route1192 : Chain :=
  ⟨⟨5187261394, 9663676416⟩, 30, [], 30⟩

theorem line1192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5187261394 9663676416 :=
  path (face J) hinv route1192 (by decide +kernel)

/-- n = 4502931 (mod 8388608): B = 5187376594 (mod 9663676416), clock 30, endpoint 623891747 + 1162261467 z. -/
def route1193 : Chain :=
  ⟨⟨5187376594, 9663676416⟩, 30, [], 30⟩

theorem line1193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5187376594 9663676416 :=
  path (face J) hinv route1193 (by decide +kernel)

/-- n = 4503406 (mod 8388608): B = 5187923794 (mod 9663676416), clock 30, endpoint 207985853 + 387420489 z. -/
def route1194 : Chain :=
  ⟨⟨5187923794, 9663676416⟩, 30, [], 30⟩

theorem line1194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5187923794 9663676416 :=
  path (face J) hinv route1194 (by decide +kernel)

/-- n = 4503598 (mod 8388608): B = 5188144978 (mod 9663676416), clock 30, endpoint 623984159 + 1162261467 z. -/
def route1195 : Chain :=
  ⟨⟨5188144978, 9663676416⟩, 30, [], 30⟩

theorem line1195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5188144978 9663676416 :=
  path (face J) hinv route1195 (by decide +kernel)

/-- n = 4503621 (mod 8388608): B = 5188171474 (mod 9663676416), clock 30, endpoint 23110643 + 43046721 z. -/
def route1196 : Chain :=
  ⟨⟨5188171474, 9663676416⟩, 30, [], 30⟩

theorem line1196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5188171474 9663676416 :=
  path (face J) hinv route1196 (by decide +kernel)

/-- n = 4503924 (mod 8388608): B = 5188520530 (mod 9663676416), clock 30, endpoint 624029327 + 1162261467 z. -/
def route1197 : Chain :=
  ⟨⟨5188520530, 9663676416⟩, 30, [], 30⟩

theorem line1197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5188520530 9663676416 :=
  path (face J) hinv route1197 (by decide +kernel)

/-- n = 4504402 (mod 8388608): B = 5189071186 (mod 9663676416), clock 30, endpoint 208031852 + 387420489 z. -/
def route1198 : Chain :=
  ⟨⟨5189071186, 9663676416⟩, 30, [], 30⟩

theorem line1198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5189071186 9663676416 :=
  path (face J) hinv route1198 (by decide +kernel)

/-- n = 4504406 (mod 8388608): B = 5189075794 (mod 9663676416), clock 30, endpoint 624096110 + 1162261467 z. -/
def route1199 : Chain :=
  ⟨⟨5189075794, 9663676416⟩, 30, [], 30⟩

theorem line1199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5189075794 9663676416 :=
  path (face J) hinv route1199 (by decide +kernel)

/-- n = 4504919 (mod 8388608): B = 5189666770 (mod 9663676416), clock 30, endpoint 1872501563 + 3486784401 z. -/
def route1200 : Chain :=
  ⟨⟨5189666770, 9663676416⟩, 30, [], 30⟩

theorem line1200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5189666770 9663676416 :=
  path (face J) hinv route1200 (by decide +kernel)

/-- n = 4504934 (mod 8388608): B = 5189684050 (mod 9663676416), clock 30, endpoint 208056422 + 387420489 z. -/
def route1201 : Chain :=
  ⟨⟨5189684050, 9663676416⟩, 30, [], 30⟩

theorem line1201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5189684050 9663676416 :=
  path (face J) hinv route1201 (by decide +kernel)

/-- n = 4505086 (mod 8388608): B = 5189859154 (mod 9663676416), clock 30, endpoint 208063442 + 387420489 z. -/
def route1202 : Chain :=
  ⟨⟨5189859154, 9663676416⟩, 30, [], 30⟩

theorem line1202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5189859154 9663676416 :=
  path (face J) hinv route1202 (by decide +kernel)

/-- n = 4505656 (mod 8388608): B = 5190515794 (mod 9663676416), clock 30, endpoint 208089767 + 387420489 z. -/
def route1203 : Chain :=
  ⟨⟨5190515794, 9663676416⟩, 30, [], 30⟩

theorem line1203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5190515794 9663676416 :=
  path (face J) hinv route1203 (by decide +kernel)

/-- n = 4505732 (mod 8388608): B = 5190603346 (mod 9663676416), clock 30, endpoint 208093277 + 387420489 z. -/
def route1204 : Chain :=
  ⟨⟨5190603346, 9663676416⟩, 30, [], 30⟩

theorem line1204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5190603346 9663676416 :=
  path (face J) hinv route1204 (by decide +kernel)

/-- n = 4505998 (mod 8388608): B = 5190909778 (mod 9663676416), clock 30, endpoint 208105562 + 387420489 z. -/
def route1205 : Chain :=
  ⟨⟨5190909778, 9663676416⟩, 30, [], 30⟩

theorem line1205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5190909778 9663676416 :=
  path (face J) hinv route1205 (by decide +kernel)

/-- n = 4506150 (mod 8388608): B = 5191084882 (mod 9663676416), clock 30, endpoint 208112582 + 387420489 z. -/
def route1206 : Chain :=
  ⟨⟨5191084882, 9663676416⟩, 30, [], 30⟩

theorem line1206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5191084882 9663676416 :=
  path (face J) hinv route1206 (by decide +kernel)

/-- n = 4506333 (mod 8388608): B = 5191295698 (mod 9663676416), clock 30, endpoint 7708187 + 14348907 z. -/
def route1207 : Chain :=
  ⟨⟨5191295698, 9663676416⟩, 30, [], 30⟩

theorem line1207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5191295698 9663676416 :=
  path (face J) hinv route1207 (by decide +kernel)

/-- n = 4506602 (mod 8388608): B = 5191605586 (mod 9663676416), clock 30, endpoint 624400370 + 1162261467 z. -/
def route1208 : Chain :=
  ⟨⟨5191605586, 9663676416⟩, 30, [], 30⟩

theorem line1208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5191605586 9663676416 :=
  path (face J) hinv route1208 (by decide +kernel)

/-- n = 4506671 (mod 8388608): B = 5191685074 (mod 9663676416), clock 30, endpoint 624409931 + 1162261467 z. -/
def route1209 : Chain :=
  ⟨⟨5191685074, 9663676416⟩, 30, [], 30⟩

theorem line1209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5191685074 9663676416 :=
  path (face J) hinv route1209 (by decide +kernel)

/-- n = 4506719 (mod 8388608): B = 5191740370 (mod 9663676416), clock 30, endpoint 1873249742 + 3486784401 z. -/
def route1210 : Chain :=
  ⟨⟨5191740370, 9663676416⟩, 30, [], 30⟩

theorem line1210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5191740370 9663676416 :=
  path (face J) hinv route1210 (by decide +kernel)

/-- n = 4506871 (mod 8388608): B = 5191915474 (mod 9663676416), clock 30, endpoint 208145882 + 387420489 z. -/
def route1211 : Chain :=
  ⟨⟨5191915474, 9663676416⟩, 30, [], 30⟩

theorem line1211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5191915474 9663676416 :=
  path (face J) hinv route1211 (by decide +kernel)

/-- n = 4507370 (mod 8388608): B = 5192490322 (mod 9663676416), clock 30, endpoint 624506780 + 1162261467 z. -/
def route1212 : Chain :=
  ⟨⟨5192490322, 9663676416⟩, 30, [], 30⟩

theorem line1212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5192490322 9663676416 :=
  path (face J) hinv route1212 (by decide +kernel)

/-- n = 4508394 (mod 8388608): B = 5193669970 (mod 9663676416), clock 30, endpoint 624648656 + 1162261467 z. -/
def route1213 : Chain :=
  ⟨⟨5193669970, 9663676416⟩, 30, [], 30⟩

theorem line1213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5193669970 9663676416 :=
  path (face J) hinv route1213 (by decide +kernel)

/-- n = 4509222 (mod 8388608): B = 5194623826 (mod 9663676416), clock 30, endpoint 69418154 + 129140163 z. -/
def route1214 : Chain :=
  ⟨⟨5194623826, 9663676416⟩, 30, [], 30⟩

theorem line1214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5194623826 9663676416 :=
  path (face J) hinv route1214 (by decide +kernel)

/-- n = 4509450 (mod 8388608): B = 5194886482 (mod 9663676416), clock 30, endpoint 69421664 + 129140163 z. -/
def route1215 : Chain :=
  ⟨⟨5194886482, 9663676416⟩, 30, [], 30⟩

theorem line1215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5194886482 9663676416 :=
  path (face J) hinv route1215 (by decide +kernel)

/-- n = 4509669 (mod 8388608): B = 5195138770 (mod 9663676416), clock 30, endpoint 208275104 + 387420489 z. -/
def route1216 : Chain :=
  ⟨⟨5195138770, 9663676416⟩, 30, [], 30⟩

theorem line1216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5195138770 9663676416 :=
  path (face J) hinv route1216 (by decide +kernel)

/-- n = 4509877 (mod 8388608): B = 5195378386 (mod 9663676416), clock 30, endpoint 23142746 + 43046721 z. -/
def route1217 : Chain :=
  ⟨⟨5195378386, 9663676416⟩, 30, [], 30⟩

theorem line1217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5195378386 9663676416 :=
  path (face J) hinv route1217 (by decide +kernel)

/-- n = 4510874 (mod 8388608): B = 5196526930 (mod 9663676416), clock 30, endpoint 1874976797 + 3486784401 z. -/
def route1218 : Chain :=
  ⟨⟨5196526930, 9663676416⟩, 30, [], 30⟩

theorem line1218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5196526930 9663676416 :=
  path (face J) hinv route1218 (by decide +kernel)

/-- n = 4510923 (mod 8388608): B = 5196583378 (mod 9663676416), clock 30, endpoint 208333019 + 387420489 z. -/
def route1219 : Chain :=
  ⟨⟨5196583378, 9663676416⟩, 30, [], 30⟩

theorem line1219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5196583378 9663676416 :=
  path (face J) hinv route1219 (by decide +kernel)

/-- n = 4511545 (mod 8388608): B = 5197299922 (mod 9663676416), clock 30, endpoint 208361747 + 387420489 z. -/
def route1220 : Chain :=
  ⟨⟨5197299922, 9663676416⟩, 30, [], 30⟩

theorem line1220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5197299922 9663676416 :=
  path (face J) hinv route1220 (by decide +kernel)

/-- n = 4512005 (mod 8388608): B = 5197829842 (mod 9663676416), clock 30, endpoint 7717889 + 14348907 z. -/
def route1221 : Chain :=
  ⟨⟨5197829842, 9663676416⟩, 30, [], 30⟩

theorem line1221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5197829842 9663676416 :=
  path (face J) hinv route1221 (by decide +kernel)

/-- n = 4512519 (mod 8388608): B = 5198421970 (mod 9663676416), clock 30, endpoint 208406729 + 387420489 z. -/
def route1222 : Chain :=
  ⟨⟨5198421970, 9663676416⟩, 30, [], 30⟩

theorem line1222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5198421970 9663676416 :=
  path (face J) hinv route1222 (by decide +kernel)

/-- n = 4512831 (mod 8388608): B = 5198781394 (mod 9663676416), clock 30, endpoint 208421138 + 387420489 z. -/
def route1223 : Chain :=
  ⟨⟨5198781394, 9663676416⟩, 30, [], 30⟩

theorem line1223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5198781394 9663676416 :=
  path (face J) hinv route1223 (by decide +kernel)

/-- n = 4512906 (mod 8388608): B = 5198867794 (mod 9663676416), clock 30, endpoint 208424603 + 387420489 z. -/
def route1224 : Chain :=
  ⟨⟨5198867794, 9663676416⟩, 30, [], 30⟩

theorem line1224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5198867794 9663676416 :=
  path (face J) hinv route1224 (by decide +kernel)

/-- n = 4513127 (mod 8388608): B = 5199122386 (mod 9663676416), clock 30, endpoint 208434809 + 387420489 z. -/
def route1225 : Chain :=
  ⟨⟨5199122386, 9663676416⟩, 30, [], 30⟩

theorem line1225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5199122386 9663676416 :=
  path (face J) hinv route1225 (by decide +kernel)

/-- n = 4513162 (mod 8388608): B = 5199162706 (mod 9663676416), clock 30, endpoint 625309274 + 1162261467 z. -/
def route1226 : Chain :=
  ⟨⟨5199162706, 9663676416⟩, 30, [], 30⟩

theorem line1226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5199162706 9663676416 :=
  path (face J) hinv route1226 (by decide +kernel)

/-- n = 4513215 (mod 8388608): B = 5199223762 (mod 9663676416), clock 30, endpoint 625316618 + 1162261467 z. -/
def route1227 : Chain :=
  ⟨⟨5199223762, 9663676416⟩, 30, [], 30⟩

theorem line1227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5199223762 9663676416 :=
  path (face J) hinv route1227 (by decide +kernel)

/-- n = 4513287 (mod 8388608): B = 5199306706 (mod 9663676416), clock 30, endpoint 208442198 + 387420489 z. -/
def route1228 : Chain :=
  ⟨⟨5199306706, 9663676416⟩, 30, [], 30⟩

theorem line1228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5199306706 9663676416 :=
  path (face J) hinv route1228 (by decide +kernel)

/-- n = 4513439 (mod 8388608): B = 5199481810 (mod 9663676416), clock 30, endpoint 208449218 + 387420489 z. -/
def route1229 : Chain :=
  ⟨⟨5199481810, 9663676416⟩, 30, [], 30⟩

theorem line1229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5199481810 9663676416 :=
  path (face J) hinv route1229 (by decide +kernel)

/-- n = 4513895 (mod 8388608): B = 5200007122 (mod 9663676416), clock 30, endpoint 208470278 + 387420489 z. -/
def route1230 : Chain :=
  ⟨⟨5200007122, 9663676416⟩, 30, [], 30⟩

theorem line1230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5200007122 9663676416 :=
  path (face J) hinv route1230 (by decide +kernel)

/-- n = 4513907 (mod 8388608): B = 5200020946 (mod 9663676416), clock 30, endpoint 5628712457 + 10460353203 z. -/
def route1231 : Chain :=
  ⟨⟨5200020946, 9663676416⟩, 30, [], 30⟩

theorem line1231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5200020946 9663676416 :=
  path (face J) hinv route1231 (by decide +kernel)

/-- n = 4513961 (mod 8388608): B = 5200083154 (mod 9663676416), clock 30, endpoint 208473326 + 387420489 z. -/
def route1232 : Chain :=
  ⟨⟨5200083154, 9663676416⟩, 30, [], 30⟩

theorem line1232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5200083154 9663676416 :=
  path (face J) hinv route1232 (by decide +kernel)

/-- n = 4514355 (mod 8388608): B = 5200537042 (mod 9663676416), clock 30, endpoint 625474568 + 1162261467 z. -/
def route1233 : Chain :=
  ⟨⟨5200537042, 9663676416⟩, 30, [], 30⟩

theorem line1233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5200537042 9663676416 :=
  path (face J) hinv route1233 (by decide +kernel)

/-- n = 4514807 (mod 8388608): B = 5201057746 (mod 9663676416), clock 30, endpoint 208512398 + 387420489 z. -/
def route1234 : Chain :=
  ⟨⟨5201057746, 9663676416⟩, 30, [], 30⟩

theorem line1234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5201057746 9663676416 :=
  path (face J) hinv route1234 (by decide +kernel)

/-- n = 4514999 (mod 8388608): B = 5201278930 (mod 9663676416), clock 30, endpoint 5630074148 + 10460353203 z. -/
def route1235 : Chain :=
  ⟨⟨5201278930, 9663676416⟩, 30, [], 30⟩

theorem line1235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5201278930 9663676416 :=
  path (face J) hinv route1235 (by decide +kernel)

/-- n = 4515432 (mod 8388608): B = 5201777746 (mod 9663676416), clock 30, endpoint 625623788 + 1162261467 z. -/
def route1236 : Chain :=
  ⟨⟨5201777746, 9663676416⟩, 30, [], 30⟩

theorem line1236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5201777746 9663676416 :=
  path (face J) hinv route1236 (by decide +kernel)

/-- n = 4515585 (mod 8388608): B = 5201954002 (mod 9663676416), clock 30, endpoint 69516110 + 129140163 z. -/
def route1237 : Chain :=
  ⟨⟨5201954002, 9663676416⟩, 30, [], 30⟩

theorem line1237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5201954002 9663676416 :=
  path (face J) hinv route1237 (by decide +kernel)

/-- n = 4515795 (mod 8388608): B = 5202195922 (mod 9663676416), clock 30, endpoint 208558028 + 387420489 z. -/
def route1238 : Chain :=
  ⟨⟨5202195922, 9663676416⟩, 30, [], 30⟩

theorem line1238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5202195922 9663676416 :=
  path (face J) hinv route1238 (by decide +kernel)

/-- n = 4516045 (mod 8388608): B = 5202483922 (mod 9663676416), clock 30, endpoint 625708721 + 1162261467 z. -/
def route1239 : Chain :=
  ⟨⟨5202483922, 9663676416⟩, 30, [], 30⟩

theorem line1239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5202483922 9663676416 :=
  path (face J) hinv route1239 (by decide +kernel)

/-- n = 4517057 (mod 8388608): B = 5203649746 (mod 9663676416), clock 30, endpoint 208616312 + 387420489 z. -/
def route1240 : Chain :=
  ⟨⟨5203649746, 9663676416⟩, 30, [], 30⟩

theorem line1240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5203649746 9663676416 :=
  path (face J) hinv route1240 (by decide +kernel)

/-- n = 4517127 (mod 8388608): B = 5203730386 (mod 9663676416), clock 30, endpoint 625858634 + 1162261467 z. -/
def route1241 : Chain :=
  ⟨⟨5203730386, 9663676416⟩, 30, [], 30⟩

theorem line1241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5203730386 9663676416 :=
  path (face J) hinv route1241 (by decide +kernel)

/-- n = 4517801 (mod 8388608): B = 5204506834 (mod 9663676416), clock 30, endpoint 208650674 + 387420489 z. -/
def route1242 : Chain :=
  ⟨⟨5204506834, 9663676416⟩, 30, [], 30⟩

theorem line1242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5204506834 9663676416 :=
  path (face J) hinv route1242 (by decide +kernel)

/-- n = 4518078 (mod 8388608): B = 5204825938 (mod 9663676416), clock 30, endpoint 23184830 + 43046721 z. -/
def route1243 : Chain :=
  ⟨⟨5204825938, 9663676416⟩, 30, [], 30⟩

theorem line1243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5204825938 9663676416 :=
  path (face J) hinv route1243 (by decide +kernel)

/-- n = 4518440 (mod 8388608): B = 5205242962 (mod 9663676416), clock 30, endpoint 208680185 + 387420489 z. -/
def route1244 : Chain :=
  ⟨⟨5205242962, 9663676416⟩, 30, [], 30⟩

theorem line1244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5205242962 9663676416 :=
  path (face J) hinv route1244 (by decide +kernel)

/-- n = 4518570 (mod 8388608): B = 5205392722 (mod 9663676416), clock 30, endpoint 1878175694 + 3486784401 z. -/
def route1245 : Chain :=
  ⟨⟨5205392722, 9663676416⟩, 30, [], 30⟩

theorem line1245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5205392722 9663676416 :=
  path (face J) hinv route1245 (by decide +kernel)

/-- n = 4518883 (mod 8388608): B = 5205753298 (mod 9663676416), clock 30, endpoint 23188961 + 43046721 z. -/
def route1246 : Chain :=
  ⟨⟨5205753298, 9663676416⟩, 30, [], 30⟩

theorem line1246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5205753298 9663676416 :=
  path (face J) hinv route1246 (by decide +kernel)

/-- n = 4519347 (mod 8388608): B = 5206287826 (mod 9663676416), clock 30, endpoint 69574025 + 129140163 z. -/
def route1247 : Chain :=
  ⟨⟨5206287826, 9663676416⟩, 30, [], 30⟩

theorem line1247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5206287826 9663676416 :=
  path (face J) hinv route1247 (by decide +kernel)

/-- n = 4519694 (mod 8388608): B = 5206687570 (mod 9663676416), clock 30, endpoint 208738100 + 387420489 z. -/
def route1248 : Chain :=
  ⟨⟨5206687570, 9663676416⟩, 30, [], 30⟩

theorem line1248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5206687570 9663676416 :=
  path (face J) hinv route1248 (by decide +kernel)

/-- n = 4520183 (mod 8388608): B = 5207250898 (mod 9663676416), clock 30, endpoint 69586895 + 129140163 z. -/
def route1249 : Chain :=
  ⟨⟨5207250898, 9663676416⟩, 30, [], 30⟩

theorem line1249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5207250898 9663676416 :=
  path (face J) hinv route1249 (by decide +kernel)

/-- n = 4520443 (mod 8388608): B = 5207550418 (mod 9663676416), clock 30, endpoint 626318075 + 1162261467 z. -/
def route1250 : Chain :=
  ⟨⟨5207550418, 9663676416⟩, 30, [], 30⟩

theorem line1250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5207550418 9663676416 :=
  path (face J) hinv route1250 (by decide +kernel)

/-- n = 4520494 (mod 8388608): B = 5207609170 (mod 9663676416), clock 30, endpoint 626325140 + 1162261467 z. -/
def route1251 : Chain :=
  ⟨⟨5207609170, 9663676416⟩, 30, [], 30⟩

theorem line1251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5207609170 9663676416 :=
  path (face J) hinv route1251 (by decide +kernel)

/-- n = 4520504 (mod 8388608): B = 5207620690 (mod 9663676416), clock 30, endpoint 626326526 + 1162261467 z. -/
def route1252 : Chain :=
  ⟨⟨5207620690, 9663676416⟩, 30, [], 30⟩

theorem line1252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5207620690 9663676416 :=
  path (face J) hinv route1252 (by decide +kernel)

/-- n = 4520522 (mod 8388608): B = 5207641426 (mod 9663676416), clock 30, endpoint 626329019 + 1162261467 z. -/
def route1253 : Chain :=
  ⟨⟨5207641426, 9663676416⟩, 30, [], 30⟩

theorem line1253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5207641426 9663676416 :=
  path (face J) hinv route1253 (by decide +kernel)

/-- n = 4520758 (mod 8388608): B = 5207913298 (mod 9663676416), clock 30, endpoint 208787240 + 387420489 z. -/
def route1254 : Chain :=
  ⟨⟨5207913298, 9663676416⟩, 30, [], 30⟩

theorem line1254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5207913298 9663676416 :=
  path (face J) hinv route1254 (by decide +kernel)

/-- n = 4520918 (mod 8388608): B = 5208097618 (mod 9663676416), clock 30, endpoint 208794629 + 387420489 z. -/
def route1255 : Chain :=
  ⟨⟨5208097618, 9663676416⟩, 30, [], 30⟩

theorem line1255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5208097618 9663676416 :=
  path (face J) hinv route1255 (by decide +kernel)

/-- n = 4521074 (mod 8388608): B = 5208277330 (mod 9663676416), clock 30, endpoint 626405501 + 1162261467 z. -/
def route1256 : Chain :=
  ⟨⟨5208277330, 9663676416⟩, 30, [], 30⟩

theorem line1256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5208277330 9663676416 :=
  path (face J) hinv route1256 (by decide +kernel)

/-- n = 4521078 (mod 8388608): B = 5208281938 (mod 9663676416), clock 30, endpoint 1879218164 + 3486784401 z. -/
def route1257 : Chain :=
  ⟨⟨5208281938, 9663676416⟩, 30, [], 30⟩

theorem line1257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5208281938 9663676416 :=
  path (face J) hinv route1257 (by decide +kernel)

/-- n = 4521374 (mod 8388608): B = 5208622930 (mod 9663676416), clock 30, endpoint 208815689 + 387420489 z. -/
def route1258 : Chain :=
  ⟨⟨5208622930, 9663676416⟩, 30, [], 30⟩

theorem line1258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5208622930 9663676416 :=
  path (face J) hinv route1258 (by decide +kernel)

/-- n = 4521551 (mod 8388608): B = 5208826834 (mod 9663676416), clock 30, endpoint 69607955 + 129140163 z. -/
def route1259 : Chain :=
  ⟨⟨5208826834, 9663676416⟩, 30, [], 30⟩

theorem line1259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5208826834 9663676416 :=
  path (face J) hinv route1259 (by decide +kernel)

/-- n = 4521553 (mod 8388608): B = 5208829138 (mod 9663676416), clock 30, endpoint 626471867 + 1162261467 z. -/
def route1260 : Chain :=
  ⟨⟨5208829138, 9663676416⟩, 30, [], 30⟩

theorem line1260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5208829138 9663676416 :=
  path (face J) hinv route1260 (by decide +kernel)

/-- n = 4521602 (mod 8388608): B = 5208885586 (mod 9663676416), clock 30, endpoint 208826219 + 387420489 z. -/
def route1261 : Chain :=
  ⟨⟨5208885586, 9663676416⟩, 30, [], 30⟩

theorem line1261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5208885586 9663676416 :=
  path (face J) hinv route1261 (by decide +kernel)

/-- n = 4521872 (mod 8388608): B = 5209196626 (mod 9663676416), clock 30, endpoint 626516066 + 1162261467 z. -/
def route1262 : Chain :=
  ⟨⟨5209196626, 9663676416⟩, 30, [], 30⟩

theorem line1262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5209196626 9663676416 :=
  path (face J) hinv route1262 (by decide +kernel)

/-- n = 4521982 (mod 8388608): B = 5209323346 (mod 9663676416), clock 30, endpoint 208843769 + 387420489 z. -/
def route1263 : Chain :=
  ⟨⟨5209323346, 9663676416⟩, 30, [], 30⟩

theorem line1263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5209323346 9663676416 :=
  path (face J) hinv route1263 (by decide +kernel)

/-- n = 4522047 (mod 8388608): B = 5209398226 (mod 9663676416), clock 30, endpoint 626540312 + 1162261467 z. -/
def route1264 : Chain :=
  ⟨⟨5209398226, 9663676416⟩, 30, [], 30⟩

theorem line1264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5209398226 9663676416 :=
  path (face J) hinv route1264 (by decide +kernel)

/-- n = 4522351 (mod 8388608): B = 5209748434 (mod 9663676416), clock 30, endpoint 626582432 + 1162261467 z. -/
def route1265 : Chain :=
  ⟨⟨5209748434, 9663676416⟩, 30, [], 30⟩

theorem line1265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5209748434 9663676416 :=
  path (face J) hinv route1265 (by decide +kernel)

/-- n = 4522590 (mod 8388608): B = 5210023762 (mod 9663676416), clock 30, endpoint 5639539907 + 10460353203 z. -/
def route1266 : Chain :=
  ⟨⟨5210023762, 9663676416⟩, 30, [], 30⟩

theorem line1266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5210023762 9663676416 :=
  path (face J) hinv route1266 (by decide +kernel)

/-- n = 4522726 (mod 8388608): B = 5210180434 (mod 9663676416), clock 30, endpoint 626634389 + 1162261467 z. -/
def route1267 : Chain :=
  ⟨⟨5210180434, 9663676416⟩, 30, [], 30⟩

theorem line1267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5210180434 9663676416 :=
  path (face J) hinv route1267 (by decide +kernel)

/-- n = 4523334 (mod 8388608): B = 5210880850 (mod 9663676416), clock 30, endpoint 626718629 + 1162261467 z. -/
def route1268 : Chain :=
  ⟨⟨5210880850, 9663676416⟩, 30, [], 30⟩

theorem line1268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5210880850 9663676416 :=
  path (face J) hinv route1268 (by decide +kernel)

/-- n = 4523415 (mod 8388608): B = 5210974162 (mod 9663676416), clock 30, endpoint 626729852 + 1162261467 z. -/
def route1269 : Chain :=
  ⟨⟨5210974162, 9663676416⟩, 30, [], 30⟩

theorem line1269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5210974162 9663676416 :=
  path (face J) hinv route1269 (by decide +kernel)

/-- n = 4523671 (mod 8388608): B = 5211269074 (mod 9663676416), clock 30, endpoint 626765321 + 1162261467 z. -/
def route1270 : Chain :=
  ⟨⟨5211269074, 9663676416⟩, 30, [], 30⟩

theorem line1270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5211269074 9663676416 :=
  path (face J) hinv route1270 (by decide +kernel)

/-- n = 4523821 (mod 8388608): B = 5211441874 (mod 9663676416), clock 30, endpoint 208928702 + 387420489 z. -/
def route1271 : Chain :=
  ⟨⟨5211441874, 9663676416⟩, 30, [], 30⟩

theorem line1271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5211441874 9663676416 :=
  path (face J) hinv route1271 (by decide +kernel)

/-- n = 4523822 (mod 8388608): B = 5211443026 (mod 9663676416), clock 30, endpoint 16923228527 + 31381059609 z. -/
def route1272 : Chain :=
  ⟨⟨5211443026, 9663676416⟩, 30, [], 30⟩

theorem line1272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5211443026 9663676416 :=
  path (face J) hinv route1272 (by decide +kernel)

/-- n = 4524084 (mod 8388608): B = 5211744850 (mod 9663676416), clock 30, endpoint 626822543 + 1162261467 z. -/
def route1273 : Chain :=
  ⟨⟨5211744850, 9663676416⟩, 30, [], 30⟩

theorem line1273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5211744850 9663676416 :=
  path (face J) hinv route1273 (by decide +kernel)

/-- n = 4524226 (mod 8388608): B = 5211908434 (mod 9663676416), clock 30, endpoint 626842217 + 1162261467 z. -/
def route1274 : Chain :=
  ⟨⟨5211908434, 9663676416⟩, 30, [], 30⟩

theorem line1274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5211908434 9663676416 :=
  path (face J) hinv route1274 (by decide +kernel)

/-- n = 4524280 (mod 8388608): B = 5211970642 (mod 9663676416), clock 30, endpoint 69649967 + 129140163 z. -/
def route1275 : Chain :=
  ⟨⟨5211970642, 9663676416⟩, 30, [], 30⟩

theorem line1275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5211970642 9663676416 :=
  path (face J) hinv route1275 (by decide +kernel)

/-- n = 4524434 (mod 8388608): B = 5212148050 (mod 9663676416), clock 30, endpoint 1880613107 + 3486784401 z. -/
def route1276 : Chain :=
  ⟨⟨5212148050, 9663676416⟩, 30, [], 30⟩

theorem line1276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5212148050 9663676416 :=
  path (face J) hinv route1276 (by decide +kernel)

/-- n = 4524456 (mod 8388608): B = 5212173394 (mod 9663676416), clock 30, endpoint 626874086 + 1162261467 z. -/
def route1277 : Chain :=
  ⟨⟨5212173394, 9663676416⟩, 30, [], 30⟩

theorem line1277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5212173394 9663676416 :=
  path (face J) hinv route1277 (by decide +kernel)

/-- n = 4524530 (mod 8388608): B = 5212258642 (mod 9663676416), clock 30, endpoint 626884337 + 1162261467 z. -/
def route1278 : Chain :=
  ⟨⟨5212258642, 9663676416⟩, 30, [], 30⟩

theorem line1278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5212258642 9663676416 :=
  path (face J) hinv route1278 (by decide +kernel)

/-- n = 4524719 (mod 8388608): B = 5212476370 (mod 9663676416), clock 30, endpoint 69656726 + 129140163 z. -/
def route1279 : Chain :=
  ⟨⟨5212476370, 9663676416⟩, 30, [], 30⟩

theorem line1279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5212476370 9663676416 :=
  path (face J) hinv route1279 (by decide +kernel)

/-- n = 4525785 (mod 8388608): B = 5213704402 (mod 9663676416), clock 30, endpoint 7741460 + 14348907 z. -/
def route1280 : Chain :=
  ⟨⟨5213704402, 9663676416⟩, 30, [], 30⟩

theorem line1280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5213704402 9663676416 :=
  path (face J) hinv route1280 (by decide +kernel)

/-- n = 4525831 (mod 8388608): B = 5213757394 (mod 9663676416), clock 30, endpoint 1881193781 + 3486784401 z. -/
def route1281 : Chain :=
  ⟨⟨5213757394, 9663676416⟩, 30, [], 30⟩

theorem line1281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5213757394 9663676416 :=
  path (face J) hinv route1281 (by decide +kernel)

/-- n = 4526185 (mod 8388608): B = 5214165202 (mod 9663676416), clock 30, endpoint 209037881 + 387420489 z. -/
def route1282 : Chain :=
  ⟨⟨5214165202, 9663676416⟩, 30, [], 30⟩

theorem line1282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5214165202 9663676416 :=
  path (face J) hinv route1282 (by decide +kernel)

/-- n = 4526282 (mod 8388608): B = 5214276946 (mod 9663676416), clock 30, endpoint 1881381242 + 3486784401 z. -/
def route1283 : Chain :=
  ⟨⟨5214276946, 9663676416⟩, 30, [], 30⟩

theorem line1283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5214276946 9663676416 :=
  path (face J) hinv route1283 (by decide +kernel)

/-- n = 4526554 (mod 8388608): B = 5214590290 (mod 9663676416), clock 30, endpoint 1881494300 + 3486784401 z. -/
def route1284 : Chain :=
  ⟨⟨5214590290, 9663676416⟩, 30, [], 30⟩

theorem line1284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5214590290 9663676416 :=
  path (face J) hinv route1284 (by decide +kernel)

/-- n = 4526735 (mod 8388608): B = 5214798802 (mod 9663676416), clock 30, endpoint 23229254 + 43046721 z. -/
def route1285 : Chain :=
  ⟨⟨5214798802, 9663676416⟩, 30, [], 30⟩

theorem line1285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5214798802 9663676416 :=
  path (face J) hinv route1285 (by decide +kernel)

/-- n = 4527358 (mod 8388608): B = 5215516498 (mod 9663676416), clock 30, endpoint 69697352 + 129140163 z. -/
def route1286 : Chain :=
  ⟨⟨5215516498, 9663676416⟩, 30, [], 30⟩

theorem line1286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5215516498 9663676416 :=
  path (face J) hinv route1286 (by decide +kernel)

/-- n = 4527419 (mod 8388608): B = 5215586770 (mod 9663676416), clock 30, endpoint 23232764 + 43046721 z. -/
def route1287 : Chain :=
  ⟨⟨5215586770, 9663676416⟩, 30, [], 30⟩

theorem line1287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5215586770 9663676416 :=
  path (face J) hinv route1287 (by decide +kernel)

/-- n = 4527667 (mod 8388608): B = 5215872466 (mod 9663676416), clock 30, endpoint 209106326 + 387420489 z. -/
def route1288 : Chain :=
  ⟨⟨5215872466, 9663676416⟩, 30, [], 30⟩

theorem line1288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5215872466 9663676416 :=
  path (face J) hinv route1288 (by decide +kernel)

/-- n = 4527990 (mod 8388608): B = 5216244562 (mod 9663676416), clock 30, endpoint 627363731 + 1162261467 z. -/
def route1289 : Chain :=
  ⟨⟨5216244562, 9663676416⟩, 30, [], 30⟩

theorem line1289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5216244562 9663676416 :=
  path (face J) hinv route1289 (by decide +kernel)

/-- n = 4528087 (mod 8388608): B = 5216356306 (mod 9663676416), clock 30, endpoint 627377168 + 1162261467 z. -/
def route1290 : Chain :=
  ⟨⟨5216356306, 9663676416⟩, 30, [], 30⟩

theorem line1290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5216356306 9663676416 :=
  path (face J) hinv route1290 (by decide +kernel)

/-- n = 4528135 (mod 8388608): B = 5216411602 (mod 9663676416), clock 30, endpoint 627383819 + 1162261467 z. -/
def route1291 : Chain :=
  ⟨⟨5216411602, 9663676416⟩, 30, [], 30⟩

theorem line1291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5216411602 9663676416 :=
  path (face J) hinv route1291 (by decide +kernel)

/-- n = 4528177 (mod 8388608): B = 5216459986 (mod 9663676416), clock 30, endpoint 1882168913 + 3486784401 z. -/
def route1292 : Chain :=
  ⟨⟨5216459986, 9663676416⟩, 30, [], 30⟩

theorem line1292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5216459986 9663676416 :=
  path (face J) hinv route1292 (by decide +kernel)

/-- n = 4528239 (mod 8388608): B = 5216531410 (mod 9663676416), clock 30, endpoint 69710915 + 129140163 z. -/
def route1293 : Chain :=
  ⟨⟨5216531410, 9663676416⟩, 30, [], 30⟩

theorem line1293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5216531410 9663676416 :=
  path (face J) hinv route1293 (by decide +kernel)

/-- n = 4528489 (mod 8388608): B = 5216819410 (mod 9663676416), clock 30, endpoint 627432866 + 1162261467 z. -/
def route1294 : Chain :=
  ⟨⟨5216819410, 9663676416⟩, 30, [], 30⟩

theorem line1294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5216819410 9663676416 :=
  path (face J) hinv route1294 (by decide +kernel)

/-- n = 4528663 (mod 8388608): B = 5217019858 (mod 9663676416), clock 30, endpoint 209152325 + 387420489 z. -/
def route1295 : Chain :=
  ⟨⟨5217019858, 9663676416⟩, 30, [], 30⟩

theorem line1295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5217019858 9663676416 :=
  path (face J) hinv route1295 (by decide +kernel)

/-- n = 4528739 (mod 8388608): B = 5217107410 (mod 9663676416), clock 30, endpoint 209155835 + 387420489 z. -/
def route1296 : Chain :=
  ⟨⟨5217107410, 9663676416⟩, 30, [], 30⟩

theorem line1296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5217107410 9663676416 :=
  path (face J) hinv route1296 (by decide +kernel)

/-- n = 4528901 (mod 8388608): B = 5217294034 (mod 9663676416), clock 30, endpoint 23240369 + 43046721 z. -/
def route1297 : Chain :=
  ⟨⟨5217294034, 9663676416⟩, 30, [], 30⟩

theorem line1297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5217294034 9663676416 :=
  path (face J) hinv route1297 (by decide +kernel)

/-- n = 4529119 (mod 8388608): B = 5217545170 (mod 9663676416), clock 30, endpoint 209173385 + 387420489 z. -/
def route1298 : Chain :=
  ⟨⟨5217545170, 9663676416⟩, 30, [], 30⟩

theorem line1298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5217545170 9663676416 :=
  path (face J) hinv route1298 (by decide +kernel)

/-- n = 4529184 (mod 8388608): B = 5217620050 (mod 9663676416), clock 30, endpoint 627529160 + 1162261467 z. -/
def route1299 : Chain :=
  ⟨⟨5217620050, 9663676416⟩, 30, [], 30⟩

theorem line1299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5217620050 9663676416 :=
  path (face J) hinv route1299 (by decide +kernel)

/-- n = 4529336 (mod 8388608): B = 5217795154 (mod 9663676416), clock 30, endpoint 627550220 + 1162261467 z. -/
def route1300 : Chain :=
  ⟨⟨5217795154, 9663676416⟩, 30, [], 30⟩

theorem line1300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5217795154 9663676416 :=
  path (face J) hinv route1300 (by decide +kernel)

/-- n = 4529379 (mod 8388608): B = 5217844690 (mod 9663676416), clock 30, endpoint 69728465 + 129140163 z. -/
def route1301 : Chain :=
  ⟨⟨5217844690, 9663676416⟩, 30, [], 30⟩

theorem line1301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5217844690 9663676416 :=
  path (face J) hinv route1301 (by decide +kernel)

/-- n = 4529429 (mod 8388608): B = 5217902290 (mod 9663676416), clock 30, endpoint 209187704 + 387420489 z. -/
def route1302 : Chain :=
  ⟨⟨5217902290, 9663676416⟩, 30, [], 30⟩

theorem line1302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5217902290 9663676416 :=
  path (face J) hinv route1302 (by decide +kernel)

/-- n = 4529450 (mod 8388608): B = 5217926482 (mod 9663676416), clock 30, endpoint 627566015 + 1162261467 z. -/
def route1303 : Chain :=
  ⟨⟨5217926482, 9663676416⟩, 30, [], 30⟩

theorem line1303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5217926482 9663676416 :=
  path (face J) hinv route1303 (by decide +kernel)

/-- n = 4529575 (mod 8388608): B = 5218070482 (mod 9663676416), clock 30, endpoint 209194445 + 387420489 z. -/
def route1304 : Chain :=
  ⟨⟨5218070482, 9663676416⟩, 30, [], 30⟩

theorem line1304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5218070482 9663676416 :=
  path (face J) hinv route1304 (by decide +kernel)

/-- n = 4529605 (mod 8388608): B = 5218105042 (mod 9663676416), clock 30, endpoint 209195831 + 387420489 z. -/
def route1305 : Chain :=
  ⟨⟨5218105042, 9663676416⟩, 30, [], 30⟩

theorem line1305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5218105042 9663676416 :=
  path (face J) hinv route1305 (by decide +kernel)

/-- n = 4529711 (mod 8388608): B = 5218227154 (mod 9663676416), clock 30, endpoint 627602177 + 1162261467 z. -/
def route1306 : Chain :=
  ⟨⟨5218227154, 9663676416⟩, 30, [], 30⟩

theorem line1306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5218227154 9663676416 :=
  path (face J) hinv route1306 (by decide +kernel)

/-- n = 4529719 (mod 8388608): B = 5218236370 (mod 9663676416), clock 30, endpoint 209201096 + 387420489 z. -/
def route1307 : Chain :=
  ⟨⟨5218236370, 9663676416⟩, 30, [], 30⟩

theorem line1307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5218236370 9663676416 :=
  path (face J) hinv route1307 (by decide +kernel)

/-- n = 4529727 (mod 8388608): B = 5218245586 (mod 9663676416), clock 30, endpoint 209201465 + 387420489 z. -/
def route1308 : Chain :=
  ⟨⟨5218245586, 9663676416⟩, 30, [], 30⟩

theorem line1308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5218245586 9663676416 :=
  path (face J) hinv route1308 (by decide +kernel)

/-- n = 4529731 (mod 8388608): B = 5218250194 (mod 9663676416), clock 30, endpoint 627604949 + 1162261467 z. -/
def route1309 : Chain :=
  ⟨⟨5218250194, 9663676416⟩, 30, [], 30⟩

theorem line1309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5218250194 9663676416 :=
  path (face J) hinv route1309 (by decide +kernel)

/-- n = 4529765 (mod 8388608): B = 5218289362 (mod 9663676416), clock 30, endpoint 209203220 + 387420489 z. -/
def route1310 : Chain :=
  ⟨⟨5218289362, 9663676416⟩, 30, [], 30⟩

theorem line1310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5218289362 9663676416 :=
  path (face J) hinv route1310 (by decide +kernel)

/-- n = 4529906 (mod 8388608): B = 5218451794 (mod 9663676416), clock 30, endpoint 627629195 + 1162261467 z. -/
def route1311 : Chain :=
  ⟨⟨5218451794, 9663676416⟩, 30, [], 30⟩

theorem line1311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5218451794 9663676416 :=
  path (face J) hinv route1311 (by decide +kernel)

/-- n = 4529959 (mod 8388608): B = 5218512850 (mod 9663676416), clock 30, endpoint 627636539 + 1162261467 z. -/
def route1312 : Chain :=
  ⟨⟨5218512850, 9663676416⟩, 30, [], 30⟩

theorem line1312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5218512850 9663676416 :=
  path (face J) hinv route1312 (by decide +kernel)

/-- n = 4530062 (mod 8388608): B = 5218631506 (mod 9663676416), clock 30, endpoint 1882952426 + 3486784401 z. -/
def route1313 : Chain :=
  ⟨⟨5218631506, 9663676416⟩, 30, [], 30⟩

theorem line1313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5218631506 9663676416 :=
  path (face J) hinv route1313 (by decide +kernel)

/-- n = 4530129 (mod 8388608): B = 5218708690 (mod 9663676416), clock 30, endpoint 627660092 + 1162261467 z. -/
def route1314 : Chain :=
  ⟨⟨5218708690, 9663676416⟩, 30, [], 30⟩

theorem line1314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5218708690 9663676416 :=
  path (face J) hinv route1314 (by decide +kernel)

/-- n = 4530415 (mod 8388608): B = 5219038162 (mod 9663676416), clock 30, endpoint 627699719 + 1162261467 z. -/
def route1315 : Chain :=
  ⟨⟨5219038162, 9663676416⟩, 30, [], 30⟩

theorem line1315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5219038162 9663676416 :=
  path (face J) hinv route1315 (by decide +kernel)

/-- n = 4530510 (mod 8388608): B = 5219147602 (mod 9663676416), clock 30, endpoint 209237627 + 387420489 z. -/
def route1316 : Chain :=
  ⟨⟨5219147602, 9663676416⟩, 30, [], 30⟩

theorem line1316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5219147602 9663676416 :=
  path (face J) hinv route1316 (by decide +kernel)

/-- n = 4530738 (mod 8388608): B = 5219410258 (mod 9663676416), clock 30, endpoint 209248157 + 387420489 z. -/
def route1317 : Chain :=
  ⟨⟨5219410258, 9663676416⟩, 30, [], 30⟩

theorem line1317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5219410258 9663676416 :=
  path (face J) hinv route1317 (by decide +kernel)

/-- n = 4530989 (mod 8388608): B = 5219699410 (mod 9663676416), clock 30, endpoint 69753251 + 129140163 z. -/
def route1318 : Chain :=
  ⟨⟨5219699410, 9663676416⟩, 30, [], 30⟩

theorem line1318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5219699410 9663676416 :=
  path (face J) hinv route1318 (by decide +kernel)

/-- n = 4532457 (mod 8388608): B = 5221390546 (mod 9663676416), clock 30, endpoint 69775850 + 129140163 z. -/
def route1319 : Chain :=
  ⟨⟨5221390546, 9663676416⟩, 30, [], 30⟩

theorem line1319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5221390546 9663676416 :=
  path (face J) hinv route1319 (by decide +kernel)

/-- n = 4532574 (mod 8388608): B = 5221525330 (mod 9663676416), clock 30, endpoint 5651989670 + 10460353203 z. -/
def route1320 : Chain :=
  ⟨⟨5221525330, 9663676416⟩, 30, [], 30⟩

theorem line1320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5221525330 9663676416 :=
  path (face J) hinv route1320 (by decide +kernel)

/-- n = 4532639 (mod 8388608): B = 5221600210 (mod 9663676416), clock 30, endpoint 628007858 + 1162261467 z. -/
def route1321 : Chain :=
  ⟨⟨5221600210, 9663676416⟩, 30, [], 30⟩

theorem line1321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5221600210 9663676416 :=
  path (face J) hinv route1321 (by decide +kernel)

/-- n = 4532685 (mod 8388608): B = 5221653202 (mod 9663676416), clock 30, endpoint 69779360 + 129140163 z. -/
def route1322 : Chain :=
  ⟨⟨5221653202, 9663676416⟩, 30, [], 30⟩

theorem line1322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5221653202 9663676416 :=
  path (face J) hinv route1322 (by decide +kernel)

/-- n = 4533013 (mod 8388608): B = 5222031058 (mod 9663676416), clock 30, endpoint 69784409 + 129140163 z. -/
def route1323 : Chain :=
  ⟨⟨5222031058, 9663676416⟩, 30, [], 30⟩

theorem line1323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5222031058 9663676416 :=
  path (face J) hinv route1323 (by decide +kernel)

/-- n = 4533128 (mod 8388608): B = 5222163538 (mod 9663676416), clock 30, endpoint 628075610 + 1162261467 z. -/
def route1324 : Chain :=
  ⟨⟨5222163538, 9663676416⟩, 30, [], 30⟩

theorem line1324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5222163538 9663676416 :=
  path (face J) hinv route1324 (by decide +kernel)

/-- n = 4533491 (mod 8388608): B = 5222581714 (mod 9663676416), clock 30, endpoint 628125905 + 1162261467 z. -/
def route1325 : Chain :=
  ⟨⟨5222581714, 9663676416⟩, 30, [], 30⟩

theorem line1325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5222581714 9663676416 :=
  path (face J) hinv route1325 (by decide +kernel)

/-- n = 4533911 (mod 8388608): B = 5223065554 (mod 9663676416), clock 30, endpoint 628184099 + 1162261467 z. -/
def route1326 : Chain :=
  ⟨⟨5223065554, 9663676416⟩, 30, [], 30⟩

theorem line1326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5223065554 9663676416 :=
  path (face J) hinv route1326 (by decide +kernel)

/-- n = 4534039 (mod 8388608): B = 5223213010 (mod 9663676416), clock 30, endpoint 69800204 + 129140163 z. -/
def route1327 : Chain :=
  ⟨⟨5223213010, 9663676416⟩, 30, [], 30⟩

theorem line1327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5223213010 9663676416 :=
  path (face J) hinv route1327 (by decide +kernel)

/-- n = 4534728 (mod 8388608): B = 5224006738 (mod 9663676416), clock 30, endpoint 209432432 + 387420489 z. -/
def route1328 : Chain :=
  ⟨⟨5224006738, 9663676416⟩, 30, [], 30⟩

theorem line1328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5224006738 9663676416 :=
  path (face J) hinv route1328 (by decide +kernel)

/-- n = 4534875 (mod 8388608): B = 5224176082 (mod 9663676416), clock 30, endpoint 69813074 + 129140163 z. -/
def route1329 : Chain :=
  ⟨⟨5224176082, 9663676416⟩, 30, [], 30⟩

theorem line1329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5224176082 9663676416 :=
  path (face J) hinv route1329 (by decide +kernel)

/-- n = 4535135 (mod 8388608): B = 5224475602 (mod 9663676416), clock 30, endpoint 1885061054 + 3486784401 z. -/
def route1330 : Chain :=
  ⟨⟨5224475602, 9663676416⟩, 30, [], 30⟩

theorem line1330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5224475602 9663676416 :=
  path (face J) hinv route1330 (by decide +kernel)

/-- n = 4535215 (mod 8388608): B = 5224567762 (mod 9663676416), clock 30, endpoint 1885094309 + 3486784401 z. -/
def route1331 : Chain :=
  ⟨⟨5224567762, 9663676416⟩, 30, [], 30⟩

theorem line1331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5224567762 9663676416 :=
  path (face J) hinv route1331 (by decide +kernel)

/-- n = 4535331 (mod 8388608): B = 5224701394 (mod 9663676416), clock 30, endpoint 69820094 + 129140163 z. -/
def route1332 : Chain :=
  ⟨⟨5224701394, 9663676416⟩, 30, [], 30⟩

theorem line1332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5224701394 9663676416 :=
  path (face J) hinv route1332 (by decide +kernel)

/-- n = 4535420 (mod 8388608): B = 5224803922 (mod 9663676416), clock 30, endpoint 209464391 + 387420489 z. -/
def route1333 : Chain :=
  ⟨⟨5224803922, 9663676416⟩, 30, [], 30⟩

theorem line1333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5224803922 9663676416 :=
  path (face J) hinv route1333 (by decide +kernel)

/-- n = 4535535 (mod 8388608): B = 5224936402 (mod 9663676416), clock 30, endpoint 69823235 + 129140163 z. -/
def route1334 : Chain :=
  ⟨⟨5224936402, 9663676416⟩, 30, [], 30⟩

theorem line1334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5224936402 9663676416 :=
  path (face J) hinv route1334 (by decide +kernel)

/-- n = 4535597 (mod 8388608): B = 5225007826 (mod 9663676416), clock 30, endpoint 69824189 + 129140163 z. -/
def route1335 : Chain :=
  ⟨⟨5225007826, 9663676416⟩, 30, [], 30⟩

theorem line1335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5225007826 9663676416 :=
  path (face J) hinv route1335 (by decide +kernel)

/-- n = 4536180 (mod 8388608): B = 5225679442 (mod 9663676416), clock 30, endpoint 209499491 + 387420489 z. -/
def route1336 : Chain :=
  ⟨⟨5225679442, 9663676416⟩, 30, [], 30⟩

theorem line1336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5225679442 9663676416 :=
  path (face J) hinv route1336 (by decide +kernel)

/-- n = 4536196 (mod 8388608): B = 5225697874 (mod 9663676416), clock 30, endpoint 628500689 + 1162261467 z. -/
def route1337 : Chain :=
  ⟨⟨5225697874, 9663676416⟩, 30, [], 30⟩

theorem line1337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5225697874 9663676416 :=
  path (face J) hinv route1337 (by decide +kernel)

/-- n = 4536658 (mod 8388608): B = 5226230098 (mod 9663676416), clock 30, endpoint 628564700 + 1162261467 z. -/
def route1338 : Chain :=
  ⟨⟨5226230098, 9663676416⟩, 30, [], 30⟩

theorem line1338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5226230098 9663676416 :=
  path (face J) hinv route1338 (by decide +kernel)

/-- n = 4536978 (mod 8388608): B = 5226598738 (mod 9663676416), clock 30, endpoint 209536346 + 387420489 z. -/
def route1339 : Chain :=
  ⟨⟨5226598738, 9663676416⟩, 30, [], 30⟩

theorem line1339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5226598738 9663676416 :=
  path (face J) hinv route1339 (by decide +kernel)

/-- n = 4537575 (mod 8388608): B = 5227286482 (mod 9663676416), clock 30, endpoint 628691753 + 1162261467 z. -/
def route1340 : Chain :=
  ⟨⟨5227286482, 9663676416⟩, 30, [], 30⟩

theorem line1340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5227286482 9663676416 :=
  path (face J) hinv route1340 (by decide +kernel)

/-- n = 4537651 (mod 8388608): B = 5227374034 (mod 9663676416), clock 30, endpoint 628702283 + 1162261467 z. -/
def route1341 : Chain :=
  ⟨⟨5227374034, 9663676416⟩, 30, [], 30⟩

theorem line1341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5227374034 9663676416 :=
  path (face J) hinv route1341 (by decide +kernel)

/-- n = 4538171 (mod 8388608): B = 5227973074 (mod 9663676416), clock 30, endpoint 69863816 + 129140163 z. -/
def route1342 : Chain :=
  ⟨⟨5227973074, 9663676416⟩, 30, [], 30⟩

theorem line1342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5227973074 9663676416 :=
  path (face J) hinv route1342 (by decide +kernel)

/-- n = 4538335 (mod 8388608): B = 5228162002 (mod 9663676416), clock 30, endpoint 628797053 + 1162261467 z. -/
def route1343 : Chain :=
  ⟨⟨5228162002, 9663676416⟩, 30, [], 30⟩

theorem line1343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5228162002 9663676416 :=
  path (face J) hinv route1343 (by decide +kernel)

/-- n = 4539194 (mod 8388608): B = 5229151570 (mod 9663676416), clock 30, endpoint 628916069 + 1162261467 z. -/
def route1344 : Chain :=
  ⟨⟨5229151570, 9663676416⟩, 30, [], 30⟩

theorem line1344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5229151570 9663676416 :=
  path (face J) hinv route1344 (by decide +kernel)

/-- n = 4540362 (mod 8388608): B = 5230497106 (mod 9663676416), clock 30, endpoint 629077898 + 1162261467 z. -/
def route1345 : Chain :=
  ⟨⟨5230497106, 9663676416⟩, 30, [], 30⟩

theorem line1345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5230497106 9663676416 :=
  path (face J) hinv route1345 (by decide +kernel)

/-- n = 4540454 (mod 8388608): B = 5230603090 (mod 9663676416), clock 30, endpoint 69898961 + 129140163 z. -/
def route1346 : Chain :=
  ⟨⟨5230603090, 9663676416⟩, 30, [], 30⟩

theorem line1346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5230603090 9663676416 :=
  path (face J) hinv route1346 (by decide +kernel)

/-- n = 4540952 (mod 8388608): B = 5231176786 (mod 9663676416), clock 30, endpoint 1887478931 + 3486784401 z. -/
def route1347 : Chain :=
  ⟨⟨5231176786, 9663676416⟩, 30, [], 30⟩

theorem line1347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5231176786 9663676416 :=
  path (face J) hinv route1347 (by decide +kernel)

/-- n = 4541459 (mod 8388608): B = 5231760850 (mod 9663676416), clock 30, endpoint 5663069012 + 10460353203 z. -/
def route1348 : Chain :=
  ⟨⟨5231760850, 9663676416⟩, 30, [], 30⟩

theorem line1348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5231760850 9663676416 :=
  path (face J) hinv route1348 (by decide +kernel)

/-- n = 4541991 (mod 8388608): B = 5232373714 (mod 9663676416), clock 30, endpoint 5663732402 + 10460353203 z. -/
def route1349 : Chain :=
  ⟨⟨5232373714, 9663676416⟩, 30, [], 30⟩

theorem line1349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5232373714 9663676416 :=
  path (face J) hinv route1349 (by decide +kernel)

/-- n = 4542766 (mod 8388608): B = 5233266514 (mod 9663676416), clock 30, endpoint 1888232933 + 3486784401 z. -/
def route1350 : Chain :=
  ⟨⟨5233266514, 9663676416⟩, 30, [], 30⟩

theorem line1350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5233266514 9663676416 :=
  path (face J) hinv route1350 (by decide +kernel)

/-- n = 4542777 (mod 8388608): B = 5233279186 (mod 9663676416), clock 30, endpoint 209804168 + 387420489 z. -/
def route1351 : Chain :=
  ⟨⟨5233279186, 9663676416⟩, 30, [], 30⟩

theorem line1351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5233279186 9663676416 :=
  path (face J) hinv route1351 (by decide +kernel)

/-- n = 4542808 (mod 8388608): B = 5233314898 (mod 9663676416), clock 30, endpoint 1888250393 + 3486784401 z. -/
def route1352 : Chain :=
  ⟨⟨5233314898, 9663676416⟩, 30, [], 30⟩

theorem line1352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5233314898 9663676416 :=
  path (face J) hinv route1352 (by decide +kernel)

/-- n = 4543081 (mod 8388608): B = 5233629394 (mod 9663676416), clock 30, endpoint 209818208 + 387420489 z. -/
def route1353 : Chain :=
  ⟨⟨5233629394, 9663676416⟩, 30, [], 30⟩

theorem line1353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5233629394 9663676416 :=
  path (face J) hinv route1353 (by decide +kernel)

/-- n = 4543857 (mod 8388608): B = 5234523346 (mod 9663676416), clock 30, endpoint 1888686416 + 3486784401 z. -/
def route1354 : Chain :=
  ⟨⟨5234523346, 9663676416⟩, 30, [], 30⟩

theorem line1354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5234523346 9663676416 :=
  path (face J) hinv route1354 (by decide +kernel)

/-- n = 4544900 (mod 8388608): B = 5235724882 (mod 9663676416), clock 30, endpoint 69967406 + 129140163 z. -/
def route1355 : Chain :=
  ⟨⟨5235724882, 9663676416⟩, 30, [], 30⟩

theorem line1355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5235724882 9663676416 :=
  path (face J) hinv route1355 (by decide +kernel)

/-- n = 4545168 (mod 8388608): B = 5236033618 (mod 9663676416), clock 30, endpoint 629743781 + 1162261467 z. -/
def route1356 : Chain :=
  ⟨⟨5236033618, 9663676416⟩, 30, [], 30⟩

theorem line1356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5236033618 9663676416 :=
  path (face J) hinv route1356 (by decide +kernel)

/-- n = 4545624 (mod 8388608): B = 5236558930 (mod 9663676416), clock 30, endpoint 629806961 + 1162261467 z. -/
def route1357 : Chain :=
  ⟨⟨5236558930, 9663676416⟩, 30, [], 30⟩

theorem line1357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5236558930 9663676416 :=
  path (face J) hinv route1357 (by decide +kernel)

/-- n = 4545738 (mod 8388608): B = 5236690258 (mod 9663676416), clock 30, endpoint 629822756 + 1162261467 z. -/
def route1358 : Chain :=
  ⟨⟨5236690258, 9663676416⟩, 30, [], 30⟩

theorem line1358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5236690258 9663676416 :=
  path (face J) hinv route1358 (by decide +kernel)

/-- n = 4546043 (mod 8388608): B = 5237041618 (mod 9663676416), clock 30, endpoint 209955005 + 387420489 z. -/
def route1359 : Chain :=
  ⟨⟨5237041618, 9663676416⟩, 30, [], 30⟩

theorem line1359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5237041618 9663676416 :=
  path (face J) hinv route1359 (by decide +kernel)

/-- n = 4546509 (mod 8388608): B = 5237578450 (mod 9663676416), clock 30, endpoint 209976527 + 387420489 z. -/
def route1360 : Chain :=
  ⟨⟨5237578450, 9663676416⟩, 30, [], 30⟩

theorem line1360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5237578450 9663676416 :=
  path (face J) hinv route1360 (by decide +kernel)

/-- n = 4546775 (mod 8388608): B = 5237884882 (mod 9663676416), clock 30, endpoint 209988812 + 387420489 z. -/
def route1361 : Chain :=
  ⟨⟨5237884882, 9663676416⟩, 30, [], 30⟩

theorem line1361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5237884882 9663676416 :=
  path (face J) hinv route1361 (by decide +kernel)

/-- n = 4546927 (mod 8388608): B = 5238059986 (mod 9663676416), clock 30, endpoint 209995832 + 387420489 z. -/
def route1362 : Chain :=
  ⟨⟨5238059986, 9663676416⟩, 30, [], 30⟩

theorem line1362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5238059986 9663676416 :=
  path (face J) hinv route1362 (by decide +kernel)

/-- n = 4547102 (mod 8388608): B = 5238261586 (mod 9663676416), clock 30, endpoint 210003914 + 387420489 z. -/
def route1363 : Chain :=
  ⟨⟨5238261586, 9663676416⟩, 30, [], 30⟩

theorem line1363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5238261586 9663676416 :=
  path (face J) hinv route1363 (by decide +kernel)

/-- n = 4547988 (mod 8388608): B = 5239282258 (mod 9663676416), clock 30, endpoint 5671210484 + 10460353203 z. -/
def route1364 : Chain :=
  ⟨⟨5239282258, 9663676416⟩, 30, [], 30⟩

theorem line1364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5239282258 9663676416 :=
  path (face J) hinv route1364 (by decide +kernel)

/-- n = 4549465 (mod 8388608): B = 5240983762 (mod 9663676416), clock 30, endpoint 210113048 + 387420489 z. -/
def route1365 : Chain :=
  ⟨⟨5240983762, 9663676416⟩, 30, [], 30⟩

theorem line1365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5240983762 9663676416 :=
  path (face J) hinv route1365 (by decide +kernel)

/-- n = 4550085 (mod 8388608): B = 5241698002 (mod 9663676416), clock 30, endpoint 630425045 + 1162261467 z. -/
def route1366 : Chain :=
  ⟨⟨5241698002, 9663676416⟩, 30, [], 30⟩

theorem line1366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5241698002 9663676416 :=
  path (face J) hinv route1366 (by decide +kernel)

/-- n = 4550227 (mod 8388608): B = 5241861586 (mod 9663676416), clock 30, endpoint 70049414 + 129140163 z. -/
def route1367 : Chain :=
  ⟨⟨5241861586, 9663676416⟩, 30, [], 30⟩

theorem line1367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5241861586 9663676416 :=
  path (face J) hinv route1367 (by decide +kernel)

/-- n = 4550479 (mod 8388608): B = 5242151890 (mod 9663676416), clock 30, endpoint 70053293 + 129140163 z. -/
def route1368 : Chain :=
  ⟨⟨5242151890, 9663676416⟩, 30, [], 30⟩

theorem line1368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5242151890 9663676416 :=
  path (face J) hinv route1368 (by decide +kernel)

/-- n = 4550484 (mod 8388608): B = 5242157650 (mod 9663676416), clock 30, endpoint 210160109 + 387420489 z. -/
def route1369 : Chain :=
  ⟨⟨5242157650, 9663676416⟩, 30, [], 30⟩

theorem line1369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5242157650 9663676416 :=
  path (face J) hinv route1369 (by decide +kernel)

/-- n = 4550545 (mod 8388608): B = 5242227922 (mod 9663676416), clock 30, endpoint 210162926 + 387420489 z. -/
def route1370 : Chain :=
  ⟨⟨5242227922, 9663676416⟩, 30, [], 30⟩

theorem line1370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5242227922 9663676416 :=
  path (face J) hinv route1370 (by decide +kernel)

/-- n = 4550547 (mod 8388608): B = 5242230226 (mod 9663676416), clock 30, endpoint 23351447 + 43046721 z. -/
def route1371 : Chain :=
  ⟨⟨5242230226, 9663676416⟩, 30, [], 30⟩

theorem line1371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5242230226 9663676416 :=
  path (face J) hinv route1371 (by decide +kernel)

/-- n = 4550705 (mod 8388608): B = 5242412242 (mod 9663676416), clock 30, endpoint 1891532837 + 3486784401 z. -/
def route1372 : Chain :=
  ⟨⟨5242412242, 9663676416⟩, 30, [], 30⟩

theorem line1372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5242412242 9663676416 :=
  path (face J) hinv route1372 (by decide +kernel)

/-- n = 4550783 (mod 8388608): B = 5242502098 (mod 9663676416), clock 30, endpoint 70057973 + 129140163 z. -/
def route1373 : Chain :=
  ⟨⟨5242502098, 9663676416⟩, 30, [], 30⟩

theorem line1373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5242502098 9663676416 :=
  path (face J) hinv route1373 (by decide +kernel)

/-- n = 4551117 (mod 8388608): B = 5242886866 (mod 9663676416), clock 30, endpoint 23354372 + 43046721 z. -/
def route1374 : Chain :=
  ⟨⟨5242886866, 9663676416⟩, 30, [], 30⟩

theorem line1374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5242886866 9663676416 :=
  path (face J) hinv route1374 (by decide +kernel)

/-- n = 4551619 (mod 8388608): B = 5243465170 (mod 9663676416), clock 30, endpoint 70070843 + 129140163 z. -/
def route1375 : Chain :=
  ⟨⟨5243465170, 9663676416⟩, 30, [], 30⟩

theorem line1375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5243465170 9663676416 :=
  path (face J) hinv route1375 (by decide +kernel)

/-- n = 4551799 (mod 8388608): B = 5243672530 (mod 9663676416), clock 30, endpoint 210220841 + 387420489 z. -/
def route1376 : Chain :=
  ⟨⟨5243672530, 9663676416⟩, 30, [], 30⟩

theorem line1376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5243672530 9663676416 :=
  path (face J) hinv route1376 (by decide +kernel)

/-- n = 4551826 (mod 8388608): B = 5243703634 (mod 9663676416), clock 30, endpoint 630666263 + 1162261467 z. -/
def route1377 : Chain :=
  ⟨⟨5243703634, 9663676416⟩, 30, [], 30⟩

theorem line1377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5243703634 9663676416 :=
  path (face J) hinv route1377 (by decide +kernel)

/-- n = 4551928 (mod 8388608): B = 5243821138 (mod 9663676416), clock 30, endpoint 210226799 + 387420489 z. -/
def route1378 : Chain :=
  ⟨⟨5243821138, 9663676416⟩, 30, [], 30⟩

theorem line1378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5243821138 9663676416 :=
  path (face J) hinv route1378 (by decide +kernel)

/-- n = 4551990 (mod 8388608): B = 5243892562 (mod 9663676416), clock 30, endpoint 630688985 + 1162261467 z. -/
def route1379 : Chain :=
  ⟨⟨5243892562, 9663676416⟩, 30, [], 30⟩

theorem line1379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5243892562 9663676416 :=
  path (face J) hinv route1379 (by decide +kernel)

/-- n = 4552037 (mod 8388608): B = 5243946706 (mod 9663676416), clock 30, endpoint 70077278 + 129140163 z. -/
def route1380 : Chain :=
  ⟨⟨5243946706, 9663676416⟩, 30, [], 30⟩

theorem line1380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5243946706 9663676416 :=
  path (face J) hinv route1380 (by decide +kernel)

/-- n = 4552202 (mod 8388608): B = 5244136786 (mod 9663676416), clock 30, endpoint 210239453 + 387420489 z. -/
def route1381 : Chain :=
  ⟨⟨5244136786, 9663676416⟩, 30, [], 30⟩

theorem line1381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5244136786 9663676416 :=
  path (face J) hinv route1381 (by decide +kernel)

/-- n = 4552490 (mod 8388608): B = 5244468562 (mod 9663676416), clock 30, endpoint 630758261 + 1162261467 z. -/
def route1382 : Chain :=
  ⟨⟨5244468562, 9663676416⟩, 30, [], 30⟩

theorem line1382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5244468562 9663676416 :=
  path (face J) hinv route1382 (by decide +kernel)

/-- n = 4552696 (mod 8388608): B = 5244705874 (mod 9663676416), clock 30, endpoint 210262268 + 387420489 z. -/
def route1383 : Chain :=
  ⟨⟨5244705874, 9663676416⟩, 30, [], 30⟩

theorem line1383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5244705874 9663676416 :=
  path (face J) hinv route1383 (by decide +kernel)

/-- n = 4552738 (mod 8388608): B = 5244754258 (mod 9663676416), clock 30, endpoint 630792623 + 1162261467 z. -/
def route1384 : Chain :=
  ⟨⟨5244754258, 9663676416⟩, 30, [], 30⟩

theorem line1384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5244754258 9663676416 :=
  path (face J) hinv route1384 (by decide +kernel)

/-- n = 4552946 (mod 8388608): B = 5244993874 (mod 9663676416), clock 30, endpoint 630821441 + 1162261467 z. -/
def route1385 : Chain :=
  ⟨⟨5244993874, 9663676416⟩, 30, [], 30⟩

theorem line1385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5244993874 9663676416 :=
  path (face J) hinv route1385 (by decide +kernel)

/-- n = 4553255 (mod 8388608): B = 5245349842 (mod 9663676416), clock 30, endpoint 630864254 + 1162261467 z. -/
def route1386 : Chain :=
  ⟨⟨5245349842, 9663676416⟩, 30, [], 30⟩

theorem line1386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5245349842 9663676416 :=
  path (face J) hinv route1386 (by decide +kernel)

/-- n = 4553327 (mod 8388608): B = 5245432786 (mod 9663676416), clock 30, endpoint 1892622692 + 3486784401 z. -/
def route1387 : Chain :=
  ⟨⟨5245432786, 9663676416⟩, 30, [], 30⟩

theorem line1387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5245432786 9663676416 :=
  path (face J) hinv route1387 (by decide +kernel)

/-- n = 4553524 (mod 8388608): B = 5245659730 (mod 9663676416), clock 30, endpoint 210300509 + 387420489 z. -/
def route1388 : Chain :=
  ⟨⟨5245659730, 9663676416⟩, 30, [], 30⟩

theorem line1388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5245659730 9663676416 :=
  path (face J) hinv route1388 (by decide +kernel)

/-- n = 4553640 (mod 8388608): B = 5245793362 (mod 9663676416), clock 30, endpoint 70101956 + 129140163 z. -/
def route1389 : Chain :=
  ⟨⟨5245793362, 9663676416⟩, 30, [], 30⟩

theorem line1389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5245793362 9663676416 :=
  path (face J) hinv route1389 (by decide +kernel)

/-- n = 4553866 (mod 8388608): B = 5246053714 (mod 9663676416), clock 30, endpoint 210316304 + 387420489 z. -/
def route1390 : Chain :=
  ⟨⟨5246053714, 9663676416⟩, 30, [], 30⟩

theorem line1390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5246053714 9663676416 :=
  path (face J) hinv route1390 (by decide +kernel)

/-- n = 4553950 (mod 8388608): B = 5246150482 (mod 9663676416), clock 30, endpoint 210320183 + 387420489 z. -/
def route1391 : Chain :=
  ⟨⟨5246150482, 9663676416⟩, 30, [], 30⟩

theorem line1391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5246150482 9663676416 :=
  path (face J) hinv route1391 (by decide +kernel)

/-- n = 4553967 (mod 8388608): B = 5246170066 (mod 9663676416), clock 30, endpoint 23368997 + 43046721 z. -/
def route1392 : Chain :=
  ⟨⟨5246170066, 9663676416⟩, 30, [], 30⟩

theorem line1392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5246170066 9663676416 :=
  path (face J) hinv route1392 (by decide +kernel)

/-- n = 4554367 (mod 8388608): B = 5246630866 (mod 9663676416), clock 30, endpoint 210339443 + 387420489 z. -/
def route1393 : Chain :=
  ⟨⟨5246630866, 9663676416⟩, 30, [], 30⟩

theorem line1393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5246630866 9663676416 :=
  path (face J) hinv route1393 (by decide +kernel)

/-- n = 4554547 (mod 8388608): B = 5246838226 (mod 9663676416), clock 30, endpoint 631043264 + 1162261467 z. -/
def route1394 : Chain :=
  ⟨⟨5246838226, 9663676416⟩, 30, [], 30⟩

theorem line1394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5246838226 9663676416 :=
  path (face J) hinv route1394 (by decide +kernel)

/-- n = 4554552 (mod 8388608): B = 5246843986 (mod 9663676416), clock 30, endpoint 70115996 + 129140163 z. -/
def route1395 : Chain :=
  ⟨⟨5246843986, 9663676416⟩, 30, [], 30⟩

theorem line1395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5246843986 9663676416 :=
  path (face J) hinv route1395 (by decide +kernel)

/-- n = 4554773 (mod 8388608): B = 5247098578 (mod 9663676416), clock 30, endpoint 70119398 + 129140163 z. -/
def route1396 : Chain :=
  ⟨⟨5247098578, 9663676416⟩, 30, [], 30⟩

theorem line1396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5247098578 9663676416 :=
  path (face J) hinv route1396 (by decide +kernel)

/-- n = 4554880 (mod 8388608): B = 5247221842 (mod 9663676416), clock 30, endpoint 70121045 + 129140163 z. -/
def route1397 : Chain :=
  ⟨⟨5247221842, 9663676416⟩, 30, [], 30⟩

theorem line1397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5247221842 9663676416 :=
  path (face J) hinv route1397 (by decide +kernel)

/-- n = 4555124 (mod 8388608): B = 5247502930 (mod 9663676416), clock 30, endpoint 631123208 + 1162261467 z. -/
def route1398 : Chain :=
  ⟨⟨5247502930, 9663676416⟩, 30, [], 30⟩

theorem line1398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5247502930 9663676416 :=
  path (face J) hinv route1398 (by decide +kernel)

/-- n = 4555159 (mod 8388608): B = 5247543250 (mod 9663676416), clock 30, endpoint 1893384173 + 3486784401 z. -/
def route1399 : Chain :=
  ⟨⟨5247543250, 9663676416⟩, 30, [], 30⟩

theorem line1399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5247543250 9663676416 :=
  path (face J) hinv route1399 (by decide +kernel)

/-- n = 4555178 (mod 8388608): B = 5247565138 (mod 9663676416), clock 30, endpoint 631130690 + 1162261467 z. -/
def route1400 : Chain :=
  ⟨⟨5247565138, 9663676416⟩, 30, [], 30⟩

theorem line1400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5247565138 9663676416 :=
  path (face J) hinv route1400 (by decide +kernel)

/-- n = 4555183 (mod 8388608): B = 5247570898 (mod 9663676416), clock 30, endpoint 631131383 + 1162261467 z. -/
def route1401 : Chain :=
  ⟨⟨5247570898, 9663676416⟩, 30, [], 30⟩

theorem line1401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5247570898 9663676416 :=
  path (face J) hinv route1401 (by decide +kernel)

/-- n = 4556120 (mod 8388608): B = 5248650322 (mod 9663676416), clock 30, endpoint 631261208 + 1162261467 z. -/
def route1402 : Chain :=
  ⟨⟨5248650322, 9663676416⟩, 30, [], 30⟩

theorem line1402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5248650322 9663676416 :=
  path (face J) hinv route1402 (by decide +kernel)

/-- n = 4556215 (mod 8388608): B = 5248759762 (mod 9663676416), clock 30, endpoint 210424790 + 387420489 z. -/
def route1403 : Chain :=
  ⟨⟨5248759762, 9663676416⟩, 30, [], 30⟩

theorem line1403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5248759762 9663676416 :=
  path (face J) hinv route1403 (by decide +kernel)

/-- n = 4556270 (mod 8388608): B = 5248823122 (mod 9663676416), clock 30, endpoint 631281989 + 1162261467 z. -/
def route1404 : Chain :=
  ⟨⟨5248823122, 9663676416⟩, 30, [], 30⟩

theorem line1404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5248823122 9663676416 :=
  path (face J) hinv route1404 (by decide +kernel)

/-- n = 4556498 (mod 8388608): B = 5249085778 (mod 9663676416), clock 30, endpoint 631313579 + 1162261467 z. -/
def route1405 : Chain :=
  ⟨⟨5249085778, 9663676416⟩, 30, [], 30⟩

theorem line1405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5249085778 9663676416 :=
  path (face J) hinv route1405 (by decide +kernel)

/-- n = 4557272 (mod 8388608): B = 5249977426 (mod 9663676416), clock 30, endpoint 1894262456 + 3486784401 z. -/
def route1406 : Chain :=
  ⟨⟨5249977426, 9663676416⟩, 30, [], 30⟩

theorem line1406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5249977426 9663676416 :=
  path (face J) hinv route1406 (by decide +kernel)

/-- n = 4557630 (mod 8388608): B = 5250389842 (mod 9663676416), clock 30, endpoint 70163381 + 129140163 z. -/
def route1407 : Chain :=
  ⟨⟨5250389842, 9663676416⟩, 30, [], 30⟩

theorem line1407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5250389842 9663676416 :=
  path (face J) hinv route1407 (by decide +kernel)

/-- n = 4557946 (mod 8388608): B = 5250753874 (mod 9663676416), clock 30, endpoint 1894542608 + 3486784401 z. -/
def route1408 : Chain :=
  ⟨⟨5250753874, 9663676416⟩, 30, [], 30⟩

theorem line1408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5250753874 9663676416 :=
  path (face J) hinv route1408 (by decide +kernel)

/-- n = 4558191 (mod 8388608): B = 5251036114 (mod 9663676416), clock 30, endpoint 210516050 + 387420489 z. -/
def route1409 : Chain :=
  ⟨⟨5251036114, 9663676416⟩, 30, [], 30⟩

theorem line1409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5251036114 9663676416 :=
  path (face J) hinv route1409 (by decide +kernel)

/-- n = 4558224 (mod 8388608): B = 5251074130 (mod 9663676416), clock 30, endpoint 70172525 + 129140163 z. -/
def route1410 : Chain :=
  ⟨⟨5251074130, 9663676416⟩, 30, [], 30⟩

theorem line1410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5251074130 9663676416 :=
  path (face J) hinv route1410 (by decide +kernel)

/-- n = 4558913 (mod 8388608): B = 5251867858 (mod 9663676416), clock 30, endpoint 210549395 + 387420489 z. -/
def route1411 : Chain :=
  ⟨⟨5251867858, 9663676416⟩, 30, [], 30⟩

theorem line1411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5251867858 9663676416 :=
  path (face J) hinv route1411 (by decide +kernel)

/-- n = 4559262 (mod 8388608): B = 5252269906 (mod 9663676416), clock 30, endpoint 210565514 + 387420489 z. -/
def route1412 : Chain :=
  ⟨⟨5252269906, 9663676416⟩, 30, [], 30⟩

theorem line1412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5252269906 9663676416 :=
  path (face J) hinv route1412 (by decide +kernel)

/-- n = 4559539 (mod 8388608): B = 5252589010 (mod 9663676416), clock 30, endpoint 23397590 + 43046721 z. -/
def route1413 : Chain :=
  ⟨⟨5252589010, 9663676416⟩, 30, [], 30⟩

theorem line1413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5252589010 9663676416 :=
  path (face J) hinv route1413 (by decide +kernel)

/-- n = 4560327 (mod 8388608): B = 5253496786 (mod 9663676416), clock 30, endpoint 210614699 + 387420489 z. -/
def route1414 : Chain :=
  ⟨⟨5253496786, 9663676416⟩, 30, [], 30⟩

theorem line1414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5253496786 9663676416 :=
  path (face J) hinv route1414 (by decide +kernel)

/-- n = 4561003 (mod 8388608): B = 5254275538 (mod 9663676416), clock 30, endpoint 210645920 + 387420489 z. -/
def route1415 : Chain :=
  ⟨⟨5254275538, 9663676416⟩, 30, [], 30⟩

theorem line1415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5254275538 9663676416 :=
  path (face J) hinv route1415 (by decide +kernel)

/-- n = 4561009 (mod 8388608): B = 5254282450 (mod 9663676416), clock 30, endpoint 1895815766 + 3486784401 z. -/
def route1416 : Chain :=
  ⟨⟨5254282450, 9663676416⟩, 30, [], 30⟩

theorem line1416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5254282450 9663676416 :=
  path (face J) hinv route1416 (by decide +kernel)

/-- n = 4561011 (mod 8388608): B = 5254284754 (mod 9663676416), clock 30, endpoint 210646289 + 387420489 z. -/
def route1417 : Chain :=
  ⟨⟨5254284754, 9663676416⟩, 30, [], 30⟩

theorem line1417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5254284754 9663676416 :=
  path (face J) hinv route1417 (by decide +kernel)

/-- n = 4561043 (mod 8388608): B = 5254321618 (mod 9663676416), clock 30, endpoint 70215923 + 129140163 z. -/
def route1418 : Chain :=
  ⟨⟨5254321618, 9663676416⟩, 30, [], 30⟩

theorem line1418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5254321618 9663676416 :=
  path (face J) hinv route1418 (by decide +kernel)

/-- n = 4561271 (mod 8388608): B = 5254584274 (mod 9663676416), clock 30, endpoint 70219433 + 129140163 z. -/
def route1419 : Chain :=
  ⟨⟨5254584274, 9663676416⟩, 30, [], 30⟩

theorem line1419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5254584274 9663676416 :=
  path (face J) hinv route1419 (by decide +kernel)

/-- n = 4561351 (mod 8388608): B = 5254676434 (mod 9663676416), clock 30, endpoint 1895957921 + 3486784401 z. -/
def route1420 : Chain :=
  ⟨⟨5254676434, 9663676416⟩, 30, [], 30⟩

theorem line1420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5254676434 9663676416 :=
  path (face J) hinv route1420 (by decide +kernel)

/-- n = 4561418 (mod 8388608): B = 5254753618 (mod 9663676416), clock 30, endpoint 631995257 + 1162261467 z. -/
def route1421 : Chain :=
  ⟨⟨5254753618, 9663676416⟩, 30, [], 30⟩

theorem line1421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5254753618 9663676416 :=
  path (face J) hinv route1421 (by decide +kernel)

/-- n = 4561498 (mod 8388608): B = 5254845778 (mod 9663676416), clock 30, endpoint 1896019022 + 3486784401 z. -/
def route1422 : Chain :=
  ⟨⟨5254845778, 9663676416⟩, 30, [], 30⟩

theorem line1422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5254845778 9663676416 :=
  path (face J) hinv route1422 (by decide +kernel)

/-- n = 4561912 (mod 8388608): B = 5255322706 (mod 9663676416), clock 30, endpoint 632063702 + 1162261467 z. -/
def route1423 : Chain :=
  ⟨⟨5255322706, 9663676416⟩, 30, [], 30⟩

theorem line1423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5255322706 9663676416 :=
  path (face J) hinv route1423 (by decide +kernel)

/-- n = 4561927 (mod 8388608): B = 5255339986 (mod 9663676416), clock 30, endpoint 632065781 + 1162261467 z. -/
def route1424 : Chain :=
  ⟨⟨5255339986, 9663676416⟩, 30, [], 30⟩

theorem line1424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5255339986 9663676416 :=
  path (face J) hinv route1424 (by decide +kernel)

/-- n = 4562275 (mod 8388608): B = 5255740882 (mod 9663676416), clock 30, endpoint 23411630 + 43046721 z. -/
def route1425 : Chain :=
  ⟨⟨5255740882, 9663676416⟩, 30, [], 30⟩

theorem line1425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5255740882 9663676416 :=
  path (face J) hinv route1425 (by decide +kernel)

/-- n = 4562341 (mod 8388608): B = 5255816914 (mod 9663676416), clock 30, endpoint 210707714 + 387420489 z. -/
def route1426 : Chain :=
  ⟨⟨5255816914, 9663676416⟩, 30, [], 30⟩

theorem line1426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5255816914 9663676416 :=
  path (face J) hinv route1426 (by decide +kernel)

/-- n = 4562535 (mod 8388608): B = 5256040402 (mod 9663676416), clock 30, endpoint 632150021 + 1162261467 z. -/
def route1427 : Chain :=
  ⟨⟨5256040402, 9663676416⟩, 30, [], 30⟩

theorem line1427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5256040402 9663676416 :=
  path (face J) hinv route1427 (by decide +kernel)

/-- n = 4563166 (mod 8388608): B = 5256767314 (mod 9663676416), clock 30, endpoint 632237447 + 1162261467 z. -/
def route1428 : Chain :=
  ⟨⟨5256767314, 9663676416⟩, 30, [], 30⟩

theorem line1428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5256767314 9663676416 :=
  path (face J) hinv route1428 (by decide +kernel)

/-- n = 4563523 (mod 8388608): B = 5257178578 (mod 9663676416), clock 30, endpoint 632286911 + 1162261467 z. -/
def route1429 : Chain :=
  ⟨⟨5257178578, 9663676416⟩, 30, [], 30⟩

theorem line1429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5257178578 9663676416 :=
  path (face J) hinv route1429 (by decide +kernel)

/-- n = 4564031 (mod 8388608): B = 5257763794 (mod 9663676416), clock 30, endpoint 70261922 + 129140163 z. -/
def route1430 : Chain :=
  ⟨⟨5257763794, 9663676416⟩, 30, [], 30⟩

theorem line1430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5257763794 9663676416 :=
  path (face J) hinv route1430 (by decide +kernel)

/-- n = 4566720 (mod 8388608): B = 5260861522 (mod 9663676416), clock 30, endpoint 632729861 + 1162261467 z. -/
def route1431 : Chain :=
  ⟨⟨5260861522, 9663676416⟩, 30, [], 30⟩

theorem line1431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5260861522 9663676416 :=
  path (face J) hinv route1431 (by decide +kernel)

/-- n = 4566826 (mod 8388608): B = 5260983634 (mod 9663676416), clock 30, endpoint 1898233643 + 3486784401 z. -/
def route1432 : Chain :=
  ⟨⟨5260983634, 9663676416⟩, 30, [], 30⟩

theorem line1432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5260983634 9663676416 :=
  path (face J) hinv route1432 (by decide +kernel)

/-- n = 4566879 (mod 8388608): B = 5261044690 (mod 9663676416), clock 30, endpoint 1898255675 + 3486784401 z. -/
def route1433 : Chain :=
  ⟨⟨5261044690, 9663676416⟩, 30, [], 30⟩

theorem line1433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5261044690 9663676416 :=
  path (face J) hinv route1433 (by decide +kernel)

/-- n = 4567007 (mod 8388608): B = 5261192146 (mod 9663676416), clock 30, endpoint 210923210 + 387420489 z. -/
def route1434 : Chain :=
  ⟨⟨5261192146, 9663676416⟩, 30, [], 30⟩

theorem line1434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5261192146 9663676416 :=
  path (face J) hinv route1434 (by decide +kernel)

/-- n = 4567646 (mod 8388608): B = 5261928274 (mod 9663676416), clock 30, endpoint 1898574482 + 3486784401 z. -/
def route1435 : Chain :=
  ⟨⟨5261928274, 9663676416⟩, 30, [], 30⟩

theorem line1435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5261928274 9663676416 :=
  path (face J) hinv route1435 (by decide +kernel)

/-- n = 4567679 (mod 8388608): B = 5261966290 (mod 9663676416), clock 30, endpoint 70318082 + 129140163 z. -/
def route1436 : Chain :=
  ⟨⟨5261966290, 9663676416⟩, 30, [], 30⟩

theorem line1436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5261966290 9663676416 :=
  path (face J) hinv route1436 (by decide +kernel)

/-- n = 4568453 (mod 8388608): B = 5262857938 (mod 9663676416), clock 30, endpoint 70329998 + 129140163 z. -/
def route1437 : Chain :=
  ⟨⟨5262857938, 9663676416⟩, 30, [], 30⟩

theorem line1437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5262857938 9663676416 :=
  path (face J) hinv route1437 (by decide +kernel)

/-- n = 4568566 (mod 8388608): B = 5262988114 (mod 9663676416), clock 30, endpoint 210995210 + 387420489 z. -/
def route1438 : Chain :=
  ⟨⟨5262988114, 9663676416⟩, 30, [], 30⟩

theorem line1438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5262988114 9663676416 :=
  path (face J) hinv route1438 (by decide +kernel)

/-- n = 4568831 (mod 8388608): B = 5263293394 (mod 9663676416), clock 30, endpoint 211007450 + 387420489 z. -/
def route1439 : Chain :=
  ⟨⟨5263293394, 9663676416⟩, 30, [], 30⟩

theorem line1439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5263293394 9663676416 :=
  path (face J) hinv route1439 (by decide +kernel)

/-- n = 4569109 (mod 8388608): B = 5263613650 (mod 9663676416), clock 30, endpoint 633060866 + 1162261467 z. -/
def route1440 : Chain :=
  ⟨⟨5263613650, 9663676416⟩, 30, [], 30⟩

theorem line1440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5263613650 9663676416 :=
  path (face J) hinv route1440 (by decide +kernel)

/-- n = 4569239 (mod 8388608): B = 5263763410 (mod 9663676416), clock 30, endpoint 633078875 + 1162261467 z. -/
def route1441 : Chain :=
  ⟨⟨5263763410, 9663676416⟩, 30, [], 30⟩

theorem line1441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5263763410 9663676416 :=
  path (face J) hinv route1441 (by decide +kernel)

/-- n = 4570910 (mod 8388608): B = 5265688402 (mod 9663676416), clock 30, endpoint 1899931187 + 3486784401 z. -/
def route1442 : Chain :=
  ⟨⟨5265688402, 9663676416⟩, 30, [], 30⟩

theorem line1442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5265688402 9663676416 :=
  path (face J) hinv route1442 (by decide +kernel)

/-- n = 4571268 (mod 8388608): B = 5266100818 (mod 9663676416), clock 30, endpoint 633359999 + 1162261467 z. -/
def route1443 : Chain :=
  ⟨⟨5266100818, 9663676416⟩, 30, [], 30⟩

theorem line1443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5266100818 9663676416 :=
  path (face J) hinv route1443 (by decide +kernel)

/-- n = 4571631 (mod 8388608): B = 5266518994 (mod 9663676416), clock 30, endpoint 70378922 + 129140163 z. -/
def route1444 : Chain :=
  ⟨⟨5266518994, 9663676416⟩, 30, [], 30⟩

theorem line1444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5266518994 9663676416 :=
  path (face J) hinv route1444 (by decide +kernel)

/-- n = 4571656 (mod 8388608): B = 5266547794 (mod 9663676416), clock 30, endpoint 633413756 + 1162261467 z. -/
def route1445 : Chain :=
  ⟨⟨5266547794, 9663676416⟩, 30, [], 30⟩

theorem line1445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5266547794 9663676416 :=
  path (face J) hinv route1445 (by decide +kernel)

/-- n = 4572010 (mod 8388608): B = 5266955602 (mod 9663676416), clock 30, endpoint 633462803 + 1162261467 z. -/
def route1446 : Chain :=
  ⟨⟨5266955602, 9663676416⟩, 30, [], 30⟩

theorem line1446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5266955602 9663676416 :=
  path (face J) hinv route1446 (by decide +kernel)

/-- n = 4572199 (mod 8388608): B = 5267173330 (mod 9663676416), clock 30, endpoint 211162997 + 387420489 z. -/
def route1447 : Chain :=
  ⟨⟨5267173330, 9663676416⟩, 30, [], 30⟩

theorem line1447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5267173330 9663676416 :=
  path (face J) hinv route1447 (by decide +kernel)

/-- n = 4572536 (mod 8388608): B = 5267561554 (mod 9663676416), clock 30, endpoint 70392854 + 129140163 z. -/
def route1448 : Chain :=
  ⟨⟨5267561554, 9663676416⟩, 30, [], 30⟩

theorem line1448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5267561554 9663676416 :=
  path (face J) hinv route1448 (by decide +kernel)

/-- n = 4573655 (mod 8388608): B = 5268850642 (mod 9663676416), clock 30, endpoint 5703216500 + 10460353203 z. -/
def route1449 : Chain :=
  ⟨⟨5268850642, 9663676416⟩, 30, [], 30⟩

theorem line1449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5268850642 9663676416 :=
  path (face J) hinv route1449 (by decide +kernel)

/-- n = 4573930 (mod 8388608): B = 5269167442 (mod 9663676416), clock 30, endpoint 1901186471 + 3486784401 z. -/
def route1450 : Chain :=
  ⟨⟨5269167442, 9663676416⟩, 30, [], 30⟩

theorem line1450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5269167442 9663676416 :=
  path (face J) hinv route1450 (by decide +kernel)

/-- n = 4574510 (mod 8388608): B = 5269835602 (mod 9663676416), clock 30, endpoint 1901427554 + 3486784401 z. -/
def route1451 : Chain :=
  ⟨⟨5269835602, 9663676416⟩, 30, [], 30⟩

theorem line1451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5269835602 9663676416 :=
  path (face J) hinv route1451 (by decide +kernel)

/-- n = 4574587 (mod 8388608): B = 5269924306 (mod 9663676416), clock 30, endpoint 23474810 + 43046721 z. -/
def route1452 : Chain :=
  ⟨⟨5269924306, 9663676416⟩, 30, [], 30⟩

theorem line1452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5269924306 9663676416 :=
  path (face J) hinv route1452 (by decide +kernel)

/-- n = 4574676 (mod 8388608): B = 5270026834 (mod 9663676416), clock 30, endpoint 633832184 + 1162261467 z. -/
def route1453 : Chain :=
  ⟨⟨5270026834, 9663676416⟩, 30, [], 30⟩

theorem line1453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5270026834 9663676416 :=
  path (face J) hinv route1453 (by decide +kernel)

/-- n = 4574814 (mod 8388608): B = 5270185810 (mod 9663676416), clock 30, endpoint 1901553914 + 3486784401 z. -/
def route1454 : Chain :=
  ⟨⟨5270185810, 9663676416⟩, 30, [], 30⟩

theorem line1454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5270185810 9663676416 :=
  path (face J) hinv route1454 (by decide +kernel)

/-- n = 4575087 (mod 8388608): B = 5270500306 (mod 9663676416), clock 30, endpoint 211296377 + 387420489 z. -/
def route1455 : Chain :=
  ⟨⟨5270500306, 9663676416⟩, 30, [], 30⟩

theorem line1455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5270500306 9663676416 :=
  path (face J) hinv route1455 (by decide +kernel)

/-- n = 4575089 (mod 8388608): B = 5270502610 (mod 9663676416), clock 30, endpoint 633889406 + 1162261467 z. -/
def route1456 : Chain :=
  ⟨⟨5270502610, 9663676416⟩, 30, [], 30⟩

theorem line1456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5270502610 9663676416 :=
  path (face J) hinv route1456 (by decide +kernel)

/-- n = 4575275 (mod 8388608): B = 5270716882 (mod 9663676416), clock 30, endpoint 1901745530 + 3486784401 z. -/
def route1457 : Chain :=
  ⟨⟨5270716882, 9663676416⟩, 30, [], 30⟩

theorem line1457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5270716882 9663676416 :=
  path (face J) hinv route1457 (by decide +kernel)

/-- n = 4576120 (mod 8388608): B = 5271690322 (mod 9663676416), clock 30, endpoint 211344086 + 387420489 z. -/
def route1458 : Chain :=
  ⟨⟨5271690322, 9663676416⟩, 30, [], 30⟩

theorem line1458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5271690322 9663676416 :=
  path (face J) hinv route1458 (by decide +kernel)

/-- n = 4576325 (mod 8388608): B = 5271926482 (mod 9663676416), clock 30, endpoint 23483729 + 43046721 z. -/
def route1459 : Chain :=
  ⟨⟨5271926482, 9663676416⟩, 30, [], 30⟩

theorem line1459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5271926482 9663676416 :=
  path (face J) hinv route1459 (by decide +kernel)

/-- n = 4576564 (mod 8388608): B = 5272201810 (mod 9663676416), clock 30, endpoint 70454864 + 129140163 z. -/
def route1460 : Chain :=
  ⟨⟨5272201810, 9663676416⟩, 30, [], 30⟩

theorem line1460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5272201810 9663676416 :=
  path (face J) hinv route1460 (by decide +kernel)

/-- n = 4576577 (mod 8388608): B = 5272216786 (mod 9663676416), clock 30, endpoint 211365191 + 387420489 z. -/
def route1461 : Chain :=
  ⟨⟨5272216786, 9663676416⟩, 30, [], 30⟩

theorem line1461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5272216786 9663676416 :=
  path (face J) hinv route1461 (by decide +kernel)

/-- n = 4576906 (mod 8388608): B = 5272595794 (mod 9663676416), clock 30, endpoint 70460129 + 129140163 z. -/
def route1462 : Chain :=
  ⟨⟨5272595794, 9663676416⟩, 30, [], 30⟩

theorem line1462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5272595794 9663676416 :=
  path (face J) hinv route1462 (by decide +kernel)

/-- n = 4577081 (mod 8388608): B = 5272797394 (mod 9663676416), clock 30, endpoint 23487608 + 43046721 z. -/
def route1463 : Chain :=
  ⟨⟨5272797394, 9663676416⟩, 30, [], 30⟩

theorem line1463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5272797394 9663676416 :=
  path (face J) hinv route1463 (by decide +kernel)

/-- n = 4577493 (mod 8388608): B = 5273272018 (mod 9663676416), clock 30, endpoint 634222487 + 1162261467 z. -/
def route1464 : Chain :=
  ⟨⟨5273272018, 9663676416⟩, 30, [], 30⟩

theorem line1464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5273272018 9663676416 :=
  path (face J) hinv route1464 (by decide +kernel)

/-- n = 4577588 (mod 8388608): B = 5273381458 (mod 9663676416), clock 30, endpoint 1902706949 + 3486784401 z. -/
def route1465 : Chain :=
  ⟨⟨5273381458, 9663676416⟩, 30, [], 30⟩

theorem line1465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5273381458 9663676416 :=
  path (face J) hinv route1465 (by decide +kernel)

/-- n = 4577884 (mod 8388608): B = 5273722450 (mod 9663676416), clock 30, endpoint 211425554 + 387420489 z. -/
def route1466 : Chain :=
  ⟨⟨5273722450, 9663676416⟩, 30, [], 30⟩

theorem line1466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5273722450 9663676416 :=
  path (face J) hinv route1466 (by decide +kernel)

/-- n = 4577907 (mod 8388608): B = 5273748946 (mod 9663676416), clock 30, endpoint 211426616 + 387420489 z. -/
def route1467 : Chain :=
  ⟨⟨5273748946, 9663676416⟩, 30, [], 30⟩

theorem line1467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5273748946 9663676416 :=
  path (face J) hinv route1467 (by decide +kernel)

/-- n = 4578766 (mod 8388608): B = 5274738514 (mod 9663676416), clock 30, endpoint 211466288 + 387420489 z. -/
def route1468 : Chain :=
  ⟨⟨5274738514, 9663676416⟩, 30, [], 30⟩

theorem line1468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5274738514 9663676416 :=
  path (face J) hinv route1468 (by decide +kernel)

/-- n = 4578840 (mod 8388608): B = 5274823762 (mod 9663676416), clock 30, endpoint 1903227347 + 3486784401 z. -/
def route1469 : Chain :=
  ⟨⟨5274823762, 9663676416⟩, 30, [], 30⟩

theorem line1469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5274823762 9663676416 :=
  path (face J) hinv route1469 (by decide +kernel)

/-- n = 4578895 (mod 8388608): B = 5274887122 (mod 9663676416), clock 30, endpoint 211472246 + 387420489 z. -/
def route1470 : Chain :=
  ⟨⟨5274887122, 9663676416⟩, 30, [], 30⟩

theorem line1470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5274887122 9663676416 :=
  path (face J) hinv route1470 (by decide +kernel)

/-- n = 4578917 (mod 8388608): B = 5274912466 (mod 9663676416), clock 30, endpoint 634419785 + 1162261467 z. -/
def route1471 : Chain :=
  ⟨⟨5274912466, 9663676416⟩, 30, [], 30⟩

theorem line1471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5274912466 9663676416 :=
  path (face J) hinv route1471 (by decide +kernel)

/-- n = 4579155 (mod 8388608): B = 5275186642 (mod 9663676416), clock 30, endpoint 70494752 + 129140163 z. -/
def route1472 : Chain :=
  ⟨⟨5275186642, 9663676416⟩, 30, [], 30⟩

theorem line1472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5275186642 9663676416 :=
  path (face J) hinv route1472 (by decide +kernel)

/-- n = 4579503 (mod 8388608): B = 5275587538 (mod 9663676416), clock 30, endpoint 211500326 + 387420489 z. -/
def route1473 : Chain :=
  ⟨⟨5275587538, 9663676416⟩, 30, [], 30⟩

theorem line1473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5275587538 9663676416 :=
  path (face J) hinv route1473 (by decide +kernel)

/-- n = 4579845 (mod 8388608): B = 5275981522 (mod 9663676416), clock 30, endpoint 23501792 + 43046721 z. -/
def route1474 : Chain :=
  ⟨⟨5275981522, 9663676416⟩, 30, [], 30⟩

theorem line1474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5275981522 9663676416 :=
  path (face J) hinv route1474 (by decide +kernel)

/-- n = 4579939 (mod 8388608): B = 5276089810 (mod 9663676416), clock 30, endpoint 70506821 + 129140163 z. -/
def route1475 : Chain :=
  ⟨⟨5276089810, 9663676416⟩, 30, [], 30⟩

theorem line1475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5276089810 9663676416 :=
  path (face J) hinv route1475 (by decide +kernel)

/-- n = 4579944 (mod 8388608): B = 5276095570 (mod 9663676416), clock 30, endpoint 211520693 + 387420489 z. -/
def route1476 : Chain :=
  ⟨⟨5276095570, 9663676416⟩, 30, [], 30⟩

theorem line1476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5276095570 9663676416 :=
  path (face J) hinv route1476 (by decide +kernel)

/-- n = 4580096 (mod 8388608): B = 5276270674 (mod 9663676416), clock 30, endpoint 211527713 + 387420489 z. -/
def route1477 : Chain :=
  ⟨⟨5276270674, 9663676416⟩, 30, [], 30⟩

theorem line1477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5276270674 9663676416 :=
  path (face J) hinv route1477 (by decide +kernel)

/-- n = 4580651 (mod 8388608): B = 5276910034 (mod 9663676416), clock 30, endpoint 211553345 + 387420489 z. -/
def route1478 : Chain :=
  ⟨⟨5276910034, 9663676416⟩, 30, [], 30⟩

theorem line1478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5276910034 9663676416 :=
  path (face J) hinv route1478 (by decide +kernel)

/-- n = 4580775 (mod 8388608): B = 5277052882 (mod 9663676416), clock 30, endpoint 70519691 + 129140163 z. -/
def route1479 : Chain :=
  ⟨⟨5277052882, 9663676416⟩, 30, [], 30⟩

theorem line1479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5277052882 9663676416 :=
  path (face J) hinv route1479 (by decide +kernel)

/-- n = 4581129 (mod 8388608): B = 5277460690 (mod 9663676416), clock 30, endpoint 211575422 + 387420489 z. -/
def route1480 : Chain :=
  ⟨⟨5277460690, 9663676416⟩, 30, [], 30⟩

theorem line1480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5277460690 9663676416 :=
  path (face J) hinv route1480 (by decide +kernel)

/-- n = 4581991 (mod 8388608): B = 5278453714 (mod 9663676416), clock 30, endpoint 70538411 + 129140163 z. -/
def route1481 : Chain :=
  ⟨⟨5278453714, 9663676416⟩, 30, [], 30⟩

theorem line1481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5278453714 9663676416 :=
  path (face J) hinv route1481 (by decide +kernel)

/-- n = 4582321 (mod 8388608): B = 5278833874 (mod 9663676416), clock 30, endpoint 1904674250 + 3486784401 z. -/
def route1482 : Chain :=
  ⟨⟨5278833874, 9663676416⟩, 30, [], 30⟩

theorem line1482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5278833874 9663676416 :=
  path (face J) hinv route1482 (by decide +kernel)

/-- n = 4582663 (mod 8388608): B = 5279227858 (mod 9663676416), clock 30, endpoint 1904816405 + 3486784401 z. -/
def route1483 : Chain :=
  ⟨⟨5279227858, 9663676416⟩, 30, [], 30⟩

theorem line1483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5279227858 9663676416 :=
  path (face J) hinv route1483 (by decide +kernel)

/-- n = 4583017 (mod 8388608): B = 5279635666 (mod 9663676416), clock 30, endpoint 70554206 + 129140163 z. -/
def route1484 : Chain :=
  ⟨⟨5279635666, 9663676416⟩, 30, [], 30⟩

theorem line1484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5279635666 9663676416 :=
  path (face J) hinv route1484 (by decide +kernel)

/-- n = 4583237 (mod 8388608): B = 5279889106 (mod 9663676416), clock 30, endpoint 23519198 + 43046721 z. -/
def route1485 : Chain :=
  ⟨⟨5279889106, 9663676416⟩, 30, [], 30⟩

theorem line1485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5279889106 9663676416 :=
  path (face J) hinv route1485 (by decide +kernel)

/-- n = 4583250 (mod 8388608): B = 5279904082 (mod 9663676416), clock 30, endpoint 211673378 + 387420489 z. -/
def route1486 : Chain :=
  ⟨⟨5279904082, 9663676416⟩, 30, [], 30⟩

theorem line1486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5279904082 9663676416 :=
  path (face J) hinv route1486 (by decide +kernel)

/-- n = 4583442 (mod 8388608): B = 5280125266 (mod 9663676416), clock 30, endpoint 635046734 + 1162261467 z. -/
def route1487 : Chain :=
  ⟨⟨5280125266, 9663676416⟩, 30, [], 30⟩

theorem line1487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5280125266 9663676416 :=
  path (face J) hinv route1487 (by decide +kernel)

/-- n = 4583637 (mod 8388608): B = 5280349906 (mod 9663676416), clock 30, endpoint 211691252 + 387420489 z. -/
def route1488 : Chain :=
  ⟨⟨5280349906, 9663676416⟩, 30, [], 30⟩

theorem line1488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5280349906 9663676416 :=
  path (face J) hinv route1488 (by decide +kernel)

/-- n = 4583771 (mod 8388608): B = 5280504274 (mod 9663676416), clock 30, endpoint 635092319 + 1162261467 z. -/
def route1489 : Chain :=
  ⟨⟨5280504274, 9663676416⟩, 30, [], 30⟩

theorem line1489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5280504274 9663676416 :=
  path (face J) hinv route1489 (by decide +kernel)

/-- n = 4584174 (mod 8388608): B = 5280968530 (mod 9663676416), clock 30, endpoint 635148155 + 1162261467 z. -/
def route1490 : Chain :=
  ⟨⟨5280968530, 9663676416⟩, 30, [], 30⟩

theorem line1490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5280968530 9663676416 :=
  path (face J) hinv route1490 (by decide +kernel)

/-- n = 4584263 (mod 8388608): B = 5281071058 (mod 9663676416), clock 30, endpoint 23524463 + 43046721 z. -/
def route1491 : Chain :=
  ⟨⟨5281071058, 9663676416⟩, 30, [], 30⟩

theorem line1491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5281071058 9663676416 :=
  path (face J) hinv route1491 (by decide +kernel)

/-- n = 4584344 (mod 8388608): B = 5281164370 (mod 9663676416), clock 30, endpoint 635171708 + 1162261467 z. -/
def route1492 : Chain :=
  ⟨⟨5281164370, 9663676416⟩, 30, [], 30⟩

theorem line1492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5281164370 9663676416 :=
  path (face J) hinv route1492 (by decide +kernel)

/-- n = 4584360 (mod 8388608): B = 5281182802 (mod 9663676416), clock 30, endpoint 211724642 + 387420489 z. -/
def route1493 : Chain :=
  ⟨⟨5281182802, 9663676416⟩, 30, [], 30⟩

theorem line1493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5281182802 9663676416 :=
  path (face J) hinv route1493 (by decide +kernel)

/-- n = 4584434 (mod 8388608): B = 5281268050 (mod 9663676416), clock 30, endpoint 1905552533 + 3486784401 z. -/
def route1494 : Chain :=
  ⟨⟨5281268050, 9663676416⟩, 30, [], 30⟩

theorem line1494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5281268050 9663676416 :=
  path (face J) hinv route1494 (by decide +kernel)

/-- n = 4584512 (mod 8388608): B = 5281357906 (mod 9663676416), clock 30, endpoint 211731662 + 387420489 z. -/
def route1495 : Chain :=
  ⟨⟨5281357906, 9663676416⟩, 30, [], 30⟩

theorem line1495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5281357906 9663676416 :=
  path (face J) hinv route1495 (by decide +kernel)

/-- n = 4584542 (mod 8388608): B = 5281392466 (mod 9663676416), clock 30, endpoint 211733048 + 387420489 z. -/
def route1496 : Chain :=
  ⟨⟨5281392466, 9663676416⟩, 30, [], 30⟩

theorem line1496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5281392466 9663676416 :=
  path (face J) hinv route1496 (by decide +kernel)

/-- n = 4584702 (mod 8388608): B = 5281576786 (mod 9663676416), clock 30, endpoint 211740437 + 387420489 z. -/
def route1497 : Chain :=
  ⟨⟨5281576786, 9663676416⟩, 30, [], 30⟩

theorem line1497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5281576786 9663676416 :=
  path (face J) hinv route1497 (by decide +kernel)

/-- n = 4584881 (mod 8388608): B = 5281782994 (mod 9663676416), clock 30, endpoint 635246111 + 1162261467 z. -/
def route1498 : Chain :=
  ⟨⟨5281782994, 9663676416⟩, 30, [], 30⟩

theorem line1498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5281782994 9663676416 :=
  path (face J) hinv route1498 (by decide +kernel)

/-- n = 4585107 (mod 8388608): B = 5282043346 (mod 9663676416), clock 30, endpoint 1905832271 + 3486784401 z. -/
def route1499 : Chain :=
  ⟨⟨5282043346, 9663676416⟩, 30, [], 30⟩

theorem line1499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5282043346 9663676416 :=
  path (face J) hinv route1499 (by decide +kernel)

/-- n = 4585614 (mod 8388608): B = 5282627410 (mod 9663676416), clock 30, endpoint 211782557 + 387420489 z. -/
def route1500 : Chain :=
  ⟨⟨5282627410, 9663676416⟩, 30, [], 30⟩

theorem line1500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5282627410 9663676416 :=
  path (face J) hinv route1500 (by decide +kernel)

/-- n = 4585766 (mod 8388608): B = 5282802514 (mod 9663676416), clock 30, endpoint 211789577 + 387420489 z. -/
def route1501 : Chain :=
  ⟨⟨5282802514, 9663676416⟩, 30, [], 30⟩

theorem line1501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5282802514 9663676416 :=
  path (face J) hinv route1501 (by decide +kernel)

/-- n = 4586218 (mod 8388608): B = 5283323218 (mod 9663676416), clock 30, endpoint 635431355 + 1162261467 z. -/
def route1502 : Chain :=
  ⟨⟨5283323218, 9663676416⟩, 30, [], 30⟩

theorem line1502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5283323218 9663676416 :=
  path (face J) hinv route1502 (by decide +kernel)

/-- n = 4586446 (mod 8388608): B = 5283585874 (mod 9663676416), clock 30, endpoint 635462945 + 1162261467 z. -/
def route1503 : Chain :=
  ⟨⟨5283585874, 9663676416⟩, 30, [], 30⟩

theorem line1503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5283585874 9663676416 :=
  path (face J) hinv route1503 (by decide +kernel)

/-- n = 4586558 (mod 8388608): B = 5283714898 (mod 9663676416), clock 30, endpoint 70608719 + 129140163 z. -/
def route1504 : Chain :=
  ⟨⟨5283714898, 9663676416⟩, 30, [], 30⟩

theorem line1504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5283714898 9663676416 :=
  path (face J) hinv route1504 (by decide +kernel)

/-- n = 4588162 (mod 8388608): B = 5285562706 (mod 9663676416), clock 30, endpoint 635700701 + 1162261467 z. -/
def route1505 : Chain :=
  ⟨⟨5285562706, 9663676416⟩, 30, [], 30⟩

theorem line1505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5285562706 9663676416 :=
  path (face J) hinv route1505 (by decide +kernel)

/-- n = 4588504 (mod 8388608): B = 5285956690 (mod 9663676416), clock 30, endpoint 635748086 + 1162261467 z. -/
def route1506 : Chain :=
  ⟨⟨5285956690, 9663676416⟩, 30, [], 30⟩

theorem line1506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5285956690 9663676416 :=
  path (face J) hinv route1506 (by decide +kernel)

/-- n = 4588542 (mod 8388608): B = 5286000466 (mod 9663676416), clock 30, endpoint 635753351 + 1162261467 z. -/
def route1507 : Chain :=
  ⟨⟨5286000466, 9663676416⟩, 30, [], 30⟩

theorem line1507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5286000466 9663676416 :=
  path (face J) hinv route1507 (by decide +kernel)

/-- n = 4588563 (mod 8388608): B = 5286024658 (mod 9663676416), clock 30, endpoint 211918754 + 387420489 z. -/
def route1508 : Chain :=
  ⟨⟨5286024658, 9663676416⟩, 30, [], 30⟩

theorem line1508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5286024658 9663676416 :=
  path (face J) hinv route1508 (by decide +kernel)

/-- n = 4588814 (mod 8388608): B = 5286313810 (mod 9663676416), clock 30, endpoint 211930346 + 387420489 z. -/
def route1509 : Chain :=
  ⟨⟨5286313810, 9663676416⟩, 30, [], 30⟩

theorem line1509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5286313810 9663676416 :=
  path (face J) hinv route1509 (by decide +kernel)

/-- n = 4588942 (mod 8388608): B = 5286461266 (mod 9663676416), clock 30, endpoint 1907426315 + 3486784401 z. -/
def route1510 : Chain :=
  ⟨⟨5286461266, 9663676416⟩, 30, [], 30⟩

theorem line1510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5286461266 9663676416 :=
  path (face J) hinv route1510 (by decide +kernel)

/-- n = 4589122 (mod 8388608): B = 5286668626 (mod 9663676416), clock 30, endpoint 635833712 + 1162261467 z. -/
def route1511 : Chain :=
  ⟨⟨5286668626, 9663676416⟩, 30, [], 30⟩

theorem line1511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5286668626 9663676416 :=
  path (face J) hinv route1511 (by decide +kernel)

/-- n = 4589159 (mod 8388608): B = 5286711250 (mod 9663676416), clock 30, endpoint 1907516513 + 3486784401 z. -/
def route1512 : Chain :=
  ⟨⟨5286711250, 9663676416⟩, 30, [], 30⟩

theorem line1512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5286711250 9663676416 :=
  path (face J) hinv route1512 (by decide +kernel)

/-- n = 4589734 (mod 8388608): B = 5287373650 (mod 9663676416), clock 30, endpoint 1907755517 + 3486784401 z. -/
def route1513 : Chain :=
  ⟨⟨5287373650, 9663676416⟩, 30, [], 30⟩

theorem line1513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5287373650 9663676416 :=
  path (face J) hinv route1513 (by decide +kernel)

/-- n = 4589762 (mod 8388608): B = 5287405906 (mod 9663676416), clock 30, endpoint 1907767154 + 3486784401 z. -/
def route1514 : Chain :=
  ⟨⟨5287405906, 9663676416⟩, 30, [], 30⟩

theorem line1514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5287405906 9663676416 :=
  path (face J) hinv route1514 (by decide +kernel)

/-- n = 4590066 (mod 8388608): B = 5287756114 (mod 9663676416), clock 30, endpoint 1907893514 + 3486784401 z. -/
def route1515 : Chain :=
  ⟨⟨5287756114, 9663676416⟩, 30, [], 30⟩

theorem line1515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5287756114 9663676416 :=
  path (face J) hinv route1515 (by decide +kernel)

/-- n = 4590419 (mod 8388608): B = 5288162770 (mod 9663676416), clock 30, endpoint 23556053 + 43046721 z. -/
def route1516 : Chain :=
  ⟨⟨5288162770, 9663676416⟩, 30, [], 30⟩

theorem line1516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5288162770 9663676416 :=
  path (face J) hinv route1516 (by decide +kernel)

/-- n = 4590463 (mod 8388608): B = 5288213458 (mod 9663676416), clock 30, endpoint 1908058538 + 3486784401 z. -/
def route1517 : Chain :=
  ⟨⟨5288213458, 9663676416⟩, 30, [], 30⟩

theorem line1517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5288213458 9663676416 :=
  path (face J) hinv route1517 (by decide +kernel)

/-- n = 4590577 (mod 8388608): B = 5288344786 (mod 9663676416), clock 30, endpoint 212011769 + 387420489 z. -/
def route1518 : Chain :=
  ⟨⟨5288344786, 9663676416⟩, 30, [], 30⟩

theorem line1518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5288344786 9663676416 :=
  path (face J) hinv route1518 (by decide +kernel)

/-- n = 4590798 (mod 8388608): B = 5288599378 (mod 9663676416), clock 30, endpoint 1908197777 + 3486784401 z. -/
def route1519 : Chain :=
  ⟨⟨5288599378, 9663676416⟩, 30, [], 30⟩

theorem line1519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5288599378 9663676416 :=
  path (face J) hinv route1519 (by decide +kernel)

/-- n = 4590982 (mod 8388608): B = 5288811346 (mod 9663676416), clock 30, endpoint 23558942 + 43046721 z. -/
def route1520 : Chain :=
  ⟨⟨5288811346, 9663676416⟩, 30, [], 30⟩

theorem line1520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5288811346 9663676416 :=
  path (face J) hinv route1520 (by decide +kernel)

/-- n = 4591370 (mod 8388608): B = 5289258322 (mod 9663676416), clock 30, endpoint 70682798 + 129140163 z. -/
def route1521 : Chain :=
  ⟨⟨5289258322, 9663676416⟩, 30, [], 30⟩

theorem line1521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5289258322 9663676416 :=
  path (face J) hinv route1521 (by decide +kernel)

/-- n = 4591431 (mod 8388608): B = 5289328594 (mod 9663676416), clock 30, endpoint 23561246 + 43046721 z. -/
def route1522 : Chain :=
  ⟨⟨5289328594, 9663676416⟩, 30, [], 30⟩

theorem line1522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5289328594 9663676416 :=
  path (face J) hinv route1522 (by decide +kernel)

/-- n = 4591451 (mod 8388608): B = 5289351634 (mod 9663676416), clock 30, endpoint 212052134 + 387420489 z. -/
def route1523 : Chain :=
  ⟨⟨5289351634, 9663676416⟩, 30, [], 30⟩

theorem line1523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5289351634 9663676416 :=
  path (face J) hinv route1523 (by decide +kernel)

/-- n = 4591679 (mod 8388608): B = 5289614290 (mod 9663676416), clock 30, endpoint 212062664 + 387420489 z. -/
def route1524 : Chain :=
  ⟨⟨5289614290, 9663676416⟩, 30, [], 30⟩

theorem line1524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5289614290 9663676416 :=
  path (face J) hinv route1524 (by decide +kernel)

/-- n = 4591808 (mod 8388608): B = 5289762898 (mod 9663676416), clock 30, endpoint 1908617588 + 3486784401 z. -/
def route1525 : Chain :=
  ⟨⟨5289762898, 9663676416⟩, 30, [], 30⟩

theorem line1525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5289762898 9663676416 :=
  path (face J) hinv route1525 (by decide +kernel)

/-- n = 4591953 (mod 8388608): B = 5289929938 (mod 9663676416), clock 30, endpoint 212075318 + 387420489 z. -/
def route1526 : Chain :=
  ⟨⟨5289929938, 9663676416⟩, 30, [], 30⟩

theorem line1526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5289929938 9663676416 :=
  path (face J) hinv route1526 (by decide +kernel)

/-- n = 4592083 (mod 8388608): B = 5290079698 (mod 9663676416), clock 30, endpoint 636243965 + 1162261467 z. -/
def route1527 : Chain :=
  ⟨⟨5290079698, 9663676416⟩, 30, [], 30⟩

theorem line1527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5290079698 9663676416 :=
  path (face J) hinv route1527 (by decide +kernel)

/-- n = 4592743 (mod 8388608): B = 5290840018 (mod 9663676416), clock 30, endpoint 212111804 + 387420489 z. -/
def route1528 : Chain :=
  ⟨⟨5290840018, 9663676416⟩, 30, [], 30⟩

theorem line1528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5290840018 9663676416 :=
  path (face J) hinv route1528 (by decide +kernel)

/-- n = 4592778 (mod 8388608): B = 5290880338 (mod 9663676416), clock 30, endpoint 636340259 + 1162261467 z. -/
def route1529 : Chain :=
  ⟨⟨5290880338, 9663676416⟩, 30, [], 30⟩

theorem line1529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5290880338 9663676416 :=
  path (face J) hinv route1529 (by decide +kernel)

/-- n = 4593093 (mod 8388608): B = 5291243218 (mod 9663676416), clock 30, endpoint 212127968 + 387420489 z. -/
def route1530 : Chain :=
  ⟨⟨5291243218, 9663676416⟩, 30, [], 30⟩

theorem line1530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5291243218 9663676416 :=
  path (face J) hinv route1530 (by decide +kernel)

/-- n = 4593918 (mod 8388608): B = 5292193618 (mod 9663676416), clock 30, endpoint 636498209 + 1162261467 z. -/
def route1531 : Chain :=
  ⟨⟨5292193618, 9663676416⟩, 30, [], 30⟩

theorem line1531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5292193618 9663676416 :=
  path (face J) hinv route1531 (by decide +kernel)

/-- n = 4594643 (mod 8388608): B = 5293028818 (mod 9663676416), clock 30, endpoint 212199554 + 387420489 z. -/
def route1532 : Chain :=
  ⟨⟨5293028818, 9663676416⟩, 30, [], 30⟩

theorem line1532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5293028818 9663676416 :=
  path (face J) hinv route1532 (by decide +kernel)

/-- n = 4594744 (mod 8388608): B = 5293145170 (mod 9663676416), clock 30, endpoint 636612653 + 1162261467 z. -/
def route1533 : Chain :=
  ⟨⟨5293145170, 9663676416⟩, 30, [], 30⟩

theorem line1533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5293145170 9663676416 :=
  path (face J) hinv route1533 (by decide +kernel)

/-- n = 4594782 (mod 8388608): B = 5293188946 (mod 9663676416), clock 30, endpoint 636617918 + 1162261467 z. -/
def route1534 : Chain :=
  ⟨⟨5293188946, 9663676416⟩, 30, [], 30⟩

theorem line1534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5293188946 9663676416 :=
  path (face J) hinv route1534 (by decide +kernel)

/-- n = 4594830 (mod 8388608): B = 5293244242 (mod 9663676416), clock 30, endpoint 636624569 + 1162261467 z. -/
def route1535 : Chain :=
  ⟨⟨5293244242, 9663676416⟩, 30, [], 30⟩

theorem line1535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5293244242 9663676416 :=
  path (face J) hinv route1535 (by decide +kernel)

/-- n = 4594965 (mod 8388608): B = 5293399762 (mod 9663676416), clock 30, endpoint 23579381 + 43046721 z. -/
def route1536 : Chain :=
  ⟨⟨5293399762, 9663676416⟩, 30, [], 30⟩

theorem line1536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5293399762 9663676416 :=
  path (face J) hinv route1536 (by decide +kernel)

/-- n = 4595335 (mod 8388608): B = 5293826002 (mod 9663676416), clock 30, endpoint 212231513 + 387420489 z. -/
def route1537 : Chain :=
  ⟨⟨5293826002, 9663676416⟩, 30, [], 30⟩

theorem line1537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5293826002 9663676416 :=
  path (face J) hinv route1537 (by decide +kernel)

/-- n = 4595422 (mod 8388608): B = 5293926226 (mod 9663676416), clock 30, endpoint 636706595 + 1162261467 z. -/
def route1538 : Chain :=
  ⟨⟨5293926226, 9663676416⟩, 30, [], 30⟩

theorem line1538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5293926226 9663676416 :=
  path (face J) hinv route1538 (by decide +kernel)

/-- n = 4596743 (mod 8388608): B = 5295448018 (mod 9663676416), clock 30, endpoint 636889619 + 1162261467 z. -/
def route1539 : Chain :=
  ⟨⟨5295448018, 9663676416⟩, 30, [], 30⟩

theorem line1539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5295448018 9663676416 :=
  path (face J) hinv route1539 (by decide +kernel)

/-- n = 4597239 (mod 8388608): B = 5296019410 (mod 9663676416), clock 30, endpoint 636958343 + 1162261467 z. -/
def route1540 : Chain :=
  ⟨⟨5296019410, 9663676416⟩, 30, [], 30⟩

theorem line1540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5296019410 9663676416 :=
  path (face J) hinv route1540 (by decide +kernel)

/-- n = 4597258 (mod 8388608): B = 5296041298 (mod 9663676416), clock 30, endpoint 212320325 + 387420489 z. -/
def route1541 : Chain :=
  ⟨⟨5296041298, 9663676416⟩, 30, [], 30⟩

theorem line1541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5296041298 9663676416 :=
  path (face J) hinv route1541 (by decide +kernel)

/-- n = 4598056 (mod 8388608): B = 5296960594 (mod 9663676416), clock 30, endpoint 212357180 + 387420489 z. -/
def route1542 : Chain :=
  ⟨⟨5296960594, 9663676416⟩, 30, [], 30⟩

theorem line1542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5296960594 9663676416 :=
  path (face J) hinv route1542 (by decide +kernel)

/-- n = 4598168 (mod 8388608): B = 5297089618 (mod 9663676416), clock 30, endpoint 1911261167 + 3486784401 z. -/
def route1543 : Chain :=
  ⟨⟨5297089618, 9663676416⟩, 30, [], 30⟩

theorem line1543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5297089618 9663676416 :=
  path (face J) hinv route1543 (by decide +kernel)

/-- n = 4598383 (mod 8388608): B = 5297337298 (mod 9663676416), clock 30, endpoint 212372282 + 387420489 z. -/
def route1544 : Chain :=
  ⟨⟨5297337298, 9663676416⟩, 30, [], 30⟩

theorem line1544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5297337298 9663676416 :=
  path (face J) hinv route1544 (by decide +kernel)

/-- n = 4599469 (mod 8388608): B = 5298588370 (mod 9663676416), clock 30, endpoint 212422439 + 387420489 z. -/
def route1545 : Chain :=
  ⟨⟨5298588370, 9663676416⟩, 30, [], 30⟩

theorem line1545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5298588370 9663676416 :=
  path (face J) hinv route1545 (by decide +kernel)

/-- n = 4599508 (mod 8388608): B = 5298633298 (mod 9663676416), clock 30, endpoint 212424239 + 387420489 z. -/
def route1546 : Chain :=
  ⟨⟨5298633298, 9663676416⟩, 30, [], 30⟩

theorem line1546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5298633298 9663676416 :=
  path (face J) hinv route1546 (by decide +kernel)

/-- n = 4599766 (mod 8388608): B = 5298930514 (mod 9663676416), clock 30, endpoint 212436155 + 387420489 z. -/
def route1547 : Chain :=
  ⟨⟨5298930514, 9663676416⟩, 30, [], 30⟩

theorem line1547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5298930514 9663676416 :=
  path (face J) hinv route1547 (by decide +kernel)

/-- n = 4599828 (mod 8388608): B = 5299001938 (mod 9663676416), clock 30, endpoint 637317053 + 1162261467 z. -/
def route1548 : Chain :=
  ⟨⟨5299001938, 9663676416⟩, 30, [], 30⟩

theorem line1548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5299001938 9663676416 :=
  path (face J) hinv route1548 (by decide +kernel)

/-- n = 4599918 (mod 8388608): B = 5299105618 (mod 9663676416), clock 30, endpoint 212443175 + 387420489 z. -/
def route1549 : Chain :=
  ⟨⟨5299105618, 9663676416⟩, 30, [], 30⟩

theorem line1549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5299105618 9663676416 :=
  path (face J) hinv route1549 (by decide +kernel)

/-- n = 4600192 (mod 8388608): B = 5299421266 (mod 9663676416), clock 30, endpoint 212455829 + 387420489 z. -/
def route1550 : Chain :=
  ⟨⟨5299421266, 9663676416⟩, 30, [], 30⟩

theorem line1550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5299421266 9663676416 :=
  path (face J) hinv route1550 (by decide +kernel)

/-- n = 4600266 (mod 8388608): B = 5299506514 (mod 9663676416), clock 30, endpoint 1912133216 + 3486784401 z. -/
def route1551 : Chain :=
  ⟨⟨5299506514, 9663676416⟩, 30, [], 30⟩

theorem line1551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5299506514 9663676416 :=
  path (face J) hinv route1551 (by decide +kernel)

/-- n = 4600431 (mod 8388608): B = 5299696594 (mod 9663676416), clock 30, endpoint 637400603 + 1162261467 z. -/
def route1552 : Chain :=
  ⟨⟨5299696594, 9663676416⟩, 30, [], 30⟩

theorem line1552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5299696594 9663676416 :=
  path (face J) hinv route1552 (by decide +kernel)

/-- n = 4600462 (mod 8388608): B = 5299732306 (mod 9663676416), clock 30, endpoint 637404896 + 1162261467 z. -/
def route1553 : Chain :=
  ⟨⟨5299732306, 9663676416⟩, 30, [], 30⟩

theorem line1553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5299732306 9663676416 :=
  path (face J) hinv route1553 (by decide +kernel)

/-- n = 4600534 (mod 8388608): B = 5299815250 (mod 9663676416), clock 30, endpoint 212471624 + 387420489 z. -/
def route1554 : Chain :=
  ⟨⟨5299815250, 9663676416⟩, 30, [], 30⟩

theorem line1554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5299815250 9663676416 :=
  path (face J) hinv route1554 (by decide +kernel)

/-- n = 4600773 (mod 8388608): B = 5300090578 (mod 9663676416), clock 30, endpoint 637447988 + 1162261467 z. -/
def route1555 : Chain :=
  ⟨⟨5300090578, 9663676416⟩, 30, [], 30⟩

theorem line1555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5300090578 9663676416 :=
  path (face J) hinv route1555 (by decide +kernel)

/-- n = 4601032 (mod 8388608): B = 5300388946 (mod 9663676416), clock 30, endpoint 637483871 + 1162261467 z. -/
def route1556 : Chain :=
  ⟨⟨5300388946, 9663676416⟩, 30, [], 30⟩

theorem line1556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5300388946 9663676416 :=
  path (face J) hinv route1556 (by decide +kernel)

/-- n = 4601169 (mod 8388608): B = 5300546770 (mod 9663676416), clock 30, endpoint 637502852 + 1162261467 z. -/
def route1557 : Chain :=
  ⟨⟨5300546770, 9663676416⟩, 30, [], 30⟩

theorem line1557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5300546770 9663676416 :=
  path (face J) hinv route1557 (by decide +kernel)

/-- n = 4601663 (mod 8388608): B = 5301115858 (mod 9663676416), clock 30, endpoint 637571297 + 1162261467 z. -/
def route1558 : Chain :=
  ⟨⟨5301115858, 9663676416⟩, 30, [], 30⟩

theorem line1558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5301115858 9663676416 :=
  path (face J) hinv route1558 (by decide +kernel)

/-- n = 4601815 (mod 8388608): B = 5301290962 (mod 9663676416), clock 30, endpoint 637592357 + 1162261467 z. -/
def route1559 : Chain :=
  ⟨⟨5301290962, 9663676416⟩, 30, [], 30⟩

theorem line1559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5301290962 9663676416 :=
  path (face J) hinv route1559 (by decide +kernel)

/-- n = 4601838 (mod 8388608): B = 5301317458 (mod 9663676416), clock 30, endpoint 637595543 + 1162261467 z. -/
def route1560 : Chain :=
  ⟨⟨5301317458, 9663676416⟩, 30, [], 30⟩

theorem line1560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5301317458 9663676416 :=
  path (face J) hinv route1560 (by decide +kernel)

/-- n = 4602503 (mod 8388608): B = 5302083538 (mod 9663676416), clock 30, endpoint 1913063042 + 3486784401 z. -/
def route1561 : Chain :=
  ⟨⟨5302083538, 9663676416⟩, 30, [], 30⟩

theorem line1561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5302083538 9663676416 :=
  path (face J) hinv route1561 (by decide +kernel)

/-- n = 4603027 (mod 8388608): B = 5302687186 (mod 9663676416), clock 30, endpoint 212586761 + 387420489 z. -/
def route1562 : Chain :=
  ⟨⟨5302687186, 9663676416⟩, 30, [], 30⟩

theorem line1562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5302687186 9663676416 :=
  path (face J) hinv route1562 (by decide +kernel)

/-- n = 4603111 (mod 8388608): B = 5302783954 (mod 9663676416), clock 30, endpoint 1913315762 + 3486784401 z. -/
def route1563 : Chain :=
  ⟨⟨5302783954, 9663676416⟩, 30, [], 30⟩

theorem line1563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5302783954 9663676416 :=
  path (face J) hinv route1563 (by decide +kernel)

/-- n = 4603554 (mod 8388608): B = 5303294290 (mod 9663676416), clock 30, endpoint 70870367 + 129140163 z. -/
def route1564 : Chain :=
  ⟨⟨5303294290, 9663676416⟩, 30, [], 30⟩

theorem line1564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5303294290 9663676416 :=
  path (face J) hinv route1564 (by decide +kernel)

/-- n = 4604168 (mod 8388608): B = 5304001618 (mod 9663676416), clock 30, endpoint 637918370 + 1162261467 z. -/
def route1565 : Chain :=
  ⟨⟨5304001618, 9663676416⟩, 30, [], 30⟩

theorem line1565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5304001618 9663676416 :=
  path (face J) hinv route1565 (by decide +kernel)

/-- n = 4604312 (mod 8388608): B = 5304167506 (mod 9663676416), clock 30, endpoint 1913814965 + 3486784401 z. -/
def route1566 : Chain :=
  ⟨⟨5304167506, 9663676416⟩, 30, [], 30⟩

theorem line1566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5304167506 9663676416 :=
  path (face J) hinv route1566 (by decide +kernel)

/-- n = 4604374 (mod 8388608): B = 5304238930 (mod 9663676416), clock 30, endpoint 637946912 + 1162261467 z. -/
def route1567 : Chain :=
  ⟨⟨5304238930, 9663676416⟩, 30, [], 30⟩

theorem line1567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5304238930 9663676416 :=
  path (face J) hinv route1567 (by decide +kernel)

/-- n = 4604646 (mod 8388608): B = 5304552274 (mod 9663676416), clock 30, endpoint 212661533 + 387420489 z. -/
def route1568 : Chain :=
  ⟨⟨5304552274, 9663676416⟩, 30, [], 30⟩

theorem line1568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5304552274 9663676416 :=
  path (face J) hinv route1568 (by decide +kernel)

/-- n = 4604775 (mod 8388608): B = 5304700882 (mod 9663676416), clock 30, endpoint 212667491 + 387420489 z. -/
def route1569 : Chain :=
  ⟨⟨5304700882, 9663676416⟩, 30, [], 30⟩

theorem line1569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5304700882 9663676416 :=
  path (face J) hinv route1569 (by decide +kernel)

/-- n = 4604882 (mod 8388608): B = 5304824146 (mod 9663676416), clock 30, endpoint 1914051890 + 3486784401 z. -/
def route1570 : Chain :=
  ⟨⟨5304824146, 9663676416⟩, 30, [], 30⟩

theorem line1570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5304824146 9663676416 :=
  path (face J) hinv route1570 (by decide +kernel)

/-- n = 4604926 (mod 8388608): B = 5304874834 (mod 9663676416), clock 30, endpoint 1914070178 + 3486784401 z. -/
def route1571 : Chain :=
  ⟨⟨5304874834, 9663676416⟩, 30, [], 30⟩

theorem line1571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5304874834 9663676416 :=
  path (face J) hinv route1571 (by decide +kernel)

/-- n = 4605126 (mod 8388608): B = 5305105234 (mod 9663676416), clock 30, endpoint 70894568 + 129140163 z. -/
def route1572 : Chain :=
  ⟨⟨5305105234, 9663676416⟩, 30, [], 30⟩

theorem line1572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5305105234 9663676416 :=
  path (face J) hinv route1572 (by decide +kernel)

/-- n = 4605347 (mod 8388608): B = 5305359826 (mod 9663676416), clock 30, endpoint 70897970 + 129140163 z. -/
def route1573 : Chain :=
  ⟨⟨5305359826, 9663676416⟩, 30, [], 30⟩

theorem line1573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5305359826 9663676416 :=
  path (face J) hinv route1573 (by decide +kernel)

/-- n = 4605566 (mod 8388608): B = 5305612114 (mod 9663676416), clock 30, endpoint 1914336200 + 3486784401 z. -/
def route1574 : Chain :=
  ⟨⟨5305612114, 9663676416⟩, 30, [], 30⟩

theorem line1574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5305612114 9663676416 :=
  path (face J) hinv route1574 (by decide +kernel)

/-- n = 4605898 (mod 8388608): B = 5305994578 (mod 9663676416), clock 30, endpoint 1914474197 + 3486784401 z. -/
def route1575 : Chain :=
  ⟨⟨5305994578, 9663676416⟩, 30, [], 30⟩

theorem line1575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5305994578 9663676416 :=
  path (face J) hinv route1575 (by decide +kernel)

/-- n = 4605910 (mod 8388608): B = 5306008402 (mod 9663676416), clock 30, endpoint 70906637 + 129140163 z. -/
def route1576 : Chain :=
  ⟨⟨5306008402, 9663676416⟩, 30, [], 30⟩

theorem line1576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5306008402 9663676416 :=
  path (face J) hinv route1576 (by decide +kernel)

/-- n = 4606518 (mod 8388608): B = 5306708818 (mod 9663676416), clock 30, endpoint 70915997 + 129140163 z. -/
def route1577 : Chain :=
  ⟨⟨5306708818, 9663676416⟩, 30, [], 30⟩

theorem line1577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5306708818 9663676416 :=
  path (face J) hinv route1577 (by decide +kernel)

/-- n = 4607214 (mod 8388608): B = 5307510610 (mod 9663676416), clock 30, endpoint 212780135 + 387420489 z. -/
def route1578 : Chain :=
  ⟨⟨5307510610, 9663676416⟩, 30, [], 30⟩

theorem line1578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5307510610 9663676416 :=
  path (face J) hinv route1578 (by decide +kernel)

/-- n = 4607463 (mod 8388608): B = 5307797458 (mod 9663676416), clock 30, endpoint 212791637 + 387420489 z. -/
def route1579 : Chain :=
  ⟨⟨5307797458, 9663676416⟩, 30, [], 30⟩

theorem line1579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5307797458 9663676416 :=
  path (face J) hinv route1579 (by decide +kernel)

/-- n = 4607640 (mod 8388608): B = 5308001362 (mod 9663676416), clock 30, endpoint 1915198271 + 3486784401 z. -/
def route1580 : Chain :=
  ⟨⟨5308001362, 9663676416⟩, 30, [], 30⟩

theorem line1580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5308001362 9663676416 :=
  path (face J) hinv route1580 (by decide +kernel)

/-- n = 4607751 (mod 8388608): B = 5308129234 (mod 9663676416), clock 30, endpoint 638414804 + 1162261467 z. -/
def route1581 : Chain :=
  ⟨⟨5308129234, 9663676416⟩, 30, [], 30⟩

theorem line1581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5308129234 9663676416 :=
  path (face J) hinv route1581 (by decide +kernel)

/-- n = 4607785 (mod 8388608): B = 5308168402 (mod 9663676416), clock 30, endpoint 212806505 + 387420489 z. -/
def route1582 : Chain :=
  ⟨⟨5308168402, 9663676416⟩, 30, [], 30⟩

theorem line1582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5308168402 9663676416 :=
  path (face J) hinv route1582 (by decide +kernel)

/-- n = 4608241 (mod 8388608): B = 5308693714 (mod 9663676416), clock 30, endpoint 212827565 + 387420489 z. -/
def route1583 : Chain :=
  ⟨⟨5308693714, 9663676416⟩, 30, [], 30⟩

theorem line1583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5308693714 9663676416 :=
  path (face J) hinv route1583 (by decide +kernel)

/-- n = 4608415 (mod 8388608): B = 5308894162 (mod 9663676416), clock 30, endpoint 638506802 + 1162261467 z. -/
def route1584 : Chain :=
  ⟨⟨5308894162, 9663676416⟩, 30, [], 30⟩

theorem line1584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5308894162 9663676416 :=
  path (face J) hinv route1584 (by decide +kernel)

/-- n = 4609119 (mod 8388608): B = 5309705170 (mod 9663676416), clock 30, endpoint 1915813028 + 3486784401 z. -/
def route1585 : Chain :=
  ⟨⟨5309705170, 9663676416⟩, 30, [], 30⟩

theorem line1585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5309705170 9663676416 :=
  path (face J) hinv route1585 (by decide +kernel)

/-- n = 4609157 (mod 8388608): B = 5309748946 (mod 9663676416), clock 30, endpoint 638609609 + 1162261467 z. -/
def route1586 : Chain :=
  ⟨⟨5309748946, 9663676416⟩, 30, [], 30⟩

theorem line1586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5309748946 9663676416 :=
  path (face J) hinv route1586 (by decide +kernel)

/-- n = 4609256 (mod 8388608): B = 5309862994 (mod 9663676416), clock 30, endpoint 638623325 + 1162261467 z. -/
def route1587 : Chain :=
  ⟨⟨5309862994, 9663676416⟩, 30, [], 30⟩

theorem line1587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5309862994 9663676416 :=
  path (face J) hinv route1587 (by decide +kernel)

/-- n = 4609886 (mod 8388608): B = 5310588754 (mod 9663676416), clock 30, endpoint 638710616 + 1162261467 z. -/
def route1588 : Chain :=
  ⟨⟨5310588754, 9663676416⟩, 30, [], 30⟩

theorem line1588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5310588754 9663676416 :=
  path (face J) hinv route1588 (by decide +kernel)

/-- n = 4610103 (mod 8388608): B = 5310838738 (mod 9663676416), clock 30, endpoint 212913560 + 387420489 z. -/
def route1589 : Chain :=
  ⟨⟨5310838738, 9663676416⟩, 30, [], 30⟩

theorem line1589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5310838738 9663676416 :=
  path (face J) hinv route1589 (by decide +kernel)

/-- n = 4610206 (mod 8388608): B = 5310957394 (mod 9663676416), clock 30, endpoint 638754950 + 1162261467 z. -/
def route1590 : Chain :=
  ⟨⟨5310957394, 9663676416⟩, 30, [], 30⟩

theorem line1590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5310957394 9663676416 :=
  path (face J) hinv route1590 (by decide +kernel)

/-- n = 4610483 (mod 8388608): B = 5311276498 (mod 9663676416), clock 30, endpoint 212931110 + 387420489 z. -/
def route1591 : Chain :=
  ⟨⟨5311276498, 9663676416⟩, 30, [], 30⟩

theorem line1591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5311276498 9663676416 :=
  path (face J) hinv route1591 (by decide +kernel)

/-- n = 4610618 (mod 8388608): B = 5311432018 (mod 9663676416), clock 30, endpoint 1916436098 + 3486784401 z. -/
def route1592 : Chain :=
  ⟨⟨5311432018, 9663676416⟩, 30, [], 30⟩

theorem line1592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5311432018 9663676416 :=
  path (face J) hinv route1592 (by decide +kernel)

/-- n = 4610729 (mod 8388608): B = 5311559890 (mod 9663676416), clock 30, endpoint 70980824 + 129140163 z. -/
def route1593 : Chain :=
  ⟨⟨5311559890, 9663676416⟩, 30, [], 30⟩

theorem line1593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5311559890 9663676416 :=
  path (face J) hinv route1593 (by decide +kernel)

/-- n = 4610814 (mod 8388608): B = 5311657810 (mod 9663676416), clock 30, endpoint 638839190 + 1162261467 z. -/
def route1594 : Chain :=
  ⟨⟨5311657810, 9663676416⟩, 30, [], 30⟩

theorem line1594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5311657810 9663676416 :=
  path (face J) hinv route1594 (by decide +kernel)

/-- n = 4610863 (mod 8388608): B = 5311714258 (mod 9663676416), clock 30, endpoint 212948660 + 387420489 z. -/
def route1595 : Chain :=
  ⟨⟨5311714258, 9663676416⟩, 30, [], 30⟩

theorem line1595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5311714258 9663676416 :=
  path (face J) hinv route1595 (by decide +kernel)

/-- n = 4611079 (mod 8388608): B = 5311963090 (mod 9663676416), clock 30, endpoint 1916627717 + 3486784401 z. -/
def route1596 : Chain :=
  ⟨⟨5311963090, 9663676416⟩, 30, [], 30⟩

theorem line1596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5311963090 9663676416 :=
  path (face J) hinv route1596 (by decide +kernel)

/-- n = 4611641 (mod 8388608): B = 5312610514 (mod 9663676416), clock 30, endpoint 70994864 + 129140163 z. -/
def route1597 : Chain :=
  ⟨⟨5312610514, 9663676416⟩, 30, [], 30⟩

theorem line1597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5312610514 9663676416 :=
  path (face J) hinv route1597 (by decide +kernel)

/-- n = 4611658 (mod 8388608): B = 5312630098 (mod 9663676416), clock 30, endpoint 5750605145 + 10460353203 z. -/
def route1598 : Chain :=
  ⟨⟨5312630098, 9663676416⟩, 30, [], 30⟩

theorem line1598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5312630098 9663676416 :=
  path (face J) hinv route1598 (by decide +kernel)

/-- n = 4611755 (mod 8388608): B = 5312741842 (mod 9663676416), clock 30, endpoint 70996619 + 129140163 z. -/
def route1599 : Chain :=
  ⟨⟨5312741842, 9663676416⟩, 30, [], 30⟩

theorem line1599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5312741842 9663676416 :=
  path (face J) hinv route1599 (by decide +kernel)

/-- n = 4611845 (mod 8388608): B = 5312845522 (mod 9663676416), clock 30, endpoint 70998005 + 129140163 z. -/
def route1600 : Chain :=
  ⟨⟨5312845522, 9663676416⟩, 30, [], 30⟩

theorem line1600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5312845522 9663676416 :=
  path (face J) hinv route1600 (by decide +kernel)

/-- n = 4612152 (mod 8388608): B = 5313199186 (mod 9663676416), clock 30, endpoint 5751221150 + 10460353203 z. -/
def route1601 : Chain :=
  ⟨⟨5313199186, 9663676416⟩, 30, [], 30⟩

theorem line1601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5313199186 9663676416 :=
  path (face J) hinv route1601 (by decide +kernel)

/-- n = 4612406 (mod 8388608): B = 5313491794 (mod 9663676416), clock 30, endpoint 213019922 + 387420489 z. -/
def route1602 : Chain :=
  ⟨⟨5313491794, 9663676416⟩, 30, [], 30⟩

theorem line1602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5313491794 9663676416 :=
  path (face J) hinv route1602 (by decide +kernel)

/-- n = 4612469 (mod 8388608): B = 5313564370 (mod 9663676416), clock 30, endpoint 7889735 + 14348907 z. -/
def route1603 : Chain :=
  ⟨⟨5313564370, 9663676416⟩, 30, [], 30⟩

theorem line1603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5313564370 9663676416 :=
  path (face J) hinv route1603 (by decide +kernel)

/-- n = 4612679 (mod 8388608): B = 5313806290 (mod 9663676416), clock 30, endpoint 213032531 + 387420489 z. -/
def route1604 : Chain :=
  ⟨⟨5313806290, 9663676416⟩, 30, [], 30⟩

theorem line1604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5313806290 9663676416 :=
  path (face J) hinv route1604 (by decide +kernel)

/-- n = 4613009 (mod 8388608): B = 5314186450 (mod 9663676416), clock 30, endpoint 71015924 + 129140163 z. -/
def route1605 : Chain :=
  ⟨⟨5314186450, 9663676416⟩, 30, [], 30⟩

theorem line1605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5314186450 9663676416 :=
  path (face J) hinv route1605 (by decide +kernel)

/-- n = 4613767 (mod 8388608): B = 5315059666 (mod 9663676416), clock 30, endpoint 1917745004 + 3486784401 z. -/
def route1606 : Chain :=
  ⟨⟨5315059666, 9663676416⟩, 30, [], 30⟩

theorem line1606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5315059666 9663676416 :=
  path (face J) hinv route1606 (by decide +kernel)

/-- n = 4613933 (mod 8388608): B = 5315250898 (mod 9663676416), clock 30, endpoint 213090446 + 387420489 z. -/
def route1607 : Chain :=
  ⟨⟨5315250898, 9663676416⟩, 30, [], 30⟩

theorem line1607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5315250898 9663676416 :=
  path (face J) hinv route1607 (by decide +kernel)

/-- n = 4614101 (mod 8388608): B = 5315444434 (mod 9663676416), clock 30, endpoint 213098204 + 387420489 z. -/
def route1608 : Chain :=
  ⟨⟨5315444434, 9663676416⟩, 30, [], 30⟩

theorem line1608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5315444434 9663676416 :=
  path (face J) hinv route1608 (by decide +kernel)

/-- n = 4614192 (mod 8388608): B = 5315549266 (mod 9663676416), clock 30, endpoint 213102407 + 387420489 z. -/
def route1609 : Chain :=
  ⟨⟨5315549266, 9663676416⟩, 30, [], 30⟩

theorem line1609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5315549266 9663676416 :=
  path (face J) hinv route1609 (by decide +kernel)

/-- n = 4614605 (mod 8388608): B = 5316025042 (mod 9663676416), clock 30, endpoint 71040494 + 129140163 z. -/
def route1610 : Chain :=
  ⟨⟨5316025042, 9663676416⟩, 30, [], 30⟩

theorem line1610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5316025042 9663676416 :=
  path (face J) hinv route1610 (by decide +kernel)

/-- n = 4614634 (mod 8388608): B = 5316058450 (mod 9663676416), clock 30, endpoint 639368459 + 1162261467 z. -/
def route1611 : Chain :=
  ⟨⟨5316058450, 9663676416⟩, 30, [], 30⟩

theorem line1611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5316058450 9663676416 :=
  path (face J) hinv route1611 (by decide +kernel)

/-- n = 4615294 (mod 8388608): B = 5316818770 (mod 9663676416), clock 30, endpoint 213153302 + 387420489 z. -/
def route1612 : Chain :=
  ⟨⟨5316818770, 9663676416⟩, 30, [], 30⟩

theorem line1612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5316818770 9663676416 :=
  path (face J) hinv route1612 (by decide +kernel)

/-- n = 4615606 (mod 8388608): B = 5317178194 (mod 9663676416), clock 30, endpoint 213167711 + 387420489 z. -/
def route1613 : Chain :=
  ⟨⟨5317178194, 9663676416⟩, 30, [], 30⟩

theorem line1613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5317178194 9663676416 :=
  path (face J) hinv route1613 (by decide +kernel)

/-- n = 4615614 (mod 8388608): B = 5317187410 (mod 9663676416), clock 30, endpoint 1918512722 + 3486784401 z. -/
def route1614 : Chain :=
  ⟨⟨5317187410, 9663676416⟩, 30, [], 30⟩

theorem line1614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5317187410 9663676416 :=
  path (face J) hinv route1614 (by decide +kernel)

/-- n = 4615832 (mod 8388608): B = 5317438546 (mod 9663676416), clock 30, endpoint 1918603334 + 3486784401 z. -/
def route1615 : Chain :=
  ⟨⟨5317438546, 9663676416⟩, 30, [], 30⟩

theorem line1615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5317438546 9663676416 :=
  path (face J) hinv route1615 (by decide +kernel)

/-- n = 4615914 (mod 8388608): B = 5317533010 (mod 9663676416), clock 30, endpoint 639545807 + 1162261467 z. -/
def route1616 : Chain :=
  ⟨⟨5317533010, 9663676416⟩, 30, [], 30⟩

theorem line1616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5317533010 9663676416 :=
  path (face J) hinv route1616 (by decide +kernel)

/-- n = 4616024 (mod 8388608): B = 5317659730 (mod 9663676416), clock 30, endpoint 213187016 + 387420489 z. -/
def route1617 : Chain :=
  ⟨⟨5317659730, 9663676416⟩, 30, [], 30⟩

theorem line1617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5317659730 9663676416 :=
  path (face J) hinv route1617 (by decide +kernel)

/-- n = 4616100 (mod 8388608): B = 5317747282 (mod 9663676416), clock 30, endpoint 213190526 + 387420489 z. -/
def route1618 : Chain :=
  ⟨⟨5317747282, 9663676416⟩, 30, [], 30⟩

theorem line1618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5317747282 9663676416 :=
  path (face J) hinv route1618 (by decide +kernel)

/-- n = 4616122 (mod 8388608): B = 5317772626 (mod 9663676416), clock 30, endpoint 639574625 + 1162261467 z. -/
def route1619 : Chain :=
  ⟨⟨5317772626, 9663676416⟩, 30, [], 30⟩

theorem line1619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5317772626 9663676416 :=
  path (face J) hinv route1619 (by decide +kernel)

/-- n = 4616510 (mod 8388608): B = 5318219602 (mod 9663676416), clock 30, endpoint 213209462 + 387420489 z. -/
def route1620 : Chain :=
  ⟨⟨5318219602, 9663676416⟩, 30, [], 30⟩

theorem line1620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5318219602 9663676416 :=
  path (face J) hinv route1620 (by decide +kernel)

/-- n = 4616543 (mod 8388608): B = 5318257618 (mod 9663676416), clock 30, endpoint 71070329 + 129140163 z. -/
def route1621 : Chain :=
  ⟨⟨5318257618, 9663676416⟩, 30, [], 30⟩

theorem line1621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5318257618 9663676416 :=
  path (face J) hinv route1621 (by decide +kernel)

/-- n = 4616750 (mod 8388608): B = 5318496082 (mod 9663676416), clock 30, endpoint 639661637 + 1162261467 z. -/
def route1622 : Chain :=
  ⟨⟨5318496082, 9663676416⟩, 30, [], 30⟩

theorem line1622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5318496082 9663676416 :=
  path (face J) hinv route1622 (by decide +kernel)

/-- n = 4616834 (mod 8388608): B = 5318592850 (mod 9663676416), clock 30, endpoint 5757059468 + 10460353203 z. -/
def route1623 : Chain :=
  ⟨⟨5318592850, 9663676416⟩, 30, [], 30⟩

theorem line1623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5318592850 9663676416 :=
  path (face J) hinv route1623 (by decide +kernel)

/-- n = 4616953 (mod 8388608): B = 5318729938 (mod 9663676416), clock 30, endpoint 23692214 + 43046721 z. -/
def route1624 : Chain :=
  ⟨⟨5318729938, 9663676416⟩, 30, [], 30⟩

theorem line1624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5318729938 9663676416 :=
  path (face J) hinv route1624 (by decide +kernel)

/-- n = 4617300 (mod 8388608): B = 5319129682 (mod 9663676416), clock 30, endpoint 639737840 + 1162261467 z. -/
def route1625 : Chain :=
  ⟨⟨5319129682, 9663676416⟩, 30, [], 30⟩

theorem line1625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5319129682 9663676416 :=
  path (face J) hinv route1625 (by decide +kernel)

/-- n = 4617457 (mod 8388608): B = 5319310546 (mod 9663676416), clock 30, endpoint 639759593 + 1162261467 z. -/
def route1626 : Chain :=
  ⟨⟨5319310546, 9663676416⟩, 30, [], 30⟩

theorem line1626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5319310546 9663676416 :=
  path (face J) hinv route1626 (by decide +kernel)

/-- n = 4617718 (mod 8388608): B = 5319611218 (mod 9663676416), clock 30, endpoint 639795755 + 1162261467 z. -/
def route1627 : Chain :=
  ⟨⟨5319611218, 9663676416⟩, 30, [], 30⟩

theorem line1627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5319611218 9663676416 :=
  path (face J) hinv route1627 (by decide +kernel)

/-- n = 4618259 (mod 8388608): B = 5320234450 (mod 9663676416), clock 30, endpoint 1919612135 + 3486784401 z. -/
def route1628 : Chain :=
  ⟨⟨5320234450, 9663676416⟩, 30, [], 30⟩

theorem line1628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5320234450 9663676416 :=
  path (face J) hinv route1628 (by decide +kernel)

/-- n = 4618332 (mod 8388608): B = 5320318546 (mod 9663676416), clock 30, endpoint 213293609 + 387420489 z. -/
def route1629 : Chain :=
  ⟨⟨5320318546, 9663676416⟩, 30, [], 30⟩

theorem line1629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5320318546 9663676416 :=
  path (face J) hinv route1629 (by decide +kernel)

/-- n = 4619220 (mod 8388608): B = 5321341522 (mod 9663676416), clock 30, endpoint 640003862 + 1162261467 z. -/
def route1630 : Chain :=
  ⟨⟨5321341522, 9663676416⟩, 30, [], 30⟩

theorem line1630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5321341522 9663676416 :=
  path (face J) hinv route1630 (by decide +kernel)

/-- n = 4619254 (mod 8388608): B = 5321380690 (mod 9663676416), clock 30, endpoint 23704022 + 43046721 z. -/
def route1631 : Chain :=
  ⟨⟨5321380690, 9663676416⟩, 30, [], 30⟩

theorem line1631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5321380690 9663676416 :=
  path (face J) hinv route1631 (by decide +kernel)

/-- n = 4619723 (mod 8388608): B = 5321920978 (mod 9663676416), clock 30, endpoint 213357851 + 387420489 z. -/
def route1632 : Chain :=
  ⟨⟨5321920978, 9663676416⟩, 30, [], 30⟩

theorem line1632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5321920978 9663676416 :=
  path (face J) hinv route1632 (by decide +kernel)

/-- n = 4620168 (mod 8388608): B = 5322433618 (mod 9663676416), clock 30, endpoint 640135208 + 1162261467 z. -/
def route1633 : Chain :=
  ⟨⟨5322433618, 9663676416⟩, 30, [], 30⟩

theorem line1633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5322433618 9663676416 :=
  path (face J) hinv route1633 (by decide +kernel)

/-- n = 4620196 (mod 8388608): B = 5322465874 (mod 9663676416), clock 30, endpoint 213379697 + 387420489 z. -/
def route1634 : Chain :=
  ⟨⟨5322465874, 9663676416⟩, 30, [], 30⟩

theorem line1634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5322465874 9663676416 :=
  path (face J) hinv route1634 (by decide +kernel)

/-- n = 4620532 (mod 8388608): B = 5322852946 (mod 9663676416), clock 30, endpoint 640185641 + 1162261467 z. -/
def route1635 : Chain :=
  ⟨⟨5322852946, 9663676416⟩, 30, [], 30⟩

theorem line1635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5322852946 9663676416 :=
  path (face J) hinv route1635 (by decide +kernel)

/-- n = 4620695 (mod 8388608): B = 5323040722 (mod 9663676416), clock 30, endpoint 5761874027 + 10460353203 z. -/
def route1636 : Chain :=
  ⟨⟨5323040722, 9663676416⟩, 30, [], 30⟩

theorem line1636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5323040722 9663676416 :=
  path (face J) hinv route1636 (by decide +kernel)

/-- n = 4620758 (mod 8388608): B = 5323113298 (mod 9663676416), clock 30, endpoint 1920650861 + 3486784401 z. -/
def route1637 : Chain :=
  ⟨⟨5323113298, 9663676416⟩, 30, [], 30⟩

theorem line1637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5323113298 9663676416 :=
  path (face J) hinv route1637 (by decide +kernel)

/-- n = 4621056 (mod 8388608): B = 5323456594 (mod 9663676416), clock 30, endpoint 1920774728 + 3486784401 z. -/
def route1638 : Chain :=
  ⟨⟨5323456594, 9663676416⟩, 30, [], 30⟩

theorem line1638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5323456594 9663676416 :=
  path (face J) hinv route1638 (by decide +kernel)

/-- n = 4621336 (mod 8388608): B = 5323779154 (mod 9663676416), clock 30, endpoint 640297037 + 1162261467 z. -/
def route1639 : Chain :=
  ⟨⟨5323779154, 9663676416⟩, 30, [], 30⟩

theorem line1639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5323779154 9663676416 :=
  path (face J) hinv route1639 (by decide +kernel)

/-- n = 4621499 (mod 8388608): B = 5323966930 (mod 9663676416), clock 30, endpoint 23715542 + 43046721 z. -/
def route1640 : Chain :=
  ⟨⟨5323966930, 9663676416⟩, 30, [], 30⟩

theorem line1640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5323966930 9663676416 :=
  path (face J) hinv route1640 (by decide +kernel)

/-- n = 4621854 (mod 8388608): B = 5324375890 (mod 9663676416), clock 30, endpoint 1921106423 + 3486784401 z. -/
def route1641 : Chain :=
  ⟨⟨5324375890, 9663676416⟩, 30, [], 30⟩

theorem line1641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5324375890 9663676416 :=
  path (face J) hinv route1641 (by decide +kernel)

/-- n = 4622697 (mod 8388608): B = 5325347026 (mod 9663676416), clock 30, endpoint 213495203 + 387420489 z. -/
def route1642 : Chain :=
  ⟨⟨5325347026, 9663676416⟩, 30, [], 30⟩

theorem line1642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5325347026 9663676416 :=
  path (face J) hinv route1642 (by decide +kernel)

/-- n = 4623001 (mod 8388608): B = 5325697234 (mod 9663676416), clock 30, endpoint 213509243 + 387420489 z. -/
def route1643 : Chain :=
  ⟨⟨5325697234, 9663676416⟩, 30, [], 30⟩

theorem line1643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5325697234 9663676416 :=
  path (face J) hinv route1643 (by decide +kernel)

/-- n = 4623115 (mod 8388608): B = 5325828562 (mod 9663676416), clock 30, endpoint 213514508 + 387420489 z. -/
def route1644 : Chain :=
  ⟨⟨5325828562, 9663676416⟩, 30, [], 30⟩

theorem line1644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5325828562 9663676416 :=
  path (face J) hinv route1644 (by decide +kernel)

/-- n = 4623155 (mod 8388608): B = 5325874642 (mod 9663676416), clock 30, endpoint 640549064 + 1162261467 z. -/
def route1645 : Chain :=
  ⟨⟨5325874642, 9663676416⟩, 30, [], 30⟩

theorem line1645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5325874642 9663676416 :=
  path (face J) hinv route1645 (by decide +kernel)

/-- n = 4623278 (mod 8388608): B = 5326016338 (mod 9663676416), clock 30, endpoint 1921698317 + 3486784401 z. -/
def route1646 : Chain :=
  ⟨⟨5326016338, 9663676416⟩, 30, [], 30⟩

theorem line1646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5326016338 9663676416 :=
  path (face J) hinv route1646 (by decide +kernel)

/-- n = 4623519 (mod 8388608): B = 5326293970 (mod 9663676416), clock 30, endpoint 640599497 + 1162261467 z. -/
def route1647 : Chain :=
  ⟨⟨5326293970, 9663676416⟩, 30, [], 30⟩

theorem line1647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5326293970 9663676416 :=
  path (face J) hinv route1647 (by decide +kernel)

/-- n = 4623747 (mod 8388608): B = 5326556626 (mod 9663676416), clock 30, endpoint 640631087 + 1162261467 z. -/
def route1648 : Chain :=
  ⟨⟨5326556626, 9663676416⟩, 30, [], 30⟩

theorem line1648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5326556626 9663676416 :=
  path (face J) hinv route1648 (by decide +kernel)

/-- n = 4624043 (mod 8388608): B = 5326897618 (mod 9663676416), clock 30, endpoint 1922016296 + 3486784401 z. -/
def route1649 : Chain :=
  ⟨⟨5326897618, 9663676416⟩, 30, [], 30⟩

theorem line1649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5326897618 9663676416 :=
  path (face J) hinv route1649 (by decide +kernel)

/-- n = 4624121 (mod 8388608): B = 5326987474 (mod 9663676416), clock 30, endpoint 23728997 + 43046721 z. -/
def route1650 : Chain :=
  ⟨⟨5326987474, 9663676416⟩, 30, [], 30⟩

theorem line1650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5326987474 9663676416 :=
  path (face J) hinv route1650 (by decide +kernel)

/-- n = 4624179 (mod 8388608): B = 5327054290 (mod 9663676416), clock 30, endpoint 213563648 + 387420489 z. -/
def route1651 : Chain :=
  ⟨⟨5327054290, 9663676416⟩, 30, [], 30⟩

theorem line1651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5327054290 9663676416 :=
  path (face J) hinv route1651 (by decide +kernel)

/-- n = 4624339 (mod 8388608): B = 5327238610 (mod 9663676416), clock 30, endpoint 213571037 + 387420489 z. -/
def route1652 : Chain :=
  ⟨⟨5327238610, 9663676416⟩, 30, [], 30⟩

theorem line1652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5327238610 9663676416 :=
  path (face J) hinv route1652 (by decide +kernel)

/-- n = 4624495 (mod 8388608): B = 5327418322 (mod 9663676416), clock 30, endpoint 640734725 + 1162261467 z. -/
def route1653 : Chain :=
  ⟨⟨5327418322, 9663676416⟩, 30, [], 30⟩

theorem line1653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5327418322 9663676416 :=
  path (face J) hinv route1653 (by decide +kernel)

/-- n = 4624597 (mod 8388608): B = 5327535826 (mod 9663676416), clock 30, endpoint 213582953 + 387420489 z. -/
def route1654 : Chain :=
  ⟨⟨5327535826, 9663676416⟩, 30, [], 30⟩

theorem line1654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5327535826 9663676416 :=
  path (face J) hinv route1654 (by decide +kernel)

/-- n = 4624703 (mod 8388608): B = 5327657938 (mod 9663676416), clock 30, endpoint 640763543 + 1162261467 z. -/
def route1655 : Chain :=
  ⟨⟨5327657938, 9663676416⟩, 30, [], 30⟩

theorem line1655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5327657938 9663676416 :=
  path (face J) hinv route1655 (by decide +kernel)

/-- n = 4625159 (mod 8388608): B = 5328183250 (mod 9663676416), clock 30, endpoint 640826723 + 1162261467 z. -/
def route1656 : Chain :=
  ⟨⟨5328183250, 9663676416⟩, 30, [], 30⟩

theorem line1656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5328183250 9663676416 :=
  path (face J) hinv route1656 (by decide +kernel)

/-- n = 4625202 (mod 8388608): B = 5328232786 (mod 9663676416), clock 30, endpoint 640832681 + 1162261467 z. -/
def route1657 : Chain :=
  ⟨⟨5328232786, 9663676416⟩, 30, [], 30⟩

theorem line1657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5328232786 9663676416 :=
  path (face J) hinv route1657 (by decide +kernel)

/-- n = 4625407 (mod 8388608): B = 5328468946 (mod 9663676416), clock 30, endpoint 640861085 + 1162261467 z. -/
def route1658 : Chain :=
  ⟨⟨5328468946, 9663676416⟩, 30, [], 30⟩

theorem line1658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5328468946 9663676416 :=
  path (face J) hinv route1658 (by decide +kernel)

/-- n = 4626034 (mod 8388608): B = 5329191250 (mod 9663676416), clock 30, endpoint 213649319 + 387420489 z. -/
def route1659 : Chain :=
  ⟨⟨5329191250, 9663676416⟩, 30, [], 30⟩

theorem line1659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5329191250 9663676416 :=
  path (face J) hinv route1659 (by decide +kernel)

/-- n = 4626629 (mod 8388608): B = 5329876690 (mod 9663676416), clock 30, endpoint 23741867 + 43046721 z. -/
def route1660 : Chain :=
  ⟨⟨5329876690, 9663676416⟩, 30, [], 30⟩

theorem line1660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5329876690 9663676416 :=
  path (face J) hinv route1660 (by decide +kernel)

/-- n = 4626870 (mod 8388608): B = 5330154322 (mod 9663676416), clock 30, endpoint 213687929 + 387420489 z. -/
def route1661 : Chain :=
  ⟨⟨5330154322, 9663676416⟩, 30, [], 30⟩

theorem line1661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5330154322 9663676416 :=
  path (face J) hinv route1661 (by decide +kernel)

/-- n = 4627335 (mod 8388608): B = 5330690002 (mod 9663676416), clock 30, endpoint 71236469 + 129140163 z. -/
def route1662 : Chain :=
  ⟨⟨5330690002, 9663676416⟩, 30, [], 30⟩

theorem line1662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5330690002 9663676416 :=
  path (face J) hinv route1662 (by decide +kernel)

/-- n = 4627435 (mod 8388608): B = 5330805202 (mod 9663676416), clock 30, endpoint 71238008 + 129140163 z. -/
def route1663 : Chain :=
  ⟨⟨5330805202, 9663676416⟩, 30, [], 30⟩

theorem line1663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5330805202 9663676416 :=
  path (face J) hinv route1663 (by decide +kernel)

/-- n = 4627505 (mod 8388608): B = 5330885842 (mod 9663676416), clock 30, endpoint 641151767 + 1162261467 z. -/
def route1664 : Chain :=
  ⟨⟨5330885842, 9663676416⟩, 30, [], 30⟩

theorem line1664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5330885842 9663676416 :=
  path (face J) hinv route1664 (by decide +kernel)

/-- n = 4627877 (mod 8388608): B = 5331314386 (mod 9663676416), clock 30, endpoint 641203310 + 1162261467 z. -/
def route1665 : Chain :=
  ⟨⟨5331314386, 9663676416⟩, 30, [], 30⟩

theorem line1665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5331314386 9663676416 :=
  path (face J) hinv route1665 (by decide +kernel)

/-- n = 4628098 (mod 8388608): B = 5331568978 (mod 9663676416), clock 30, endpoint 5771105354 + 10460353203 z. -/
def route1666 : Chain :=
  ⟨⟨5331568978, 9663676416⟩, 30, [], 30⟩

theorem line1666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5331568978 9663676416 :=
  path (face J) hinv route1666 (by decide +kernel)

/-- n = 4628613 (mod 8388608): B = 5332162258 (mod 9663676416), clock 30, endpoint 71256143 + 129140163 z. -/
def route1667 : Chain :=
  ⟨⟨5332162258, 9663676416⟩, 30, [], 30⟩

theorem line1667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5332162258 9663676416 :=
  path (face J) hinv route1667 (by decide +kernel)

/-- n = 4628657 (mod 8388608): B = 5332212946 (mod 9663676416), clock 30, endpoint 641311379 + 1162261467 z. -/
def route1668 : Chain :=
  ⟨⟨5332212946, 9663676416⟩, 30, [], 30⟩

theorem line1668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5332212946 9663676416 :=
  path (face J) hinv route1668 (by decide +kernel)

/-- n = 4628679 (mod 8388608): B = 5332238290 (mod 9663676416), clock 30, endpoint 213771476 + 387420489 z. -/
def route1669 : Chain :=
  ⟨⟨5332238290, 9663676416⟩, 30, [], 30⟩

theorem line1669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5332238290 9663676416 :=
  path (face J) hinv route1669 (by decide +kernel)

/-- n = 4629515 (mod 8388608): B = 5333201362 (mod 9663676416), clock 30, endpoint 213810086 + 387420489 z. -/
def route1670 : Chain :=
  ⟨⟨5333201362, 9663676416⟩, 30, [], 30⟩

theorem line1670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5333201362 9663676416 :=
  path (face J) hinv route1670 (by decide +kernel)

/-- n = 4629525 (mod 8388608): B = 5333212882 (mod 9663676416), clock 30, endpoint 71270183 + 129140163 z. -/
def route1671 : Chain :=
  ⟨⟨5333212882, 9663676416⟩, 30, [], 30⟩

theorem line1671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5333212882 9663676416 :=
  path (face J) hinv route1671 (by decide +kernel)

/-- n = 4629875 (mod 8388608): B = 5333616082 (mod 9663676416), clock 30, endpoint 1924440407 + 3486784401 z. -/
def route1672 : Chain :=
  ⟨⟨5333616082, 9663676416⟩, 30, [], 30⟩

theorem line1672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5333616082 9663676416 :=
  path (face J) hinv route1672 (by decide +kernel)

/-- n = 4630944 (mod 8388608): B = 5334847570 (mod 9663676416), clock 30, endpoint 213876083 + 387420489 z. -/
def route1673 : Chain :=
  ⟨⟨5334847570, 9663676416⟩, 30, [], 30⟩

theorem line1673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5334847570 9663676416 :=
  path (face J) hinv route1673 (by decide +kernel)

/-- n = 4631475 (mod 8388608): B = 5335459282 (mod 9663676416), clock 30, endpoint 213900608 + 387420489 z. -/
def route1674 : Chain :=
  ⟨⟨5335459282, 9663676416⟩, 30, [], 30⟩

theorem line1674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5335459282 9663676416 :=
  path (face J) hinv route1674 (by decide +kernel)

/-- n = 4631575 (mod 8388608): B = 5335574482 (mod 9663676416), clock 30, endpoint 1925147027 + 3486784401 z. -/
def route1675 : Chain :=
  ⟨⟨5335574482, 9663676416⟩, 30, [], 30⟩

theorem line1675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5335574482 9663676416 :=
  path (face J) hinv route1675 (by decide +kernel)

/-- n = 4631746 (mod 8388608): B = 5335771474 (mod 9663676416), clock 30, endpoint 641739368 + 1162261467 z. -/
def route1676 : Chain :=
  ⟨⟨5335771474, 9663676416⟩, 30, [], 30⟩

theorem line1676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5335771474 9663676416 :=
  path (face J) hinv route1676 (by decide +kernel)

/-- n = 4631781 (mod 8388608): B = 5335811794 (mod 9663676416), clock 30, endpoint 71304914 + 129140163 z. -/
def route1677 : Chain :=
  ⟨⟨5335811794, 9663676416⟩, 30, [], 30⟩

theorem line1677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5335811794 9663676416 :=
  path (face J) hinv route1677 (by decide +kernel)

/-- n = 4631910 (mod 8388608): B = 5335960402 (mod 9663676416), clock 30, endpoint 641762090 + 1162261467 z. -/
def route1678 : Chain :=
  ⟨⟨5335960402, 9663676416⟩, 30, [], 30⟩

theorem line1678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5335960402 9663676416 :=
  path (face J) hinv route1678 (by decide +kernel)

/-- n = 4632008 (mod 8388608): B = 5336073298 (mod 9663676416), clock 30, endpoint 213925223 + 387420489 z. -/
def route1679 : Chain :=
  ⟨⟨5336073298, 9663676416⟩, 30, [], 30⟩

theorem line1679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5336073298 9663676416 :=
  path (face J) hinv route1679 (by decide +kernel)

/-- n = 4632562 (mod 8388608): B = 5336711506 (mod 9663676416), clock 30, endpoint 641852426 + 1162261467 z. -/
def route1680 : Chain :=
  ⟨⟨5336711506, 9663676416⟩, 30, [], 30⟩

theorem line1680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5336711506 9663676416 :=
  path (face J) hinv route1680 (by decide +kernel)

/-- n = 4632692 (mod 8388608): B = 5336861266 (mod 9663676416), clock 30, endpoint 213956813 + 387420489 z. -/
def route1681 : Chain :=
  ⟨⟨5336861266, 9663676416⟩, 30, [], 30⟩

theorem line1681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5336861266 9663676416 :=
  path (face J) hinv route1681 (by decide +kernel)

/-- n = 4633023 (mod 8388608): B = 5337242578 (mod 9663676416), clock 30, endpoint 641916299 + 1162261467 z. -/
def route1682 : Chain :=
  ⟨⟨5337242578, 9663676416⟩, 30, [], 30⟩

theorem line1682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5337242578 9663676416 :=
  path (face J) hinv route1682 (by decide +kernel)

/-- n = 4633832 (mod 8388608): B = 5338174546 (mod 9663676416), clock 30, endpoint 214009463 + 387420489 z. -/
def route1683 : Chain :=
  ⟨⟨5338174546, 9663676416⟩, 30, [], 30⟩

theorem line1683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5338174546 9663676416 :=
  path (face J) hinv route1683 (by decide +kernel)

/-- n = 4633859 (mod 8388608): B = 5338205650 (mod 9663676416), clock 30, endpoint 642032129 + 1162261467 z. -/
def route1684 : Chain :=
  ⟨⟨5338205650, 9663676416⟩, 30, [], 30⟩

theorem line1684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5338205650 9663676416 :=
  path (face J) hinv route1684 (by decide +kernel)

/-- n = 4633969 (mod 8388608): B = 5338332370 (mod 9663676416), clock 30, endpoint 214015790 + 387420489 z. -/
def route1685 : Chain :=
  ⟨⟨5338332370, 9663676416⟩, 30, [], 30⟩

theorem line1685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5338332370 9663676416 :=
  path (face J) hinv route1685 (by decide +kernel)

/-- n = 4634094 (mod 8388608): B = 5338476370 (mod 9663676416), clock 30, endpoint 642064688 + 1162261467 z. -/
def route1686 : Chain :=
  ⟨⟨5338476370, 9663676416⟩, 30, [], 30⟩

theorem line1686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5338476370 9663676416 :=
  path (face J) hinv route1686 (by decide +kernel)

/-- n = 4634775 (mod 8388608): B = 5339260882 (mod 9663676416), clock 30, endpoint 1926477128 + 3486784401 z. -/
def route1687 : Chain :=
  ⟨⟨5339260882, 9663676416⟩, 30, [], 30⟩

theorem line1687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5339260882 9663676416 :=
  path (face J) hinv route1687 (by decide +kernel)

/-- n = 4635026 (mod 8388608): B = 5339550034 (mod 9663676416), clock 30, endpoint 17339233106 + 31381059609 z. -/
def route1688 : Chain :=
  ⟨⟨5339550034, 9663676416⟩, 30, [], 30⟩

theorem line1688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5339550034 9663676416 :=
  path (face J) hinv route1688 (by decide +kernel)

/-- n = 4635039 (mod 8388608): B = 5339565010 (mod 9663676416), clock 30, endpoint 642195620 + 1162261467 z. -/
def route1689 : Chain :=
  ⟨⟨5339565010, 9663676416⟩, 30, [], 30⟩

theorem line1689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5339565010 9663676416 :=
  path (face J) hinv route1689 (by decide +kernel)

/-- n = 4635734 (mod 8388608): B = 5340365650 (mod 9663676416), clock 30, endpoint 642291914 + 1162261467 z. -/
def route1690 : Chain :=
  ⟨⟨5340365650, 9663676416⟩, 30, [], 30⟩

theorem line1690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5340365650 9663676416 :=
  path (face J) hinv route1690 (by decide +kernel)

/-- n = 4635848 (mod 8388608): B = 5340496978 (mod 9663676416), clock 30, endpoint 642307709 + 1162261467 z. -/
def route1691 : Chain :=
  ⟨⟨5340496978, 9663676416⟩, 30, [], 30⟩

theorem line1691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5340496978 9663676416 :=
  path (face J) hinv route1691 (by decide +kernel)

/-- n = 4636114 (mod 8388608): B = 5340803410 (mod 9663676416), clock 30, endpoint 642344564 + 1162261467 z. -/
def route1692 : Chain :=
  ⟨⟨5340803410, 9663676416⟩, 30, [], 30⟩

theorem line1692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5340803410 9663676416 :=
  path (face J) hinv route1692 (by decide +kernel)

/-- n = 4636152 (mod 8388608): B = 5340847186 (mod 9663676416), clock 30, endpoint 642349829 + 1162261467 z. -/
def route1693 : Chain :=
  ⟨⟨5340847186, 9663676416⟩, 30, [], 30⟩

theorem line1693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5340847186 9663676416 :=
  path (face J) hinv route1693 (by decide +kernel)

/-- n = 4636310 (mod 8388608): B = 5341029202 (mod 9663676416), clock 30, endpoint 214123907 + 387420489 z. -/
def route1694 : Chain :=
  ⟨⟨5341029202, 9663676416⟩, 30, [], 30⟩

theorem line1694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5341029202 9663676416 :=
  path (face J) hinv route1694 (by decide +kernel)

/-- n = 4636736 (mod 8388608): B = 5341519954 (mod 9663676416), clock 30, endpoint 1927292231 + 3486784401 z. -/
def route1695 : Chain :=
  ⟨⟨5341519954, 9663676416⟩, 30, [], 30⟩

theorem line1695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5341519954 9663676416 :=
  path (face J) hinv route1695 (by decide +kernel)

/-- n = 4636790 (mod 8388608): B = 5341582162 (mod 9663676416), clock 30, endpoint 71382026 + 129140163 z. -/
def route1696 : Chain :=
  ⟨⟨5341582162, 9663676416⟩, 30, [], 30⟩

theorem line1696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5341582162 9663676416 :=
  path (face J) hinv route1696 (by decide +kernel)

/-- n = 4636798 (mod 8388608): B = 5341591378 (mod 9663676416), clock 30, endpoint 642439334 + 1162261467 z. -/
def route1697 : Chain :=
  ⟨⟨5341591378, 9663676416⟩, 30, [], 30⟩

theorem line1697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5341591378 9663676416 :=
  path (face J) hinv route1697 (by decide +kernel)

/-- n = 4636990 (mod 8388608): B = 5341812562 (mod 9663676416), clock 30, endpoint 642465938 + 1162261467 z. -/
def route1698 : Chain :=
  ⟨⟨5341812562, 9663676416⟩, 30, [], 30⟩

theorem line1698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5341812562 9663676416 :=
  path (face J) hinv route1698 (by decide +kernel)

/-- n = 4637009 (mod 8388608): B = 5341834450 (mod 9663676416), clock 30, endpoint 214156190 + 387420489 z. -/
def route1699 : Chain :=
  ⟨⟨5341834450, 9663676416⟩, 30, [], 30⟩

theorem line1699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5341834450 9663676416 :=
  path (face J) hinv route1699 (by decide +kernel)

/-- n = 4637230 (mod 8388608): B = 5342089042 (mod 9663676416), clock 30, endpoint 1927497566 + 3486784401 z. -/
def route1700 : Chain :=
  ⟨⟨5342089042, 9663676416⟩, 30, [], 30⟩

theorem line1700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5342089042 9663676416 :=
  path (face J) hinv route1700 (by decide +kernel)

/-- n = 4638035 (mod 8388608): B = 5343016402 (mod 9663676416), clock 30, endpoint 214203575 + 387420489 z. -/
def route1701 : Chain :=
  ⟨⟨5343016402, 9663676416⟩, 30, [], 30⟩

theorem line1701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5343016402 9663676416 :=
  path (face J) hinv route1701 (by decide +kernel)

/-- n = 4639198 (mod 8388608): B = 5344356178 (mod 9663676416), clock 30, endpoint 71419097 + 129140163 z. -/
def route1702 : Chain :=
  ⟨⟨5344356178, 9663676416⟩, 30, [], 30⟩

theorem line1702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5344356178 9663676416 :=
  path (face J) hinv route1702 (by decide +kernel)

/-- n = 4639498 (mod 8388608): B = 5344701778 (mod 9663676416), clock 30, endpoint 642813428 + 1162261467 z. -/
def route1703 : Chain :=
  ⟨⟨5344701778, 9663676416⟩, 30, [], 30⟩

theorem line1703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5344701778 9663676416 :=
  path (face J) hinv route1703 (by decide +kernel)

/-- n = 4639854 (mod 8388608): B = 5345111890 (mod 9663676416), clock 30, endpoint 1928588249 + 3486784401 z. -/
def route1704 : Chain :=
  ⟨⟨5345111890, 9663676416⟩, 30, [], 30⟩

theorem line1704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5345111890 9663676416 :=
  path (face J) hinv route1704 (by decide +kernel)

/-- n = 4639859 (mod 8388608): B = 5345117650 (mod 9663676416), clock 30, endpoint 214287815 + 387420489 z. -/
def route1705 : Chain :=
  ⟨⟨5345117650, 9663676416⟩, 30, [], 30⟩

theorem line1705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5345117650 9663676416 :=
  path (face J) hinv route1705 (by decide +kernel)

/-- n = 4640087 (mod 8388608): B = 5345380306 (mod 9663676416), clock 30, endpoint 214298345 + 387420489 z. -/
def route1706 : Chain :=
  ⟨⟨5345380306, 9663676416⟩, 30, [], 30⟩

theorem line1706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5345380306 9663676416 :=
  path (face J) hinv route1706 (by decide +kernel)

/-- n = 4640625 (mod 8388608): B = 5346000082 (mod 9663676416), clock 30, endpoint 1928908721 + 3486784401 z. -/
def route1707 : Chain :=
  ⟨⟨5346000082, 9663676416⟩, 30, [], 30⟩

theorem line1707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5346000082 9663676416 :=
  path (face J) hinv route1707 (by decide +kernel)

/-- n = 4640627 (mod 8388608): B = 5346002386 (mod 9663676416), clock 30, endpoint 214323284 + 387420489 z. -/
def route1708 : Chain :=
  ⟨⟨5346002386, 9663676416⟩, 30, [], 30⟩

theorem line1708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5346002386 9663676416 :=
  path (face J) hinv route1708 (by decide +kernel)

/-- n = 4640657 (mod 8388608): B = 5346036946 (mod 9663676416), clock 30, endpoint 214324670 + 387420489 z. -/
def route1709 : Chain :=
  ⟨⟨5346036946, 9663676416⟩, 30, [], 30⟩

theorem line1709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5346036946 9663676416 :=
  path (face J) hinv route1709 (by decide +kernel)

/-- n = 4640959 (mod 8388608): B = 5346384850 (mod 9663676416), clock 30, endpoint 214338617 + 387420489 z. -/
def route1710 : Chain :=
  ⟨⟨5346384850, 9663676416⟩, 30, [], 30⟩

theorem line1710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5346384850 9663676416 :=
  path (face J) hinv route1710 (by decide +kernel)

/-- n = 4641113 (mod 8388608): B = 5346562258 (mod 9663676416), clock 30, endpoint 214345730 + 387420489 z. -/
def route1711 : Chain :=
  ⟨⟨5346562258, 9663676416⟩, 30, [], 30⟩

theorem line1711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5346562258 9663676416 :=
  path (face J) hinv route1711 (by decide +kernel)

/-- n = 4641257 (mod 8388608): B = 5346728146 (mod 9663676416), clock 30, endpoint 643057139 + 1162261467 z. -/
def route1712 : Chain :=
  ⟨⟨5346728146, 9663676416⟩, 30, [], 30⟩

theorem line1712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5346728146 9663676416 :=
  path (face J) hinv route1712 (by decide +kernel)

/-- n = 4641663 (mod 8388608): B = 5347195858 (mod 9663676416), clock 30, endpoint 23819015 + 43046721 z. -/
def route1713 : Chain :=
  ⟨⟨5347195858, 9663676416⟩, 30, [], 30⟩

theorem line1713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5347195858 9663676416 :=
  path (face J) hinv route1713 (by decide +kernel)

/-- n = 4641710 (mod 8388608): B = 5347250002 (mod 9663676416), clock 30, endpoint 1929359708 + 3486784401 z. -/
def route1714 : Chain :=
  ⟨⟨5347250002, 9663676416⟩, 30, [], 30⟩

theorem line1714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5347250002 9663676416 :=
  path (face J) hinv route1714 (by decide +kernel)

/-- n = 4641763 (mod 8388608): B = 5347311058 (mod 9663676416), clock 30, endpoint 214375754 + 387420489 z. -/
def route1715 : Chain :=
  ⟨⟨5347311058, 9663676416⟩, 30, [], 30⟩

theorem line1715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5347311058 9663676416 :=
  path (face J) hinv route1715 (by decide +kernel)

/-- n = 4641797 (mod 8388608): B = 5347350226 (mod 9663676416), clock 30, endpoint 214377320 + 387420489 z. -/
def route1716 : Chain :=
  ⟨⟨5347350226, 9663676416⟩, 30, [], 30⟩

theorem line1716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5347350226 9663676416 :=
  path (face J) hinv route1716 (by decide +kernel)

/-- n = 4642451 (mod 8388608): B = 5348103634 (mod 9663676416), clock 30, endpoint 214407524 + 387420489 z. -/
def route1717 : Chain :=
  ⟨⟨5348103634, 9663676416⟩, 30, [], 30⟩

theorem line1717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5348103634 9663676416 :=
  path (face J) hinv route1717 (by decide +kernel)

/-- n = 4643614 (mod 8388608): B = 5349443410 (mod 9663676416), clock 30, endpoint 214461236 + 387420489 z. -/
def route1718 : Chain :=
  ⟨⟨5349443410, 9663676416⟩, 30, [], 30⟩

theorem line1718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5349443410 9663676416 :=
  path (face J) hinv route1718 (by decide +kernel)

/-- n = 4643842 (mod 8388608): B = 5349706066 (mod 9663676416), clock 30, endpoint 214471766 + 387420489 z. -/
def route1719 : Chain :=
  ⟨⟨5349706066, 9663676416⟩, 30, [], 30⟩

theorem line1719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5349706066 9663676416 :=
  path (face J) hinv route1719 (by decide +kernel)

/-- n = 4643875 (mod 8388608): B = 5349744082 (mod 9663676416), clock 30, endpoint 71491097 + 129140163 z. -/
def route1720 : Chain :=
  ⟨⟨5349744082, 9663676416⟩, 30, [], 30⟩

theorem line1720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5349744082 9663676416 :=
  path (face J) hinv route1720 (by decide +kernel)

/-- n = 4643935 (mod 8388608): B = 5349813202 (mod 9663676416), clock 30, endpoint 643428182 + 1162261467 z. -/
def route1721 : Chain :=
  ⟨⟨5349813202, 9663676416⟩, 30, [], 30⟩

theorem line1721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5349813202 9663676416 :=
  path (face J) hinv route1721 (by decide +kernel)

/-- n = 4644013 (mod 8388608): B = 5349903058 (mod 9663676416), clock 30, endpoint 643438991 + 1162261467 z. -/
def route1722 : Chain :=
  ⟨⟨5349903058, 9663676416⟩, 30, [], 30⟩

theorem line1722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5349903058 9663676416 :=
  path (face J) hinv route1722 (by decide +kernel)

/-- n = 4644293 (mod 8388608): B = 5350225618 (mod 9663676416), clock 30, endpoint 71497532 + 129140163 z. -/
def route1723 : Chain :=
  ⟨⟨5350225618, 9663676416⟩, 30, [], 30⟩

theorem line1723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5350225618 9663676416 :=
  path (face J) hinv route1723 (by decide +kernel)

/-- n = 4644894 (mod 8388608): B = 5350917970 (mod 9663676416), clock 30, endpoint 1930683161 + 3486784401 z. -/
def route1724 : Chain :=
  ⟨⟨5350917970, 9663676416⟩, 30, [], 30⟩

theorem line1724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5350917970 9663676416 :=
  path (face J) hinv route1724 (by decide +kernel)

/-- n = 4645077 (mod 8388608): B = 5351128786 (mod 9663676416), clock 30, endpoint 643586411 + 1162261467 z. -/
def route1725 : Chain :=
  ⟨⟨5351128786, 9663676416⟩, 30, [], 30⟩

theorem line1725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5351128786 9663676416 :=
  path (face J) hinv route1725 (by decide +kernel)

/-- n = 4645465 (mod 8388608): B = 5351575762 (mod 9663676416), clock 30, endpoint 643640168 + 1162261467 z. -/
def route1726 : Chain :=
  ⟨⟨5351575762, 9663676416⟩, 30, [], 30⟩

theorem line1726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5351575762 9663676416 :=
  path (face J) hinv route1726 (by decide +kernel)

/-- n = 4645797 (mod 8388608): B = 5351958226 (mod 9663676416), clock 30, endpoint 643686167 + 1162261467 z. -/
def route1727 : Chain :=
  ⟨⟨5351958226, 9663676416⟩, 30, [], 30⟩

theorem line1727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5351958226 9663676416 :=
  path (face J) hinv route1727 (by decide +kernel)

/-- n = 4645813 (mod 8388608): B = 5351976658 (mod 9663676416), clock 30, endpoint 71520932 + 129140163 z. -/
def route1728 : Chain :=
  ⟨⟨5351976658, 9663676416⟩, 30, [], 30⟩

theorem line1728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5351976658 9663676416 :=
  path (face J) hinv route1728 (by decide +kernel)

/-- n = 4646003 (mod 8388608): B = 5352195538 (mod 9663676416), clock 30, endpoint 71523857 + 129140163 z. -/
def route1729 : Chain :=
  ⟨⟨5352195538, 9663676416⟩, 30, [], 30⟩

theorem line1729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5352195538 9663676416 :=
  path (face J) hinv route1729 (by decide +kernel)

/-- n = 4646567 (mod 8388608): B = 5352845266 (mod 9663676416), clock 30, endpoint 1931378555 + 3486784401 z. -/
def route1730 : Chain :=
  ⟨⟨5352845266, 9663676416⟩, 30, [], 30⟩

theorem line1730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5352845266 9663676416 :=
  path (face J) hinv route1730 (by decide +kernel)

/-- n = 4647198 (mod 8388608): B = 5353572178 (mod 9663676416), clock 30, endpoint 643880279 + 1162261467 z. -/
def route1731 : Chain :=
  ⟨⟨5353572178, 9663676416⟩, 30, [], 30⟩

theorem line1731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5353572178 9663676416 :=
  path (face J) hinv route1731 (by decide +kernel)

/-- n = 4647384 (mod 8388608): B = 5353786450 (mod 9663676416), clock 30, endpoint 214635350 + 387420489 z. -/
def route1732 : Chain :=
  ⟨⟨5353786450, 9663676416⟩, 30, [], 30⟩

theorem line1732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5353786450 9663676416 :=
  path (face J) hinv route1732 (by decide +kernel)

/-- n = 4647438 (mod 8388608): B = 5353848658 (mod 9663676416), clock 30, endpoint 643913531 + 1162261467 z. -/
def route1733 : Chain :=
  ⟨⟨5353848658, 9663676416⟩, 30, [], 30⟩

theorem line1733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5353848658 9663676416 :=
  path (face J) hinv route1733 (by decide +kernel)

/-- n = 4647616 (mod 8388608): B = 5354053714 (mod 9663676416), clock 30, endpoint 643938194 + 1162261467 z. -/
def route1734 : Chain :=
  ⟨⟨5354053714, 9663676416⟩, 30, [], 30⟩

theorem line1734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5354053714 9663676416 :=
  path (face J) hinv route1734 (by decide +kernel)

/-- n = 4647688 (mod 8388608): B = 5354136658 (mod 9663676416), clock 30, endpoint 214649390 + 387420489 z. -/
def route1735 : Chain :=
  ⟨⟨5354136658, 9663676416⟩, 30, [], 30⟩

theorem line1735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5354136658 9663676416 :=
  path (face J) hinv route1735 (by decide +kernel)

/-- n = 4647730 (mod 8388608): B = 5354185042 (mod 9663676416), clock 30, endpoint 643953989 + 1162261467 z. -/
def route1736 : Chain :=
  ⟨⟨5354185042, 9663676416⟩, 30, [], 30⟩

theorem line1736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5354185042 9663676416 :=
  path (face J) hinv route1736 (by decide +kernel)

/-- n = 4648014 (mod 8388608): B = 5354512210 (mod 9663676416), clock 30, endpoint 643993337 + 1162261467 z. -/
def route1737 : Chain :=
  ⟨⟨5354512210, 9663676416⟩, 30, [], 30⟩

theorem line1737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5354512210 9663676416 :=
  path (face J) hinv route1737 (by decide +kernel)

/-- n = 4648394 (mod 8388608): B = 5354949970 (mod 9663676416), clock 30, endpoint 644045987 + 1162261467 z. -/
def route1738 : Chain :=
  ⟨⟨5354949970, 9663676416⟩, 30, [], 30⟩

theorem line1738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5354949970 9663676416 :=
  path (face J) hinv route1738 (by decide +kernel)

/-- n = 4648551 (mod 8388608): B = 5355130834 (mod 9663676416), clock 30, endpoint 644067740 + 1162261467 z. -/
def route1739 : Chain :=
  ⟨⟨5355130834, 9663676416⟩, 30, [], 30⟩

theorem line1739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5355130834 9663676416 :=
  path (face J) hinv route1739 (by decide +kernel)

/-- n = 4648645 (mod 8388608): B = 5355239122 (mod 9663676416), clock 30, endpoint 23854844 + 43046721 z. -/
def route1740 : Chain :=
  ⟨⟨5355239122, 9663676416⟩, 30, [], 30⟩

theorem line1740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5355239122 9663676416 :=
  path (face J) hinv route1740 (by decide +kernel)

/-- n = 4648866 (mod 8388608): B = 5355493714 (mod 9663676416), clock 30, endpoint 214703795 + 387420489 z. -/
def route1741 : Chain :=
  ⟨⟨5355493714, 9663676416⟩, 30, [], 30⟩

theorem line1741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5355493714 9663676416 :=
  path (face J) hinv route1741 (by decide +kernel)

/-- n = 4649542 (mod 8388608): B = 5356272466 (mod 9663676416), clock 30, endpoint 214735016 + 387420489 z. -/
def route1742 : Chain :=
  ⟨⟨5356272466, 9663676416⟩, 30, [], 30⟩

theorem line1742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5356272466 9663676416 :=
  path (face J) hinv route1742 (by decide +kernel)

/-- n = 4649577 (mod 8388608): B = 5356312786 (mod 9663676416), clock 30, endpoint 644209895 + 1162261467 z. -/
def route1743 : Chain :=
  ⟨⟨5356312786, 9663676416⟩, 30, [], 30⟩

theorem line1743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5356312786 9663676416 :=
  path (face J) hinv route1743 (by decide +kernel)

/-- n = 4649690 (mod 8388608): B = 5356442962 (mod 9663676416), clock 30, endpoint 1932676652 + 3486784401 z. -/
def route1744 : Chain :=
  ⟨⟨5356442962, 9663676416⟩, 30, [], 30⟩

theorem line1744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5356442962 9663676416 :=
  path (face J) hinv route1744 (by decide +kernel)

/-- n = 4649843 (mod 8388608): B = 5356619218 (mod 9663676416), clock 30, endpoint 644246750 + 1162261467 z. -/
def route1745 : Chain :=
  ⟨⟨5356619218, 9663676416⟩, 30, [], 30⟩

theorem line1745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5356619218 9663676416 :=
  path (face J) hinv route1745 (by decide +kernel)

/-- n = 4649957 (mod 8388608): B = 5356750546 (mod 9663676416), clock 30, endpoint 644262545 + 1162261467 z. -/
def route1746 : Chain :=
  ⟨⟨5356750546, 9663676416⟩, 30, [], 30⟩

theorem line1746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5356750546 9663676416 :=
  path (face J) hinv route1746 (by decide +kernel)

/-- n = 4650373 (mod 8388608): B = 5357229778 (mod 9663676416), clock 30, endpoint 71591132 + 129140163 z. -/
def route1747 : Chain :=
  ⟨⟨5357229778, 9663676416⟩, 30, [], 30⟩

theorem line1747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5357229778 9663676416 :=
  path (face J) hinv route1747 (by decide +kernel)

/-- n = 4651285 (mod 8388608): B = 5358280402 (mod 9663676416), clock 30, endpoint 71605172 + 129140163 z. -/
def route1748 : Chain :=
  ⟨⟨5358280402, 9663676416⟩, 30, [], 30⟩

theorem line1748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5358280402 9663676416 :=
  path (face J) hinv route1748 (by decide +kernel)

/-- n = 4651589 (mod 8388608): B = 5358630610 (mod 9663676416), clock 30, endpoint 644488670 + 1162261467 z. -/
def route1749 : Chain :=
  ⟨⟨5358630610, 9663676416⟩, 30, [], 30⟩

theorem line1749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5358630610 9663676416 :=
  path (face J) hinv route1749 (by decide +kernel)

/-- n = 4651695 (mod 8388608): B = 5358752722 (mod 9663676416), clock 30, endpoint 23870495 + 43046721 z. -/
def route1750 : Chain :=
  ⟨⟨5358752722, 9663676416⟩, 30, [], 30⟩

theorem line1750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5358752722 9663676416 :=
  path (face J) hinv route1750 (by decide +kernel)

/-- n = 4651717 (mod 8388608): B = 5358778066 (mod 9663676416), clock 30, endpoint 71611823 + 129140163 z. -/
def route1751 : Chain :=
  ⟨⟨5358778066, 9663676416⟩, 30, [], 30⟩

theorem line1751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5358778066 9663676416 :=
  path (face J) hinv route1751 (by decide +kernel)

/-- n = 4651760 (mod 8388608): B = 5358827602 (mod 9663676416), clock 30, endpoint 214837454 + 387420489 z. -/
def route1752 : Chain :=
  ⟨⟨5358827602, 9663676416⟩, 30, [], 30⟩

theorem line1752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5358827602 9663676416 :=
  path (face J) hinv route1752 (by decide +kernel)

/-- n = 4652124 (mod 8388608): B = 5359246930 (mod 9663676416), clock 30, endpoint 214854263 + 387420489 z. -/
def route1753 : Chain :=
  ⟨⟨5359246930, 9663676416⟩, 30, [], 30⟩

theorem line1753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5359246930 9663676416 :=
  path (face J) hinv route1753 (by decide +kernel)

/-- n = 4652499 (mod 8388608): B = 5359678930 (mod 9663676416), clock 30, endpoint 214871582 + 387420489 z. -/
def route1754 : Chain :=
  ⟨⟨5359678930, 9663676416⟩, 30, [], 30⟩

theorem line1754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5359678930 9663676416 :=
  path (face J) hinv route1754 (by decide +kernel)

/-- n = 4653114 (mod 8388608): B = 5360387410 (mod 9663676416), clock 30, endpoint 644699954 + 1162261467 z. -/
def route1755 : Chain :=
  ⟨⟨5360387410, 9663676416⟩, 30, [], 30⟩

theorem line1755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5360387410 9663676416 :=
  path (face J) hinv route1755 (by decide +kernel)

/-- n = 4654242 (mod 8388608): B = 5361686866 (mod 9663676416), clock 30, endpoint 71650694 + 129140163 z. -/
def route1756 : Chain :=
  ⟨⟨5361686866, 9663676416⟩, 30, [], 30⟩

theorem line1756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5361686866 9663676416 :=
  path (face J) hinv route1756 (by decide +kernel)

/-- n = 4654867 (mod 8388608): B = 5362406866 (mod 9663676416), clock 30, endpoint 5804485535 + 10460353203 z. -/
def route1757 : Chain :=
  ⟨⟨5362406866, 9663676416⟩, 30, [], 30⟩

theorem line1757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5362406866 9663676416 :=
  path (face J) hinv route1757 (by decide +kernel)

/-- n = 4655297 (mod 8388608): B = 5362902226 (mod 9663676416), clock 30, endpoint 645002414 + 1162261467 z. -/
def route1758 : Chain :=
  ⟨⟨5362902226, 9663676416⟩, 30, [], 30⟩

theorem line1758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5362902226 9663676416 :=
  path (face J) hinv route1758 (by decide +kernel)

/-- n = 4656035 (mod 8388608): B = 5363752402 (mod 9663676416), clock 30, endpoint 71678297 + 129140163 z. -/
def route1759 : Chain :=
  ⟨⟨5363752402, 9663676416⟩, 30, [], 30⟩

theorem line1759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5363752402 9663676416 :=
  path (face J) hinv route1759 (by decide +kernel)

/-- n = 4656258 (mod 8388608): B = 5364009298 (mod 9663676416), clock 30, endpoint 645135563 + 1162261467 z. -/
def route1760 : Chain :=
  ⟨⟨5364009298, 9663676416⟩, 30, [], 30⟩

theorem line1760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5364009298 9663676416 :=
  path (face J) hinv route1760 (by decide +kernel)

/-- n = 4656387 (mod 8388608): B = 5364157906 (mod 9663676416), clock 30, endpoint 645153437 + 1162261467 z. -/
def route1761 : Chain :=
  ⟨⟨5364157906, 9663676416⟩, 30, [], 30⟩

theorem line1761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5364157906 9663676416 :=
  path (face J) hinv route1761 (by decide +kernel)

/-- n = 4656497 (mod 8388608): B = 5364284626 (mod 9663676416), clock 30, endpoint 215056226 + 387420489 z. -/
def route1762 : Chain :=
  ⟨⟨5364284626, 9663676416⟩, 30, [], 30⟩

theorem line1762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5364284626 9663676416 :=
  path (face J) hinv route1762 (by decide +kernel)

/-- n = 4656638 (mod 8388608): B = 5364447058 (mod 9663676416), clock 30, endpoint 645188213 + 1162261467 z. -/
def route1763 : Chain :=
  ⟨⟨5364447058, 9663676416⟩, 30, [], 30⟩

theorem line1763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5364447058 9663676416 :=
  path (face J) hinv route1763 (by decide +kernel)

/-- n = 4656904 (mod 8388608): B = 5364753490 (mod 9663676416), clock 30, endpoint 645225068 + 1162261467 z. -/
def route1764 : Chain :=
  ⟨⟨5364753490, 9663676416⟩, 30, [], 30⟩

theorem line1764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5364753490 9663676416 :=
  path (face J) hinv route1764 (by decide +kernel)

/-- n = 4656980 (mod 8388608): B = 5364841042 (mod 9663676416), clock 30, endpoint 645235598 + 1162261467 z. -/
def route1765 : Chain :=
  ⟨⟨5364841042, 9663676416⟩, 30, [], 30⟩

theorem line1765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5364841042 9663676416 :=
  path (face J) hinv route1765 (by decide +kernel)

/-- n = 4656983 (mod 8388608): B = 5364844498 (mod 9663676416), clock 30, endpoint 215078672 + 387420489 z. -/
def route1766 : Chain :=
  ⟨⟨5364844498, 9663676416⟩, 30, [], 30⟩

theorem line1766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5364844498 9663676416 :=
  path (face J) hinv route1766 (by decide +kernel)

/-- n = 4657170 (mod 8388608): B = 5365059922 (mod 9663676416), clock 30, endpoint 645261923 + 1162261467 z. -/
def route1767 : Chain :=
  ⟨⟨5365059922, 9663676416⟩, 30, [], 30⟩

theorem line1767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5365059922 9663676416 :=
  path (face J) hinv route1767 (by decide +kernel)

/-- n = 4657173 (mod 8388608): B = 5365063378 (mod 9663676416), clock 30, endpoint 215087447 + 387420489 z. -/
def route1768 : Chain :=
  ⟨⟨5365063378, 9663676416⟩, 30, [], 30⟩

theorem line1768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5365063378 9663676416 :=
  path (face J) hinv route1768 (by decide +kernel)

/-- n = 4657287 (mod 8388608): B = 5365194706 (mod 9663676416), clock 30, endpoint 215092712 + 387420489 z. -/
def route1769 : Chain :=
  ⟨⟨5365194706, 9663676416⟩, 30, [], 30⟩

theorem line1769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5365194706 9663676416 :=
  path (face J) hinv route1769 (by decide +kernel)

/-- n = 4657299 (mod 8388608): B = 5365208530 (mod 9663676416), clock 30, endpoint 645279797 + 1162261467 z. -/
def route1770 : Chain :=
  ⟨⟨5365208530, 9663676416⟩, 30, [], 30⟩

theorem line1770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5365208530 9663676416 :=
  path (face J) hinv route1770 (by decide +kernel)

/-- n = 4657475 (mod 8388608): B = 5365411282 (mod 9663676416), clock 30, endpoint 215101394 + 387420489 z. -/
def route1771 : Chain :=
  ⟨⟨5365411282, 9663676416⟩, 30, [], 30⟩

theorem line1771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5365411282 9663676416 :=
  path (face J) hinv route1771 (by decide +kernel)

/-- n = 4657571 (mod 8388608): B = 5365521874 (mod 9663676416), clock 30, endpoint 7966883 + 14348907 z. -/
def route1772 : Chain :=
  ⟨⟨5365521874, 9663676416⟩, 30, [], 30⟩

theorem line1772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5365521874 9663676416 :=
  path (face J) hinv route1772 (by decide +kernel)

/-- n = 4658118 (mod 8388608): B = 5366152018 (mod 9663676416), clock 30, endpoint 71710364 + 129140163 z. -/
def route1773 : Chain :=
  ⟨⟨5366152018, 9663676416⟩, 30, [], 30⟩

theorem line1773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5366152018 9663676416 :=
  path (face J) hinv route1773 (by decide +kernel)

/-- n = 4658570 (mod 8388608): B = 5366672722 (mod 9663676416), clock 30, endpoint 1936367687 + 3486784401 z. -/
def route1774 : Chain :=
  ⟨⟨5366672722, 9663676416⟩, 30, [], 30⟩

theorem line1774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5366672722 9663676416 :=
  path (face J) hinv route1774 (by decide +kernel)

/-- n = 4658803 (mod 8388608): B = 5366941138 (mod 9663676416), clock 30, endpoint 1936464536 + 3486784401 z. -/
def route1775 : Chain :=
  ⟨⟨5366941138, 9663676416⟩, 30, [], 30⟩

theorem line1775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5366941138 9663676416 :=
  path (face J) hinv route1775 (by decide +kernel)

/-- n = 4659035 (mod 8388608): B = 5367208402 (mod 9663676416), clock 30, endpoint 215173442 + 387420489 z. -/
def route1776 : Chain :=
  ⟨⟨5367208402, 9663676416⟩, 30, [], 30⟩

theorem line1776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5367208402 9663676416 :=
  path (face J) hinv route1776 (by decide +kernel)

/-- n = 4659683 (mod 8388608): B = 5367954898 (mod 9663676416), clock 30, endpoint 71734457 + 129140163 z. -/
def route1777 : Chain :=
  ⟨⟨5367954898, 9663676416⟩, 30, [], 30⟩

theorem line1777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5367954898 9663676416 :=
  path (face J) hinv route1777 (by decide +kernel)

/-- n = 4659707 (mod 8388608): B = 5367982546 (mod 9663676416), clock 30, endpoint 71734826 + 129140163 z. -/
def route1778 : Chain :=
  ⟨⟨5367982546, 9663676416⟩, 30, [], 30⟩

theorem line1778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5367982546 9663676416 :=
  path (face J) hinv route1778 (by decide +kernel)

/-- n = 4659782 (mod 8388608): B = 5368068946 (mod 9663676416), clock 30, endpoint 645623822 + 1162261467 z. -/
def route1779 : Chain :=
  ⟨⟨5368068946, 9663676416⟩, 30, [], 30⟩

theorem line1779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5368068946 9663676416 :=
  path (face J) hinv route1779 (by decide +kernel)

/-- n = 4660375 (mod 8388608): B = 5368752082 (mod 9663676416), clock 30, endpoint 645705983 + 1162261467 z. -/
def route1780 : Chain :=
  ⟨⟨5368752082, 9663676416⟩, 30, [], 30⟩

theorem line1780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5368752082 9663676416 :=
  path (face J) hinv route1780 (by decide +kernel)

/-- n = 4660567 (mod 8388608): B = 5368973266 (mod 9663676416), clock 30, endpoint 645732587 + 1162261467 z. -/
def route1781 : Chain :=
  ⟨⟨5368973266, 9663676416⟩, 30, [], 30⟩

theorem line1781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5368973266 9663676416 :=
  path (face J) hinv route1781 (by decide +kernel)

/-- n = 4661491 (mod 8388608): B = 5370037714 (mod 9663676416), clock 30, endpoint 1937581823 + 3486784401 z. -/
def route1782 : Chain :=
  ⟨⟨5370037714, 9663676416⟩, 30, [], 30⟩

theorem line1782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5370037714 9663676416 :=
  path (face J) hinv route1782 (by decide +kernel)

/-- n = 4661823 (mod 8388608): B = 5370420178 (mod 9663676416), clock 30, endpoint 1937719820 + 3486784401 z. -/
def route1783 : Chain :=
  ⟨⟨5370420178, 9663676416⟩, 30, [], 30⟩

theorem line1783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5370420178 9663676416 :=
  path (face J) hinv route1783 (by decide +kernel)

/-- n = 4662329 (mod 8388608): B = 5371003090 (mod 9663676416), clock 30, endpoint 71775191 + 129140163 z. -/
def route1784 : Chain :=
  ⟨⟨5371003090, 9663676416⟩, 30, [], 30⟩

theorem line1784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5371003090 9663676416 :=
  path (face J) hinv route1784 (by decide +kernel)

/-- n = 4662336 (mod 8388608): B = 5371011154 (mod 9663676416), clock 30, endpoint 645977684 + 1162261467 z. -/
def route1785 : Chain :=
  ⟨⟨5371011154, 9663676416⟩, 30, [], 30⟩

theorem line1785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5371011154 9663676416 :=
  path (face J) hinv route1785 (by decide +kernel)

/-- n = 4662776 (mod 8388608): B = 5371518034 (mod 9663676416), clock 30, endpoint 646038647 + 1162261467 z. -/
def route1786 : Chain :=
  ⟨⟨5371518034, 9663676416⟩, 30, [], 30⟩

theorem line1786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5371518034 9663676416 :=
  path (face J) hinv route1786 (by decide +kernel)

/-- n = 4663156 (mod 8388608): B = 5371955794 (mod 9663676416), clock 30, endpoint 646091297 + 1162261467 z. -/
def route1787 : Chain :=
  ⟨⟨5371955794, 9663676416⟩, 30, [], 30⟩

theorem line1787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5371955794 9663676416 :=
  path (face J) hinv route1787 (by decide +kernel)

/-- n = 4663576 (mod 8388608): B = 5372439634 (mod 9663676416), clock 30, endpoint 1938448466 + 3486784401 z. -/
def route1788 : Chain :=
  ⟨⟨5372439634, 9663676416⟩, 30, [], 30⟩

theorem line1788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5372439634 9663676416 :=
  path (face J) hinv route1788 (by decide +kernel)

/-- n = 4663862 (mod 8388608): B = 5372769106 (mod 9663676416), clock 30, endpoint 215396372 + 387420489 z. -/
def route1789 : Chain :=
  ⟨⟨5372769106, 9663676416⟩, 30, [], 30⟩

theorem line1789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5372769106 9663676416 :=
  path (face J) hinv route1789 (by decide +kernel)

/-- n = 4663887 (mod 8388608): B = 5372797906 (mod 9663676416), clock 30, endpoint 71799176 + 129140163 z. -/
def route1790 : Chain :=
  ⟨⟨5372797906, 9663676416⟩, 30, [], 30⟩

theorem line1790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5372797906 9663676416 :=
  path (face J) hinv route1790 (by decide +kernel)

/-- n = 4664039 (mod 8388608): B = 5372973010 (mod 9663676416), clock 30, endpoint 71801516 + 129140163 z. -/
def route1791 : Chain :=
  ⟨⟨5372973010, 9663676416⟩, 30, [], 30⟩

theorem line1791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5372973010 9663676416 :=
  path (face J) hinv route1791 (by decide +kernel)

/-- n = 4664153 (mod 8388608): B = 5373104338 (mod 9663676416), clock 30, endpoint 71803271 + 129140163 z. -/
def route1792 : Chain :=
  ⟨⟨5373104338, 9663676416⟩, 30, [], 30⟩

theorem line1792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5373104338 9663676416 :=
  path (face J) hinv route1792 (by decide +kernel)

/-- n = 4664166 (mod 8388608): B = 5373119314 (mod 9663676416), clock 30, endpoint 215410412 + 387420489 z. -/
def route1793 : Chain :=
  ⟨⟨5373119314, 9663676416⟩, 30, [], 30⟩

theorem line1793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5373119314 9663676416 :=
  path (face J) hinv route1793 (by decide +kernel)

/-- n = 4664246 (mod 8388608): B = 5373211474 (mod 9663676416), clock 30, endpoint 646242320 + 1162261467 z. -/
def route1794 : Chain :=
  ⟨⟨5373211474, 9663676416⟩, 30, [], 30⟩

theorem line1794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5373211474 9663676416 :=
  path (face J) hinv route1794 (by decide +kernel)

/-- n = 4664690 (mod 8388608): B = 5373722962 (mod 9663676416), clock 30, endpoint 215434613 + 387420489 z. -/
def route1795 : Chain :=
  ⟨⟨5373722962, 9663676416⟩, 30, [], 30⟩

theorem line1795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5373722962 9663676416 :=
  path (face J) hinv route1795 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow1Depth23J
