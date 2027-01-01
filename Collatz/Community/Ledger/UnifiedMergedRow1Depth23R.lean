import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,1) depth 23 R: 1783 of 32315 merged classes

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

namespace CollatzConjecture.UnifiedMergedRow1Depth23R
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 7926938 (mod 8388608): B = 9131832658 (mod 9663676416), clock 30, endpoint 3294888023 + 3486784401 z. -/
def route0 : Chain :=
  ⟨⟨9131832658, 9663676416⟩, 30, [], 30⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9131832658 9663676416 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 7926962 (mod 8388608): B = 9131860306 (mod 9663676416), clock 30, endpoint 1098299333 + 1162261467 z. -/
def route1 : Chain :=
  ⟨⟨9131860306, 9663676416⟩, 30, [], 30⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9131860306 9663676416 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 7927000 (mod 8388608): B = 9131904082 (mod 9663676416), clock 30, endpoint 1098304598 + 1162261467 z. -/
def route2 : Chain :=
  ⟨⟨9131904082, 9663676416⟩, 30, [], 30⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9131904082 9663676416 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 7927096 (mod 8388608): B = 9132014674 (mod 9663676416), clock 30, endpoint 1098317900 + 1162261467 z. -/
def route3 : Chain :=
  ⟨⟨9132014674, 9663676416⟩, 30, [], 30⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9132014674 9663676416 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 7927114 (mod 8388608): B = 9132035410 (mod 9663676416), clock 30, endpoint 1098320393 + 1162261467 z. -/
def route4 : Chain :=
  ⟨⟨9132035410, 9663676416⟩, 30, [], 30⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9132035410 9663676416 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 7927131 (mod 8388608): B = 9132054994 (mod 9663676416), clock 30, endpoint 122035862 + 129140163 z. -/
def route5 : Chain :=
  ⟨⟨9132054994, 9663676416⟩, 30, [], 30⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9132054994 9663676416 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 7927167 (mod 8388608): B = 9132096466 (mod 9663676416), clock 30, endpoint 366109247 + 387420489 z. -/
def route6 : Chain :=
  ⟨⟨9132096466, 9663676416⟩, 30, [], 30⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9132096466 9663676416 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 7927598 (mod 8388608): B = 9132592978 (mod 9663676416), clock 30, endpoint 9885487070 + 10460353203 z. -/
def route7 : Chain :=
  ⟨⟨9132592978, 9663676416⟩, 30, [], 30⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9132592978 9663676416 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 7927662 (mod 8388608): B = 9132666706 (mod 9663676416), clock 30, endpoint 366132107 + 387420489 z. -/
def route8 : Chain :=
  ⟨⟨9132666706, 9663676416⟩, 30, [], 30⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9132666706 9663676416 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 7927704 (mod 8388608): B = 9132715090 (mod 9663676416), clock 30, endpoint 3295206416 + 3486784401 z. -/
def route9 : Chain :=
  ⟨⟨9132715090, 9663676416⟩, 30, [], 30⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9132715090 9663676416 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 7927928 (mod 8388608): B = 9132973138 (mod 9663676416), clock 30, endpoint 366144392 + 387420489 z. -/
def route10 : Chain :=
  ⟨⟨9132973138, 9663676416⟩, 30, [], 30⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9132973138 9663676416 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 7928046 (mod 8388608): B = 9133109074 (mod 9663676416), clock 30, endpoint 1098449525 + 1162261467 z. -/
def route11 : Chain :=
  ⟨⟨9133109074, 9663676416⟩, 30, [], 30⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9133109074 9663676416 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 7928129 (mod 8388608): B = 9133204690 (mod 9663676416), clock 30, endpoint 1098461027 + 1162261467 z. -/
def route12 : Chain :=
  ⟨⟨9133204690, 9663676416⟩, 30, [], 30⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9133204690 9663676416 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 7929182 (mod 8388608): B = 9134417746 (mod 9663676416), clock 30, endpoint 366202307 + 387420489 z. -/
def route13 : Chain :=
  ⟨⟨9134417746, 9663676416⟩, 30, [], 30⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9134417746 9663676416 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 7929243 (mod 8388608): B = 9134488018 (mod 9663676416), clock 30, endpoint 366205124 + 387420489 z. -/
def route14 : Chain :=
  ⟨⟨9134488018, 9663676416⟩, 30, [], 30⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9134488018 9663676416 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 7929935 (mod 8388608): B = 9135285202 (mod 9663676416), clock 30, endpoint 3296133749 + 3486784401 z. -/
def route15 : Chain :=
  ⟨⟨9135285202, 9663676416⟩, 30, [], 30⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9135285202 9663676416 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 7930535 (mod 8388608): B = 9135976402 (mod 9663676416), clock 30, endpoint 366264794 + 387420489 z. -/
def route16 : Chain :=
  ⟨⟨9135976402, 9663676416⟩, 30, [], 30⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9135976402 9663676416 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 7931896 (mod 8388608): B = 9137544274 (mod 9663676416), clock 30, endpoint 3296948852 + 3486784401 z. -/
def route17 : Chain :=
  ⟨⟨9137544274, 9663676416⟩, 30, [], 30⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9137544274 9663676416 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 7932290 (mod 8388608): B = 9137998162 (mod 9663676416), clock 30, endpoint 1099037540 + 1162261467 z. -/
def route18 : Chain :=
  ⟨⟨9137998162, 9663676416⟩, 30, [], 30⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9137998162 9663676416 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 7932301 (mod 8388608): B = 9138010834 (mod 9663676416), clock 30, endpoint 13568384 + 14348907 z. -/
def route19 : Chain :=
  ⟨⟨9138010834, 9663676416⟩, 30, [], 30⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9138010834 9663676416 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 7932608 (mod 8388608): B = 9138364498 (mod 9663676416), clock 30, endpoint 3297244799 + 3486784401 z. -/
def route20 : Chain :=
  ⟨⟨9138364498, 9663676416⟩, 30, [], 30⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9138364498 9663676416 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 7932628 (mod 8388608): B = 9138387538 (mod 9663676416), clock 30, endpoint 3297253112 + 3486784401 z. -/
def route21 : Chain :=
  ⟨⟨9138387538, 9663676416⟩, 30, [], 30⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9138387538 9663676416 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 7932643 (mod 8388608): B = 9138404818 (mod 9663676416), clock 30, endpoint 13568969 + 14348907 z. -/
def route22 : Chain :=
  ⟨⟨9138404818, 9663676416⟩, 30, [], 30⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9138404818 9663676416 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 7932734 (mod 8388608): B = 9138509650 (mod 9663676416), clock 30, endpoint 122122118 + 129140163 z. -/
def route23 : Chain :=
  ⟨⟨9138509650, 9663676416⟩, 30, [], 30⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9138509650 9663676416 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 7932960 (mod 8388608): B = 9138770002 (mod 9663676416), clock 30, endpoint 3297391112 + 3486784401 z. -/
def route24 : Chain :=
  ⟨⟨9138770002, 9663676416⟩, 30, [], 30⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9138770002 9663676416 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 7933841 (mod 8388608): B = 9139784914 (mod 9663676416), clock 30, endpoint 366417479 + 387420489 z. -/
def route25 : Chain :=
  ⟨⟨9139784914, 9663676416⟩, 30, [], 30⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9139784914 9663676416 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 7934011 (mod 8388608): B = 9139980754 (mod 9663676416), clock 30, endpoint 13571309 + 14348907 z. -/
def route26 : Chain :=
  ⟨⟨9139980754, 9663676416⟩, 30, [], 30⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9139980754 9663676416 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 7934297 (mod 8388608): B = 9140310226 (mod 9663676416), clock 30, endpoint 366438539 + 387420489 z. -/
def route27 : Chain :=
  ⟨⟨9140310226, 9663676416⟩, 30, [], 30⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9140310226 9663676416 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 7934346 (mod 8388608): B = 9140366674 (mod 9663676416), clock 30, endpoint 3297967211 + 3486784401 z. -/
def route28 : Chain :=
  ⟨⟨9140366674, 9663676416⟩, 30, [], 30⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9140366674 9663676416 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 7934375 (mod 8388608): B = 9140400082 (mod 9663676416), clock 30, endpoint 1099326422 + 1162261467 z. -/
def route29 : Chain :=
  ⟨⟨9140400082, 9663676416⟩, 30, [], 30⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9140400082 9663676416 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 7934695 (mod 8388608): B = 9140768722 (mod 9663676416), clock 30, endpoint 13572479 + 14348907 z. -/
def route30 : Chain :=
  ⟨⟨9140768722, 9663676416⟩, 30, [], 30⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9140768722 9663676416 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 7934981 (mod 8388608): B = 9141098194 (mod 9663676416), clock 30, endpoint 366470129 + 387420489 z. -/
def route31 : Chain :=
  ⟨⟨9141098194, 9663676416⟩, 30, [], 30⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9141098194 9663676416 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 7935434 (mod 8388608): B = 9141620050 (mod 9663676416), clock 30, endpoint 1099473149 + 1162261467 z. -/
def route32 : Chain :=
  ⟨⟨9141620050, 9663676416⟩, 30, [], 30⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9141620050 9663676416 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 7935586 (mod 8388608): B = 9141795154 (mod 9663676416), clock 30, endpoint 1099494209 + 1162261467 z. -/
def route33 : Chain :=
  ⟨⟨9141795154, 9663676416⟩, 30, [], 30⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9141795154 9663676416 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 7936243 (mod 8388608): B = 9142552018 (mod 9663676416), clock 30, endpoint 366528413 + 387420489 z. -/
def route34 : Chain :=
  ⟨⟨9142552018, 9663676416⟩, 30, [], 30⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9142552018 9663676416 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 7936623 (mod 8388608): B = 9142989778 (mod 9663676416), clock 30, endpoint 366545963 + 387420489 z. -/
def route35 : Chain :=
  ⟨⟨9142989778, 9663676416⟩, 30, [], 30⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9142989778 9663676416 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 7936685 (mod 8388608): B = 9143061202 (mod 9663676416), clock 30, endpoint 40727648 + 43046721 z. -/
def route36 : Chain :=
  ⟨⟨9143061202, 9663676416⟩, 30, [], 30⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9143061202 9663676416 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 7937127 (mod 8388608): B = 9143570386 (mod 9663676416), clock 30, endpoint 40729916 + 43046721 z. -/
def route37 : Chain :=
  ⟨⟨9143570386, 9663676416⟩, 30, [], 30⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9143570386 9663676416 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 7937263 (mod 8388608): B = 9143727058 (mod 9663676416), clock 30, endpoint 122191841 + 129140163 z. -/
def route38 : Chain :=
  ⟨⟨9143727058, 9663676416⟩, 30, [], 30⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9143727058 9663676416 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 7937368 (mod 8388608): B = 9143848018 (mod 9663676416), clock 30, endpoint 366580370 + 387420489 z. -/
def route39 : Chain :=
  ⟨⟨9143848018, 9663676416⟩, 30, [], 30⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9143848018 9663676416 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 7937915 (mod 8388608): B = 9144478162 (mod 9663676416), clock 30, endpoint 13577987 + 14348907 z. -/
def route40 : Chain :=
  ⟨⟨9144478162, 9663676416⟩, 30, [], 30⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9144478162 9663676416 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 7938313 (mod 8388608): B = 9144936658 (mod 9663676416), clock 30, endpoint 122208005 + 129140163 z. -/
def route41 : Chain :=
  ⟨⟨9144936658, 9663676416⟩, 30, [], 30⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9144936658 9663676416 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 7938375 (mod 8388608): B = 9145008082 (mod 9663676416), clock 30, endpoint 1099880633 + 1162261467 z. -/
def route42 : Chain :=
  ⟨⟨9145008082, 9663676416⟩, 30, [], 30⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9145008082 9663676416 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 7939459 (mod 8388608): B = 9146256850 (mod 9663676416), clock 30, endpoint 1100030822 + 1162261467 z. -/
def route43 : Chain :=
  ⟨⟨9146256850, 9663676416⟩, 30, [], 30⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9146256850 9663676416 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 7939967 (mod 8388608): B = 9146842066 (mod 9663676416), clock 30, endpoint 366700403 + 387420489 z. -/
def route44 : Chain :=
  ⟨⟨9146842066, 9663676416⟩, 30, [], 30⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9146842066 9663676416 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 7940911 (mod 8388608): B = 9147929554 (mod 9663676416), clock 30, endpoint 122248001 + 129140163 z. -/
def route45 : Chain :=
  ⟨⟨9147929554, 9663676416⟩, 30, [], 30⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9147929554 9663676416 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 7941011 (mod 8388608): B = 9148044754 (mod 9663676416), clock 30, endpoint 122249540 + 129140163 z. -/
def route46 : Chain :=
  ⟨⟨9148044754, 9663676416⟩, 30, [], 30⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9148044754 9663676416 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 7941571 (mod 8388608): B = 9148689874 (mod 9663676416), clock 30, endpoint 366774482 + 387420489 z. -/
def route47 : Chain :=
  ⟨⟨9148689874, 9663676416⟩, 30, [], 30⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9148689874 9663676416 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 7941586 (mod 8388608): B = 9148707154 (mod 9663676416), clock 30, endpoint 366775175 + 387420489 z. -/
def route48 : Chain :=
  ⟨⟨9148707154, 9663676416⟩, 30, [], 30⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9148707154 9663676416 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 7941686 (mod 8388608): B = 9148822354 (mod 9663676416), clock 30, endpoint 1100339378 + 1162261467 z. -/
def route49 : Chain :=
  ⟨⟨9148822354, 9663676416⟩, 30, [], 30⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9148822354 9663676416 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 7941735 (mod 8388608): B = 9148878802 (mod 9663676416), clock 30, endpoint 9903115505 + 10460353203 z. -/
def route50 : Chain :=
  ⟨⟨9148878802, 9663676416⟩, 30, [], 30⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9148878802 9663676416 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 7941778 (mod 8388608): B = 9148928338 (mod 9663676416), clock 30, endpoint 1100352125 + 1162261467 z. -/
def route51 : Chain :=
  ⟨⟨9148928338, 9663676416⟩, 30, [], 30⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9148928338 9663676416 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 7941877 (mod 8388608): B = 9149042386 (mod 9663676416), clock 30, endpoint 13584764 + 14348907 z. -/
def route52 : Chain :=
  ⟨⟨9149042386, 9663676416⟩, 30, [], 30⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9149042386 9663676416 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 7942088 (mod 8388608): B = 9149285458 (mod 9663676416), clock 30, endpoint 366798359 + 387420489 z. -/
def route53 : Chain :=
  ⟨⟨9149285458, 9663676416⟩, 30, [], 30⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9149285458 9663676416 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 7942270 (mod 8388608): B = 9149495122 (mod 9663676416), clock 30, endpoint 366806765 + 387420489 z. -/
def route54 : Chain :=
  ⟨⟨9149495122, 9663676416⟩, 30, [], 30⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9149495122 9663676416 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 7942379 (mod 8388608): B = 9149620690 (mod 9663676416), clock 30, endpoint 122270600 + 129140163 z. -/
def route55 : Chain :=
  ⟨⟨9149620690, 9663676416⟩, 30, [], 30⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9149620690 9663676416 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 7942455 (mod 8388608): B = 9149708242 (mod 9663676416), clock 30, endpoint 122271770 + 129140163 z. -/
def route56 : Chain :=
  ⟨⟨9149708242, 9663676416⟩, 30, [], 30⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9149708242 9663676416 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 7942544 (mod 8388608): B = 9149810770 (mod 9663676416), clock 30, endpoint 366819419 + 387420489 z. -/
def route57 : Chain :=
  ⟨⟨9149810770, 9663676416⟩, 30, [], 30⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9149810770 9663676416 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 7942582 (mod 8388608): B = 9149854546 (mod 9663676416), clock 30, endpoint 366821174 + 387420489 z. -/
def route58 : Chain :=
  ⟨⟨9149854546, 9663676416⟩, 30, [], 30⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9149854546 9663676416 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 7942597 (mod 8388608): B = 9149871826 (mod 9663676416), clock 30, endpoint 366821867 + 387420489 z. -/
def route59 : Chain :=
  ⟨⟨9149871826, 9663676416⟩, 30, [], 30⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9149871826 9663676416 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 7942612 (mod 8388608): B = 9149889106 (mod 9663676416), clock 30, endpoint 366822560 + 387420489 z. -/
def route60 : Chain :=
  ⟨⟨9149889106, 9663676416⟩, 30, [], 30⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9149889106 9663676416 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 7943000 (mod 8388608): B = 9150336082 (mod 9663676416), clock 30, endpoint 366840479 + 387420489 z. -/
def route61 : Chain :=
  ⟨⟨9150336082, 9663676416⟩, 30, [], 30⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9150336082 9663676416 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 7943327 (mod 8388608): B = 9150712786 (mod 9663676416), clock 30, endpoint 3301700231 + 3486784401 z. -/
def route62 : Chain :=
  ⟨⟨9150712786, 9663676416⟩, 30, [], 30⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9150712786 9663676416 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 7943422 (mod 8388608): B = 9150822226 (mod 9663676416), clock 30, endpoint 1100579906 + 1162261467 z. -/
def route63 : Chain :=
  ⟨⟨9150822226, 9663676416⟩, 30, [], 30⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9150822226 9663676416 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 7943606 (mod 8388608): B = 9151034194 (mod 9663676416), clock 30, endpoint 3301816196 + 3486784401 z. -/
def route64 : Chain :=
  ⟨⟨9151034194, 9663676416⟩, 30, [], 30⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9151034194 9663676416 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 7943614 (mod 8388608): B = 9151043410 (mod 9663676416), clock 30, endpoint 1100606507 + 1162261467 z. -/
def route65 : Chain :=
  ⟨⟨9151043410, 9663676416⟩, 30, [], 30⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9151043410 9663676416 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 7943798 (mod 8388608): B = 9151255378 (mod 9663676416), clock 30, endpoint 366877334 + 387420489 z. -/
def route66 : Chain :=
  ⟨⟨9151255378, 9663676416⟩, 30, [], 30⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9151255378 9663676416 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 7943853 (mod 8388608): B = 9151318738 (mod 9663676416), clock 30, endpoint 40764431 + 43046721 z. -/
def route67 : Chain :=
  ⟨⟨9151318738, 9663676416⟩, 30, [], 30⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9151318738 9663676416 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 7944178 (mod 8388608): B = 9151693138 (mod 9663676416), clock 30, endpoint 366894884 + 387420489 z. -/
def route68 : Chain :=
  ⟨⟨9151693138, 9663676416⟩, 30, [], 30⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9151693138 9663676416 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 7944330 (mod 8388608): B = 9151868242 (mod 9663676416), clock 30, endpoint 366901904 + 387420489 z. -/
def route69 : Chain :=
  ⟨⟨9151868242, 9663676416⟩, 30, [], 30⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9151868242 9663676416 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 7944851 (mod 8388608): B = 9152468434 (mod 9663676416), clock 30, endpoint 1100777897 + 1162261467 z. -/
def route70 : Chain :=
  ⟨⟨9152468434, 9663676416⟩, 30, [], 30⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9152468434 9663676416 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 7944896 (mod 8388608): B = 9152520274 (mod 9663676416), clock 30, endpoint 1100784131 + 1162261467 z. -/
def route71 : Chain :=
  ⟨⟨9152520274, 9663676416⟩, 30, [], 30⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9152520274 9663676416 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 7946574 (mod 8388608): B = 9154453330 (mod 9663676416), clock 30, endpoint 1101016622 + 1162261467 z. -/
def route72 : Chain :=
  ⟨⟨9154453330, 9663676416⟩, 30, [], 30⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9154453330 9663676416 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 7946650 (mod 8388608): B = 9154540882 (mod 9663676416), clock 30, endpoint 1101027152 + 1162261467 z. -/
def route73 : Chain :=
  ⟨⟨9154540882, 9663676416⟩, 30, [], 30⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9154540882 9663676416 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 7946840 (mod 8388608): B = 9154759762 (mod 9663676416), clock 30, endpoint 1101053477 + 1162261467 z. -/
def route74 : Chain :=
  ⟨⟨9154759762, 9663676416⟩, 30, [], 30⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9154759762 9663676416 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 7947426 (mod 8388608): B = 9155434834 (mod 9663676416), clock 30, endpoint 122348297 + 129140163 z. -/
def route75 : Chain :=
  ⟨⟨9155434834, 9663676416⟩, 30, [], 30⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9155434834 9663676416 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 7948057 (mod 8388608): B = 9156161746 (mod 9663676416), clock 30, endpoint 40786004 + 43046721 z. -/
def route76 : Chain :=
  ⟨⟨9156161746, 9663676416⟩, 30, [], 30⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9156161746 9663676416 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 7948440 (mod 8388608): B = 9156602962 (mod 9663676416), clock 30, endpoint 3303825482 + 3486784401 z. -/
def route77 : Chain :=
  ⟨⟨9156602962, 9663676416⟩, 30, [], 30⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9156602962 9663676416 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 7949072 (mod 8388608): B = 9157331026 (mod 9663676416), clock 30, endpoint 1101362726 + 1162261467 z. -/
def route78 : Chain :=
  ⟨⟨9157331026, 9663676416⟩, 30, [], 30⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9157331026 9663676416 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 7950053 (mod 8388608): B = 9158461138 (mod 9663676416), clock 30, endpoint 367166216 + 387420489 z. -/
def route79 : Chain :=
  ⟨⟨9158461138, 9663676416⟩, 30, [], 30⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9158461138 9663676416 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 7950699 (mod 8388608): B = 9159205330 (mod 9663676416), clock 30, endpoint 367196051 + 387420489 z. -/
def route80 : Chain :=
  ⟨⟨9159205330, 9663676416⟩, 30, [], 30⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9159205330 9663676416 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 7950709 (mod 8388608): B = 9159216850 (mod 9663676416), clock 30, endpoint 122398838 + 129140163 z. -/
def route81 : Chain :=
  ⟨⟨9159216850, 9663676416⟩, 30, [], 30⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9159216850 9663676416 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 7951103 (mod 8388608): B = 9159670738 (mod 9663676416), clock 30, endpoint 1101644126 + 1162261467 z. -/
def route82 : Chain :=
  ⟨⟨9159670738, 9663676416⟩, 30, [], 30⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9159670738 9663676416 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 7951199 (mod 8388608): B = 9159781330 (mod 9663676416), clock 30, endpoint 3304972280 + 3486784401 z. -/
def route83 : Chain :=
  ⟨⟨9159781330, 9663676416⟩, 30, [], 30⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9159781330 9663676416 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 7951249 (mod 8388608): B = 9159838930 (mod 9663676416), clock 30, endpoint 40802384 + 43046721 z. -/
def route84 : Chain :=
  ⟨⟨9159838930, 9663676416⟩, 30, [], 30⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9159838930 9663676416 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 7951269 (mod 8388608): B = 9159861970 (mod 9663676416), clock 30, endpoint 367222376 + 387420489 z. -/
def route85 : Chain :=
  ⟨⟨9159861970, 9663676416⟩, 30, [], 30⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9159861970 9663676416 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 7951281 (mod 8388608): B = 9159875794 (mod 9663676416), clock 30, endpoint 1101668789 + 1162261467 z. -/
def route86 : Chain :=
  ⟨⟨9159875794, 9663676416⟩, 30, [], 30⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9159875794 9663676416 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 7951342 (mod 8388608): B = 9159946066 (mod 9663676416), clock 30, endpoint 1101677240 + 1162261467 z. -/
def route87 : Chain :=
  ⟨⟨9159946066, 9663676416⟩, 30, [], 30⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9159946066 9663676416 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 7951414 (mod 8388608): B = 9160029010 (mod 9663676416), clock 30, endpoint 3305061650 + 3486784401 z. -/
def route88 : Chain :=
  ⟨⟨9160029010, 9663676416⟩, 30, [], 30⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9160029010 9663676416 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 7951695 (mod 8388608): B = 9160352722 (mod 9663676416), clock 30, endpoint 367242050 + 387420489 z. -/
def route89 : Chain :=
  ⟨⟨9160352722, 9663676416⟩, 30, [], 30⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9160352722 9663676416 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 7951727 (mod 8388608): B = 9160389586 (mod 9663676416), clock 30, endpoint 122414510 + 129140163 z. -/
def route90 : Chain :=
  ⟨⟨9160389586, 9663676416⟩, 30, [], 30⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9160389586 9663676416 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 7951802 (mod 8388608): B = 9160475986 (mod 9663676416), clock 30, endpoint 3305222921 + 3486784401 z. -/
def route91 : Chain :=
  ⟨⟨9160475986, 9663676416⟩, 30, [], 30⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9160475986 9663676416 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 7951923 (mod 8388608): B = 9160615378 (mod 9663676416), clock 30, endpoint 367252580 + 387420489 z. -/
def route92 : Chain :=
  ⟨⟨9160615378, 9663676416⟩, 30, [], 30⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9160615378 9663676416 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 7951988 (mod 8388608): B = 9160690258 (mod 9663676416), clock 30, endpoint 1101766745 + 1162261467 z. -/
def route93 : Chain :=
  ⟨⟨9160690258, 9663676416⟩, 30, [], 30⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9160690258 9663676416 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 7952216 (mod 8388608): B = 9160952914 (mod 9663676416), clock 30, endpoint 1101798335 + 1162261467 z. -/
def route94 : Chain :=
  ⟨⟨9160952914, 9663676416⟩, 30, [], 30⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9160952914 9663676416 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 7952307 (mod 8388608): B = 9161057746 (mod 9663676416), clock 30, endpoint 1101810944 + 1162261467 z. -/
def route95 : Chain :=
  ⟨⟨9161057746, 9663676416⟩, 30, [], 30⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9161057746 9663676416 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 7952390 (mod 8388608): B = 9161153362 (mod 9663676416), clock 30, endpoint 1101822446 + 1162261467 z. -/
def route96 : Chain :=
  ⟨⟨9161153362, 9663676416⟩, 30, [], 30⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9161153362 9663676416 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 7952454 (mod 8388608): B = 9161227090 (mod 9663676416), clock 30, endpoint 367277105 + 387420489 z. -/
def route97 : Chain :=
  ⟨⟨9161227090, 9663676416⟩, 30, [], 30⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9161227090 9663676416 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 7952535 (mod 8388608): B = 9161320402 (mod 9663676416), clock 30, endpoint 1101842534 + 1162261467 z. -/
def route98 : Chain :=
  ⟨⟨9161320402, 9663676416⟩, 30, [], 30⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9161320402 9663676416 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 7954791 (mod 8388608): B = 9163919314 (mod 9663676416), clock 30, endpoint 122461679 + 129140163 z. -/
def route99 : Chain :=
  ⟨⟨9163919314, 9663676416⟩, 30, [], 30⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9163919314 9663676416 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 7955513 (mod 8388608): B = 9164751058 (mod 9663676416), clock 30, endpoint 122472794 + 129140163 z. -/
def route100 : Chain :=
  ⟨⟨9164751058, 9663676416⟩, 30, [], 30⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9164751058 9663676416 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 7956037 (mod 8388608): B = 9165354706 (mod 9663676416), clock 30, endpoint 40826954 + 43046721 z. -/
def route101 : Chain :=
  ⟨⟨9165354706, 9663676416⟩, 30, [], 30⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9165354706 9663676416 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 7956245 (mod 8388608): B = 9165594322 (mod 9663676416), clock 30, endpoint 367452188 + 387420489 z. -/
def route102 : Chain :=
  ⟨⟨9165594322, 9663676416⟩, 30, [], 30⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9165594322 9663676416 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 7956685 (mod 8388608): B = 9166101202 (mod 9663676416), clock 30, endpoint 1102417526 + 1162261467 z. -/
def route103 : Chain :=
  ⟨⟨9166101202, 9663676416⟩, 30, [], 30⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9166101202 9663676416 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 7957261 (mod 8388608): B = 9166764754 (mod 9663676416), clock 30, endpoint 122499704 + 129140163 z. -/
def route104 : Chain :=
  ⟨⟨9166764754, 9663676416⟩, 30, [], 30⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9166764754 9663676416 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 7957337 (mod 8388608): B = 9166852306 (mod 9663676416), clock 30, endpoint 122500874 + 129140163 z. -/
def route105 : Chain :=
  ⟨⟨9166852306, 9663676416⟩, 30, [], 30⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9166852306 9663676416 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 7957518 (mod 8388608): B = 9167060818 (mod 9663676416), clock 30, endpoint 1102532939 + 1162261467 z. -/
def route106 : Chain :=
  ⟨⟨9167060818, 9663676416⟩, 30, [], 30⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9167060818 9663676416 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 7957527 (mod 8388608): B = 9167071186 (mod 9663676416), clock 30, endpoint 122503799 + 129140163 z. -/
def route107 : Chain :=
  ⟨⟨9167071186, 9663676416⟩, 30, [], 30⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9167071186 9663676416 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 7957775 (mod 8388608): B = 9167356882 (mod 9663676416), clock 30, endpoint 40835873 + 43046721 z. -/
def route108 : Chain :=
  ⟨⟨9167356882, 9663676416⟩, 30, [], 30⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9167356882 9663676416 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 7957874 (mod 8388608): B = 9167470930 (mod 9663676416), clock 30, endpoint 367527422 + 387420489 z. -/
def route109 : Chain :=
  ⟨⟨9167470930, 9663676416⟩, 30, [], 30⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9167470930 9663676416 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 7958011 (mod 8388608): B = 9167628754 (mod 9663676416), clock 30, endpoint 367533749 + 387420489 z. -/
def route110 : Chain :=
  ⟨⟨9167628754, 9663676416⟩, 30, [], 30⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9167628754 9663676416 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 7958375 (mod 8388608): B = 9168048082 (mod 9663676416), clock 30, endpoint 367550561 + 387420489 z. -/
def route111 : Chain :=
  ⟨⟨9168048082, 9663676416⟩, 30, [], 30⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9168048082 9663676416 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 7958393 (mod 8388608): B = 9168068818 (mod 9663676416), clock 30, endpoint 13613015 + 14348907 z. -/
def route112 : Chain :=
  ⟨⟨9168068818, 9663676416⟩, 30, [], 30⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9168068818 9663676416 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 7958674 (mod 8388608): B = 9168392530 (mod 9663676416), clock 30, endpoint 1102693106 + 1162261467 z. -/
def route113 : Chain :=
  ⟨⟨9168392530, 9663676416⟩, 30, [], 30⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9168392530 9663676416 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 7959096 (mod 8388608): B = 9168878674 (mod 9663676416), clock 30, endpoint 3308254724 + 3486784401 z. -/
def route114 : Chain :=
  ⟨⟨9168878674, 9663676416⟩, 30, [], 30⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9168878674 9663676416 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 7959254 (mod 8388608): B = 9169060690 (mod 9663676416), clock 30, endpoint 1102773467 + 1162261467 z. -/
def route115 : Chain :=
  ⟨⟨9169060690, 9663676416⟩, 30, [], 30⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9169060690 9663676416 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 7959338 (mod 8388608): B = 9169157458 (mod 9663676416), clock 30, endpoint 9925065938 + 10460353203 z. -/
def route116 : Chain :=
  ⟨⟨9169157458, 9663676416⟩, 30, [], 30⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9169157458 9663676416 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 7959592 (mod 8388608): B = 9169450066 (mod 9663676416), clock 30, endpoint 367606766 + 387420489 z. -/
def route117 : Chain :=
  ⟨⟨9169450066, 9663676416⟩, 30, [], 30⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9169450066 9663676416 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 7960010 (mod 8388608): B = 9169931602 (mod 9663676416), clock 30, endpoint 367626071 + 387420489 z. -/
def route118 : Chain :=
  ⟨⟨9169931602, 9663676416⟩, 30, [], 30⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9169931602 9663676416 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 7960014 (mod 8388608): B = 9169936210 (mod 9663676416), clock 30, endpoint 1102878767 + 1162261467 z. -/
def route119 : Chain :=
  ⟨⟨9169936210, 9663676416⟩, 30, [], 30⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9169936210 9663676416 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 7960162 (mod 8388608): B = 9170106706 (mod 9663676416), clock 30, endpoint 367633091 + 387420489 z. -/
def route120 : Chain :=
  ⟨⟨9170106706, 9663676416⟩, 30, [], 30⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9170106706 9663676416 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 7960250 (mod 8388608): B = 9170208082 (mod 9663676416), clock 30, endpoint 1102911464 + 1162261467 z. -/
def route121 : Chain :=
  ⟨⟨9170208082, 9663676416⟩, 30, [], 30⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9170208082 9663676416 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 7960531 (mod 8388608): B = 9170531794 (mod 9663676416), clock 30, endpoint 1102950398 + 1162261467 z. -/
def route122 : Chain :=
  ⟨⟨9170531794, 9663676416⟩, 30, [], 30⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9170531794 9663676416 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 7960619 (mod 8388608): B = 9170633170 (mod 9663676416), clock 30, endpoint 1102962590 + 1162261467 z. -/
def route123 : Chain :=
  ⟨⟨9170633170, 9663676416⟩, 30, [], 30⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9170633170 9663676416 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 7962002 (mod 8388608): B = 9172226386 (mod 9663676416), clock 30, endpoint 29785163609 + 31381059609 z. -/
def route124 : Chain :=
  ⟨⟨9172226386, 9663676416⟩, 30, [], 30⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9172226386 9663676416 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 7962239 (mod 8388608): B = 9172499410 (mod 9663676416), clock 30, endpoint 122576339 + 129140163 z. -/
def route125 : Chain :=
  ⟨⟨9172499410, 9663676416⟩, 30, [], 30⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9172499410 9663676416 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 7962899 (mod 8388608): B = 9173259730 (mod 9663676416), clock 30, endpoint 122586500 + 129140163 z. -/
def route126 : Chain :=
  ⟨⟨9173259730, 9663676416⟩, 30, [], 30⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9173259730 9663676416 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 7963128 (mod 8388608): B = 9173523538 (mod 9663676416), clock 30, endpoint 1103310218 + 1162261467 z. -/
def route127 : Chain :=
  ⟨⟨9173523538, 9663676416⟩, 30, [], 30⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9173523538 9663676416 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 7963263 (mod 8388608): B = 9173679058 (mod 9663676416), clock 30, endpoint 3309986774 + 3486784401 z. -/
def route128 : Chain :=
  ⟨⟨9173679058, 9663676416⟩, 30, [], 30⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9173679058 9663676416 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 7963486 (mod 8388608): B = 9173935954 (mod 9663676416), clock 30, endpoint 122595536 + 129140163 z. -/
def route129 : Chain :=
  ⟨⟨9173935954, 9663676416⟩, 30, [], 30⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9173935954 9663676416 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 7963503 (mod 8388608): B = 9173955538 (mod 9663676416), clock 30, endpoint 9930259577 + 10460353203 z. -/
def route130 : Chain :=
  ⟨⟨9173955538, 9663676416⟩, 30, [], 30⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9173955538 9663676416 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 7964339 (mod 8388608): B = 9174918610 (mod 9663676416), clock 30, endpoint 9931302047 + 10460353203 z. -/
def route131 : Chain :=
  ⟨⟨9174918610, 9663676416⟩, 30, [], 30⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9174918610 9663676416 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 7964904 (mod 8388608): B = 9175569490 (mod 9663676416), clock 30, endpoint 1103556287 + 1162261467 z. -/
def route132 : Chain :=
  ⟨⟨9175569490, 9663676416⟩, 30, [], 30⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9175569490 9663676416 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 7965038 (mod 8388608): B = 9175723858 (mod 9663676416), clock 30, endpoint 3310724558 + 3486784401 z. -/
def route133 : Chain :=
  ⟨⟨9175723858, 9663676416⟩, 30, [], 30⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9175723858 9663676416 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 7966015 (mod 8388608): B = 9176849362 (mod 9663676416), clock 30, endpoint 3311130656 + 3486784401 z. -/
def route134 : Chain :=
  ⟨⟨9176849362, 9663676416⟩, 30, [], 30⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9176849362 9663676416 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 7966334 (mod 8388608): B = 9177216850 (mod 9663676416), clock 30, endpoint 3311263253 + 3486784401 z. -/
def route135 : Chain :=
  ⟨⟨9177216850, 9663676416⟩, 30, [], 30⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9177216850 9663676416 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 7966419 (mod 8388608): B = 9177314770 (mod 9663676416), clock 30, endpoint 122640689 + 129140163 z. -/
def route136 : Chain :=
  ⟨⟨9177314770, 9663676416⟩, 30, [], 30⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9177314770 9663676416 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 7966759 (mod 8388608): B = 9177706450 (mod 9663676416), clock 30, endpoint 367937768 + 387420489 z. -/
def route137 : Chain :=
  ⟨⟨9177706450, 9663676416⟩, 30, [], 30⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9177706450 9663676416 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 7966821 (mod 8388608): B = 9177777874 (mod 9663676416), clock 30, endpoint 1103821892 + 1162261467 z. -/
def route138 : Chain :=
  ⟨⟨9177777874, 9663676416⟩, 30, [], 30⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9177777874 9663676416 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 7967134 (mod 8388608): B = 9178138450 (mod 9663676416), clock 30, endpoint 122651696 + 129140163 z. -/
def route139 : Chain :=
  ⟨⟨9178138450, 9663676416⟩, 30, [], 30⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9178138450 9663676416 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 7967288 (mod 8388608): B = 9178315858 (mod 9663676416), clock 30, endpoint 1103886596 + 1162261467 z. -/
def route140 : Chain :=
  ⟨⟨9178315858, 9663676416⟩, 30, [], 30⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9178315858 9663676416 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 7967326 (mod 8388608): B = 9178359634 (mod 9663676416), clock 30, endpoint 1103891861 + 1162261467 z. -/
def route141 : Chain :=
  ⟨⟨9178359634, 9663676416⟩, 30, [], 30⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9178359634 9663676416 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 7967554 (mod 8388608): B = 9178622290 (mod 9663676416), clock 30, endpoint 1103923451 + 1162261467 z. -/
def route142 : Chain :=
  ⟨⟨9178622290, 9663676416⟩, 30, [], 30⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9178622290 9663676416 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 7967765 (mod 8388608): B = 9178865362 (mod 9663676416), clock 30, endpoint 40887137 + 43046721 z. -/
def route143 : Chain :=
  ⟨⟨9178865362, 9663676416⟩, 30, [], 30⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9178865362 9663676416 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 7967782 (mod 8388608): B = 9178884946 (mod 9663676416), clock 30, endpoint 1103955041 + 1162261467 z. -/
def route144 : Chain :=
  ⟨⟨9178884946, 9663676416⟩, 30, [], 30⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9178884946 9663676416 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 7967793 (mod 8388608): B = 9178897618 (mod 9663676416), clock 30, endpoint 367985522 + 387420489 z. -/
def route145 : Chain :=
  ⟨⟨9178897618, 9663676416⟩, 30, [], 30⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9178897618 9663676416 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 7967823 (mod 8388608): B = 9178932178 (mod 9663676416), clock 30, endpoint 367986908 + 387420489 z. -/
def route146 : Chain :=
  ⟨⟨9178932178, 9663676416⟩, 30, [], 30⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9178932178 9663676416 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 7967891 (mod 8388608): B = 9179010514 (mod 9663676416), clock 30, endpoint 1103970143 + 1162261467 z. -/
def route147 : Chain :=
  ⟨⟨9179010514, 9663676416⟩, 30, [], 30⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9179010514 9663676416 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 7968242 (mod 8388608): B = 9179414866 (mod 9663676416), clock 30, endpoint 3312056324 + 3486784401 z. -/
def route148 : Chain :=
  ⟨⟨9179414866, 9663676416⟩, 30, [], 30⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9179414866 9663676416 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 7968542 (mod 8388608): B = 9179760466 (mod 9663676416), clock 30, endpoint 1104060341 + 1162261467 z. -/
def route149 : Chain :=
  ⟨⟨9179760466, 9663676416⟩, 30, [], 30⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9179760466 9663676416 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 7968595 (mod 8388608): B = 9179821522 (mod 9663676416), clock 30, endpoint 1104067685 + 1162261467 z. -/
def route150 : Chain :=
  ⟨⟨9179821522, 9663676416⟩, 30, [], 30⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9179821522 9663676416 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 7968690 (mod 8388608): B = 9179930962 (mod 9663676416), clock 30, endpoint 368026949 + 387420489 z. -/
def route151 : Chain :=
  ⟨⟨9179930962, 9663676416⟩, 30, [], 30⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9179930962 9663676416 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 7968823 (mod 8388608): B = 9180084178 (mod 9663676416), clock 30, endpoint 1104099275 + 1162261467 z. -/
def route152 : Chain :=
  ⟨⟨9180084178, 9663676416⟩, 30, [], 30⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9180084178 9663676416 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 7969199 (mod 8388608): B = 9180517330 (mod 9663676416), clock 30, endpoint 9937362323 + 10460353203 z. -/
def route153 : Chain :=
  ⟨⟨9180517330, 9663676416⟩, 30, [], 30⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9180517330 9663676416 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 7969410 (mod 8388608): B = 9180760402 (mod 9663676416), clock 30, endpoint 3312541811 + 3486784401 z. -/
def route154 : Chain :=
  ⟨⟨9180760402, 9663676416⟩, 30, [], 30⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9180760402 9663676416 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 7969472 (mod 8388608): B = 9180831826 (mod 9663676416), clock 30, endpoint 1104189194 + 1162261467 z. -/
def route155 : Chain :=
  ⟨⟨9180831826, 9663676416⟩, 30, [], 30⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9180831826 9663676416 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 7969495 (mod 8388608): B = 9180858322 (mod 9663676416), clock 30, endpoint 368064128 + 387420489 z. -/
def route156 : Chain :=
  ⟨⟨9180858322, 9663676416⟩, 30, [], 30⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9180858322 9663676416 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 7969534 (mod 8388608): B = 9180903250 (mod 9663676416), clock 30, endpoint 3312593354 + 3486784401 z. -/
def route157 : Chain :=
  ⟨⟨9180903250, 9663676416⟩, 30, [], 30⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9180903250 9663676416 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 7969684 (mod 8388608): B = 9181076050 (mod 9663676416), clock 30, endpoint 1104218567 + 1162261467 z. -/
def route158 : Chain :=
  ⟨⟨9181076050, 9663676416⟩, 30, [], 30⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9181076050 9663676416 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 7969841 (mod 8388608): B = 9181256914 (mod 9663676416), clock 30, endpoint 1104240320 + 1162261467 z. -/
def route159 : Chain :=
  ⟨⟨9181256914, 9663676416⟩, 30, [], 30⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9181256914 9663676416 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 7970159 (mod 8388608): B = 9181623250 (mod 9663676416), clock 30, endpoint 40899422 + 43046721 z. -/
def route160 : Chain :=
  ⟨⟨9181623250, 9663676416⟩, 30, [], 30⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9181623250 9663676416 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 7970395 (mod 8388608): B = 9181895122 (mod 9663676416), clock 30, endpoint 122701898 + 129140163 z. -/
def route161 : Chain :=
  ⟨⟨9181895122, 9663676416⟩, 30, [], 30⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9181895122 9663676416 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 7970547 (mod 8388608): B = 9182070226 (mod 9663676416), clock 30, endpoint 122704238 + 129140163 z. -/
def route162 : Chain :=
  ⟨⟨9182070226, 9663676416⟩, 30, [], 30⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9182070226 9663676416 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 7970687 (mod 8388608): B = 9182231506 (mod 9663676416), clock 30, endpoint 368119181 + 387420489 z. -/
def route163 : Chain :=
  ⟨⟨9182231506, 9663676416⟩, 30, [], 30⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9182231506 9663676416 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 7970769 (mod 8388608): B = 9182325970 (mod 9663676416), clock 30, endpoint 1104368897 + 1162261467 z. -/
def route164 : Chain :=
  ⟨⟨9182325970, 9663676416⟩, 30, [], 30⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9182325970 9663676416 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 7970911 (mod 8388608): B = 9182489554 (mod 9663676416), clock 30, endpoint 1104388571 + 1162261467 z. -/
def route165 : Chain :=
  ⟨⟨9182489554, 9663676416⟩, 30, [], 30⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9182489554 9663676416 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 7971443 (mod 8388608): B = 9183102418 (mod 9663676416), clock 30, endpoint 1104462281 + 1162261467 z. -/
def route166 : Chain :=
  ⟨⟨9183102418, 9663676416⟩, 30, [], 30⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9183102418 9663676416 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 7973274 (mod 8388608): B = 9185211730 (mod 9663676416), clock 30, endpoint 1104715970 + 1162261467 z. -/
def route167 : Chain :=
  ⟨⟨9185211730, 9663676416⟩, 30, [], 30⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9185211730 9663676416 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 7973312 (mod 8388608): B = 9185255506 (mod 9663676416), clock 30, endpoint 1104721235 + 1162261467 z. -/
def route168 : Chain :=
  ⟨⟨9185255506, 9663676416⟩, 30, [], 30⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9185255506 9663676416 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 7973395 (mod 8388608): B = 9185351122 (mod 9663676416), clock 30, endpoint 3314198207 + 3486784401 z. -/
def route169 : Chain :=
  ⟨⟨9185351122, 9663676416⟩, 30, [], 30⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9185351122 9663676416 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 7973715 (mod 8388608): B = 9185719762 (mod 9663676416), clock 30, endpoint 122753009 + 129140163 z. -/
def route170 : Chain :=
  ⟨⟨9185719762, 9663676416⟩, 30, [], 30⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9185719762 9663676416 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 7974250 (mod 8388608): B = 9186336082 (mod 9663676416), clock 30, endpoint 1104851198 + 1162261467 z. -/
def route171 : Chain :=
  ⟨⟨9186336082, 9663676416⟩, 30, [], 30⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9186336082 9663676416 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 7974278 (mod 8388608): B = 9186368338 (mod 9663676416), clock 30, endpoint 122761676 + 129140163 z. -/
def route172 : Chain :=
  ⟨⟨9186368338, 9663676416⟩, 30, [], 30⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9186368338 9663676416 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 7974338 (mod 8388608): B = 9186437458 (mod 9663676416), clock 30, endpoint 1104863390 + 1162261467 z. -/
def route173 : Chain :=
  ⟨⟨9186437458, 9663676416⟩, 30, [], 30⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9186437458 9663676416 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 7974398 (mod 8388608): B = 9186506578 (mod 9663676416), clock 30, endpoint 368290568 + 387420489 z. -/
def route174 : Chain :=
  ⟨⟨9186506578, 9663676416⟩, 30, [], 30⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9186506578 9663676416 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 7974627 (mod 8388608): B = 9186770386 (mod 9663676416), clock 30, endpoint 122767049 + 129140163 z. -/
def route175 : Chain :=
  ⟨⟨9186770386, 9663676416⟩, 30, [], 30⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9186770386 9663676416 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 7974744 (mod 8388608): B = 9186905170 (mod 9663676416), clock 30, endpoint 1104919643 + 1162261467 z. -/
def route176 : Chain :=
  ⟨⟨9186905170, 9663676416⟩, 30, [], 30⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9186905170 9663676416 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 7974879 (mod 8388608): B = 9187060690 (mod 9663676416), clock 30, endpoint 122770928 + 129140163 z. -/
def route177 : Chain :=
  ⟨⟨9187060690, 9663676416⟩, 30, [], 30⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9187060690 9663676416 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 7975044 (mod 8388608): B = 9187250770 (mod 9663676416), clock 30, endpoint 368320403 + 387420489 z. -/
def route178 : Chain :=
  ⟨⟨9187250770, 9663676416⟩, 30, [], 30⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9187250770 9663676416 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 7975347 (mod 8388608): B = 9187599826 (mod 9663676416), clock 30, endpoint 368334398 + 387420489 z. -/
def route179 : Chain :=
  ⟨⟨9187599826, 9663676416⟩, 30, [], 30⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9187599826 9663676416 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 7975512 (mod 8388608): B = 9187789906 (mod 9663676416), clock 30, endpoint 9945234452 + 10460353203 z. -/
def route180 : Chain :=
  ⟨⟨9187789906, 9663676416⟩, 30, [], 30⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9187789906 9663676416 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 7975690 (mod 8388608): B = 9187994962 (mod 9663676416), clock 30, endpoint 368350238 + 387420489 z. -/
def route181 : Chain :=
  ⟨⟨9187994962, 9663676416⟩, 30, [], 30⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9187994962 9663676416 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 7976074 (mod 8388608): B = 9188437330 (mod 9663676416), clock 30, endpoint 1105103918 + 1162261467 z. -/
def route182 : Chain :=
  ⟨⟨9188437330, 9663676416⟩, 30, [], 30⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9188437330 9663676416 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 7976315 (mod 8388608): B = 9188714962 (mod 9663676416), clock 30, endpoint 40931012 + 43046721 z. -/
def route183 : Chain :=
  ⟨⟨9188714962, 9663676416⟩, 30, [], 30⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9188714962 9663676416 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 7976568 (mod 8388608): B = 9189006418 (mod 9663676416), clock 30, endpoint 1105172363 + 1162261467 z. -/
def route184 : Chain :=
  ⟨⟨9189006418, 9663676416⟩, 30, [], 30⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9189006418 9663676416 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 7976670 (mod 8388608): B = 9189123922 (mod 9663676416), clock 30, endpoint 368395499 + 387420489 z. -/
def route185 : Chain :=
  ⟨⟨9189123922, 9663676416⟩, 30, [], 30⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9189123922 9663676416 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 7976703 (mod 8388608): B = 9189161938 (mod 9663676416), clock 30, endpoint 122799008 + 129140163 z. -/
def route186 : Chain :=
  ⟨⟨9189161938, 9663676416⟩, 30, [], 30⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9189161938 9663676416 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 7976933 (mod 8388608): B = 9189426898 (mod 9663676416), clock 30, endpoint 1105222934 + 1162261467 z. -/
def route187 : Chain :=
  ⟨⟨9189426898, 9663676416⟩, 30, [], 30⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9189426898 9663676416 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 7977431 (mod 8388608): B = 9190000594 (mod 9663676416), clock 30, endpoint 3315875798 + 3486784401 z. -/
def route188 : Chain :=
  ⟨⟨9190000594, 9663676416⟩, 30, [], 30⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9190000594 9663676416 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 7978254 (mod 8388608): B = 9190948690 (mod 9663676416), clock 30, endpoint 122822885 + 129140163 z. -/
def route189 : Chain :=
  ⟨⟨9190948690, 9663676416⟩, 30, [], 30⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9190948690 9663676416 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 7978367 (mod 8388608): B = 9191078866 (mod 9663676416), clock 30, endpoint 40941542 + 43046721 z. -/
def route190 : Chain :=
  ⟨⟨9191078866, 9663676416⟩, 30, [], 30⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9191078866 9663676416 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 7978634 (mod 8388608): B = 9191386450 (mod 9663676416), clock 30, endpoint 122828735 + 129140163 z. -/
def route191 : Chain :=
  ⟨⟨9191386450, 9663676416⟩, 30, [], 30⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9191386450 9663676416 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 7978862 (mod 8388608): B = 9191649106 (mod 9663676416), clock 30, endpoint 122832245 + 129140163 z. -/
def route192 : Chain :=
  ⟨⟨9191649106, 9663676416⟩, 30, [], 30⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9191649106 9663676416 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 7978993 (mod 8388608): B = 9191800018 (mod 9663676416), clock 30, endpoint 9949575161 + 10460353203 z. -/
def route193 : Chain :=
  ⟨⟨9191800018, 9663676416⟩, 30, [], 30⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9191800018 9663676416 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 7979202 (mod 8388608): B = 9192040786 (mod 9663676416), clock 30, endpoint 3316611926 + 3486784401 z. -/
def route194 : Chain :=
  ⟨⟨9192040786, 9663676416⟩, 30, [], 30⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9192040786 9663676416 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 7980230 (mod 8388608): B = 9193225042 (mod 9663676416), clock 30, endpoint 122853305 + 129140163 z. -/
def route195 : Chain :=
  ⟨⟨9193225042, 9663676416⟩, 30, [], 30⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9193225042 9663676416 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 7980446 (mod 8388608): B = 9193473874 (mod 9663676416), clock 30, endpoint 3317129003 + 3486784401 z. -/
def route196 : Chain :=
  ⟨⟨9193473874, 9663676416⟩, 30, [], 30⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9193473874 9663676416 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 7980454 (mod 8388608): B = 9193483090 (mod 9663676416), clock 30, endpoint 1105710776 + 1162261467 z. -/
def route197 : Chain :=
  ⟨⟨9193483090, 9663676416⟩, 30, [], 30⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9193483090 9663676416 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 7980750 (mod 8388608): B = 9193824082 (mod 9663676416), clock 30, endpoint 3317255363 + 3486784401 z. -/
def route198 : Chain :=
  ⟨⟨9193824082, 9663676416⟩, 30, [], 30⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9193824082 9663676416 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 7980946 (mod 8388608): B = 9194049874 (mod 9663676416), clock 30, endpoint 3317336831 + 3486784401 z. -/
def route199 : Chain :=
  ⟨⟨9194049874, 9663676416⟩, 30, [], 30⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9194049874 9663676416 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 7981033 (mod 8388608): B = 9194150098 (mod 9663676416), clock 30, endpoint 368597000 + 387420489 z. -/
def route200 : Chain :=
  ⟨⟨9194150098, 9663676416⟩, 30, [], 30⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9194150098 9663676416 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 7981107 (mod 8388608): B = 9194235346 (mod 9663676416), clock 30, endpoint 3317403752 + 3486784401 z. -/
def route201 : Chain :=
  ⟨⟨9194235346, 9663676416⟩, 30, [], 30⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9194235346 9663676416 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 7981375 (mod 8388608): B = 9194544082 (mod 9663676416), clock 30, endpoint 368612795 + 387420489 z. -/
def route202 : Chain :=
  ⟨⟨9194544082, 9663676416⟩, 30, [], 30⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9194544082 9663676416 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 7981679 (mod 8388608): B = 9194894290 (mod 9663676416), clock 30, endpoint 368626835 + 387420489 z. -/
def route203 : Chain :=
  ⟨⟨9194894290, 9663676416⟩, 30, [], 30⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9194894290 9663676416 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 7981894 (mod 8388608): B = 9195141970 (mod 9663676416), clock 30, endpoint 40959641 + 43046721 z. -/
def route204 : Chain :=
  ⟨⟨9195141970, 9663676416⟩, 30, [], 30⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9195141970 9663676416 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 7982751 (mod 8388608): B = 9196129234 (mod 9663676416), clock 30, endpoint 368676344 + 387420489 z. -/
def route205 : Chain :=
  ⟨⟨9196129234, 9663676416⟩, 30, [], 30⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9196129234 9663676416 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 7982865 (mod 8388608): B = 9196260562 (mod 9663676416), clock 30, endpoint 368681609 + 387420489 z. -/
def route206 : Chain :=
  ⟨⟨9196260562, 9663676416⟩, 30, [], 30⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9196260562 9663676416 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 7982933 (mod 8388608): B = 9196338898 (mod 9663676416), clock 30, endpoint 368684750 + 387420489 z. -/
def route207 : Chain :=
  ⟨⟨9196338898, 9663676416⟩, 30, [], 30⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9196338898 9663676416 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 7983169 (mod 8388608): B = 9196610770 (mod 9663676416), clock 30, endpoint 368695649 + 387420489 z. -/
def route208 : Chain :=
  ⟨⟨9196610770, 9663676416⟩, 30, [], 30⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9196610770 9663676416 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 7983348 (mod 8388608): B = 9196816978 (mod 9663676416), clock 30, endpoint 1106111747 + 1162261467 z. -/
def route209 : Chain :=
  ⟨⟨9196816978, 9663676416⟩, 30, [], 30⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9196816978 9663676416 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 7983576 (mod 8388608): B = 9197079634 (mod 9663676416), clock 30, endpoint 1106143337 + 1162261467 z. -/
def route210 : Chain :=
  ⟨⟨9197079634, 9663676416⟩, 30, [], 30⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9197079634 9663676416 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 7983880 (mod 8388608): B = 9197429842 (mod 9663676416), clock 30, endpoint 1106185457 + 1162261467 z. -/
def route211 : Chain :=
  ⟨⟨9197429842, 9663676416⟩, 30, [], 30⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9197429842 9663676416 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 7983992 (mod 8388608): B = 9197558866 (mod 9663676416), clock 30, endpoint 122911220 + 129140163 z. -/
def route212 : Chain :=
  ⟨⟨9197558866, 9663676416⟩, 30, [], 30⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9197558866 9663676416 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 7984074 (mod 8388608): B = 9197653330 (mod 9663676416), clock 30, endpoint 3318637007 + 3486784401 z. -/
def route213 : Chain :=
  ⟨⟨9197653330, 9663676416⟩, 30, [], 30⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9197653330 9663676416 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 7984119 (mod 8388608): B = 9197705170 (mod 9663676416), clock 30, endpoint 368739524 + 387420489 z. -/
def route214 : Chain :=
  ⟨⟨9197705170, 9663676416⟩, 30, [], 30⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9197705170 9663676416 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 7984195 (mod 8388608): B = 9197792722 (mod 9663676416), clock 30, endpoint 368743034 + 387420489 z. -/
def route215 : Chain :=
  ⟨⟨9197792722, 9663676416⟩, 30, [], 30⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9197792722 9663676416 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 7984879 (mod 8388608): B = 9198580690 (mod 9663676416), clock 30, endpoint 368774624 + 387420489 z. -/
def route216 : Chain :=
  ⟨⟨9198580690, 9663676416⟩, 30, [], 30⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9198580690 9663676416 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 7985107 (mod 8388608): B = 9198843346 (mod 9663676416), clock 30, endpoint 368785154 + 387420489 z. -/
def route217 : Chain :=
  ⟨⟨9198843346, 9663676416⟩, 30, [], 30⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9198843346 9663676416 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 7985727 (mod 8388608): B = 9199557586 (mod 9663676416), clock 30, endpoint 1106441363 + 1162261467 z. -/
def route218 : Chain :=
  ⟨⟨9199557586, 9663676416⟩, 30, [], 30⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9199557586 9663676416 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 7985775 (mod 8388608): B = 9199612882 (mod 9663676416), clock 30, endpoint 1106448014 + 1162261467 z. -/
def route219 : Chain :=
  ⟨⟨9199612882, 9663676416⟩, 30, [], 30⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9199612882 9663676416 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 7986232 (mod 8388608): B = 9200139346 (mod 9663676416), clock 30, endpoint 368837111 + 387420489 z. -/
def route220 : Chain :=
  ⟨⟨9200139346, 9663676416⟩, 30, [], 30⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9200139346 9663676416 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 7986776 (mod 8388608): B = 9200766034 (mod 9663676416), clock 30, endpoint 9959280338 + 10460353203 z. -/
def route221 : Chain :=
  ⟨⟨9200766034, 9663676416⟩, 30, [], 30⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9200766034 9663676416 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 7986961 (mod 8388608): B = 9200979154 (mod 9663676416), clock 30, endpoint 368870780 + 387420489 z. -/
def route222 : Chain :=
  ⟨⟨9200979154, 9663676416⟩, 30, [], 30⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9200979154 9663676416 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 7987246 (mod 8388608): B = 9201307474 (mod 9663676416), clock 30, endpoint 3319955471 + 3486784401 z. -/
def route223 : Chain :=
  ⟨⟨9201307474, 9663676416⟩, 30, [], 30⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9201307474 9663676416 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 7987351 (mod 8388608): B = 9201428434 (mod 9663676416), clock 30, endpoint 1106666372 + 1162261467 z. -/
def route224 : Chain :=
  ⟨⟨9201428434, 9663676416⟩, 30, [], 30⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9201428434 9663676416 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 7988453 (mod 8388608): B = 9202697938 (mod 9663676416), clock 30, endpoint 1106819057 + 1162261467 z. -/
def route225 : Chain :=
  ⟨⟨9202697938, 9663676416⟩, 30, [], 30⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9202697938 9663676416 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 7988968 (mod 8388608): B = 9203291218 (mod 9663676416), clock 30, endpoint 368963471 + 387420489 z. -/
def route226 : Chain :=
  ⟨⟨9203291218, 9663676416⟩, 30, [], 30⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9203291218 9663676416 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 7989001 (mod 8388608): B = 9203329234 (mod 9663676416), clock 30, endpoint 122988332 + 129140163 z. -/
def route227 : Chain :=
  ⟨⟨9203329234, 9663676416⟩, 30, [], 30⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9203329234 9663676416 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 7989299 (mod 8388608): B = 9203672530 (mod 9663676416), clock 30, endpoint 3320808815 + 3486784401 z. -/
def route228 : Chain :=
  ⟨⟨9203672530, 9663676416⟩, 30, [], 30⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9203672530 9663676416 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 7989303 (mod 8388608): B = 9203677138 (mod 9663676416), clock 30, endpoint 3320810480 + 3486784401 z. -/
def route229 : Chain :=
  ⟨⟨9203677138, 9663676416⟩, 30, [], 30⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9203677138 9663676416 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 7989904 (mod 8388608): B = 9204369490 (mod 9663676416), clock 30, endpoint 1107020096 + 1162261467 z. -/
def route230 : Chain :=
  ⟨⟨9204369490, 9663676416⟩, 30, [], 30⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9204369490 9663676416 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 7990072 (mod 8388608): B = 9204563026 (mod 9663676416), clock 30, endpoint 1107043373 + 1162261467 z. -/
def route231 : Chain :=
  ⟨⟨9204563026, 9663676416⟩, 30, [], 30⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9204563026 9663676416 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 7990424 (mod 8388608): B = 9204968530 (mod 9663676416), clock 30, endpoint 1107092144 + 1162261467 z. -/
def route232 : Chain :=
  ⟨⟨9204968530, 9663676416⟩, 30, [], 30⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9204968530 9663676416 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 7991507 (mod 8388608): B = 9206216146 (mod 9663676416), clock 30, endpoint 3321726590 + 3486784401 z. -/
def route233 : Chain :=
  ⟨⟨9206216146, 9663676416⟩, 30, [], 30⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9206216146 9663676416 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 7991509 (mod 8388608): B = 9206218450 (mod 9663676416), clock 30, endpoint 123026942 + 129140163 z. -/
def route234 : Chain :=
  ⟨⟨9206218450, 9663676416⟩, 30, [], 30⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9206218450 9663676416 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 7991815 (mod 8388608): B = 9206570962 (mod 9663676416), clock 30, endpoint 1107284870 + 1162261467 z. -/
def route235 : Chain :=
  ⟨⟨9206570962, 9663676416⟩, 30, [], 30⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9206570962 9663676416 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 7992147 (mod 8388608): B = 9206953426 (mod 9663676416), clock 30, endpoint 41012255 + 43046721 z. -/
def route236 : Chain :=
  ⟨⟨9206953426, 9663676416⟩, 30, [], 30⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9206953426 9663676416 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 7992168 (mod 8388608): B = 9206977618 (mod 9663676416), clock 30, endpoint 369111260 + 387420489 z. -/
def route237 : Chain :=
  ⟨⟨9206977618, 9663676416⟩, 30, [], 30⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9206977618 9663676416 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 7992533 (mod 8388608): B = 9207398098 (mod 9663676416), clock 30, endpoint 3322153055 + 3486784401 z. -/
def route238 : Chain :=
  ⟨⟨9207398098, 9663676416⟩, 30, [], 30⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9207398098 9663676416 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 7992547 (mod 8388608): B = 9207414226 (mod 9663676416), clock 30, endpoint 369128765 + 387420489 z. -/
def route239 : Chain :=
  ⟨⟨9207414226, 9663676416⟩, 30, [], 30⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9207414226 9663676416 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 7992727 (mod 8388608): B = 9207621586 (mod 9663676416), clock 30, endpoint 1107411230 + 1162261467 z. -/
def route240 : Chain :=
  ⟨⟨9207621586, 9663676416⟩, 30, [], 30⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9207621586 9663676416 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 7992799 (mod 8388608): B = 9207704530 (mod 9663676416), clock 30, endpoint 369140402 + 387420489 z. -/
def route241 : Chain :=
  ⟨⟨9207704530, 9663676416⟩, 30, [], 30⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9207704530 9663676416 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 7993029 (mod 8388608): B = 9207969490 (mod 9663676416), clock 30, endpoint 123050342 + 129140163 z. -/
def route242 : Chain :=
  ⟨⟨9207969490, 9663676416⟩, 30, [], 30⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9207969490 9663676416 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 7993255 (mod 8388608): B = 9208229842 (mod 9663676416), clock 30, endpoint 369161462 + 387420489 z. -/
def route243 : Chain :=
  ⟨⟨9208229842, 9663676416⟩, 30, [], 30⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9208229842 9663676416 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 7993363 (mod 8388608): B = 9208354258 (mod 9663676416), clock 30, endpoint 1107499349 + 1162261467 z. -/
def route244 : Chain :=
  ⟨⟨9208354258, 9663676416⟩, 30, [], 30⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9208354258 9663676416 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 7993711 (mod 8388608): B = 9208755154 (mod 9663676416), clock 30, endpoint 369182522 + 387420489 z. -/
def route245 : Chain :=
  ⟨⟨9208755154, 9663676416⟩, 30, [], 30⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9208755154 9663676416 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 7994008 (mod 8388608): B = 9209097298 (mod 9663676416), clock 30, endpoint 29904895298 + 31381059609 z. -/
def route246 : Chain :=
  ⟨⟨9209097298, 9663676416⟩, 30, [], 30⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9209097298 9663676416 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 7994086 (mod 8388608): B = 9209187154 (mod 9663676416), clock 30, endpoint 123066614 + 129140163 z. -/
def route247 : Chain :=
  ⟨⟨9209187154, 9663676416⟩, 30, [], 30⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9209187154 9663676416 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 7994352 (mod 8388608): B = 9209493586 (mod 9663676416), clock 30, endpoint 123070709 + 129140163 z. -/
def route248 : Chain :=
  ⟨⟨9209493586, 9663676416⟩, 30, [], 30⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9209493586 9663676416 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 7994450 (mod 8388608): B = 9209606482 (mod 9663676416), clock 30, endpoint 1107649955 + 1162261467 z. -/
def route249 : Chain :=
  ⟨⟨9209606482, 9663676416⟩, 30, [], 30⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9209606482 9663676416 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 7994547 (mod 8388608): B = 9209718226 (mod 9663676416), clock 30, endpoint 369221132 + 387420489 z. -/
def route250 : Chain :=
  ⟨⟨9209718226, 9663676416⟩, 30, [], 30⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9209718226 9663676416 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 7994830 (mod 8388608): B = 9210044242 (mod 9663676416), clock 30, endpoint 1107702605 + 1162261467 z. -/
def route251 : Chain :=
  ⟨⟨9210044242, 9663676416⟩, 30, [], 30⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9210044242 9663676416 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 7994912 (mod 8388608): B = 9210138706 (mod 9663676416), clock 30, endpoint 369237989 + 387420489 z. -/
def route252 : Chain :=
  ⟨⟨9210138706, 9663676416⟩, 30, [], 30⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9210138706 9663676416 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 7995134 (mod 8388608): B = 9210394450 (mod 9663676416), clock 30, endpoint 1107744725 + 1162261467 z. -/
def route253 : Chain :=
  ⟨⟨9210394450, 9663676416⟩, 30, [], 30⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9210394450 9663676416 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 7995846 (mod 8388608): B = 9211214674 (mod 9663676416), clock 30, endpoint 369281126 + 387420489 z. -/
def route254 : Chain :=
  ⟨⟨9211214674, 9663676416⟩, 30, [], 30⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9211214674 9663676416 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 7996371 (mod 8388608): B = 9211819474 (mod 9663676416), clock 30, endpoint 369305372 + 387420489 z. -/
def route255 : Chain :=
  ⟨⟨9211819474, 9663676416⟩, 30, [], 30⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9211819474 9663676416 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 7996404 (mod 8388608): B = 9211857490 (mod 9663676416), clock 30, endpoint 123102299 + 129140163 z. -/
def route256 : Chain :=
  ⟨⟨9211857490, 9663676416⟩, 30, [], 30⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9211857490 9663676416 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 7996582 (mod 8388608): B = 9212062546 (mod 9663676416), clock 30, endpoint 3323836046 + 3486784401 z. -/
def route257 : Chain :=
  ⟨⟨9212062546, 9663676416⟩, 30, [], 30⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9212062546 9663676416 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 7997442 (mod 8388608): B = 9213053266 (mod 9663676416), clock 30, endpoint 369354836 + 387420489 z. -/
def route258 : Chain :=
  ⟨⟨9213053266, 9663676416⟩, 30, [], 30⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9213053266 9663676416 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 7997535 (mod 8388608): B = 9213160402 (mod 9663676416), clock 30, endpoint 1108077389 + 1162261467 z. -/
def route259 : Chain :=
  ⟨⟨9213160402, 9663676416⟩, 30, [], 30⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9213160402 9663676416 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 7997563 (mod 8388608): B = 9213192658 (mod 9663676416), clock 30, endpoint 369360425 + 387420489 z. -/
def route260 : Chain :=
  ⟨⟨9213192658, 9663676416⟩, 30, [], 30⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9213192658 9663676416 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 7998599 (mod 8388608): B = 9214386130 (mod 9663676416), clock 30, endpoint 1108224809 + 1162261467 z. -/
def route261 : Chain :=
  ⟨⟨9214386130, 9663676416⟩, 30, [], 30⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9214386130 9663676416 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 7999327 (mod 8388608): B = 9215224786 (mod 9663676416), clock 30, endpoint 1108325675 + 1162261467 z. -/
def route262 : Chain :=
  ⟨⟨9215224786, 9663676416⟩, 30, [], 30⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9215224786 9663676416 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 7999347 (mod 8388608): B = 9215247826 (mod 9663676416), clock 30, endpoint 1108328447 + 1162261467 z. -/
def route263 : Chain :=
  ⟨⟨9215247826, 9663676416⟩, 30, [], 30⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9215247826 9663676416 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 7999370 (mod 8388608): B = 9215274322 (mod 9663676416), clock 30, endpoint 1108331633 + 1162261467 z. -/
def route264 : Chain :=
  ⟨⟨9215274322, 9663676416⟩, 30, [], 30⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9215274322 9663676416 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 7999451 (mod 8388608): B = 9215367634 (mod 9663676416), clock 30, endpoint 123149207 + 129140163 z. -/
def route265 : Chain :=
  ⟨⟨9215367634, 9663676416⟩, 30, [], 30⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9215367634 9663676416 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 7999461 (mod 8388608): B = 9215379154 (mod 9663676416), clock 30, endpoint 1108344242 + 1162261467 z. -/
def route266 : Chain :=
  ⟨⟨9215379154, 9663676416⟩, 30, [], 30⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9215379154 9663676416 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 7999583 (mod 8388608): B = 9215519698 (mod 9663676416), clock 30, endpoint 9975250298 + 10460353203 z. -/
def route267 : Chain :=
  ⟨⟨9215519698, 9663676416⟩, 30, [], 30⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9215519698 9663676416 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 7999723 (mod 8388608): B = 9215680978 (mod 9663676416), clock 30, endpoint 369460181 + 387420489 z. -/
def route268 : Chain :=
  ⟨⟨9215680978, 9663676416⟩, 30, [], 30⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9215680978 9663676416 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 8000027 (mod 8388608): B = 9216031186 (mod 9663676416), clock 30, endpoint 369474221 + 387420489 z. -/
def route269 : Chain :=
  ⟨⟨9216031186, 9663676416⟩, 30, [], 30⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9216031186 9663676416 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 8000103 (mod 8388608): B = 9216118738 (mod 9663676416), clock 30, endpoint 369477731 + 387420489 z. -/
def route270 : Chain :=
  ⟨⟨9216118738, 9663676416⟩, 30, [], 30⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9216118738 9663676416 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 8000133 (mod 8388608): B = 9216153298 (mod 9663676416), clock 30, endpoint 369479117 + 387420489 z. -/
def route271 : Chain :=
  ⟨⟨9216153298, 9663676416⟩, 30, [], 30⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9216153298 9663676416 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 8000255 (mod 8388608): B = 9216293842 (mod 9663676416), clock 30, endpoint 369484751 + 387420489 z. -/
def route272 : Chain :=
  ⟨⟨9216293842, 9663676416⟩, 30, [], 30⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9216293842 9663676416 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 8000472 (mod 8388608): B = 9216543826 (mod 9663676416), clock 30, endpoint 1108484318 + 1162261467 z. -/
def route273 : Chain :=
  ⟨⟨9216543826, 9663676416⟩, 30, [], 30⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9216543826 9663676416 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 8000544 (mod 8388608): B = 9216626770 (mod 9663676416), clock 30, endpoint 369498098 + 387420489 z. -/
def route274 : Chain :=
  ⟨⟨9216626770, 9663676416⟩, 30, [], 30⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9216626770 9663676416 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 8000559 (mod 8388608): B = 9216644050 (mod 9663676416), clock 30, endpoint 369498791 + 387420489 z. -/
def route275 : Chain :=
  ⟨⟨9216644050, 9663676416⟩, 30, [], 30⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9216644050 9663676416 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 8001336 (mod 8388608): B = 9217539154 (mod 9663676416), clock 30, endpoint 1108604027 + 1162261467 z. -/
def route276 : Chain :=
  ⟨⟨9217539154, 9663676416⟩, 30, [], 30⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9217539154 9663676416 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 8001384 (mod 8388608): B = 9217594450 (mod 9663676416), clock 30, endpoint 1108610678 + 1162261467 z. -/
def route277 : Chain :=
  ⟨⟨9217594450, 9663676416⟩, 30, [], 30⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9217594450 9663676416 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 8001679 (mod 8388608): B = 9217934290 (mod 9663676416), clock 30, endpoint 123183506 + 129140163 z. -/
def route278 : Chain :=
  ⟨⟨9217934290, 9663676416⟩, 30, [], 30⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9217934290 9663676416 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 8001957 (mod 8388608): B = 9218254546 (mod 9663676416), clock 30, endpoint 369563357 + 387420489 z. -/
def route279 : Chain :=
  ⟨⟨9218254546, 9663676416⟩, 30, [], 30⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9218254546 9663676416 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 8002211 (mod 8388608): B = 9218547154 (mod 9663676416), clock 30, endpoint 123191696 + 129140163 z. -/
def route280 : Chain :=
  ⟨⟨9218547154, 9663676416⟩, 30, [], 30⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9218547154 9663676416 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 8002287 (mod 8388608): B = 9218634706 (mod 9663676416), clock 30, endpoint 123192866 + 129140163 z. -/
def route281 : Chain :=
  ⟨⟨9218634706, 9663676416⟩, 30, [], 30⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9218634706 9663676416 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 8002879 (mod 8388608): B = 9219316690 (mod 9663676416), clock 30, endpoint 1108817813 + 1162261467 z. -/
def route282 : Chain :=
  ⟨⟨9219316690, 9663676416⟩, 30, [], 30⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9219316690 9663676416 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 8002895 (mod 8388608): B = 9219335122 (mod 9663676416), clock 30, endpoint 123202226 + 129140163 z. -/
def route283 : Chain :=
  ⟨⟨9219335122, 9663676416⟩, 30, [], 30⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9219335122 9663676416 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 8003123 (mod 8388608): B = 9219597778 (mod 9663676416), clock 30, endpoint 123205736 + 129140163 z. -/
def route284 : Chain :=
  ⟨⟨9219597778, 9663676416⟩, 30, [], 30⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9219597778 9663676416 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 8003327 (mod 8388608): B = 9219832786 (mod 9663676416), clock 30, endpoint 123208877 + 129140163 z. -/
def route285 : Chain :=
  ⟨⟨9219832786, 9663676416⟩, 30, [], 30⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9219832786 9663676416 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 8003639 (mod 8388608): B = 9220192210 (mod 9663676416), clock 30, endpoint 1108923113 + 1162261467 z. -/
def route286 : Chain :=
  ⟨⟨9220192210, 9663676416⟩, 30, [], 30⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9220192210 9663676416 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 8003819 (mod 8388608): B = 9220399570 (mod 9663676416), clock 30, endpoint 369649352 + 387420489 z. -/
def route287 : Chain :=
  ⟨⟨9220399570, 9663676416⟩, 30, [], 30⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9220399570 9663676416 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 8004337 (mod 8388608): B = 9220996306 (mod 9663676416), clock 30, endpoint 3327059468 + 3486784401 z. -/
def route288 : Chain :=
  ⟨⟨9220996306, 9663676416⟩, 30, [], 30⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9220996306 9663676416 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 8004465 (mod 8388608): B = 9221143762 (mod 9663676416), clock 30, endpoint 1109037557 + 1162261467 z. -/
def route289 : Chain :=
  ⟨⟨9221143762, 9663676416⟩, 30, [], 30⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9221143762 9663676416 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 8005583 (mod 8388608): B = 9222431698 (mod 9663676416), clock 30, endpoint 369730820 + 387420489 z. -/
def route290 : Chain :=
  ⟨⟨9222431698, 9663676416⟩, 30, [], 30⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9222431698 9663676416 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 8005790 (mod 8388608): B = 9222670162 (mod 9663676416), clock 30, endpoint 1109221139 + 1162261467 z. -/
def route291 : Chain :=
  ⟨⟨9222670162, 9663676416⟩, 30, [], 30⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9222670162 9663676416 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 8005859 (mod 8388608): B = 9222749650 (mod 9663676416), clock 30, endpoint 123247856 + 129140163 z. -/
def route292 : Chain :=
  ⟨⟨9222749650, 9663676416⟩, 30, [], 30⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9222749650 9663676416 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 8005935 (mod 8388608): B = 9222837202 (mod 9663676416), clock 30, endpoint 123249026 + 129140163 z. -/
def route293 : Chain :=
  ⟨⟨9222837202, 9663676416⟩, 30, [], 30⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9222837202 9663676416 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 8006282 (mod 8388608): B = 9223236946 (mod 9663676416), clock 30, endpoint 369763103 + 387420489 z. -/
def route294 : Chain :=
  ⟨⟨9223236946, 9663676416⟩, 30, [], 30⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9223236946 9663676416 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 8006408 (mod 8388608): B = 9223382098 (mod 9663676416), clock 30, endpoint 1109306765 + 1162261467 z. -/
def route295 : Chain :=
  ⟨⟨9223382098, 9663676416⟩, 30, [], 30⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9223382098 9663676416 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 8006712 (mod 8388608): B = 9223732306 (mod 9663676416), clock 30, endpoint 1109348885 + 1162261467 z. -/
def route296 : Chain :=
  ⟨⟨9223732306, 9663676416⟩, 30, [], 30⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9223732306 9663676416 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 8006958 (mod 8388608): B = 9224015698 (mod 9663676416), clock 30, endpoint 1109382968 + 1162261467 z. -/
def route297 : Chain :=
  ⟨⟨9224015698, 9663676416⟩, 30, [], 30⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9224015698 9663676416 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 8006978 (mod 8388608): B = 9224038738 (mod 9663676416), clock 30, endpoint 1109385740 + 1162261467 z. -/
def route298 : Chain :=
  ⟨⟨9224038738, 9663676416⟩, 30, [], 30⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9224038738 9663676416 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 8007174 (mod 8388608): B = 9224264530 (mod 9663676416), clock 30, endpoint 41089367 + 43046721 z. -/
def route299 : Chain :=
  ⟨⟨9224264530, 9663676416⟩, 30, [], 30⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9224264530 9663676416 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 8007268 (mod 8388608): B = 9224372818 (mod 9663676416), clock 30, endpoint 369808640 + 387420489 z. -/
def route300 : Chain :=
  ⟨⟨9224372818, 9663676416⟩, 30, [], 30⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9224372818 9663676416 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 8007341 (mod 8388608): B = 9224456914 (mod 9663676416), clock 30, endpoint 123270671 + 129140163 z. -/
def route301 : Chain :=
  ⟨⟨9224456914, 9663676416⟩, 30, [], 30⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9224456914 9663676416 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 8008000 (mod 8388608): B = 9225216082 (mod 9663676416), clock 30, endpoint 369842447 + 387420489 z. -/
def route302 : Chain :=
  ⟨⟨9225216082, 9663676416⟩, 30, [], 30⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9225216082 9663676416 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 8009011 (mod 8388608): B = 9226380754 (mod 9663676416), clock 30, endpoint 369889139 + 387420489 z. -/
def route303 : Chain :=
  ⟨⟨9226380754, 9663676416⟩, 30, [], 30⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9226380754 9663676416 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 8009166 (mod 8388608): B = 9226559314 (mod 9663676416), clock 30, endpoint 3329066675 + 3486784401 z. -/
def route304 : Chain :=
  ⟨⟨9226559314, 9663676416⟩, 30, [], 30⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9226559314 9663676416 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 8009272 (mod 8388608): B = 9226681426 (mod 9663676416), clock 30, endpoint 123300398 + 129140163 z. -/
def route305 : Chain :=
  ⟨⟨9226681426, 9663676416⟩, 30, [], 30⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9226681426 9663676416 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 8009334 (mod 8388608): B = 9226752850 (mod 9663676416), clock 30, endpoint 1109712170 + 1162261467 z. -/
def route306 : Chain :=
  ⟨⟨9226752850, 9663676416⟩, 30, [], 30⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9226752850 9663676416 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 8009775 (mod 8388608): B = 9227260882 (mod 9663676416), clock 30, endpoint 1109773271 + 1162261467 z. -/
def route307 : Chain :=
  ⟨⟨9227260882, 9663676416⟩, 30, [], 30⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9227260882 9663676416 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 8009811 (mod 8388608): B = 9227302354 (mod 9663676416), clock 30, endpoint 123308696 + 129140163 z. -/
def route308 : Chain :=
  ⟨⟨9227302354, 9663676416⟩, 30, [], 30⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9227302354 9663676416 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 8010031 (mod 8388608): B = 9227555794 (mod 9663676416), clock 30, endpoint 41104028 + 43046721 z. -/
def route309 : Chain :=
  ⟨⟨9227555794, 9663676416⟩, 30, [], 30⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9227555794 9663676416 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 8010282 (mod 8388608): B = 9227844946 (mod 9663676416), clock 30, endpoint 1109843516 + 1162261467 z. -/
def route310 : Chain :=
  ⟨⟨9227844946, 9663676416⟩, 30, [], 30⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9227844946 9663676416 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 8010480 (mod 8388608): B = 9228073042 (mod 9663676416), clock 30, endpoint 41106332 + 43046721 z. -/
def route311 : Chain :=
  ⟨⟨9228073042, 9663676416⟩, 30, [], 30⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9228073042 9663676416 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 8010934 (mod 8388608): B = 9228596050 (mod 9663676416), clock 30, endpoint 369977951 + 387420489 z. -/
def route312 : Chain :=
  ⟨⟨9228596050, 9663676416⟩, 30, [], 30⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9228596050 9663676416 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 8011614 (mod 8388608): B = 9229379410 (mod 9663676416), clock 30, endpoint 1110028070 + 1162261467 z. -/
def route313 : Chain :=
  ⟨⟨9229379410, 9663676416⟩, 30, [], 30⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9229379410 9663676416 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 8011678 (mod 8388608): B = 9229453138 (mod 9663676416), clock 30, endpoint 370012313 + 387420489 z. -/
def route314 : Chain :=
  ⟨⟨9229453138, 9663676416⟩, 30, [], 30⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9229453138 9663676416 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 8011739 (mod 8388608): B = 9229523410 (mod 9663676416), clock 30, endpoint 370015130 + 387420489 z. -/
def route315 : Chain :=
  ⟨⟨9229523410, 9663676416⟩, 30, [], 30⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9229523410 9663676416 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 8011792 (mod 8388608): B = 9229584466 (mod 9663676416), clock 30, endpoint 1110052730 + 1162261467 z. -/
def route316 : Chain :=
  ⟨⟨9229584466, 9663676416⟩, 30, [], 30⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9229584466 9663676416 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 8011894 (mod 8388608): B = 9229701970 (mod 9663676416), clock 30, endpoint 123340763 + 129140163 z. -/
def route317 : Chain :=
  ⟨⟨9229701970, 9663676416⟩, 30, [], 30⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9229701970 9663676416 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 8012110 (mod 8388608): B = 9229950802 (mod 9663676416), clock 30, endpoint 3330290369 + 3486784401 z. -/
def route318 : Chain :=
  ⟨⟨9229950802, 9663676416⟩, 30, [], 30⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9229950802 9663676416 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 8012426 (mod 8388608): B = 9230314834 (mod 9663676416), clock 30, endpoint 123348953 + 129140163 z. -/
def route319 : Chain :=
  ⟨⟨9230314834, 9663676416⟩, 30, [], 30⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9230314834 9663676416 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 8012690 (mod 8388608): B = 9230618962 (mod 9663676416), clock 30, endpoint 3330531452 + 3486784401 z. -/
def route320 : Chain :=
  ⟨⟨9230618962, 9663676416⟩, 30, [], 30⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9230618962 9663676416 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 8013267 (mod 8388608): B = 9231283666 (mod 9663676416), clock 30, endpoint 370085699 + 387420489 z. -/
def route321 : Chain :=
  ⟨⟨9231283666, 9663676416⟩, 30, [], 30⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9231283666 9663676416 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 8013951 (mod 8388608): B = 9232071634 (mod 9663676416), clock 30, endpoint 370117289 + 387420489 z. -/
def route322 : Chain :=
  ⟨⟨9232071634, 9663676416⟩, 30, [], 30⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9232071634 9663676416 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 8014027 (mod 8388608): B = 9232159186 (mod 9663676416), clock 30, endpoint 370120799 + 387420489 z. -/
def route323 : Chain :=
  ⟨⟨9232159186, 9663676416⟩, 30, [], 30⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9232159186 9663676416 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 8014136 (mod 8388608): B = 9232284754 (mod 9663676416), clock 30, endpoint 123375278 + 129140163 z. -/
def route324 : Chain :=
  ⟨⟨9232284754, 9663676416⟩, 30, [], 30⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9232284754 9663676416 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 8014255 (mod 8388608): B = 9232421842 (mod 9663676416), clock 30, endpoint 3331181954 + 3486784401 z. -/
def route325 : Chain :=
  ⟨⟨9232421842, 9663676416⟩, 30, [], 30⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9232421842 9663676416 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 8014331 (mod 8388608): B = 9232509394 (mod 9663676416), clock 30, endpoint 370134839 + 387420489 z. -/
def route326 : Chain :=
  ⟨⟨9232509394, 9663676416⟩, 30, [], 30⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9232509394 9663676416 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 8014529 (mod 8388608): B = 9232737490 (mod 9663676416), clock 30, endpoint 370143983 + 387420489 z. -/
def route327 : Chain :=
  ⟨⟨9232737490, 9663676416⟩, 30, [], 30⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9232737490 9663676416 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 8014936 (mod 8388608): B = 9233206354 (mod 9663676416), clock 30, endpoint 1110488339 + 1162261467 z. -/
def route328 : Chain :=
  ⟨⟨9233206354, 9663676416⟩, 30, [], 30⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9233206354 9663676416 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 8015050 (mod 8388608): B = 9233337682 (mod 9663676416), clock 30, endpoint 1110504134 + 1162261467 z. -/
def route329 : Chain :=
  ⟨⟨9233337682, 9663676416⟩, 30, [], 30⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9233337682 9663676416 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 8015086 (mod 8388608): B = 9233379154 (mod 9663676416), clock 30, endpoint 123389903 + 129140163 z. -/
def route330 : Chain :=
  ⟨⟨9233379154, 9663676416⟩, 30, [], 30⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9233379154 9663676416 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 8015183 (mod 8388608): B = 9233490898 (mod 9663676416), clock 30, endpoint 3331567685 + 3486784401 z. -/
def route331 : Chain :=
  ⟨⟨9233490898, 9663676416⟩, 30, [], 30⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9233490898 9663676416 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 8015407 (mod 8388608): B = 9233748946 (mod 9663676416), clock 30, endpoint 1110553598 + 1162261467 z. -/
def route332 : Chain :=
  ⟨⟨9233748946, 9663676416⟩, 30, [], 30⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9233748946 9663676416 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 8015790 (mod 8388608): B = 9234190162 (mod 9663676416), clock 30, endpoint 9995459960 + 10460353203 z. -/
def route333 : Chain :=
  ⟨⟨9234190162, 9663676416⟩, 30, [], 30⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9234190162 9663676416 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 8015928 (mod 8388608): B = 9234349138 (mod 9663676416), clock 30, endpoint 3331877348 + 3486784401 z. -/
def route334 : Chain :=
  ⟨⟨9234349138, 9663676416⟩, 30, [], 30⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9234349138 9663676416 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 8015977 (mod 8388608): B = 9234405586 (mod 9663676416), clock 30, endpoint 1110632573 + 1162261467 z. -/
def route335 : Chain :=
  ⟨⟨9234405586, 9663676416⟩, 30, [], 30⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9234405586 9663676416 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 8016307 (mod 8388608): B = 9234785746 (mod 9663676416), clock 30, endpoint 370226099 + 387420489 z. -/
def route336 : Chain :=
  ⟨⟨9234785746, 9663676416⟩, 30, [], 30⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9234785746 9663676416 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 8016946 (mod 8388608): B = 9235521874 (mod 9663676416), clock 30, endpoint 370255610 + 387420489 z. -/
def route337 : Chain :=
  ⟨⟨9235521874, 9663676416⟩, 30, [], 30⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9235521874 9663676416 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 8016999 (mod 8388608): B = 9235582930 (mod 9663676416), clock 30, endpoint 370258058 + 387420489 z. -/
def route338 : Chain :=
  ⟨⟨9235582930, 9663676416⟩, 30, [], 30⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9235582930 9663676416 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 8017216 (mod 8388608): B = 9235832914 (mod 9663676416), clock 30, endpoint 1110804239 + 1162261467 z. -/
def route339 : Chain :=
  ⟨⟨9235832914, 9663676416⟩, 30, [], 30⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9235832914 9663676416 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 8017683 (mod 8388608): B = 9236370898 (mod 9663676416), clock 30, endpoint 370289648 + 387420489 z. -/
def route340 : Chain :=
  ⟨⟨9236370898, 9663676416⟩, 30, [], 30⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9236370898 9663676416 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 8018021 (mod 8388608): B = 9236760274 (mod 9663676416), clock 30, endpoint 1110915773 + 1162261467 z. -/
def route341 : Chain :=
  ⟨⟨9236760274, 9663676416⟩, 30, [], 30⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9236760274 9663676416 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 8018119 (mod 8388608): B = 9236873170 (mod 9663676416), clock 30, endpoint 123436595 + 129140163 z. -/
def route342 : Chain :=
  ⟨⟨9236873170, 9663676416⟩, 30, [], 30⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9236873170 9663676416 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 8018339 (mod 8388608): B = 9237126610 (mod 9663676416), clock 30, endpoint 41146661 + 43046721 z. -/
def route343 : Chain :=
  ⟨⟨9237126610, 9663676416⟩, 30, [], 30⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9237126610 9663676416 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 8018803 (mod 8388608): B = 9237661138 (mod 9663676416), clock 30, endpoint 123447125 + 129140163 z. -/
def route344 : Chain :=
  ⟨⟨9237661138, 9663676416⟩, 30, [], 30⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9237661138 9663676416 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 8019195 (mod 8388608): B = 9238112722 (mod 9663676416), clock 30, endpoint 370359479 + 387420489 z. -/
def route345 : Chain :=
  ⟨⟨9238112722, 9663676416⟩, 30, [], 30⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9238112722 9663676416 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 8020017 (mod 8388608): B = 9239059666 (mod 9663676416), clock 30, endpoint 3333576971 + 3486784401 z. -/
def route346 : Chain :=
  ⟨⟨9239059666, 9663676416⟩, 30, [], 30⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9239059666 9663676416 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 8020551 (mod 8388608): B = 9239674834 (mod 9663676416), clock 30, endpoint 123474035 + 129140163 z. -/
def route347 : Chain :=
  ⟨⟨9239674834, 9663676416⟩, 30, [], 30⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9239674834 9663676416 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 8020599 (mod 8388608): B = 9239730130 (mod 9663676416), clock 30, endpoint 370424321 + 387420489 z. -/
def route348 : Chain :=
  ⟨⟨9239730130, 9663676416⟩, 30, [], 30⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9239730130 9663676416 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 8021175 (mod 8388608): B = 9240393682 (mod 9663676416), clock 30, endpoint 30006524702 + 31381059609 z. -/
def route349 : Chain :=
  ⟨⟨9240393682, 9663676416⟩, 30, [], 30⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9240393682 9663676416 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 8021256 (mod 8388608): B = 9240486994 (mod 9663676416), clock 30, endpoint 3334091969 + 3486784401 z. -/
def route350 : Chain :=
  ⟨⟨9240486994, 9663676416⟩, 30, [], 30⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9240486994 9663676416 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 8021423 (mod 8388608): B = 9240679378 (mod 9663676416), clock 30, endpoint 3334161386 + 3486784401 z. -/
def route351 : Chain :=
  ⟨⟨9240679378, 9663676416⟩, 30, [], 30⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9240679378 9663676416 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 8021704 (mod 8388608): B = 9241003090 (mod 9663676416), clock 30, endpoint 370475354 + 387420489 z. -/
def route352 : Chain :=
  ⟨⟨9241003090, 9663676416⟩, 30, [], 30⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9241003090 9663676416 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 8021805 (mod 8388608): B = 9241119442 (mod 9663676416), clock 30, endpoint 123493340 + 129140163 z. -/
def route353 : Chain :=
  ⟨⟨9241119442, 9663676416⟩, 30, [], 30⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9241119442 9663676416 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 8021817 (mod 8388608): B = 9241133266 (mod 9663676416), clock 30, endpoint 370480574 + 387420489 z. -/
def route354 : Chain :=
  ⟨⟨9241133266, 9663676416⟩, 30, [], 30⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9241133266 9663676416 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 8021980 (mod 8388608): B = 9241321042 (mod 9663676416), clock 30, endpoint 41165345 + 43046721 z. -/
def route355 : Chain :=
  ⟨⟨9241321042, 9663676416⟩, 30, [], 30⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9241321042 9663676416 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 8022050 (mod 8388608): B = 9241401682 (mod 9663676416), clock 30, endpoint 1111474001 + 1162261467 z. -/
def route356 : Chain :=
  ⟨⟨9241401682, 9663676416⟩, 30, [], 30⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9241401682 9663676416 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 8022123 (mod 8388608): B = 9241485778 (mod 9663676416), clock 30, endpoint 123498236 + 129140163 z. -/
def route357 : Chain :=
  ⟨⟨9241485778, 9663676416⟩, 30, [], 30⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9241485778 9663676416 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 8022354 (mod 8388608): B = 9241751890 (mod 9663676416), clock 30, endpoint 1111516121 + 1162261467 z. -/
def route358 : Chain :=
  ⟨⟨9241751890, 9663676416⟩, 30, [], 30⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9241751890 9663676416 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 8022582 (mod 8388608): B = 9242014546 (mod 9663676416), clock 30, endpoint 1111547711 + 1162261467 z. -/
def route359 : Chain :=
  ⟨⟨9242014546, 9663676416⟩, 30, [], 30⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9242014546 9663676416 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 8022766 (mod 8388608): B = 9242226514 (mod 9663676416), clock 30, endpoint 3334719611 + 3486784401 z. -/
def route360 : Chain :=
  ⟨⟨9242226514, 9663676416⟩, 30, [], 30⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9242226514 9663676416 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 8023338 (mod 8388608): B = 9242885458 (mod 9663676416), clock 30, endpoint 370550819 + 387420489 z. -/
def route361 : Chain :=
  ⟨⟨9242885458, 9663676416⟩, 30, [], 30⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9242885458 9663676416 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 8023469 (mod 8388608): B = 9243036370 (mod 9663676416), clock 30, endpoint 41172986 + 43046721 z. -/
def route362 : Chain :=
  ⟨⟨9243036370, 9663676416⟩, 30, [], 30⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9243036370 9663676416 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 8023794 (mod 8388608): B = 9243410770 (mod 9663676416), clock 30, endpoint 370571879 + 387420489 z. -/
def route363 : Chain :=
  ⟨⟨9243410770, 9663676416⟩, 30, [], 30⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9243410770 9663676416 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 8024126 (mod 8388608): B = 9243793234 (mod 9663676416), clock 30, endpoint 370587212 + 387420489 z. -/
def route364 : Chain :=
  ⟨⟨9243793234, 9663676416⟩, 30, [], 30⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9243793234 9663676416 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 8024478 (mod 8388608): B = 9244198738 (mod 9663676416), clock 30, endpoint 370603469 + 387420489 z. -/
def route365 : Chain :=
  ⟨⟨9244198738, 9663676416⟩, 30, [], 30⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9244198738 9663676416 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 8024626 (mod 8388608): B = 9244369234 (mod 9663676416), clock 30, endpoint 1111830911 + 1162261467 z. -/
def route366 : Chain :=
  ⟨⟨9244369234, 9663676416⟩, 30, [], 30⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9244369234 9663676416 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 8024699 (mod 8388608): B = 9244453330 (mod 9663676416), clock 30, endpoint 13726433 + 14348907 z. -/
def route367 : Chain :=
  ⟨⟨9244453330, 9663676416⟩, 30, [], 30⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9244453330 9663676416 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 8024842 (mod 8388608): B = 9244618066 (mod 9663676416), clock 30, endpoint 1111860839 + 1162261467 z. -/
def route368 : Chain :=
  ⟨⟨9244618066, 9663676416⟩, 30, [], 30⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9244618066 9663676416 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 8025226 (mod 8388608): B = 9245060434 (mod 9663676416), clock 30, endpoint 3335742128 + 3486784401 z. -/
def route369 : Chain :=
  ⟨⟨9245060434, 9663676416⟩, 30, [], 30⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9245060434 9663676416 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 8025255 (mod 8388608): B = 9245093842 (mod 9663676416), clock 30, endpoint 1111918061 + 1162261467 z. -/
def route370 : Chain :=
  ⟨⟨9245093842, 9663676416⟩, 30, [], 30⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9245093842 9663676416 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 8025407 (mod 8388608): B = 9245268946 (mod 9663676416), clock 30, endpoint 1111939121 + 1162261467 z. -/
def route371 : Chain :=
  ⟨⟨9245268946, 9663676416⟩, 30, [], 30⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9245268946 9663676416 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 8025750 (mod 8388608): B = 9245664082 (mod 9663676416), clock 30, endpoint 123554072 + 129140163 z. -/
def route372 : Chain :=
  ⟨⟨9245664082, 9663676416⟩, 30, [], 30⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9245664082 9663676416 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 8026266 (mod 8388608): B = 9246258514 (mod 9663676416), clock 30, endpoint 1112058137 + 1162261467 z. -/
def route373 : Chain :=
  ⟨⟨9246258514, 9663676416⟩, 30, [], 30⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9246258514 9663676416 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 8026304 (mod 8388608): B = 9246302290 (mod 9663676416), clock 30, endpoint 1112063402 + 1162261467 z. -/
def route374 : Chain :=
  ⟨⟨9246302290, 9663676416⟩, 30, [], 30⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9246302290 9663676416 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 8026516 (mod 8388608): B = 9246546514 (mod 9663676416), clock 30, endpoint 1112092775 + 1162261467 z. -/
def route375 : Chain :=
  ⟨⟨9246546514, 9663676416⟩, 30, [], 30⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9246546514 9663676416 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 8026548 (mod 8388608): B = 9246583378 (mod 9663676416), clock 30, endpoint 123566357 + 129140163 z. -/
def route376 : Chain :=
  ⟨⟨9246583378, 9663676416⟩, 30, [], 30⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9246583378 9663676416 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 8026836 (mod 8388608): B = 9246915154 (mod 9663676416), clock 30, endpoint 1112137112 + 1162261467 z. -/
def route377 : Chain :=
  ⟨⟨9246915154, 9663676416⟩, 30, [], 30⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9246915154 9663676416 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 8026994 (mod 8388608): B = 9247097170 (mod 9663676416), clock 30, endpoint 370719668 + 387420489 z. -/
def route378 : Chain :=
  ⟨⟨9247097170, 9663676416⟩, 30, [], 30⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9247097170 9663676416 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 8027122 (mod 8388608): B = 9247244626 (mod 9663676416), clock 30, endpoint 3336530213 + 3486784401 z. -/
def route379 : Chain :=
  ⟨⟨9247244626, 9663676416⟩, 30, [], 30⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9247244626 9663676416 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 8027384 (mod 8388608): B = 9247546450 (mod 9663676416), clock 30, endpoint 123579227 + 129140163 z. -/
def route380 : Chain :=
  ⟨⟨9247546450, 9663676416⟩, 30, [], 30⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9247546450 9663676416 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 8027673 (mod 8388608): B = 9247879378 (mod 9663676416), clock 30, endpoint 41194559 + 43046721 z. -/
def route381 : Chain :=
  ⟨⟨9247879378, 9663676416⟩, 30, [], 30⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9247879378 9663676416 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 8028068 (mod 8388608): B = 9248334418 (mod 9663676416), clock 30, endpoint 123589757 + 129140163 z. -/
def route382 : Chain :=
  ⟨⟨9248334418, 9663676416⟩, 30, [], 30⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9248334418 9663676416 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 8028813 (mod 8388608): B = 9249192658 (mod 9663676416), clock 30, endpoint 41200409 + 43046721 z. -/
def route383 : Chain :=
  ⟨⟨9249192658, 9663676416⟩, 30, [], 30⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9249192658 9663676416 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 8028978 (mod 8388608): B = 9249382738 (mod 9663676416), clock 30, endpoint 3337301675 + 3486784401 z. -/
def route384 : Chain :=
  ⟨⟨9249382738, 9663676416⟩, 30, [], 30⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9249382738 9663676416 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 8029030 (mod 8388608): B = 9249442642 (mod 9663676416), clock 30, endpoint 1112441096 + 1162261467 z. -/
def route385 : Chain :=
  ⟨⟨9249442642, 9663676416⟩, 30, [], 30⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9249442642 9663676416 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 8030057 (mod 8388608): B = 9250625746 (mod 9663676416), clock 30, endpoint 370861130 + 387420489 z. -/
def route386 : Chain :=
  ⟨⟨9250625746, 9663676416⟩, 30, [], 30⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9250625746 9663676416 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 8030203 (mod 8388608): B = 9250793938 (mod 9663676416), clock 30, endpoint 123622625 + 129140163 z. -/
def route387 : Chain :=
  ⟨⟨9250793938, 9663676416⟩, 30, [], 30⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9250793938 9663676416 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 8030637 (mod 8388608): B = 9251293906 (mod 9663676416), clock 30, endpoint 41209769 + 43046721 z. -/
def route388 : Chain :=
  ⟨⟨9251293906, 9663676416⟩, 30, [], 30⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9251293906 9663676416 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 8030687 (mod 8388608): B = 9251351506 (mod 9663676416), clock 30, endpoint 1112670677 + 1162261467 z. -/
def route389 : Chain :=
  ⟨⟨9251351506, 9663676416⟩, 30, [], 30⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9251351506 9663676416 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 8030771 (mod 8388608): B = 9251448274 (mod 9663676416), clock 30, endpoint 370894106 + 387420489 z. -/
def route390 : Chain :=
  ⟨⟨9251448274, 9663676416⟩, 30, [], 30⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9251448274 9663676416 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 8030958 (mod 8388608): B = 9251663698 (mod 9663676416), clock 30, endpoint 1112708225 + 1162261467 z. -/
def route391 : Chain :=
  ⟨⟨9251663698, 9663676416⟩, 30, [], 30⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9251663698 9663676416 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 8031011 (mod 8388608): B = 9251724754 (mod 9663676416), clock 30, endpoint 1112715569 + 1162261467 z. -/
def route392 : Chain :=
  ⟨⟨9251724754, 9663676416⟩, 30, [], 30⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9251724754 9663676416 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 8031151 (mod 8388608): B = 9251886034 (mod 9663676416), clock 30, endpoint 370911656 + 387420489 z. -/
def route393 : Chain :=
  ⟨⟨9251886034, 9663676416⟩, 30, [], 30⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9251886034 9663676416 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 8031224 (mod 8388608): B = 9251970130 (mod 9663676416), clock 30, endpoint 1112745080 + 1162261467 z. -/
def route394 : Chain :=
  ⟨⟨9251970130, 9663676416⟩, 30, [], 30⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9251970130 9663676416 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 8031365 (mod 8388608): B = 9252132562 (mod 9663676416), clock 30, endpoint 1112764616 + 1162261467 z. -/
def route395 : Chain :=
  ⟨⟨9252132562, 9663676416⟩, 30, [], 30⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9252132562 9663676416 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 8031614 (mod 8388608): B = 9252419410 (mod 9663676416), clock 30, endpoint 370933040 + 387420489 z. -/
def route396 : Chain :=
  ⟨⟨9252419410, 9663676416⟩, 30, [], 30⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9252419410 9663676416 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 8032223 (mod 8388608): B = 9253120978 (mod 9663676416), clock 30, endpoint 370961165 + 387420489 z. -/
def route397 : Chain :=
  ⟨⟨9253120978, 9663676416⟩, 30, [], 30⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9253120978 9663676416 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 8032254 (mod 8388608): B = 9253156690 (mod 9663676416), clock 30, endpoint 3338663366 + 3486784401 z. -/
def route398 : Chain :=
  ⟨⟨9253156690, 9663676416⟩, 30, [], 30⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9253156690 9663676416 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 8032823 (mod 8388608): B = 9253812178 (mod 9663676416), clock 30, endpoint 370988876 + 387420489 z. -/
def route399 : Chain :=
  ⟨⟨9253812178, 9663676416⟩, 30, [], 30⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9253812178 9663676416 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 8032862 (mod 8388608): B = 9253857106 (mod 9663676416), clock 30, endpoint 3338916086 + 3486784401 z. -/
def route400 : Chain :=
  ⟨⟨9253857106, 9663676416⟩, 30, [], 30⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9253857106 9663676416 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 8033010 (mod 8388608): B = 9254027602 (mod 9663676416), clock 30, endpoint 1112992535 + 1162261467 z. -/
def route401 : Chain :=
  ⟨⟨9254027602, 9663676416⟩, 30, [], 30⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9254027602 9663676416 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 8033507 (mod 8388608): B = 9254600146 (mod 9663676416), clock 30, endpoint 371020466 + 387420489 z. -/
def route402 : Chain :=
  ⟨⟨9254600146, 9663676416⟩, 30, [], 30⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9254600146 9663676416 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 8033880 (mod 8388608): B = 9255029842 (mod 9663676416), clock 30, endpoint 371037692 + 387420489 z. -/
def route403 : Chain :=
  ⟨⟨9255029842, 9663676416⟩, 30, [], 30⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9255029842 9663676416 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 8034171 (mod 8388608): B = 9255365074 (mod 9663676416), clock 30, endpoint 41227904 + 43046721 z. -/
def route404 : Chain :=
  ⟨⟨9255365074, 9663676416⟩, 30, [], 30⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9255365074 9663676416 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 8034559 (mod 8388608): B = 9255812050 (mod 9663676416), clock 30, endpoint 123689684 + 129140163 z. -/
def route405 : Chain :=
  ⟨⟨9255812050, 9663676416⟩, 30, [], 30⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9255812050 9663676416 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 8034649 (mod 8388608): B = 9255915730 (mod 9663676416), clock 30, endpoint 123691070 + 129140163 z. -/
def route406 : Chain :=
  ⟨⟨9255915730, 9663676416⟩, 30, [], 30⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9255915730 9663676416 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 8035129 (mod 8388608): B = 9256468690 (mod 9663676416), clock 30, endpoint 123698459 + 129140163 z. -/
def route407 : Chain :=
  ⟨⟨9256468690, 9663676416⟩, 30, [], 30⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9256468690 9663676416 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 8035607 (mod 8388608): B = 9257019346 (mod 9663676416), clock 30, endpoint 1113352355 + 1162261467 z. -/
def route408 : Chain :=
  ⟨⟨9257019346, 9663676416⟩, 30, [], 30⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9257019346 9663676416 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 8036167 (mod 8388608): B = 9257664466 (mod 9663676416), clock 30, endpoint 371143316 + 387420489 z. -/
def route409 : Chain :=
  ⟨⟨9257664466, 9663676416⟩, 30, [], 30⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9257664466 9663676416 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 8036223 (mod 8388608): B = 9257728978 (mod 9663676416), clock 30, endpoint 41238434 + 43046721 z. -/
def route410 : Chain :=
  ⟨⟨9257728978, 9663676416⟩, 30, [], 30⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9257728978 9663676416 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 8036305 (mod 8388608): B = 9257823442 (mod 9663676416), clock 30, endpoint 3340347194 + 3486784401 z. -/
def route411 : Chain :=
  ⟨⟨9257823442, 9663676416⟩, 30, [], 30⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9257823442 9663676416 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 8036563 (mod 8388608): B = 9258120658 (mod 9663676416), clock 30, endpoint 371161604 + 387420489 z. -/
def route412 : Chain :=
  ⟨⟨9258120658, 9663676416⟩, 30, [], 30⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9258120658 9663676416 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 8036723 (mod 8388608): B = 9258304978 (mod 9663676416), clock 30, endpoint 3340520939 + 3486784401 z. -/
def route413 : Chain :=
  ⟨⟨9258304978, 9663676416⟩, 30, [], 30⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9258304978 9663676416 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 8037058 (mod 8388608): B = 9258690898 (mod 9663676416), clock 30, endpoint 1113553394 + 1162261467 z. -/
def route414 : Chain :=
  ⟨⟨9258690898, 9663676416⟩, 30, [], 30⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9258690898 9663676416 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 8037470 (mod 8388608): B = 9259165522 (mod 9663676416), clock 30, endpoint 41244833 + 43046721 z. -/
def route415 : Chain :=
  ⟨⟨9259165522, 9663676416⟩, 30, [], 30⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9259165522 9663676416 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 8037589 (mod 8388608): B = 9259302610 (mod 9663676416), clock 30, endpoint 371208989 + 387420489 z. -/
def route416 : Chain :=
  ⟨⟨9259302610, 9663676416⟩, 30, [], 30⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9259302610 9663676416 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 8037606 (mod 8388608): B = 9259322194 (mod 9663676416), clock 30, endpoint 123736592 + 129140163 z. -/
def route417 : Chain :=
  ⟨⟨9259322194, 9663676416⟩, 30, [], 30⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9259322194 9663676416 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 8037933 (mod 8388608): B = 9259698898 (mod 9663676416), clock 30, endpoint 41247209 + 43046721 z. -/
def route418 : Chain :=
  ⟨⟨9259698898, 9663676416⟩, 30, [], 30⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9259698898 9663676416 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 8038098 (mod 8388608): B = 9259888978 (mod 9663676416), clock 30, endpoint 371232497 + 387420489 z. -/
def route419 : Chain :=
  ⟨⟨9259888978, 9663676416⟩, 30, [], 30⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9259888978 9663676416 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 8038288 (mod 8388608): B = 9260107858 (mod 9663676416), clock 30, endpoint 371241272 + 387420489 z. -/
def route420 : Chain :=
  ⟨⟨9260107858, 9663676416⟩, 30, [], 30⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9260107858 9663676416 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 8038600 (mod 8388608): B = 9260467282 (mod 9663676416), clock 30, endpoint 371255681 + 387420489 z. -/
def route421 : Chain :=
  ⟨⟨9260467282, 9663676416⟩, 30, [], 30⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9260467282 9663676416 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 8038611 (mod 8388608): B = 9260479954 (mod 9663676416), clock 30, endpoint 1113768569 + 1162261467 z. -/
def route422 : Chain :=
  ⟨⟨9260479954, 9663676416⟩, 30, [], 30⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9260479954 9663676416 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 8038642 (mod 8388608): B = 9260515666 (mod 9663676416), clock 30, endpoint 1113772862 + 1162261467 z. -/
def route423 : Chain :=
  ⟨⟨9260515666, 9663676416⟩, 30, [], 30⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9260515666 9663676416 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 8038942 (mod 8388608): B = 9260861266 (mod 9663676416), clock 30, endpoint 371271476 + 387420489 z. -/
def route424 : Chain :=
  ⟨⟨9260861266, 9663676416⟩, 30, [], 30⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9260861266 9663676416 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 8038981 (mod 8388608): B = 9260906194 (mod 9663676416), clock 30, endpoint 123757760 + 129140163 z. -/
def route425 : Chain :=
  ⟨⟨9260906194, 9663676416⟩, 30, [], 30⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9260906194 9663676416 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 8039301 (mod 8388608): B = 9261274834 (mod 9663676416), clock 30, endpoint 41254229 + 43046721 z. -/
def route426 : Chain :=
  ⟨⟨9261274834, 9663676416⟩, 30, [], 30⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9261274834 9663676416 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 8039347 (mod 8388608): B = 9261327826 (mod 9663676416), clock 30, endpoint 123763394 + 129140163 z. -/
def route427 : Chain :=
  ⟨⟨9261327826, 9663676416⟩, 30, [], 30⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9261327826 9663676416 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 8039544 (mod 8388608): B = 9261554770 (mod 9663676416), clock 30, endpoint 123766427 + 129140163 z. -/
def route428 : Chain :=
  ⟨⟨9261554770, 9663676416⟩, 30, [], 30⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9261554770 9663676416 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 8039550 (mod 8388608): B = 9261561682 (mod 9663676416), clock 30, endpoint 371299556 + 387420489 z. -/
def route429 : Chain :=
  ⟨⟨9261561682, 9663676416⟩, 30, [], 30⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9261561682 9663676416 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 8039803 (mod 8388608): B = 9261853138 (mod 9663676416), clock 30, endpoint 123770414 + 129140163 z. -/
def route430 : Chain :=
  ⟨⟨9261853138, 9663676416⟩, 30, [], 30⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9261853138 9663676416 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 8040018 (mod 8388608): B = 9262100818 (mod 9663676416), clock 30, endpoint 1113963509 + 1162261467 z. -/
def route431 : Chain :=
  ⟨⟨9262100818, 9663676416⟩, 30, [], 30⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9262100818 9663676416 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 8040631 (mod 8388608): B = 9262806994 (mod 9663676416), clock 30, endpoint 1114048442 + 1162261467 z. -/
def route432 : Chain :=
  ⟨⟨9262806994, 9663676416⟩, 30, [], 30⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9262806994 9663676416 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 8040898 (mod 8388608): B = 9263114578 (mod 9663676416), clock 30, endpoint 123787271 + 129140163 z. -/
def route433 : Chain :=
  ⟨⟨9263114578, 9663676416⟩, 30, [], 30⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9263114578 9663676416 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 8040936 (mod 8388608): B = 9263158354 (mod 9663676416), clock 30, endpoint 123787856 + 129140163 z. -/
def route434 : Chain :=
  ⟨⟨9263158354, 9663676416⟩, 30, [], 30⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9263158354 9663676416 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 8041011 (mod 8388608): B = 9263244754 (mod 9663676416), clock 30, endpoint 1114101092 + 1162261467 z. -/
def route435 : Chain :=
  ⟨⟨9263244754, 9663676416⟩, 30, [], 30⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9263244754 9663676416 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 8041391 (mod 8388608): B = 9263682514 (mod 9663676416), clock 30, endpoint 1114153742 + 1162261467 z. -/
def route436 : Chain :=
  ⟨⟨9263682514, 9663676416⟩, 30, [], 30⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9263682514 9663676416 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 8042136 (mod 8388608): B = 9264540754 (mod 9663676416), clock 30, endpoint 1114256963 + 1162261467 z. -/
def route437 : Chain :=
  ⟨⟨9264540754, 9663676416⟩, 30, [], 30⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9264540754 9663676416 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 8042597 (mod 8388608): B = 9265071826 (mod 9663676416), clock 30, endpoint 1114320836 + 1162261467 z. -/
def route438 : Chain :=
  ⟨⟨9265071826, 9663676416⟩, 30, [], 30⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9265071826 9663676416 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 8042950 (mod 8388608): B = 9265478482 (mod 9663676416), clock 30, endpoint 123818861 + 129140163 z. -/
def route439 : Chain :=
  ⟨⟨9265478482, 9663676416⟩, 30, [], 30⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9265478482 9663676416 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 8042954 (mod 8388608): B = 9265483090 (mod 9663676416), clock 30, endpoint 3343110896 + 3486784401 z. -/
def route440 : Chain :=
  ⟨⟨9265483090, 9663676416⟩, 30, [], 30⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9265483090 9663676416 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 8042967 (mod 8388608): B = 9265498066 (mod 9663676416), clock 30, endpoint 10029348902 + 10460353203 z. -/
def route441 : Chain :=
  ⟨⟨9265498066, 9663676416⟩, 30, [], 30⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9265498066 9663676416 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 8043010 (mod 8388608): B = 9265547602 (mod 9663676416), clock 30, endpoint 1114378058 + 1162261467 z. -/
def route442 : Chain :=
  ⟨⟨9265547602, 9663676416⟩, 30, [], 30⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9265547602 9663676416 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 8044209 (mod 8388608): B = 9266928850 (mod 9663676416), clock 30, endpoint 371514728 + 387420489 z. -/
def route443 : Chain :=
  ⟨⟨9266928850, 9663676416⟩, 30, [], 30⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9266928850 9663676416 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 8044432 (mod 8388608): B = 9267185746 (mod 9663676416), clock 30, endpoint 123841676 + 129140163 z. -/
def route444 : Chain :=
  ⟨⟨9267185746, 9663676416⟩, 30, [], 30⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9267185746 9663676416 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 8044654 (mod 8388608): B = 9267441490 (mod 9663676416), clock 30, endpoint 3343817513 + 3486784401 z. -/
def route445 : Chain :=
  ⟨⟨9267441490, 9663676416⟩, 30, [], 30⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9267441490 9663676416 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 8044926 (mod 8388608): B = 9267754834 (mod 9663676416), clock 30, endpoint 123849281 + 129140163 z. -/
def route446 : Chain :=
  ⟨⟨9267754834, 9663676416⟩, 30, [], 30⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9267754834 9663676416 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 8045394 (mod 8388608): B = 9268293970 (mod 9663676416), clock 30, endpoint 371569457 + 387420489 z. -/
def route447 : Chain :=
  ⟨⟨9268293970, 9663676416⟩, 30, [], 30⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9268293970 9663676416 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 8045889 (mod 8388608): B = 9268864210 (mod 9663676416), clock 30, endpoint 371592317 + 387420489 z. -/
def route448 : Chain :=
  ⟨⟨9268864210, 9663676416⟩, 30, [], 30⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9268864210 9663676416 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 8046687 (mod 8388608): B = 9269783506 (mod 9663676416), clock 30, endpoint 371629172 + 387420489 z. -/
def route449 : Chain :=
  ⟨⟨9269783506, 9663676416⟩, 30, [], 30⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9269783506 9663676416 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 8046953 (mod 8388608): B = 9270089938 (mod 9663676416), clock 30, endpoint 371641457 + 387420489 z. -/
def route450 : Chain :=
  ⟨⟨9270089938, 9663676416⟩, 30, [], 30⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9270089938 9663676416 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 8047018 (mod 8388608): B = 9270164818 (mod 9663676416), clock 30, endpoint 1114933376 + 1162261467 z. -/
def route451 : Chain :=
  ⟨⟨9270164818, 9663676416⟩, 30, [], 30⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9270164818 9663676416 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 8047143 (mod 8388608): B = 9270308818 (mod 9663676416), clock 30, endpoint 371650232 + 387420489 z. -/
def route452 : Chain :=
  ⟨⟨9270308818, 9663676416⟩, 30, [], 30⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9270308818 9663676416 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 8047631 (mod 8388608): B = 9270870994 (mod 9663676416), clock 30, endpoint 123890924 + 129140163 z. -/
def route453 : Chain :=
  ⟨⟨9270870994, 9663676416⟩, 30, [], 30⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9270870994 9663676416 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 8048055 (mod 8388608): B = 9271359442 (mod 9663676416), clock 30, endpoint 371692352 + 387420489 z. -/
def route454 : Chain :=
  ⟨⟨9271359442, 9663676416⟩, 30, [], 30⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9271359442 9663676416 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 8048207 (mod 8388608): B = 9271534546 (mod 9663676416), clock 30, endpoint 371699372 + 387420489 z. -/
def route455 : Chain :=
  ⟨⟨9271534546, 9663676416⟩, 30, [], 30⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9271534546 9663676416 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 8048952 (mod 8388608): B = 9272392786 (mod 9663676416), clock 30, endpoint 371733779 + 387420489 z. -/
def route456 : Chain :=
  ⟨⟨9272392786, 9663676416⟩, 30, [], 30⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9272392786 9663676416 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 8048984 (mod 8388608): B = 9272429650 (mod 9663676416), clock 30, endpoint 1115205770 + 1162261467 z. -/
def route457 : Chain :=
  ⟨⟨9272429650, 9663676416⟩, 30, [], 30⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9272429650 9663676416 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 8048995 (mod 8388608): B = 9272442322 (mod 9663676416), clock 30, endpoint 371735765 + 387420489 z. -/
def route458 : Chain :=
  ⟨⟨9272442322, 9663676416⟩, 30, [], 30⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9272442322 9663676416 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 8049043 (mod 8388608): B = 9272497618 (mod 9663676416), clock 30, endpoint 371737982 + 387420489 z. -/
def route459 : Chain :=
  ⟨⟨9272497618, 9663676416⟩, 30, [], 30⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9272497618 9663676416 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 8049300 (mod 8388608): B = 9272793682 (mod 9663676416), clock 30, endpoint 1115249552 + 1162261467 z. -/
def route460 : Chain :=
  ⟨⟨9272793682, 9663676416⟩, 30, [], 30⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9272793682 9663676416 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 8049821 (mod 8388608): B = 9273393874 (mod 9663676416), clock 30, endpoint 123924638 + 129140163 z. -/
def route461 : Chain :=
  ⟨⟨9273393874, 9663676416⟩, 30, [], 30⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9273393874 9663676416 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 8050823 (mod 8388608): B = 9274548178 (mod 9663676416), clock 30, endpoint 123940064 + 129140163 z. -/
def route462 : Chain :=
  ⟨⟨9274548178, 9663676416⟩, 30, [], 30⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9274548178 9663676416 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 8051237 (mod 8388608): B = 9275025106 (mod 9663676416), clock 30, endpoint 371839310 + 387420489 z. -/
def route463 : Chain :=
  ⟨⟨9275025106, 9663676416⟩, 30, [], 30⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9275025106 9663676416 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 8051251 (mod 8388608): B = 9275041234 (mod 9663676416), clock 30, endpoint 1115519870 + 1162261467 z. -/
def route464 : Chain :=
  ⟨⟨9275041234, 9663676416⟩, 30, [], 30⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9275041234 9663676416 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 8051270 (mod 8388608): B = 9275063122 (mod 9663676416), clock 30, endpoint 371840834 + 387420489 z. -/
def route465 : Chain :=
  ⟨⟨9275063122, 9663676416⟩, 30, [], 30⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9275063122 9663676416 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 8051719 (mod 8388608): B = 9275580370 (mod 9663676416), clock 30, endpoint 3346754132 + 3486784401 z. -/
def route466 : Chain :=
  ⟨⟨9275580370, 9663676416⟩, 30, [], 30⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9275580370 9663676416 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 8052091 (mod 8388608): B = 9276008914 (mod 9663676416), clock 30, endpoint 123959585 + 129140163 z. -/
def route467 : Chain :=
  ⟨⟨9276008914, 9663676416⟩, 30, [], 30⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9276008914 9663676416 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 8052291 (mod 8388608): B = 9276239314 (mod 9663676416), clock 30, endpoint 123962663 + 129140163 z. -/
def route468 : Chain :=
  ⟨⟨9276239314, 9663676416⟩, 30, [], 30⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9276239314 9663676416 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 8052408 (mod 8388608): B = 9276374098 (mod 9663676416), clock 30, endpoint 3347040518 + 3486784401 z. -/
def route469 : Chain :=
  ⟨⟨9276374098, 9663676416⟩, 30, [], 30⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9276374098 9663676416 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 8052890 (mod 8388608): B = 9276929362 (mod 9663676416), clock 30, endpoint 1115746955 + 1162261467 z. -/
def route470 : Chain :=
  ⟨⟨9276929362, 9663676416⟩, 30, [], 30⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9276929362 9663676416 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 8053109 (mod 8388608): B = 9277181650 (mod 9663676416), clock 30, endpoint 41325086 + 43046721 z. -/
def route471 : Chain :=
  ⟨⟨9277181650, 9663676416⟩, 30, [], 30⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9277181650 9663676416 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 8053355 (mod 8388608): B = 9277465042 (mod 9663676416), clock 30, endpoint 123979043 + 129140163 z. -/
def route472 : Chain :=
  ⟨⟨9277465042, 9663676416⟩, 30, [], 30⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9277465042 9663676416 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 8053400 (mod 8388608): B = 9277516882 (mod 9663676416), clock 30, endpoint 1115817617 + 1162261467 z. -/
def route473 : Chain :=
  ⟨⟨9277516882, 9663676416⟩, 30, [], 30⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9277516882 9663676416 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 8053488 (mod 8388608): B = 9277618258 (mod 9663676416), clock 30, endpoint 371943272 + 387420489 z. -/
def route474 : Chain :=
  ⟨⟨9277618258, 9663676416⟩, 30, [], 30⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9277618258 9663676416 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 8053794 (mod 8388608): B = 9277970770 (mod 9663676416), clock 30, endpoint 3347616620 + 3486784401 z. -/
def route475 : Chain :=
  ⟨⟨9277970770, 9663676416⟩, 30, [], 30⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9277970770 9663676416 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 8053915 (mod 8388608): B = 9278110162 (mod 9663676416), clock 30, endpoint 371962991 + 387420489 z. -/
def route476 : Chain :=
  ⟨⟨9278110162, 9663676416⟩, 30, [], 30⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9278110162 9663676416 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 8054094 (mod 8388608): B = 9278316370 (mod 9663676416), clock 30, endpoint 1115913773 + 1162261467 z. -/
def route477 : Chain :=
  ⟨⟨9278316370, 9663676416⟩, 30, [], 30⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9278316370 9663676416 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 8054120 (mod 8388608): B = 9278346322 (mod 9663676416), clock 30, endpoint 371972459 + 387420489 z. -/
def route478 : Chain :=
  ⟨⟨9278346322, 9663676416⟩, 30, [], 30⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9278346322 9663676416 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 8054888 (mod 8388608): B = 9279231058 (mod 9663676416), clock 30, endpoint 372007928 + 387420489 z. -/
def route479 : Chain :=
  ⟨⟨9279231058, 9663676416⟩, 30, [], 30⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9279231058 9663676416 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 8054930 (mod 8388608): B = 9279279442 (mod 9663676416), clock 30, endpoint 1116029603 + 1162261467 z. -/
def route480 : Chain :=
  ⟨⟨9279279442, 9663676416⟩, 30, [], 30⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9279279442 9663676416 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 8055219 (mod 8388608): B = 9279612370 (mod 9663676416), clock 30, endpoint 1116069644 + 1162261467 z. -/
def route481 : Chain :=
  ⟨⟨9279612370, 9663676416⟩, 30, [], 30⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9279612370 9663676416 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 8055850 (mod 8388608): B = 9280339282 (mod 9663676416), clock 30, endpoint 1116157070 + 1162261467 z. -/
def route482 : Chain :=
  ⟨⟨9280339282, 9663676416⟩, 30, [], 30⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9280339282 9663676416 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 8056241 (mod 8388608): B = 9280789714 (mod 9663676416), clock 30, endpoint 372070415 + 387420489 z. -/
def route483 : Chain :=
  ⟨⟨9280789714, 9663676416⟩, 30, [], 30⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9280789714 9663676416 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 8056495 (mod 8388608): B = 9281082322 (mod 9663676416), clock 30, endpoint 1116246440 + 1162261467 z. -/
def route484 : Chain :=
  ⟨⟨9281082322, 9663676416⟩, 30, [], 30⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9281082322 9663676416 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 8056549 (mod 8388608): B = 9281144530 (mod 9663676416), clock 30, endpoint 1116253919 + 1162261467 z. -/
def route485 : Chain :=
  ⟨⟨9281144530, 9663676416⟩, 30, [], 30⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9281144530 9663676416 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 8056615 (mod 8388608): B = 9281220562 (mod 9663676416), clock 30, endpoint 1116263063 + 1162261467 z. -/
def route486 : Chain :=
  ⟨⟨9281220562, 9663676416⟩, 30, [], 30⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9281220562 9663676416 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 8057191 (mod 8388608): B = 9281884114 (mod 9663676416), clock 30, endpoint 372114290 + 387420489 z. -/
def route487 : Chain :=
  ⟨⟨9281884114, 9663676416⟩, 30, [], 30⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9281884114 9663676416 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 8057626 (mod 8388608): B = 9282385234 (mod 9663676416), clock 30, endpoint 1116403139 + 1162261467 z. -/
def route488 : Chain :=
  ⟨⟨9282385234, 9663676416⟩, 30, [], 30⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9282385234 9663676416 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 8058358 (mod 8388608): B = 9283228498 (mod 9663676416), clock 30, endpoint 1116504560 + 1162261467 z. -/
def route489 : Chain :=
  ⟨⟨9283228498, 9663676416⟩, 30, [], 30⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9283228498 9663676416 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 8058484 (mod 8388608): B = 9283373650 (mod 9663676416), clock 30, endpoint 1116522017 + 1162261467 z. -/
def route490 : Chain :=
  ⟨⟨9283373650, 9663676416⟩, 30, [], 30⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9283373650 9663676416 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 8058712 (mod 8388608): B = 9283636306 (mod 9663676416), clock 30, endpoint 1116553607 + 1162261467 z. -/
def route491 : Chain :=
  ⟨⟨9283636306, 9663676416⟩, 30, [], 30⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9283636306 9663676416 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 8058862 (mod 8388608): B = 9283809106 (mod 9663676416), clock 30, endpoint 3349723169 + 3486784401 z. -/
def route492 : Chain :=
  ⟨⟨9283809106, 9663676416⟩, 30, [], 30⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9283809106 9663676416 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 8059687 (mod 8388608): B = 9284759506 (mod 9663676416), clock 30, endpoint 3350066087 + 3486784401 z. -/
def route493 : Chain :=
  ⟨⟨9284759506, 9663676416⟩, 30, [], 30⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9284759506 9663676416 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 8059813 (mod 8388608): B = 9284904658 (mod 9663676416), clock 30, endpoint 372235385 + 387420489 z. -/
def route494 : Chain :=
  ⟨⟨9284904658, 9663676416⟩, 30, [], 30⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9284904658 9663676416 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 8060649 (mod 8388608): B = 9285867730 (mod 9663676416), clock 30, endpoint 372273995 + 387420489 z. -/
def route495 : Chain :=
  ⟨⟨9285867730, 9663676416⟩, 30, [], 30⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9285867730 9663676416 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 8061079 (mod 8388608): B = 9286363090 (mod 9663676416), clock 30, endpoint 1116881561 + 1162261467 z. -/
def route496 : Chain :=
  ⟨⟨9286363090, 9663676416⟩, 30, [], 30⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9286363090 9663676416 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 8061235 (mod 8388608): B = 9286542802 (mod 9663676416), clock 30, endpoint 3350709524 + 3486784401 z. -/
def route497 : Chain :=
  ⟨⟨9286542802, 9663676416⟩, 30, [], 30⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9286542802 9663676416 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 8061458 (mod 8388608): B = 9286799698 (mod 9663676416), clock 30, endpoint 3350802215 + 3486784401 z. -/
def route498 : Chain :=
  ⟨⟨9286799698, 9663676416⟩, 30, [], 30⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9286799698 9663676416 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 8062044 (mod 8388608): B = 9287474770 (mod 9663676416), clock 30, endpoint 1117015265 + 1162261467 z. -/
def route499 : Chain :=
  ⟨⟨9287474770, 9663676416⟩, 30, [], 30⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9287474770 9663676416 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 8062631 (mod 8388608): B = 9288150994 (mod 9663676416), clock 30, endpoint 3351289781 + 3486784401 z. -/
def route500 : Chain :=
  ⟨⟨9288150994, 9663676416⟩, 30, [], 30⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9288150994 9663676416 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 8062675 (mod 8388608): B = 9288201682 (mod 9663676416), clock 30, endpoint 1117102691 + 1162261467 z. -/
def route501 : Chain :=
  ⟨⟨9288201682, 9663676416⟩, 30, [], 30⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9288201682 9663676416 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 8063099 (mod 8388608): B = 9288690130 (mod 9663676416), clock 30, endpoint 41376350 + 43046721 z. -/
def route502 : Chain :=
  ⟨⟨9288690130, 9663676416⟩, 30, [], 30⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9288690130 9663676416 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 8063230 (mod 8388608): B = 9288841042 (mod 9663676416), clock 30, endpoint 1117179587 + 1162261467 z. -/
def route503 : Chain :=
  ⟨⟨9288841042, 9663676416⟩, 30, [], 30⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9288841042 9663676416 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 8063306 (mod 8388608): B = 9288928594 (mod 9663676416), clock 30, endpoint 1117190117 + 1162261467 z. -/
def route504 : Chain :=
  ⟨⟨9288928594, 9663676416⟩, 30, [], 30⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9288928594 9663676416 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 8063382 (mod 8388608): B = 9289016146 (mod 9663676416), clock 30, endpoint 1117200647 + 1162261467 z. -/
def route505 : Chain :=
  ⟨⟨9289016146, 9663676416⟩, 30, [], 30⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9289016146 9663676416 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 8063461 (mod 8388608): B = 9289107154 (mod 9663676416), clock 30, endpoint 372403865 + 387420489 z. -/
def route506 : Chain :=
  ⟨⟨9289107154, 9663676416⟩, 30, [], 30⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9289107154 9663676416 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 8063587 (mod 8388608): B = 9289252306 (mod 9663676416), clock 30, endpoint 1117229051 + 1162261467 z. -/
def route507 : Chain :=
  ⟨⟨9289252306, 9663676416⟩, 30, [], 30⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9289252306 9663676416 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 8063918 (mod 8388608): B = 9289633618 (mod 9663676416), clock 30, endpoint 3351824732 + 3486784401 z. -/
def route508 : Chain :=
  ⟨⟨9289633618, 9663676416⟩, 30, [], 30⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9289633618 9663676416 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 8064104 (mod 8388608): B = 9289847890 (mod 9663676416), clock 30, endpoint 1117300682 + 1162261467 z. -/
def route509 : Chain :=
  ⟨⟨9289847890, 9663676416⟩, 30, [], 30⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9289847890 9663676416 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 8064214 (mod 8388608): B = 9289974610 (mod 9663676416), clock 30, endpoint 372438641 + 387420489 z. -/
def route510 : Chain :=
  ⟨⟨9289974610, 9663676416⟩, 30, [], 30⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9289974610 9663676416 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 8064327 (mod 8388608): B = 9290104786 (mod 9663676416), clock 30, endpoint 1117331579 + 1162261467 z. -/
def route511 : Chain :=
  ⟨⟨9290104786, 9663676416⟩, 30, [], 30⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9290104786 9663676416 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 8064343 (mod 8388608): B = 9290123218 (mod 9663676416), clock 30, endpoint 372444599 + 387420489 z. -/
def route512 : Chain :=
  ⟨⟨9290123218, 9663676416⟩, 30, [], 30⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9290123218 9663676416 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 8064366 (mod 8388608): B = 9290149714 (mod 9663676416), clock 30, endpoint 372445661 + 387420489 z. -/
def route513 : Chain :=
  ⟨⟨9290149714, 9663676416⟩, 30, [], 30⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9290149714 9663676416 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 8064474 (mod 8388608): B = 9290274130 (mod 9663676416), clock 30, endpoint 1117351946 + 1162261467 z. -/
def route514 : Chain :=
  ⟨⟨9290274130, 9663676416⟩, 30, [], 30⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9290274130 9663676416 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 8065173 (mod 8388608): B = 9291079378 (mod 9663676416), clock 30, endpoint 124160978 + 129140163 z. -/
def route515 : Chain :=
  ⟨⟨9291079378, 9663676416⟩, 30, [], 30⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9291079378 9663676416 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 8065871 (mod 8388608): B = 9291883474 (mod 9663676416), clock 30, endpoint 124171724 + 129140163 z. -/
def route516 : Chain :=
  ⟨⟨9291883474, 9663676416⟩, 30, [], 30⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9291883474 9663676416 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 8066190 (mod 8388608): B = 9292250962 (mod 9663676416), clock 30, endpoint 372529901 + 387420489 z. -/
def route517 : Chain :=
  ⟨⟨9292250962, 9663676416⟩, 30, [], 30⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9292250962 9663676416 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 8066437 (mod 8388608): B = 9292535506 (mod 9663676416), clock 30, endpoint 1117623926 + 1162261467 z. -/
def route518 : Chain :=
  ⟨⟨9292535506, 9663676416⟩, 30, [], 30⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9292535506 9663676416 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 8066793 (mod 8388608): B = 9292945618 (mod 9663676416), clock 30, endpoint 124185917 + 129140163 z. -/
def route519 : Chain :=
  ⟨⟨9292945618, 9663676416⟩, 30, [], 30⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9292945618 9663676416 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 8067135 (mod 8388608): B = 9293339602 (mod 9663676416), clock 30, endpoint 124191182 + 129140163 z. -/
def route520 : Chain :=
  ⟨⟨9293339602, 9663676416⟩, 30, [], 30⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9293339602 9663676416 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 8067575 (mod 8388608): B = 9293846482 (mod 9663676416), clock 30, endpoint 1117781597 + 1162261467 z. -/
def route521 : Chain :=
  ⟨⟨9293846482, 9663676416⟩, 30, [], 30⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9293846482 9663676416 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 8067689 (mod 8388608): B = 9293977810 (mod 9663676416), clock 30, endpoint 1117797392 + 1162261467 z. -/
def route522 : Chain :=
  ⟨⟨9293977810, 9663676416⟩, 30, [], 30⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9293977810 9663676416 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 8068336 (mod 8388608): B = 9294723154 (mod 9663676416), clock 30, endpoint 41403224 + 43046721 z. -/
def route523 : Chain :=
  ⟨⟨9294723154, 9663676416⟩, 30, [], 30⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9294723154 9663676416 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 8068339 (mod 8388608): B = 9294726610 (mod 9663676416), clock 30, endpoint 3353662352 + 3486784401 z. -/
def route524 : Chain :=
  ⟨⟨9294726610, 9663676416⟩, 30, [], 30⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9294726610 9663676416 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 8068354 (mod 8388608): B = 9294743890 (mod 9663676416), clock 30, endpoint 3353668586 + 3486784401 z. -/
def route525 : Chain :=
  ⟨⟨9294743890, 9663676416⟩, 30, [], 30⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9294743890 9663676416 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 8068503 (mod 8388608): B = 9294915538 (mod 9663676416), clock 30, endpoint 124212242 + 129140163 z. -/
def route526 : Chain :=
  ⟨⟨9294915538, 9663676416⟩, 30, [], 30⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9294915538 9663676416 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 8068950 (mod 8388608): B = 9295430482 (mod 9663676416), clock 30, endpoint 1117972106 + 1162261467 z. -/
def route527 : Chain :=
  ⟨⟨9295430482, 9663676416⟩, 30, [], 30⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9295430482 9663676416 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 8069040 (mod 8388608): B = 9295534162 (mod 9663676416), clock 30, endpoint 372661526 + 387420489 z. -/
def route528 : Chain :=
  ⟨⟨9295534162, 9663676416⟩, 30, [], 30⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9295534162 9663676416 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 8069080 (mod 8388608): B = 9295580242 (mod 9663676416), clock 30, endpoint 1117990118 + 1162261467 z. -/
def route529 : Chain :=
  ⟨⟨9295580242, 9663676416⟩, 30, [], 30⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9295580242 9663676416 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 8069143 (mod 8388608): B = 9295652818 (mod 9663676416), clock 30, endpoint 3353996540 + 3486784401 z. -/
def route530 : Chain :=
  ⟨⟨9295652818, 9663676416⟩, 30, [], 30⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9295652818 9663676416 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 8069534 (mod 8388608): B = 9296103250 (mod 9663676416), clock 30, endpoint 372684341 + 387420489 z. -/
def route531 : Chain :=
  ⟨⟨9296103250, 9663676416⟩, 30, [], 30⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9296103250 9663676416 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 8069542 (mod 8388608): B = 9296112466 (mod 9663676416), clock 30, endpoint 372684710 + 387420489 z. -/
def route532 : Chain :=
  ⟨⟨9296112466, 9663676416⟩, 30, [], 30⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9296112466 9663676416 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 8069724 (mod 8388608): B = 9296322130 (mod 9663676416), clock 30, endpoint 372693116 + 387420489 z. -/
def route533 : Chain :=
  ⟨⟨9296322130, 9663676416⟩, 30, [], 30⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9296322130 9663676416 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 8069736 (mod 8388608): B = 9296335954 (mod 9663676416), clock 30, endpoint 1118081009 + 1162261467 z. -/
def route534 : Chain :=
  ⟨⟨9296335954, 9663676416⟩, 30, [], 30⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9296335954 9663676416 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 8069762 (mod 8388608): B = 9296365906 (mod 9663676416), clock 30, endpoint 372694871 + 387420489 z. -/
def route535 : Chain :=
  ⟨⟨9296365906, 9663676416⟩, 30, [], 30⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9296365906 9663676416 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 8069952 (mod 8388608): B = 9296584786 (mod 9663676416), clock 30, endpoint 372703646 + 387420489 z. -/
def route536 : Chain :=
  ⟨⟨9296584786, 9663676416⟩, 30, [], 30⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9296584786 9663676416 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 8070104 (mod 8388608): B = 9296759890 (mod 9663676416), clock 30, endpoint 372710666 + 387420489 z. -/
def route537 : Chain :=
  ⟨⟨9296759890, 9663676416⟩, 30, [], 30⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9296759890 9663676416 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 8070264 (mod 8388608): B = 9296944210 (mod 9663676416), clock 30, endpoint 372718055 + 387420489 z. -/
def route538 : Chain :=
  ⟨⟨9296944210, 9663676416⟩, 30, [], 30⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9296944210 9663676416 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 8070439 (mod 8388608): B = 9297145810 (mod 9663676416), clock 30, endpoint 3354535235 + 3486784401 z. -/
def route539 : Chain :=
  ⟨⟨9297145810, 9663676416⟩, 30, [], 30⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9297145810 9663676416 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 8070823 (mod 8388608): B = 9297588178 (mod 9663676416), clock 30, endpoint 1118231615 + 1162261467 z. -/
def route540 : Chain :=
  ⟨⟨9297588178, 9663676416⟩, 30, [], 30⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9297588178 9663676416 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 8070897 (mod 8388608): B = 9297673426 (mod 9663676416), clock 30, endpoint 124249097 + 129140163 z. -/
def route541 : Chain :=
  ⟨⟨9297673426, 9663676416⟩, 30, [], 30⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9297673426 9663676416 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 8070990 (mod 8388608): B = 9297780562 (mod 9663676416), clock 30, endpoint 3354764258 + 3486784401 z. -/
def route542 : Chain :=
  ⟨⟨9297780562, 9663676416⟩, 30, [], 30⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9297780562 9663676416 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 8070998 (mod 8388608): B = 9297789778 (mod 9663676416), clock 30, endpoint 10064302751 + 10460353203 z. -/
def route543 : Chain :=
  ⟨⟨9297789778, 9663676416⟩, 30, [], 30⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9297789778 9663676416 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 8071206 (mod 8388608): B = 9298029394 (mod 9663676416), clock 30, endpoint 372761561 + 387420489 z. -/
def route544 : Chain :=
  ⟨⟨9298029394, 9663676416⟩, 30, [], 30⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9298029394 9663676416 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 8071758 (mod 8388608): B = 9298665298 (mod 9663676416), clock 30, endpoint 1118361161 + 1162261467 z. -/
def route545 : Chain :=
  ⟨⟨9298665298, 9663676416⟩, 30, [], 30⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9298665298 9663676416 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 8072006 (mod 8388608): B = 9298950994 (mod 9663676416), clock 30, endpoint 124266170 + 129140163 z. -/
def route546 : Chain :=
  ⟨⟨9298950994, 9663676416⟩, 30, [], 30⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9298950994 9663676416 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 8072274 (mod 8388608): B = 9299259730 (mod 9663676416), clock 30, endpoint 1118432654 + 1162261467 z. -/
def route547 : Chain :=
  ⟨⟨9299259730, 9663676416⟩, 30, [], 30⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9299259730 9663676416 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 8072423 (mod 8388608): B = 9299431378 (mod 9663676416), clock 30, endpoint 3355359896 + 3486784401 z. -/
def route548 : Chain :=
  ⟨⟨9299431378, 9663676416⟩, 30, [], 30⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9299431378 9663676416 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 8072871 (mod 8388608): B = 9299947474 (mod 9663676416), clock 30, endpoint 372838457 + 387420489 z. -/
def route549 : Chain :=
  ⟨⟨9299947474, 9663676416⟩, 30, [], 30⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9299947474 9663676416 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 8072942 (mod 8388608): B = 9300029266 (mod 9663676416), clock 30, endpoint 124280579 + 129140163 z. -/
def route550 : Chain :=
  ⟨⟨9300029266, 9663676416⟩, 30, [], 30⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9300029266 9663676416 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 8074750 (mod 8388608): B = 9302112082 (mod 9663676416), clock 30, endpoint 1118775710 + 1162261467 z. -/
def route551 : Chain :=
  ⟨⟨9302112082, 9663676416⟩, 30, [], 30⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9302112082 9663676416 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 8075410 (mod 8388608): B = 9302872402 (mod 9663676416), clock 30, endpoint 3356601464 + 3486784401 z. -/
def route552 : Chain :=
  ⟨⟨9302872402, 9663676416⟩, 30, [], 30⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9302872402 9663676416 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 8075505 (mod 8388608): B = 9302981842 (mod 9663676416), clock 30, endpoint 10069922855 + 10460353203 z. -/
def route553 : Chain :=
  ⟨⟨9302981842, 9663676416⟩, 30, [], 30⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9302981842 9663676416 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 8075576 (mod 8388608): B = 9303063634 (mod 9663676416), clock 30, endpoint 372963386 + 387420489 z. -/
def route554 : Chain :=
  ⟨⟨9303063634, 9663676416⟩, 30, [], 30⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9303063634 9663676416 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 8075640 (mod 8388608): B = 9303137362 (mod 9663676416), clock 30, endpoint 124322114 + 129140163 z. -/
def route555 : Chain :=
  ⟨⟨9303137362, 9663676416⟩, 30, [], 30⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9303137362 9663676416 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 8076291 (mod 8388608): B = 9303887314 (mod 9663676416), clock 30, endpoint 372996407 + 387420489 z. -/
def route556 : Chain :=
  ⟨⟨9303887314, 9663676416⟩, 30, [], 30⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9303887314 9663676416 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 8076437 (mod 8388608): B = 9304055506 (mod 9663676416), clock 30, endpoint 41444795 + 43046721 z. -/
def route557 : Chain :=
  ⟨⟨9304055506, 9663676416⟩, 30, [], 30⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9304055506 9663676416 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 8076546 (mod 8388608): B = 9304181074 (mod 9663676416), clock 30, endpoint 3357073649 + 3486784401 z. -/
def route558 : Chain :=
  ⟨⟨9304181074, 9663676416⟩, 30, [], 30⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9304181074 9663676416 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 8076702 (mod 8388608): B = 9304360786 (mod 9663676416), clock 30, endpoint 3357138494 + 3486784401 z. -/
def route559 : Chain :=
  ⟨⟨9304360786, 9663676416⟩, 30, [], 30⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9304360786 9663676416 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 8077022 (mod 8388608): B = 9304729426 (mod 9663676416), clock 30, endpoint 124343390 + 129140163 z. -/
def route560 : Chain :=
  ⟨⟨9304729426, 9663676416⟩, 30, [], 30⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9304729426 9663676416 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 8077367 (mod 8388608): B = 9305126866 (mod 9663676416), clock 30, endpoint 1119138302 + 1162261467 z. -/
def route561 : Chain :=
  ⟨⟨9305126866, 9663676416⟩, 30, [], 30⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9305126866 9663676416 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 8077759 (mod 8388608): B = 9305578450 (mod 9663676416), clock 30, endpoint 1119192614 + 1162261467 z. -/
def route562 : Chain :=
  ⟨⟨9305578450, 9663676416⟩, 30, [], 30⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9305578450 9663676416 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 8078034 (mod 8388608): B = 9305895250 (mod 9663676416), clock 30, endpoint 3357692147 + 3486784401 z. -/
def route563 : Chain :=
  ⟨⟨9305895250, 9663676416⟩, 30, [], 30⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9305895250 9663676416 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 8078123 (mod 8388608): B = 9305997778 (mod 9663676416), clock 30, endpoint 373081016 + 387420489 z. -/
def route564 : Chain :=
  ⟨⟨9305997778, 9663676416⟩, 30, [], 30⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9305997778 9663676416 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 8078659 (mod 8388608): B = 9306615250 (mod 9663676416), clock 30, endpoint 1119317312 + 1162261467 z. -/
def route565 : Chain :=
  ⟨⟨9306615250, 9663676416⟩, 30, [], 30⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9306615250 9663676416 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 8079077 (mod 8388608): B = 9307096786 (mod 9663676416), clock 30, endpoint 1119375227 + 1162261467 z. -/
def route566 : Chain :=
  ⟨⟨9307096786, 9663676416⟩, 30, [], 30⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9307096786 9663676416 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 8079139 (mod 8388608): B = 9307168210 (mod 9663676416), clock 30, endpoint 373127939 + 387420489 z. -/
def route567 : Chain :=
  ⟨⟨9307168210, 9663676416⟩, 30, [], 30⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9307168210 9663676416 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 8079214 (mod 8388608): B = 9307254610 (mod 9663676416), clock 30, endpoint 1119394208 + 1162261467 z. -/
def route568 : Chain :=
  ⟨⟨9307254610, 9663676416⟩, 30, [], 30⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9307254610 9663676416 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 8079470 (mod 8388608): B = 9307549522 (mod 9663676416), clock 30, endpoint 1119429677 + 1162261467 z. -/
def route569 : Chain :=
  ⟨⟨9307549522, 9663676416⟩, 30, [], 30⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9307549522 9663676416 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 8079509 (mod 8388608): B = 9307594450 (mod 9663676416), clock 30, endpoint 1119435086 + 1162261467 z. -/
def route570 : Chain :=
  ⟨⟨9307594450, 9663676416⟩, 30, [], 30⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9307594450 9663676416 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 8079681 (mod 8388608): B = 9307792594 (mod 9663676416), clock 30, endpoint 373152971 + 387420489 z. -/
def route571 : Chain :=
  ⟨⟨9307792594, 9663676416⟩, 30, [], 30⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9307792594 9663676416 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 8079751 (mod 8388608): B = 9307873234 (mod 9663676416), clock 30, endpoint 124385402 + 129140163 z. -/
def route572 : Chain :=
  ⟨⟨9307873234, 9663676416⟩, 30, [], 30⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9307873234 9663676416 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 8079843 (mod 8388608): B = 9307979218 (mod 9663676416), clock 30, endpoint 41462273 + 43046721 z. -/
def route573 : Chain :=
  ⟨⟨9307979218, 9663676416⟩, 30, [], 30⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9307979218 9663676416 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 8079871 (mod 8388608): B = 9308011474 (mod 9663676416), clock 30, endpoint 373161746 + 387420489 z. -/
def route574 : Chain :=
  ⟨⟨9308011474, 9663676416⟩, 30, [], 30⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9308011474 9663676416 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 8079890 (mod 8388608): B = 9308033362 (mod 9663676416), clock 30, endpoint 3358463606 + 3486784401 z. -/
def route575 : Chain :=
  ⟨⟨9308033362, 9663676416⟩, 30, [], 30⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9308033362 9663676416 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 8080185 (mod 8388608): B = 9308373202 (mod 9663676416), clock 30, endpoint 41464028 + 43046721 z. -/
def route576 : Chain :=
  ⟨⟨9308373202, 9663676416⟩, 30, [], 30⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9308373202 9663676416 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 8080616 (mod 8388608): B = 9308869714 (mod 9663676416), clock 30, endpoint 373196153 + 387420489 z. -/
def route577 : Chain :=
  ⟨⟨9308869714, 9663676416⟩, 30, [], 30⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9308869714 9663676416 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 8080775 (mod 8388608): B = 9309052882 (mod 9663676416), clock 30, endpoint 373203497 + 387420489 z. -/
def route578 : Chain :=
  ⟨⟨9309052882, 9663676416⟩, 30, [], 30⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9309052882 9663676416 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 8081011 (mod 8388608): B = 9309324754 (mod 9663676416), clock 30, endpoint 373214396 + 387420489 z. -/
def route579 : Chain :=
  ⟨⟨9309324754, 9663676416⟩, 30, [], 30⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9309324754 9663676416 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 8081049 (mod 8388608): B = 9309368530 (mod 9663676416), clock 30, endpoint 373216151 + 387420489 z. -/
def route580 : Chain :=
  ⟨⟨9309368530, 9663676416⟩, 30, [], 30⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9309368530 9663676416 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 8081446 (mod 8388608): B = 9309825874 (mod 9663676416), clock 30, endpoint 1119703457 + 1162261467 z. -/
def route581 : Chain :=
  ⟨⟨9309825874, 9663676416⟩, 30, [], 30⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9309825874 9663676416 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 8081631 (mod 8388608): B = 9310038994 (mod 9663676416), clock 30, endpoint 1119729089 + 1162261467 z. -/
def route582 : Chain :=
  ⟨⟨9310038994, 9663676416⟩, 30, [], 30⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9310038994 9663676416 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 8082409 (mod 8388608): B = 9310935250 (mod 9663676416), clock 30, endpoint 373278962 + 387420489 z. -/
def route583 : Chain :=
  ⟨⟨9310935250, 9663676416⟩, 30, [], 30⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9310935250 9663676416 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 8083071 (mod 8388608): B = 9311697874 (mod 9663676416), clock 30, endpoint 124436513 + 129140163 z. -/
def route584 : Chain :=
  ⟨⟨9311697874, 9663676416⟩, 30, [], 30⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9311697874 9663676416 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 8083103 (mod 8388608): B = 9311734738 (mod 9663676416), clock 30, endpoint 1119933038 + 1162261467 z. -/
def route585 : Chain :=
  ⟨⟨9311734738, 9663676416⟩, 30, [], 30⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9311734738 9663676416 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 8083651 (mod 8388608): B = 9312366034 (mod 9663676416), clock 30, endpoint 124445441 + 129140163 z. -/
def route586 : Chain :=
  ⟨⟨9312366034, 9663676416⟩, 30, [], 30⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9312366034 9663676416 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 8084119 (mod 8388608): B = 9312905170 (mod 9663676416), clock 30, endpoint 373357937 + 387420489 z. -/
def route587 : Chain :=
  ⟨⟨9312905170, 9663676416⟩, 30, [], 30⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9312905170 9663676416 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 8084183 (mod 8388608): B = 9312978898 (mod 9663676416), clock 30, endpoint 124453631 + 129140163 z. -/
def route588 : Chain :=
  ⟨⟨9312978898, 9663676416⟩, 30, [], 30⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9312978898 9663676416 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 8084841 (mod 8388608): B = 9313736914 (mod 9663676416), clock 30, endpoint 1120173842 + 1162261467 z. -/
def route589 : Chain :=
  ⟨⟨9313736914, 9663676416⟩, 30, [], 30⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9313736914 9663676416 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 8084903 (mod 8388608): B = 9313808338 (mod 9663676416), clock 30, endpoint 3360547298 + 3486784401 z. -/
def route590 : Chain :=
  ⟨⟨9313808338, 9663676416⟩, 30, [], 30⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9313808338 9663676416 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 8085618 (mod 8388608): B = 9314632018 (mod 9663676416), clock 30, endpoint 1120281497 + 1162261467 z. -/
def route591 : Chain :=
  ⟨⟨9314632018, 9663676416⟩, 30, [], 30⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9314632018 9663676416 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 8085910 (mod 8388608): B = 9314968402 (mod 9663676416), clock 30, endpoint 1120321955 + 1162261467 z. -/
def route592 : Chain :=
  ⟨⟨9314968402, 9663676416⟩, 30, [], 30⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9314968402 9663676416 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 8086042 (mod 8388608): B = 9315120466 (mod 9663676416), clock 30, endpoint 1120340243 + 1162261467 z. -/
def route593 : Chain :=
  ⟨⟨9315120466, 9663676416⟩, 30, [], 30⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9315120466 9663676416 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 8086194 (mod 8388608): B = 9315295570 (mod 9663676416), clock 30, endpoint 1120361303 + 1162261467 z. -/
def route594 : Chain :=
  ⟨⟨9315295570, 9663676416⟩, 30, [], 30⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9315295570 9663676416 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 8086387 (mod 8388608): B = 9315517906 (mod 9663676416), clock 30, endpoint 124487561 + 129140163 z. -/
def route595 : Chain :=
  ⟨⟨9315517906, 9663676416⟩, 30, [], 30⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9315517906 9663676416 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 8086574 (mod 8388608): B = 9315733330 (mod 9663676416), clock 30, endpoint 1120413953 + 1162261467 z. -/
def route596 : Chain :=
  ⟨⟨9315733330, 9663676416⟩, 30, [], 30⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9315733330 9663676416 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 8086594 (mod 8388608): B = 9315756370 (mod 9663676416), clock 30, endpoint 1120416725 + 1162261467 z. -/
def route597 : Chain :=
  ⟨⟨9315756370, 9663676416⟩, 30, [], 30⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9315756370 9663676416 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 8086919 (mod 8388608): B = 9316130770 (mod 9663676416), clock 30, endpoint 124495751 + 129140163 z. -/
def route598 : Chain :=
  ⟨⟨9316130770, 9663676416⟩, 30, [], 30⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9316130770 9663676416 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 8087050 (mod 8388608): B = 9316281682 (mod 9663676416), clock 30, endpoint 1120479905 + 1162261467 z. -/
def route599 : Chain :=
  ⟨⟨9316281682, 9663676416⟩, 30, [], 30⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9316281682 9663676416 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 8087350 (mod 8388608): B = 9316627282 (mod 9663676416), clock 30, endpoint 373507157 + 387420489 z. -/
def route600 : Chain :=
  ⟨⟨9316627282, 9663676416⟩, 30, [], 30⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9316627282 9663676416 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 8087525 (mod 8388608): B = 9316828882 (mod 9663676416), clock 30, endpoint 3361637153 + 3486784401 z. -/
def route601 : Chain :=
  ⟨⟨9316828882, 9663676416⟩, 30, [], 30⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9316828882 9663676416 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 8087582 (mod 8388608): B = 9316894546 (mod 9663676416), clock 30, endpoint 1120553615 + 1162261467 z. -/
def route602 : Chain :=
  ⟨⟨9316894546, 9663676416⟩, 30, [], 30⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9316894546 9663676416 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 8088106 (mod 8388608): B = 9317498194 (mod 9663676416), clock 30, endpoint 1120626215 + 1162261467 z. -/
def route603 : Chain :=
  ⟨⟨9317498194, 9663676416⟩, 30, [], 30⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9317498194 9663676416 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 8088179 (mod 8388608): B = 9317582290 (mod 9663676416), clock 30, endpoint 3361908989 + 3486784401 z. -/
def route604 : Chain :=
  ⟨⟨9317582290, 9663676416⟩, 30, [], 30⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9317582290 9663676416 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 8088627 (mod 8388608): B = 9318098386 (mod 9663676416), clock 30, endpoint 373566134 + 387420489 z. -/
def route605 : Chain :=
  ⟨⟨9318098386, 9663676416⟩, 30, [], 30⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9318098386 9663676416 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 8088646 (mod 8388608): B = 9318120274 (mod 9663676416), clock 30, endpoint 1120701035 + 1162261467 z. -/
def route606 : Chain :=
  ⟨⟨9318120274, 9663676416⟩, 30, [], 30⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9318120274 9663676416 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 8089875 (mod 8388608): B = 9319536082 (mod 9663676416), clock 30, endpoint 41513753 + 43046721 z. -/
def route607 : Chain :=
  ⟨⟨9319536082, 9663676416⟩, 30, [], 30⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9319536082 9663676416 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 8090071 (mod 8388608): B = 9319761874 (mod 9663676416), clock 30, endpoint 373632824 + 387420489 z. -/
def route608 : Chain :=
  ⟨⟨9319761874, 9663676416⟩, 30, [], 30⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9319761874 9663676416 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 8090376 (mod 8388608): B = 9320113234 (mod 9663676416), clock 30, endpoint 1120940729 + 1162261467 z. -/
def route609 : Chain :=
  ⟨⟨9320113234, 9663676416⟩, 30, [], 30⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9320113234 9663676416 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 8090520 (mod 8388608): B = 9320279122 (mod 9663676416), clock 30, endpoint 3362882042 + 3486784401 z. -/
def route610 : Chain :=
  ⟨⟨9320279122, 9663676416⟩, 30, [], 30⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9320279122 9663676416 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 8090582 (mod 8388608): B = 9320350546 (mod 9663676416), clock 30, endpoint 1120969271 + 1162261467 z. -/
def route611 : Chain :=
  ⟨⟨9320350546, 9663676416⟩, 30, [], 30⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9320350546 9663676416 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 8091128 (mod 8388608): B = 9320979538 (mod 9663676416), clock 30, endpoint 3363134762 + 3486784401 z. -/
def route612 : Chain :=
  ⟨⟨9320979538, 9663676416⟩, 30, [], 30⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9320979538 9663676416 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 8091134 (mod 8388608): B = 9320986450 (mod 9663676416), clock 30, endpoint 3363137255 + 3486784401 z. -/
def route613 : Chain :=
  ⟨⟨9320986450, 9663676416⟩, 30, [], 30⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9320986450 9663676416 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 8091473 (mod 8388608): B = 9321376978 (mod 9663676416), clock 30, endpoint 1121092721 + 1162261467 z. -/
def route614 : Chain :=
  ⟨⟨9321376978, 9663676416⟩, 30, [], 30⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9321376978 9663676416 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 8092776 (mod 8388608): B = 9322878034 (mod 9663676416), clock 30, endpoint 373757753 + 387420489 z. -/
def route615 : Chain :=
  ⟨⟨9322878034, 9663676416⟩, 30, [], 30⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9322878034 9663676416 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 8092785 (mod 8388608): B = 9322888402 (mod 9663676416), clock 30, endpoint 3363823505 + 3486784401 z. -/
def route616 : Chain :=
  ⟨⟨9322888402, 9663676416⟩, 30, [], 30⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9322888402 9663676416 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 8093529 (mod 8388608): B = 9323745490 (mod 9663676416), clock 30, endpoint 373792529 + 387420489 z. -/
def route617 : Chain :=
  ⟨⟨9323745490, 9663676416⟩, 30, [], 30⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9323745490 9663676416 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 8093638 (mod 8388608): B = 9323871058 (mod 9663676416), clock 30, endpoint 124599188 + 129140163 z. -/
def route618 : Chain :=
  ⟨⟨9323871058, 9663676416⟩, 30, [], 30⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9323871058 9663676416 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 8093790 (mod 8388608): B = 9324046162 (mod 9663676416), clock 30, endpoint 124601528 + 129140163 z. -/
def route619 : Chain :=
  ⟨⟨9324046162, 9663676416⟩, 30, [], 30⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9324046162 9663676416 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 8093955 (mod 8388608): B = 9324236242 (mod 9663676416), clock 30, endpoint 373812203 + 387420489 z. -/
def route620 : Chain :=
  ⟨⟨9324236242, 9663676416⟩, 30, [], 30⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9324236242 9663676416 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 8094132 (mod 8388608): B = 9324440146 (mod 9663676416), clock 30, endpoint 124606793 + 129140163 z. -/
def route621 : Chain :=
  ⟨⟨9324440146, 9663676416⟩, 30, [], 30⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9324440146 9663676416 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 8094871 (mod 8388608): B = 9325291474 (mod 9663676416), clock 30, endpoint 1121563523 + 1162261467 z. -/
def route622 : Chain :=
  ⟨⟨9325291474, 9663676416⟩, 30, [], 30⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9325291474 9663676416 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 8095551 (mod 8388608): B = 9326074834 (mod 9663676416), clock 30, endpoint 373885913 + 387420489 z. -/
def route623 : Chain :=
  ⟨⟨9326074834, 9663676416⟩, 30, [], 30⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9326074834 9663676416 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 8095687 (mod 8388608): B = 9326231506 (mod 9663676416), clock 30, endpoint 1121676581 + 1162261467 z. -/
def route624 : Chain :=
  ⟨⟨9326231506, 9663676416⟩, 30, [], 30⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9326231506 9663676416 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 8095854 (mod 8388608): B = 9326423890 (mod 9663676416), clock 30, endpoint 3365099156 + 3486784401 z. -/
def route625 : Chain :=
  ⟨⟨9326423890, 9663676416⟩, 30, [], 30⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9326423890 9663676416 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 8095882 (mod 8388608): B = 9326456146 (mod 9663676416), clock 30, endpoint 1121703599 + 1162261467 z. -/
def route626 : Chain :=
  ⟨⟨9326456146, 9663676416⟩, 30, [], 30⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9326456146 9663676416 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 8095923 (mod 8388608): B = 9326503378 (mod 9663676416), clock 30, endpoint 373903094 + 387420489 z. -/
def route627 : Chain :=
  ⟨⟨9326503378, 9663676416⟩, 30, [], 30⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9326503378 9663676416 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 8096376 (mod 8388608): B = 9327025234 (mod 9663676416), clock 30, endpoint 1121772044 + 1162261467 z. -/
def route628 : Chain :=
  ⟨⟨9327025234, 9663676416⟩, 30, [], 30⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9327025234 9663676416 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 8096747 (mod 8388608): B = 9327452626 (mod 9663676416), clock 30, endpoint 124647050 + 129140163 z. -/
def route629 : Chain :=
  ⟨⟨9327452626, 9663676416⟩, 30, [], 30⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9327452626 9663676416 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 8096750 (mod 8388608): B = 9327456082 (mod 9663676416), clock 30, endpoint 3365471585 + 3486784401 z. -/
def route630 : Chain :=
  ⟨⟨9327456082, 9663676416⟩, 30, [], 30⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9327456082 9663676416 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 8096983 (mod 8388608): B = 9327724498 (mod 9663676416), clock 30, endpoint 3365568434 + 3486784401 z. -/
def route631 : Chain :=
  ⟨⟨9327724498, 9663676416⟩, 30, [], 30⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9327724498 9663676416 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 8097621 (mod 8388608): B = 9328459474 (mod 9663676416), clock 30, endpoint 124660505 + 129140163 z. -/
def route632 : Chain :=
  ⟨⟨9328459474, 9663676416⟩, 30, [], 30⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9328459474 9663676416 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 8098033 (mod 8388608): B = 9328934098 (mod 9663676416), clock 30, endpoint 1122001625 + 1162261467 z. -/
def route633 : Chain :=
  ⟨⟨9328934098, 9663676416⟩, 30, [], 30⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9328934098 9663676416 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 8098069 (mod 8388608): B = 9328975570 (mod 9663676416), clock 30, endpoint 41555801 + 43046721 z. -/
def route634 : Chain :=
  ⟨⟨9328975570, 9663676416⟩, 30, [], 30⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9328975570 9663676416 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 8098405 (mod 8388608): B = 9329362642 (mod 9663676416), clock 30, endpoint 1122053168 + 1162261467 z. -/
def route635 : Chain :=
  ⟨⟨9329362642, 9663676416⟩, 30, [], 30⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9329362642 9663676416 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 8098533 (mod 8388608): B = 9329510098 (mod 9663676416), clock 30, endpoint 124674545 + 129140163 z. -/
def route636 : Chain :=
  ⟨⟨9329510098, 9663676416⟩, 30, [], 30⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9329510098 9663676416 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 8098733 (mod 8388608): B = 9329740498 (mod 9663676416), clock 30, endpoint 374032871 + 387420489 z. -/
def route637 : Chain :=
  ⟨⟨9329740498, 9663676416⟩, 30, [], 30⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9329740498 9663676416 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 8098751 (mod 8388608): B = 9329761234 (mod 9663676416), clock 30, endpoint 374033702 + 387420489 z. -/
def route638 : Chain :=
  ⟨⟨9329761234, 9663676416⟩, 30, [], 30⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9329761234 9663676416 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 8099267 (mod 8388608): B = 9330355666 (mod 9663676416), clock 30, endpoint 374057534 + 387420489 z. -/
def route639 : Chain :=
  ⟨⟨9330355666, 9663676416⟩, 30, [], 30⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9330355666 9663676416 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 8099443 (mod 8388608): B = 9330558418 (mod 9663676416), clock 30, endpoint 3366590951 + 3486784401 z. -/
def route640 : Chain :=
  ⟨⟨9330558418, 9663676416⟩, 30, [], 30⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9330558418 9663676416 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 8099573 (mod 8388608): B = 9330708178 (mod 9663676416), clock 30, endpoint 124690556 + 129140163 z. -/
def route641 : Chain :=
  ⟨⟨9330708178, 9663676416⟩, 30, [], 30⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9330708178 9663676416 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 8099963 (mod 8388608): B = 9331157458 (mod 9663676416), clock 30, endpoint 1122269033 + 1162261467 z. -/
def route642 : Chain :=
  ⟨⟨9331157458, 9663676416⟩, 30, [], 30⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9331157458 9663676416 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 8100509 (mod 8388608): B = 9331786450 (mod 9663676416), clock 30, endpoint 124704965 + 129140163 z. -/
def route643 : Chain :=
  ⟨⟨9331786450, 9663676416⟩, 30, [], 30⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9331786450 9663676416 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 8100568 (mod 8388608): B = 9331854418 (mod 9663676416), clock 30, endpoint 3367058564 + 3486784401 z. -/
def route644 : Chain :=
  ⟨⟨9331854418, 9663676416⟩, 30, [], 30⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9331854418 9663676416 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 8100599 (mod 8388608): B = 9331890130 (mod 9663676416), clock 30, endpoint 124706351 + 129140163 z. -/
def route645 : Chain :=
  ⟨⟨9331890130, 9663676416⟩, 30, [], 30⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9331890130 9663676416 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 8101191 (mod 8388608): B = 9332572114 (mod 9663676416), clock 30, endpoint 3367317521 + 3486784401 z. -/
def route646 : Chain :=
  ⟨⟨9332572114, 9663676416⟩, 30, [], 30⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9332572114 9663676416 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 8101250 (mod 8388608): B = 9332640082 (mod 9663676416), clock 30, endpoint 10102026125 + 10460353203 z. -/
def route647 : Chain :=
  ⟨⟨9332640082, 9663676416⟩, 30, [], 30⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9332640082 9663676416 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 8101603 (mod 8388608): B = 9333046738 (mod 9663676416), clock 30, endpoint 41573936 + 43046721 z. -/
def route648 : Chain :=
  ⟨⟨9333046738, 9663676416⟩, 30, [], 30⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9333046738 9663676416 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 8101616 (mod 8388608): B = 9333061714 (mod 9663676416), clock 30, endpoint 374166020 + 387420489 z. -/
def route649 : Chain :=
  ⟨⟨9333061714, 9663676416⟩, 30, [], 30⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9333061714 9663676416 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 8102004 (mod 8388608): B = 9333508690 (mod 9663676416), clock 30, endpoint 374183939 + 387420489 z. -/
def route650 : Chain :=
  ⟨⟨9333508690, 9663676416⟩, 30, [], 30⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9333508690 9663676416 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 8102103 (mod 8388608): B = 9333622738 (mod 9663676416), clock 30, endpoint 3367696601 + 3486784401 z. -/
def route651 : Chain :=
  ⟨⟨9333622738, 9663676416⟩, 30, [], 30⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9333622738 9663676416 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 8102254 (mod 8388608): B = 9333796690 (mod 9663676416), clock 30, endpoint 1122586454 + 1162261467 z. -/
def route652 : Chain :=
  ⟨⟨9333796690, 9663676416⟩, 30, [], 30⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9333796690 9663676416 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 8102295 (mod 8388608): B = 9333843922 (mod 9663676416), clock 30, endpoint 3367776404 + 3486784401 z. -/
def route653 : Chain :=
  ⟨⟨9333843922, 9663676416⟩, 30, [], 30⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9333843922 9663676416 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 8102726 (mod 8388608): B = 9334340434 (mod 9663676416), clock 30, endpoint 374217284 + 387420489 z. -/
def route654 : Chain :=
  ⟨⟨9334340434, 9663676416⟩, 30, [], 30⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9334340434 9663676416 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 8103030 (mod 8388608): B = 9334690642 (mod 9663676416), clock 30, endpoint 374231324 + 387420489 z. -/
def route655 : Chain :=
  ⟨⟨9334690642, 9663676416⟩, 30, [], 30⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9334690642 9663676416 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 8103224 (mod 8388608): B = 9334914130 (mod 9663676416), clock 30, endpoint 1122720851 + 1162261467 z. -/
def route656 : Chain :=
  ⟨⟨9334914130, 9663676416⟩, 30, [], 30⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9334914130 9663676416 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 8103475 (mod 8388608): B = 9335203282 (mod 9663676416), clock 30, endpoint 1122755627 + 1162261467 z. -/
def route657 : Chain :=
  ⟨⟨9335203282, 9663676416⟩, 30, [], 30⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9335203282 9663676416 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 8103498 (mod 8388608): B = 9335229778 (mod 9663676416), clock 30, endpoint 1122758813 + 1162261467 z. -/
def route658 : Chain :=
  ⟨⟨9335229778, 9663676416⟩, 30, [], 30⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9335229778 9663676416 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 8103528 (mod 8388608): B = 9335264338 (mod 9663676416), clock 30, endpoint 1122762971 + 1162261467 z. -/
def route659 : Chain :=
  ⟨⟨9335264338, 9663676416⟩, 30, [], 30⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9335264338 9663676416 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 8103701 (mod 8388608): B = 9335463634 (mod 9663676416), clock 30, endpoint 124754105 + 129140163 z. -/
def route660 : Chain :=
  ⟨⟨9335463634, 9663676416⟩, 30, [], 30⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9335463634 9663676416 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 8103899 (mod 8388608): B = 9335691730 (mod 9663676416), clock 30, endpoint 124757153 + 129140163 z. -/
def route661 : Chain :=
  ⟨⟨9335691730, 9663676416⟩, 30, [], 30⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9335691730 9663676416 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 8104087 (mod 8388608): B = 9335908306 (mod 9663676416), clock 30, endpoint 3368521262 + 3486784401 z. -/
def route662 : Chain :=
  ⟨⟨9335908306, 9663676416⟩, 30, [], 30⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9335908306 9663676416 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 8104307 (mod 8388608): B = 9336161746 (mod 9663676416), clock 30, endpoint 374290301 + 387420489 z. -/
def route663 : Chain :=
  ⟨⟨9336161746, 9663676416⟩, 30, [], 30⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9336161746 9663676416 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 8104727 (mod 8388608): B = 9336645586 (mod 9663676416), clock 30, endpoint 124769900 + 129140163 z. -/
def route664 : Chain :=
  ⟨⟨9336645586, 9663676416⟩, 30, [], 30⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9336645586 9663676416 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 8104767 (mod 8388608): B = 9336691666 (mod 9663676416), clock 30, endpoint 1122934637 + 1162261467 z. -/
def route665 : Chain :=
  ⟨⟨9336691666, 9663676416⟩, 30, [], 30⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9336691666 9663676416 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 8104785 (mod 8388608): B = 9336712402 (mod 9663676416), clock 30, endpoint 1122937130 + 1162261467 z. -/
def route666 : Chain :=
  ⟨⟨9336712402, 9663676416⟩, 30, [], 30⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9336712402 9663676416 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 8106150 (mod 8388608): B = 9338284882 (mod 9663676416), clock 30, endpoint 1123126256 + 1162261467 z. -/
def route667 : Chain :=
  ⟨⟨9338284882, 9663676416⟩, 30, [], 30⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9338284882 9663676416 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 8106186 (mod 8388608): B = 9338326354 (mod 9663676416), clock 30, endpoint 1123131242 + 1162261467 z. -/
def route668 : Chain :=
  ⟨⟨9338326354, 9663676416⟩, 30, [], 30⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9338326354 9663676416 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 8106550 (mod 8388608): B = 9338745682 (mod 9663676416), clock 30, endpoint 1123181675 + 1162261467 z. -/
def route669 : Chain :=
  ⟨⟨9338745682, 9663676416⟩, 30, [], 30⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9338745682 9663676416 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 8106834 (mod 8388608): B = 9339072850 (mod 9663676416), clock 30, endpoint 1123221026 + 1162261467 z. -/
def route670 : Chain :=
  ⟨⟨9339072850, 9663676416⟩, 30, [], 30⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9339072850 9663676416 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 8106966 (mod 8388608): B = 9339224914 (mod 9663676416), clock 30, endpoint 3369717938 + 3486784401 z. -/
def route671 : Chain :=
  ⟨⟨9339224914, 9663676416⟩, 30, [], 30⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9339224914 9663676416 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 8107055 (mod 8388608): B = 9339327442 (mod 9663676416), clock 30, endpoint 10109264798 + 10460353203 z. -/
def route672 : Chain :=
  ⟨⟨9339327442, 9663676416⟩, 30, [], 30⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9339327442 9663676416 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 8108038 (mod 8388608): B = 9340459858 (mod 9663676416), clock 30, endpoint 374462615 + 387420489 z. -/
def route673 : Chain :=
  ⟨⟨9340459858, 9663676416⟩, 30, [], 30⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9340459858 9663676416 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 8108387 (mod 8388608): B = 9340861906 (mod 9663676416), clock 30, endpoint 374478734 + 387420489 z. -/
def route674 : Chain :=
  ⟨⟨9340861906, 9663676416⟩, 30, [], 30⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9340861906 9663676416 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 8108670 (mod 8388608): B = 9341187922 (mod 9663676416), clock 30, endpoint 3370426220 + 3486784401 z. -/
def route675 : Chain :=
  ⟨⟨9341187922, 9663676416⟩, 30, [], 30⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9341187922 9663676416 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 8108717 (mod 8388608): B = 9341242066 (mod 9663676416), clock 30, endpoint 124831325 + 129140163 z. -/
def route676 : Chain :=
  ⟨⟨9341242066, 9663676416⟩, 30, [], 30⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9341242066 9663676416 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 8109071 (mod 8388608): B = 9341649874 (mod 9663676416), clock 30, endpoint 374510324 + 387420489 z. -/
def route677 : Chain :=
  ⟨⟨9341649874, 9663676416⟩, 30, [], 30⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9341649874 9663676416 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 8109249 (mod 8388608): B = 9341854930 (mod 9663676416), clock 30, endpoint 124839515 + 129140163 z. -/
def route678 : Chain :=
  ⟨⟨9341854930, 9663676416⟩, 30, [], 30⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9341854930 9663676416 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 8109539 (mod 8388608): B = 9342189010 (mod 9663676416), clock 30, endpoint 41614661 + 43046721 z. -/
def route679 : Chain :=
  ⟨⟨9342189010, 9663676416⟩, 30, [], 30⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9342189010 9663676416 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 8110057 (mod 8388608): B = 9342785746 (mod 9663676416), clock 30, endpoint 1123667579 + 1162261467 z. -/
def route680 : Chain :=
  ⟨⟨9342785746, 9663676416⟩, 30, [], 30⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9342785746 9663676416 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 8110311 (mod 8388608): B = 9343078354 (mod 9663676416), clock 30, endpoint 374567591 + 387420489 z. -/
def route681 : Chain :=
  ⟨⟨9343078354, 9663676416⟩, 30, [], 30⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9343078354 9663676416 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 8110399 (mod 8388608): B = 9343179730 (mod 9663676416), clock 30, endpoint 1123714964 + 1162261467 z. -/
def route682 : Chain :=
  ⟨⟨9343179730, 9663676416⟩, 30, [], 30⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9343179730 9663676416 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 8110422 (mod 8388608): B = 9343206226 (mod 9663676416), clock 30, endpoint 1123718150 + 1162261467 z. -/
def route683 : Chain :=
  ⟨⟨9343206226, 9663676416⟩, 30, [], 30⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9343206226 9663676416 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 8110823 (mod 8388608): B = 9343668178 (mod 9663676416), clock 30, endpoint 41621249 + 43046721 z. -/
def route684 : Chain :=
  ⟨⟨9343668178, 9663676416⟩, 30, [], 30⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9343668178 9663676416 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 8110840 (mod 8388608): B = 9343687762 (mod 9663676416), clock 30, endpoint 1123776065 + 1162261467 z. -/
def route685 : Chain :=
  ⟨⟨9343687762, 9663676416⟩, 30, [], 30⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9343687762 9663676416 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 8110889 (mod 8388608): B = 9343744210 (mod 9663676416), clock 30, endpoint 374594285 + 387420489 z. -/
def route686 : Chain :=
  ⟨⟨9343744210, 9663676416⟩, 30, [], 30⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9343744210 9663676416 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 8111220 (mod 8388608): B = 9344125522 (mod 9663676416), clock 30, endpoint 1123828715 + 1162261467 z. -/
def route687 : Chain :=
  ⟨⟨9344125522, 9663676416⟩, 30, [], 30⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9344125522 9663676416 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 8111258 (mod 8388608): B = 9344169298 (mod 9663676416), clock 30, endpoint 1123833980 + 1162261467 z. -/
def route688 : Chain :=
  ⟨⟨9344169298, 9663676416⟩, 30, [], 30⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9344169298 9663676416 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 8111715 (mod 8388608): B = 9344695762 (mod 9663676416), clock 30, endpoint 374632433 + 387420489 z. -/
def route689 : Chain :=
  ⟨⟨9344695762, 9663676416⟩, 30, [], 30⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9344695762 9663676416 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 8111763 (mod 8388608): B = 9344751058 (mod 9663676416), clock 30, endpoint 374634650 + 387420489 z. -/
def route690 : Chain :=
  ⟨⟨9344751058, 9663676416⟩, 30, [], 30⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9344751058 9663676416 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 8112149 (mod 8388608): B = 9345195730 (mod 9663676416), clock 30, endpoint 374652479 + 387420489 z. -/
def route691 : Chain :=
  ⟨⟨9345195730, 9663676416⟩, 30, [], 30⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9345195730 9663676416 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 8112295 (mod 8388608): B = 9345363922 (mod 9663676416), clock 30, endpoint 374659220 + 387420489 z. -/
def route692 : Chain :=
  ⟨⟨9345363922, 9663676416⟩, 30, [], 30⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9345363922 9663676416 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 8113349 (mod 8388608): B = 9346578130 (mod 9663676416), clock 30, endpoint 374707898 + 387420489 z. -/
def route693 : Chain :=
  ⟨⟨9346578130, 9663676416⟩, 30, [], 30⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9346578130 9663676416 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 8114037 (mod 8388608): B = 9347370706 (mod 9663676416), clock 30, endpoint 124913225 + 129140163 z. -/
def route694 : Chain :=
  ⟨⟨9347370706, 9663676416⟩, 30, [], 30⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9347370706 9663676416 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 8114579 (mod 8388608): B = 9347995090 (mod 9663676416), clock 30, endpoint 1124294114 + 1162261467 z. -/
def route695 : Chain :=
  ⟨⟨9347995090, 9663676416⟩, 30, [], 30⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9347995090 9663676416 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 8114891 (mod 8388608): B = 9348354514 (mod 9663676416), clock 30, endpoint 1124337341 + 1162261467 z. -/
def route696 : Chain :=
  ⟨⟨9348354514, 9663676416⟩, 30, [], 30⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9348354514 9663676416 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 8115003 (mod 8388608): B = 9348483538 (mod 9663676416), clock 30, endpoint 13880900 + 14348907 z. -/
def route697 : Chain :=
  ⟨⟨9348483538, 9663676416⟩, 30, [], 30⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9348483538 9663676416 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 8115206 (mod 8388608): B = 9348717394 (mod 9663676416), clock 30, endpoint 3373142960 + 3486784401 z. -/
def route698 : Chain :=
  ⟨⟨9348717394, 9663676416⟩, 30, [], 30⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9348717394 9663676416 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 8115327 (mod 8388608): B = 9348856786 (mod 9663676416), clock 30, endpoint 374799251 + 387420489 z. -/
def route699 : Chain :=
  ⟨⟨9348856786, 9663676416⟩, 30, [], 30⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9348856786 9663676416 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 8116424 (mod 8388608): B = 9350120530 (mod 9663676416), clock 30, endpoint 1124549741 + 1162261467 z. -/
def route700 : Chain :=
  ⟨⟨9350120530, 9663676416⟩, 30, [], 30⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9350120530 9663676416 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 8116894 (mod 8388608): B = 9350661970 (mod 9663676416), clock 30, endpoint 3373844582 + 3486784401 z. -/
def route701 : Chain :=
  ⟨⟨9350661970, 9663676416⟩, 30, [], 30⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9350661970 9663676416 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 8117166 (mod 8388608): B = 9350975314 (mod 9663676416), clock 30, endpoint 3373957640 + 3486784401 z. -/
def route702 : Chain :=
  ⟨⟨9350975314, 9663676416⟩, 30, [], 30⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9350975314 9663676416 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 8117282 (mod 8388608): B = 9351108946 (mod 9663676416), clock 30, endpoint 1124668619 + 1162261467 z. -/
def route703 : Chain :=
  ⟨⟨9351108946, 9663676416⟩, 30, [], 30⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9351108946 9663676416 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 8117298 (mod 8388608): B = 9351127378 (mod 9663676416), clock 30, endpoint 1124670836 + 1162261467 z. -/
def route704 : Chain :=
  ⟨⟨9351127378, 9663676416⟩, 30, [], 30⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9351127378 9663676416 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 8117593 (mod 8388608): B = 9351467218 (mod 9663676416), clock 30, endpoint 3374135129 + 3486784401 z. -/
def route705 : Chain :=
  ⟨⟨9351467218, 9663676416⟩, 30, [], 30⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9351467218 9663676416 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 8117714 (mod 8388608): B = 9351606610 (mod 9663676416), clock 30, endpoint 374909492 + 387420489 z. -/
def route706 : Chain :=
  ⟨⟨9351606610, 9663676416⟩, 30, [], 30⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9351606610 9663676416 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 8118102 (mod 8388608): B = 9352053586 (mod 9663676416), clock 30, endpoint 374927411 + 387420489 z. -/
def route707 : Chain :=
  ⟨⟨9352053586, 9663676416⟩, 30, [], 30⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9352053586 9663676416 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 8118178 (mod 8388608): B = 9352141138 (mod 9663676416), clock 30, endpoint 374930921 + 387420489 z. -/
def route708 : Chain :=
  ⟨⟨9352141138, 9663676416⟩, 30, [], 30⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9352141138 9663676416 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 8118507 (mod 8388608): B = 9352520146 (mod 9663676416), clock 30, endpoint 124982039 + 129140163 z. -/
def route709 : Chain :=
  ⟨⟨9352520146, 9663676416⟩, 30, [], 30⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9352520146 9663676416 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 8118570 (mod 8388608): B = 9352592722 (mod 9663676416), clock 30, endpoint 10123623668 + 10460353203 z. -/
def route710 : Chain :=
  ⟨⟨9352592722, 9663676416⟩, 30, [], 30⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9352592722 9663676416 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 8118710 (mod 8388608): B = 9352754002 (mod 9663676416), clock 30, endpoint 374955491 + 387420489 z. -/
def route711 : Chain :=
  ⟨⟨9352754002, 9663676416⟩, 30, [], 30⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9352754002 9663676416 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 8118714 (mod 8388608): B = 9352758610 (mod 9663676416), clock 30, endpoint 3374601077 + 3486784401 z. -/
def route712 : Chain :=
  ⟨⟨9352758610, 9663676416⟩, 30, [], 30⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9352758610 9663676416 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 8119024 (mod 8388608): B = 9353115730 (mod 9663676416), clock 30, endpoint 41663333 + 43046721 z. -/
def route713 : Chain :=
  ⟨⟨9353115730, 9663676416⟩, 30, [], 30⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9353115730 9663676416 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 8119167 (mod 8388608): B = 9353280466 (mod 9663676416), clock 30, endpoint 124992200 + 129140163 z. -/
def route714 : Chain :=
  ⟨⟨9353280466, 9663676416⟩, 30, [], 30⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9353280466 9663676416 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 8119523 (mod 8388608): B = 9353690578 (mod 9663676416), clock 30, endpoint 124997681 + 129140163 z. -/
def route715 : Chain :=
  ⟨⟨9353690578, 9663676416⟩, 30, [], 30⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9353690578 9663676416 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 8119763 (mod 8388608): B = 9353967058 (mod 9663676416), clock 30, endpoint 1125012368 + 1162261467 z. -/
def route716 : Chain :=
  ⟨⟨9353967058, 9663676416⟩, 30, [], 30⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9353967058 9663676416 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 8119767 (mod 8388608): B = 9353971666 (mod 9663676416), clock 30, endpoint 3375038765 + 3486784401 z. -/
def route717 : Chain :=
  ⟨⟨9353971666, 9663676416⟩, 30, [], 30⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9353971666 9663676416 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 8120115 (mod 8388608): B = 9354372562 (mod 9663676416), clock 30, endpoint 3375183413 + 3486784401 z. -/
def route718 : Chain :=
  ⟨⟨9354372562, 9663676416⟩, 30, [], 30⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9354372562 9663676416 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 8120184 (mod 8388608): B = 9354452050 (mod 9663676416), clock 30, endpoint 375023567 + 387420489 z. -/
def route719 : Chain :=
  ⟨⟨9354452050, 9663676416⟩, 30, [], 30⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9354452050 9663676416 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 8120215 (mod 8388608): B = 9354487762 (mod 9663676416), clock 30, endpoint 3375224984 + 3486784401 z. -/
def route720 : Chain :=
  ⟨⟨9354487762, 9663676416⟩, 30, [], 30⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9354487762 9663676416 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 8120447 (mod 8388608): B = 9354755026 (mod 9663676416), clock 30, endpoint 1125107138 + 1162261467 z. -/
def route721 : Chain :=
  ⟨⟨9354755026, 9663676416⟩, 30, [], 30⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9354755026 9663676416 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 8120559 (mod 8388608): B = 9354884050 (mod 9663676416), clock 30, endpoint 125013629 + 129140163 z. -/
def route722 : Chain :=
  ⟨⟨9354884050, 9663676416⟩, 30, [], 30⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9354884050 9663676416 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 8120751 (mod 8388608): B = 9355105234 (mod 9663676416), clock 30, endpoint 1125149258 + 1162261467 z. -/
def route723 : Chain :=
  ⟨⟨9355105234, 9663676416⟩, 30, [], 30⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9355105234 9663676416 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 8121818 (mod 8388608): B = 9356334418 (mod 9663676416), clock 30, endpoint 10127673830 + 10460353203 z. -/
def route724 : Chain :=
  ⟨⟨9356334418, 9663676416⟩, 30, [], 30⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9356334418 9663676416 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 8121823 (mod 8388608): B = 9356340178 (mod 9663676416), clock 30, endpoint 10127680067 + 10460353203 z. -/
def route725 : Chain :=
  ⟨⟨9356340178, 9663676416⟩, 30, [], 30⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9356340178 9663676416 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 8121982 (mod 8388608): B = 9356523346 (mod 9663676416), clock 30, endpoint 1125319817 + 1162261467 z. -/
def route726 : Chain :=
  ⟨⟨9356523346, 9663676416⟩, 30, [], 30⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9356523346 9663676416 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 8122056 (mod 8388608): B = 9356608594 (mod 9663676416), clock 30, endpoint 1125330068 + 1162261467 z. -/
def route727 : Chain :=
  ⟨⟨9356608594, 9663676416⟩, 30, [], 30⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9356608594 9663676416 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 8122298 (mod 8388608): B = 9356887378 (mod 9663676416), clock 30, endpoint 3376090793 + 3486784401 z. -/
def route728 : Chain :=
  ⟨⟨9356887378, 9663676416⟩, 30, [], 30⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9356887378 9663676416 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 8122360 (mod 8388608): B = 9356958802 (mod 9663676416), clock 30, endpoint 1125372188 + 1162261467 z. -/
def route729 : Chain :=
  ⟨⟨9356958802, 9663676416⟩, 30, [], 30⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9356958802 9663676416 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 8122382 (mod 8388608): B = 9356984146 (mod 9663676416), clock 30, endpoint 1125375236 + 1162261467 z. -/
def route730 : Chain :=
  ⟨⟨9356984146, 9663676416⟩, 30, [], 30⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9356984146 9663676416 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 8122751 (mod 8388608): B = 9357409234 (mod 9663676416), clock 30, endpoint 375142124 + 387420489 z. -/
def route731 : Chain :=
  ⟨⟨9357409234, 9663676416⟩, 30, [], 30⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9357409234 9663676416 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 8123027 (mod 8388608): B = 9357727186 (mod 9663676416), clock 30, endpoint 375154868 + 387420489 z. -/
def route732 : Chain :=
  ⟨⟨9357727186, 9663676416⟩, 30, [], 30⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9357727186 9663676416 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 8123162 (mod 8388608): B = 9357882706 (mod 9663676416), clock 30, endpoint 3376449920 + 3486784401 z. -/
def route733 : Chain :=
  ⟨⟨9357882706, 9663676416⟩, 30, [], 30⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9357882706 9663676416 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 8123592 (mod 8388608): B = 9358378066 (mod 9663676416), clock 30, endpoint 125060321 + 129140163 z. -/
def route734 : Chain :=
  ⟨⟨9358378066, 9663676416⟩, 30, [], 30⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9358378066 9663676416 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 8123894 (mod 8388608): B = 9358725970 (mod 9663676416), clock 30, endpoint 3376754183 + 3486784401 z. -/
def route735 : Chain :=
  ⟨⟨9358725970, 9663676416⟩, 30, [], 30⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9358725970 9663676416 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 8124212 (mod 8388608): B = 9359092306 (mod 9663676416), clock 30, endpoint 375209597 + 387420489 z. -/
def route736 : Chain :=
  ⟨⟨9359092306, 9663676416⟩, 30, [], 30⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9359092306 9663676416 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 8124395 (mod 8388608): B = 9359303122 (mod 9663676416), clock 30, endpoint 375218048 + 387420489 z. -/
def route737 : Chain :=
  ⟨⟨9359303122, 9663676416⟩, 30, [], 30⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9359303122 9663676416 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 8124654 (mod 8388608): B = 9359601490 (mod 9663676416), clock 30, endpoint 3377070083 + 3486784401 z. -/
def route738 : Chain :=
  ⟨⟨9359601490, 9663676416⟩, 30, [], 30⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9359601490 9663676416 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 8125193 (mod 8388608): B = 9360222418 (mod 9663676416), clock 30, endpoint 375254903 + 387420489 z. -/
def route739 : Chain :=
  ⟨⟨9360222418, 9663676416⟩, 30, [], 30⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9360222418 9663676416 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 8125395 (mod 8388608): B = 9360455122 (mod 9663676416), clock 30, endpoint 10132134257 + 10460353203 z. -/
def route740 : Chain :=
  ⟨⟨9360455122, 9663676416⟩, 30, [], 30⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9360455122 9663676416 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 8126021 (mod 8388608): B = 9361176274 (mod 9663676416), clock 30, endpoint 125097716 + 129140163 z. -/
def route741 : Chain :=
  ⟨⟨9361176274, 9663676416⟩, 30, [], 30⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9361176274 9663676416 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 8126264 (mod 8388608): B = 9361456210 (mod 9663676416), clock 30, endpoint 375304367 + 387420489 z. -/
def route742 : Chain :=
  ⟨⟨9361456210, 9663676416⟩, 30, [], 30⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9361456210 9663676416 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 8126303 (mod 8388608): B = 9361501138 (mod 9663676416), clock 30, endpoint 375306167 + 387420489 z. -/
def route743 : Chain :=
  ⟨⟨9361501138, 9663676416⟩, 30, [], 30⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9361501138 9663676416 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 8126379 (mod 8388608): B = 9361588690 (mod 9663676416), clock 30, endpoint 375309677 + 387420489 z. -/
def route744 : Chain :=
  ⟨⟨9361588690, 9663676416⟩, 30, [], 30⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9361588690 9663676416 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 8126520 (mod 8388608): B = 9361751122 (mod 9663676416), clock 30, endpoint 1125948566 + 1162261467 z. -/
def route745 : Chain :=
  ⟨⟨9361751122, 9663676416⟩, 30, [], 30⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9361751122 9663676416 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 8126791 (mod 8388608): B = 9362063314 (mod 9663676416), clock 30, endpoint 125109569 + 129140163 z. -/
def route746 : Chain :=
  ⟨⟨9362063314, 9663676416⟩, 30, [], 30⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9362063314 9663676416 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 8126801 (mod 8388608): B = 9362074834 (mod 9663676416), clock 30, endpoint 1125987500 + 1162261467 z. -/
def route747 : Chain :=
  ⟨⟨9362074834, 9663676416⟩, 30, [], 30⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9362074834 9663676416 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 8127339 (mod 8388608): B = 9362694610 (mod 9663676416), clock 30, endpoint 41706002 + 43046721 z. -/
def route748 : Chain :=
  ⟨⟨9362694610, 9663676416⟩, 30, [], 30⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9362694610 9663676416 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 8127397 (mod 8388608): B = 9362761426 (mod 9663676416), clock 30, endpoint 375356693 + 387420489 z. -/
def route749 : Chain :=
  ⟨⟨9362761426, 9663676416⟩, 30, [], 30⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9362761426 9663676416 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 8127474 (mod 8388608): B = 9362850130 (mod 9663676416), clock 30, endpoint 3378242234 + 3486784401 z. -/
def route750 : Chain :=
  ⟨⟨9362850130, 9663676416⟩, 30, [], 30⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9362850130 9663676416 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 8127520 (mod 8388608): B = 9362903122 (mod 9663676416), clock 30, endpoint 1126087118 + 1162261467 z. -/
def route751 : Chain :=
  ⟨⟨9362903122, 9663676416⟩, 30, [], 30⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9362903122 9663676416 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 8127698 (mod 8388608): B = 9363108178 (mod 9663676416), clock 30, endpoint 1126111781 + 1162261467 z. -/
def route752 : Chain :=
  ⟨⟨9363108178, 9663676416⟩, 30, [], 30⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9363108178 9663676416 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 8127815 (mod 8388608): B = 9363242962 (mod 9663676416), clock 30, endpoint 375375998 + 387420489 z. -/
def route753 : Chain :=
  ⟨⟨9363242962, 9663676416⟩, 30, [], 30⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9363242962 9663676416 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 8127827 (mod 8388608): B = 9363256786 (mod 9663676416), clock 30, endpoint 1126129655 + 1162261467 z. -/
def route754 : Chain :=
  ⟨⟨9363256786, 9663676416⟩, 30, [], 30⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9363256786 9663676416 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 8127941 (mod 8388608): B = 9363388114 (mod 9663676416), clock 30, endpoint 1126145450 + 1162261467 z. -/
def route755 : Chain :=
  ⟨⟨9363388114, 9663676416⟩, 30, [], 30⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9363388114 9663676416 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 8128258 (mod 8388608): B = 9363753298 (mod 9663676416), clock 30, endpoint 1126189370 + 1162261467 z. -/
def route756 : Chain :=
  ⟨⟨9363753298, 9663676416⟩, 30, [], 30⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9363753298 9663676416 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 8129007 (mod 8388608): B = 9364616146 (mod 9663676416), clock 30, endpoint 375431051 + 387420489 z. -/
def route757 : Chain :=
  ⟨⟨9364616146, 9663676416⟩, 30, [], 30⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9364616146 9663676416 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 8129062 (mod 8388608): B = 9364679506 (mod 9663676416), clock 30, endpoint 375433589 + 387420489 z. -/
def route758 : Chain :=
  ⟨⟨9364679506, 9663676416⟩, 30, [], 30⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9364679506 9663676416 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 8129454 (mod 8388608): B = 9365131090 (mod 9663676416), clock 30, endpoint 10137195704 + 10460353203 z. -/
def route759 : Chain :=
  ⟨⟨9365131090, 9663676416⟩, 30, [], 30⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9365131090 9663676416 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 8129746 (mod 8388608): B = 9365467474 (mod 9663676416), clock 30, endpoint 375465179 + 387420489 z. -/
def route760 : Chain :=
  ⟨⟨9365467474, 9663676416⟩, 30, [], 30⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9365467474 9663676416 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 8129834 (mod 8388608): B = 9365568850 (mod 9663676416), clock 30, endpoint 10137669554 + 10460353203 z. -/
def route761 : Chain :=
  ⟨⟨9365568850, 9663676416⟩, 30, [], 30⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9365568850 9663676416 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 8129871 (mod 8388608): B = 9365611474 (mod 9663676416), clock 30, endpoint 1126412855 + 1162261467 z. -/
def route762 : Chain :=
  ⟨⟨9365611474, 9663676416⟩, 30, [], 30⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9365611474 9663676416 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 8130014 (mod 8388608): B = 9365776210 (mod 9663676416), clock 30, endpoint 125159186 + 129140163 z. -/
def route763 : Chain :=
  ⟨⟨9365776210, 9663676416⟩, 30, [], 30⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9365776210 9663676416 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 8130143 (mod 8388608): B = 9365924818 (mod 9663676416), clock 30, endpoint 1126450541 + 1162261467 z. -/
def route764 : Chain :=
  ⟨⟨9365924818, 9663676416⟩, 30, [], 30⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9365924818 9663676416 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 8130211 (mod 8388608): B = 9366003154 (mod 9663676416), clock 30, endpoint 125162219 + 129140163 z. -/
def route765 : Chain :=
  ⟨⟨9366003154, 9663676416⟩, 30, [], 30⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9366003154 9663676416 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 8130290 (mod 8388608): B = 9366094162 (mod 9663676416), clock 30, endpoint 10138238174 + 10460353203 z. -/
def route766 : Chain :=
  ⟨⟨9366094162, 9663676416⟩, 30, [], 30⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9366094162 9663676416 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 8130475 (mod 8388608): B = 9366307282 (mod 9663676416), clock 30, endpoint 375498848 + 387420489 z. -/
def route767 : Chain :=
  ⟨⟨9366307282, 9663676416⟩, 30, [], 30⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9366307282 9663676416 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 8130675 (mod 8388608): B = 9366537682 (mod 9663676416), clock 30, endpoint 1126524251 + 1162261467 z. -/
def route768 : Chain :=
  ⟨⟨9366537682, 9663676416⟩, 30, [], 30⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9366537682 9663676416 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 8130931 (mod 8388608): B = 9366832594 (mod 9663676416), clock 30, endpoint 375519908 + 387420489 z. -/
def route769 : Chain :=
  ⟨⟨9366832594, 9663676416⟩, 30, [], 30⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9366832594 9663676416 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 8130995 (mod 8388608): B = 9366906322 (mod 9663676416), clock 30, endpoint 125174288 + 129140163 z. -/
def route770 : Chain :=
  ⟨⟨9366906322, 9663676416⟩, 30, [], 30⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9366906322 9663676416 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 8131335 (mod 8388608): B = 9367298002 (mod 9663676416), clock 30, endpoint 3379847087 + 3486784401 z. -/
def route771 : Chain :=
  ⟨⟨9367298002, 9663676416⟩, 30, [], 30⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9367298002 9663676416 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 8131798 (mod 8388608): B = 9367831378 (mod 9663676416), clock 30, endpoint 375559949 + 387420489 z. -/
def route772 : Chain :=
  ⟨⟨9367831378, 9663676416⟩, 30, [], 30⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9367831378 9663676416 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 8132024 (mod 8388608): B = 9368091730 (mod 9663676416), clock 30, endpoint 3380133473 + 3486784401 z. -/
def route773 : Chain :=
  ⟨⟨9368091730, 9663676416⟩, 30, [], 30⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9368091730 9663676416 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 8132299 (mod 8388608): B = 9368408530 (mod 9663676416), clock 30, endpoint 1126749260 + 1162261467 z. -/
def route774 : Chain :=
  ⟨⟨9368408530, 9663676416⟩, 30, [], 30⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9368408530 9663676416 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 8132498 (mod 8388608): B = 9368637778 (mod 9663676416), clock 30, endpoint 3380330495 + 3486784401 z. -/
def route775 : Chain :=
  ⟨⟨9368637778, 9663676416⟩, 30, [], 30⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9368637778 9663676416 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 8132515 (mod 8388608): B = 9368657362 (mod 9663676416), clock 30, endpoint 125197688 + 129140163 z. -/
def route776 : Chain :=
  ⟨⟨9368657362, 9663676416⟩, 30, [], 30⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9368657362 9663676416 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 8132527 (mod 8388608): B = 9368671186 (mod 9663676416), clock 30, endpoint 375593618 + 387420489 z. -/
def route777 : Chain :=
  ⟨⟨9368671186, 9663676416⟩, 30, [], 30⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9368671186 9663676416 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 8132962 (mod 8388608): B = 9369172306 (mod 9663676416), clock 30, endpoint 1126841120 + 1162261467 z. -/
def route778 : Chain :=
  ⟨⟨9369172306, 9663676416⟩, 30, [], 30⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9369172306 9663676416 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 8133061 (mod 8388608): B = 9369286354 (mod 9663676416), clock 30, endpoint 125206094 + 129140163 z. -/
def route779 : Chain :=
  ⟨⟨9369286354, 9663676416⟩, 30, [], 30⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9369286354 9663676416 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 8133098 (mod 8388608): B = 9369328978 (mod 9663676416), clock 30, endpoint 375619988 + 387420489 z. -/
def route780 : Chain :=
  ⟨⟨9369328978, 9663676416⟩, 30, [], 30⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9369328978 9663676416 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 8133280 (mod 8388608): B = 9369538642 (mod 9663676416), clock 30, endpoint 375628394 + 387420489 z. -/
def route781 : Chain :=
  ⟨⟨9369538642, 9663676416⟩, 30, [], 30⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9369538642 9663676416 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 8133295 (mod 8388608): B = 9369555922 (mod 9663676416), clock 30, endpoint 41736566 + 43046721 z. -/
def route782 : Chain :=
  ⟨⟨9369555922, 9663676416⟩, 30, [], 30⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9369555922 9663676416 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 8133558 (mod 8388608): B = 9369858898 (mod 9663676416), clock 30, endpoint 1126923698 + 1162261467 z. -/
def route783 : Chain :=
  ⟨⟨9369858898, 9663676416⟩, 30, [], 30⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9369858898 9663676416 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 8133684 (mod 8388608): B = 9370004050 (mod 9663676416), clock 30, endpoint 1126941155 + 1162261467 z. -/
def route784 : Chain :=
  ⟨⟨9370004050, 9663676416⟩, 30, [], 30⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9370004050 9663676416 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 8133830 (mod 8388608): B = 9370172242 (mod 9663676416), clock 30, endpoint 41739311 + 43046721 z. -/
def route785 : Chain :=
  ⟨⟨9370172242, 9663676416⟩, 30, [], 30⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9370172242 9663676416 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 8133945 (mod 8388608): B = 9370304722 (mod 9663676416), clock 30, endpoint 1126977320 + 1162261467 z. -/
def route786 : Chain :=
  ⟨⟨9370304722, 9663676416⟩, 30, [], 30⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9370304722 9663676416 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 8133979 (mod 8388608): B = 9370343890 (mod 9663676416), clock 30, endpoint 41740076 + 43046721 z. -/
def route787 : Chain :=
  ⟨⟨9370343890, 9663676416⟩, 30, [], 30⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9370343890 9663676416 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 8134722 (mod 8388608): B = 9371199826 (mod 9663676416), clock 30, endpoint 375694991 + 387420489 z. -/
def route788 : Chain :=
  ⟨⟨9371199826, 9663676416⟩, 30, [], 30⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9371199826 9663676416 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 8134770 (mod 8388608): B = 9371255122 (mod 9663676416), clock 30, endpoint 375697208 + 387420489 z. -/
def route789 : Chain :=
  ⟨⟨9371255122, 9663676416⟩, 30, [], 30⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9371255122 9663676416 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 8135025 (mod 8388608): B = 9371548882 (mod 9663676416), clock 30, endpoint 1127126954 + 1162261467 z. -/
def route790 : Chain :=
  ⟨⟨9371548882, 9663676416⟩, 30, [], 30⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9371548882 9663676416 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 8135519 (mod 8388608): B = 9372117970 (mod 9663676416), clock 30, endpoint 1127195399 + 1162261467 z. -/
def route791 : Chain :=
  ⟨⟨9372117970, 9663676416⟩, 30, [], 30⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9372117970 9663676416 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 8135595 (mod 8388608): B = 9372205522 (mod 9663676416), clock 30, endpoint 1127205929 + 1162261467 z. -/
def route792 : Chain :=
  ⟨⟨9372205522, 9663676416⟩, 30, [], 30⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9372205522 9663676416 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 8136024 (mod 8388608): B = 9372699730 (mod 9663676416), clock 30, endpoint 375755123 + 387420489 z. -/
def route793 : Chain :=
  ⟨⟨9372699730, 9663676416⟩, 30, [], 30⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9372699730 9663676416 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 8136047 (mod 8388608): B = 9372726226 (mod 9663676416), clock 30, endpoint 3381805667 + 3486784401 z. -/
def route794 : Chain :=
  ⟨⟨9372726226, 9663676416⟩, 30, [], 30⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9372726226 9663676416 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 8136498 (mod 8388608): B = 9373245778 (mod 9663676416), clock 30, endpoint 125259005 + 129140163 z. -/
def route795 : Chain :=
  ⟨⟨9373245778, 9663676416⟩, 30, [], 30⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9373245778 9663676416 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 8136692 (mod 8388608): B = 9373469266 (mod 9663676416), clock 30, endpoint 1127357921 + 1162261467 z. -/
def route796 : Chain :=
  ⟨⟨9373469266, 9663676416⟩, 30, [], 30⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9373469266 9663676416 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 8138125 (mod 8388608): B = 9375120082 (mod 9663676416), clock 30, endpoint 41761352 + 43046721 z. -/
def route797 : Chain :=
  ⟨⟨9375120082, 9663676416⟩, 30, [], 30⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9375120082 9663676416 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 8138175 (mod 8388608): B = 9375177682 (mod 9663676416), clock 30, endpoint 375854465 + 387420489 z. -/
def route798 : Chain :=
  ⟨⟨9375177682, 9663676416⟩, 30, [], 30⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9375177682 9663676416 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 8138270 (mod 8388608): B = 9375287122 (mod 9663676416), clock 30, endpoint 1127576558 + 1162261467 z. -/
def route799 : Chain :=
  ⟨⟨9375287122, 9663676416⟩, 30, [], 30⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9375287122 9663676416 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 8138344 (mod 8388608): B = 9375372370 (mod 9663676416), clock 30, endpoint 1127586809 + 1162261467 z. -/
def route800 : Chain :=
  ⟨⟨9375372370, 9663676416⟩, 30, [], 30⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9375372370 9663676416 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 8138738 (mod 8388608): B = 9375826258 (mod 9663676416), clock 30, endpoint 3382924196 + 3486784401 z. -/
def route801 : Chain :=
  ⟨⟨9375826258, 9663676416⟩, 30, [], 30⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9375826258 9663676416 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 8139152 (mod 8388608): B = 9376303186 (mod 9663676416), clock 30, endpoint 1127698760 + 1162261467 z. -/
def route802 : Chain :=
  ⟨⟨9376303186, 9663676416⟩, 30, [], 30⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9376303186 9663676416 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 8140216 (mod 8388608): B = 9377528914 (mod 9663676416), clock 30, endpoint 3383538536 + 3486784401 z. -/
def route803 : Chain :=
  ⟨⟨9377528914, 9663676416⟩, 30, [], 30⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9377528914 9663676416 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 8141063 (mod 8388608): B = 9378504658 (mod 9663676416), clock 30, endpoint 375987845 + 387420489 z. -/
def route804 : Chain :=
  ⟨⟨9378504658, 9663676416⟩, 30, [], 30⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9378504658 9663676416 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 8141299 (mod 8388608): B = 9378776530 (mod 9663676416), clock 30, endpoint 375998744 + 387420489 z. -/
def route805 : Chain :=
  ⟨⟨9378776530, 9663676416⟩, 30, [], 30⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9378776530 9663676416 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 8141303 (mod 8388608): B = 9378781138 (mod 9663676416), clock 30, endpoint 1127996786 + 1162261467 z. -/
def route806 : Chain :=
  ⟨⟨9378781138, 9663676416⟩, 30, [], 30⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9378781138 9663676416 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 8141375 (mod 8388608): B = 9378864082 (mod 9663676416), clock 30, endpoint 376002254 + 387420489 z. -/
def route807 : Chain :=
  ⟨⟨9378864082, 9663676416⟩, 30, [], 30⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9378864082 9663676416 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 8142291 (mod 8388608): B = 9379919314 (mod 9663676416), clock 30, endpoint 1128133676 + 1162261467 z. -/
def route808 : Chain :=
  ⟨⟨9379919314, 9663676416⟩, 30, [], 30⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9379919314 9663676416 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 8142374 (mod 8388608): B = 9380014930 (mod 9663676416), clock 30, endpoint 1128145178 + 1162261467 z. -/
def route809 : Chain :=
  ⟨⟨9380014930, 9663676416⟩, 30, [], 30⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9380014930 9663676416 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 8142466 (mod 8388608): B = 9380120914 (mod 9663676416), clock 30, endpoint 1128157922 + 1162261467 z. -/
def route810 : Chain :=
  ⟨⟨9380120914, 9663676416⟩, 30, [], 30⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9380120914 9663676416 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 8142846 (mod 8388608): B = 9380558674 (mod 9663676416), clock 30, endpoint 1128210572 + 1162261467 z. -/
def route811 : Chain :=
  ⟨⟨9380558674, 9663676416⟩, 30, [], 30⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9380558674 9663676416 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 8143150 (mod 8388608): B = 9380908882 (mod 9663676416), clock 30, endpoint 1128252692 + 1162261467 z. -/
def route812 : Chain :=
  ⟨⟨9380908882, 9663676416⟩, 30, [], 30⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9380908882 9663676416 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 8143237 (mod 8388608): B = 9381009106 (mod 9663676416), clock 30, endpoint 376088249 + 387420489 z. -/
def route813 : Chain :=
  ⟨⟨9381009106, 9663676416⟩, 30, [], 30⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9381009106 9663676416 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 8143306 (mod 8388608): B = 9381088594 (mod 9663676416), clock 30, endpoint 3384822917 + 3486784401 z. -/
def route814 : Chain :=
  ⟨⟨9381088594, 9663676416⟩, 30, [], 30⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9381088594 9663676416 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 8143406 (mod 8388608): B = 9381203794 (mod 9663676416), clock 30, endpoint 1128288161 + 1162261467 z. -/
def route815 : Chain :=
  ⟨⟨9381203794, 9663676416⟩, 30, [], 30⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9381203794 9663676416 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 8143731 (mod 8388608): B = 9381578194 (mod 9663676416), clock 30, endpoint 376111064 + 387420489 z. -/
def route816 : Chain :=
  ⟨⟨9381578194, 9663676416⟩, 30, [], 30⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9381578194 9663676416 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 8143813 (mod 8388608): B = 9381672658 (mod 9663676416), clock 30, endpoint 376114853 + 387420489 z. -/
def route817 : Chain :=
  ⟨⟨9381672658, 9663676416⟩, 30, [], 30⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9381672658 9663676416 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 8144035 (mod 8388608): B = 9381928402 (mod 9663676416), clock 30, endpoint 376125104 + 387420489 z. -/
def route818 : Chain :=
  ⟨⟨9381928402, 9663676416⟩, 30, [], 30⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9381928402 9663676416 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 8144197 (mod 8388608): B = 9382115026 (mod 9663676416), clock 30, endpoint 41792510 + 43046721 z. -/
def route819 : Chain :=
  ⟨⟨9382115026, 9663676416⟩, 30, [], 30⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9382115026 9663676416 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 8145217 (mod 8388608): B = 9383290066 (mod 9663676416), clock 30, endpoint 1128539081 + 1162261467 z. -/
def route820 : Chain :=
  ⟨⟨9383290066, 9663676416⟩, 30, [], 30⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9383290066 9663676416 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 8145958 (mod 8388608): B = 9384143698 (mod 9663676416), clock 30, endpoint 376213916 + 387420489 z. -/
def route821 : Chain :=
  ⟨⟨9384143698, 9663676416⟩, 30, [], 30⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9384143698 9663676416 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 8146067 (mod 8388608): B = 9384269266 (mod 9663676416), clock 30, endpoint 125406317 + 129140163 z. -/
def route822 : Chain :=
  ⟨⟨9384269266, 9663676416⟩, 30, [], 30⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9384269266 9663676416 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 8146325 (mod 8388608): B = 9384566482 (mod 9663676416), clock 30, endpoint 13934477 + 14348907 z. -/
def route823 : Chain :=
  ⟨⟨9384566482, 9663676416⟩, 30, [], 30⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9384566482 9663676416 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 8146371 (mod 8388608): B = 9384619474 (mod 9663676416), clock 30, endpoint 125410997 + 129140163 z. -/
def route824 : Chain :=
  ⟨⟨9384619474, 9663676416⟩, 30, [], 30⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9384619474 9663676416 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 8146523 (mod 8388608): B = 9384794578 (mod 9663676416), clock 30, endpoint 125413337 + 129140163 z. -/
def route825 : Chain :=
  ⟨⟨9384794578, 9663676416⟩, 30, [], 30⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9384794578 9663676416 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 8146527 (mod 8388608): B = 9384799186 (mod 9663676416), clock 30, endpoint 3386161748 + 3486784401 z. -/
def route826 : Chain :=
  ⟨⟨9384799186, 9663676416⟩, 30, [], 30⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9384799186 9663676416 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 8146571 (mod 8388608): B = 9384849874 (mod 9663676416), clock 30, endpoint 376242227 + 387420489 z. -/
def route827 : Chain :=
  ⟨⟨9384849874, 9663676416⟩, 30, [], 30⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9384849874 9663676416 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 8146585 (mod 8388608): B = 9384866002 (mod 9663676416), clock 30, endpoint 1128728621 + 1162261467 z. -/
def route828 : Chain :=
  ⟨⟨9384866002, 9663676416⟩, 30, [], 30⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9384866002 9663676416 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 8147059 (mod 8388608): B = 9385412050 (mod 9663676416), clock 30, endpoint 3386382878 + 3486784401 z. -/
def route829 : Chain :=
  ⟨⟨9385412050, 9663676416⟩, 30, [], 30⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9385412050 9663676416 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 8147333 (mod 8388608): B = 9385727698 (mod 9663676416), clock 30, endpoint 376277420 + 387420489 z. -/
def route830 : Chain :=
  ⟨⟨9385727698, 9663676416⟩, 30, [], 30⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9385727698 9663676416 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 8147397 (mod 8388608): B = 9385801426 (mod 9663676416), clock 30, endpoint 125426792 + 129140163 z. -/
def route831 : Chain :=
  ⟨⟨9385801426, 9663676416⟩, 30, [], 30⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9385801426 9663676416 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 8147511 (mod 8388608): B = 9385932754 (mod 9663676416), clock 30, endpoint 125428547 + 129140163 z. -/
def route832 : Chain :=
  ⟨⟨9385932754, 9663676416⟩, 30, [], 30⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9385932754 9663676416 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 8147889 (mod 8388608): B = 9386368210 (mod 9663676416), clock 30, endpoint 3386727875 + 3486784401 z. -/
def route833 : Chain :=
  ⟨⟨9386368210, 9663676416⟩, 30, [], 30⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9386368210 9663676416 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 8148005 (mod 8388608): B = 9386501842 (mod 9663676416), clock 30, endpoint 125436152 + 129140163 z. -/
def route834 : Chain :=
  ⟨⟨9386501842, 9663676416⟩, 30, [], 30⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9386501842 9663676416 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 8148195 (mod 8388608): B = 9386720722 (mod 9663676416), clock 30, endpoint 125439077 + 129140163 z. -/
def route835 : Chain :=
  ⟨⟨9386720722, 9663676416⟩, 30, [], 30⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9386720722 9663676416 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 8148359 (mod 8388608): B = 9386909650 (mod 9663676416), clock 30, endpoint 376324805 + 387420489 z. -/
def route836 : Chain :=
  ⟨⟨9386909650, 9663676416⟩, 30, [], 30⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9386909650 9663676416 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 8148915 (mod 8388608): B = 9387550162 (mod 9663676416), clock 30, endpoint 3387154340 + 3486784401 z. -/
def route837 : Chain :=
  ⟨⟨9387550162, 9663676416⟩, 30, [], 30⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9387550162 9663676416 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 8149010 (mod 8388608): B = 9387659602 (mod 9663676416), clock 30, endpoint 1129064609 + 1162261467 z. -/
def route838 : Chain :=
  ⟨⟨9387659602, 9663676416⟩, 30, [], 30⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9387659602 9663676416 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 8149038 (mod 8388608): B = 9387691858 (mod 9663676416), clock 30, endpoint 1129068488 + 1162261467 z. -/
def route839 : Chain :=
  ⟨⟨9387691858, 9663676416⟩, 30, [], 30⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9387691858 9663676416 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 8149112 (mod 8388608): B = 9387777106 (mod 9663676416), clock 30, endpoint 376359581 + 387420489 z. -/
def route840 : Chain :=
  ⟨⟨9387777106, 9663676416⟩, 30, [], 30⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9387777106 9663676416 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 8149842 (mod 8388608): B = 9388618066 (mod 9663676416), clock 30, endpoint 376393295 + 387420489 z. -/
def route841 : Chain :=
  ⟨⟨9388618066, 9663676416⟩, 30, [], 30⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9388618066 9663676416 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 8150146 (mod 8388608): B = 9388968274 (mod 9663676416), clock 30, endpoint 376407335 + 387420489 z. -/
def route842 : Chain :=
  ⟨⟨9388968274, 9663676416⟩, 30, [], 30⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9388968274 9663676416 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 8150222 (mod 8388608): B = 9389055826 (mod 9663676416), clock 30, endpoint 376410845 + 387420489 z. -/
def route843 : Chain :=
  ⟨⟨9389055826, 9663676416⟩, 30, [], 30⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9389055826 9663676416 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 8150264 (mod 8388608): B = 9389104210 (mod 9663676416), clock 30, endpoint 1129238354 + 1162261467 z. -/
def route844 : Chain :=
  ⟨⟨9389104210, 9663676416⟩, 30, [], 30⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9389104210 9663676416 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 8150366 (mod 8388608): B = 9389221714 (mod 9663676416), clock 30, endpoint 376417496 + 387420489 z. -/
def route845 : Chain :=
  ⟨⟨9389221714, 9663676416⟩, 30, [], 30⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9389221714 9663676416 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 8150374 (mod 8388608): B = 9389230930 (mod 9663676416), clock 30, endpoint 376417865 + 387420489 z. -/
def route846 : Chain :=
  ⟨⟨9389230930, 9663676416⟩, 30, [], 30⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9389230930 9663676416 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 8150503 (mod 8388608): B = 9389379538 (mod 9663676416), clock 30, endpoint 125474609 + 129140163 z. -/
def route847 : Chain :=
  ⟨⟨9389379538, 9663676416⟩, 30, [], 30⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9389379538 9663676416 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 8150855 (mod 8388608): B = 9389785042 (mod 9663676416), clock 30, endpoint 125480027 + 129140163 z. -/
def route848 : Chain :=
  ⟨⟨9389785042, 9663676416⟩, 30, [], 30⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9389785042 9663676416 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 8150867 (mod 8388608): B = 9389798866 (mod 9663676416), clock 30, endpoint 376440635 + 387420489 z. -/
def route849 : Chain :=
  ⟨⟨9389798866, 9663676416⟩, 30, [], 30⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9389798866 9663676416 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 8151738 (mod 8388608): B = 9390802258 (mod 9663676416), clock 30, endpoint 1129442579 + 1162261467 z. -/
def route850 : Chain :=
  ⟨⟨9390802258, 9663676416⟩, 30, [], 30⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9390802258 9663676416 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 8151829 (mod 8388608): B = 9390907090 (mod 9663676416), clock 30, endpoint 1129455191 + 1162261467 z. -/
def route851 : Chain :=
  ⟨⟨9390907090, 9663676416⟩, 30, [], 30⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9390907090 9663676416 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 8151959 (mod 8388608): B = 9391056850 (mod 9663676416), clock 30, endpoint 1129473200 + 1162261467 z. -/
def route852 : Chain :=
  ⟨⟨9391056850, 9663676416⟩, 30, [], 30⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9391056850 9663676416 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 8152031 (mod 8388608): B = 9391139794 (mod 9663676416), clock 30, endpoint 376494392 + 387420489 z. -/
def route853 : Chain :=
  ⟨⟨9391139794, 9663676416⟩, 30, [], 30⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9391139794 9663676416 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 8152182 (mod 8388608): B = 9391313746 (mod 9663676416), clock 30, endpoint 1129504097 + 1162261467 z. -/
def route854 : Chain :=
  ⟨⟨9391313746, 9663676416⟩, 30, [], 30⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9391313746 9663676416 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 8152415 (mod 8388608): B = 9391582162 (mod 9663676416), clock 30, endpoint 1129536380 + 1162261467 z. -/
def route855 : Chain :=
  ⟨⟨9391582162, 9663676416⟩, 30, [], 30⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9391582162 9663676416 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 8152434 (mod 8388608): B = 9391604050 (mod 9663676416), clock 30, endpoint 125504336 + 129140163 z. -/
def route856 : Chain :=
  ⟨⟨9391604050, 9663676416⟩, 30, [], 30⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9391604050 9663676416 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 8152680 (mod 8388608): B = 9391887442 (mod 9663676416), clock 30, endpoint 3388719287 + 3486784401 z. -/
def route857 : Chain :=
  ⟨⟨9391887442, 9663676416⟩, 30, [], 30⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9391887442 9663676416 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 8153682 (mod 8388608): B = 9393041746 (mod 9663676416), clock 30, endpoint 1129711925 + 1162261467 z. -/
def route858 : Chain :=
  ⟨⟨9393041746, 9663676416⟩, 30, [], 30⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9393041746 9663676416 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 8153773 (mod 8388608): B = 9393146578 (mod 9663676416), clock 30, endpoint 41841650 + 43046721 z. -/
def route859 : Chain :=
  ⟨⟨9393146578, 9663676416⟩, 30, [], 30⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9393146578 9663676416 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 8153774 (mod 8388608): B = 9393147730 (mod 9663676416), clock 30, endpoint 125524964 + 129140163 z. -/
def route860 : Chain :=
  ⟨⟨9393147730, 9663676416⟩, 30, [], 30⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9393147730 9663676416 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 8154062 (mod 8388608): B = 9393479506 (mod 9663676416), clock 30, endpoint 1129764575 + 1162261467 z. -/
def route861 : Chain :=
  ⟨⟨9393479506, 9663676416⟩, 30, [], 30⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9393479506 9663676416 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 8154176 (mod 8388608): B = 9393610834 (mod 9663676416), clock 30, endpoint 1129780370 + 1162261467 z. -/
def route862 : Chain :=
  ⟨⟨9393610834, 9663676416⟩, 30, [], 30⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9393610834 9663676416 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 8154190 (mod 8388608): B = 9393626962 (mod 9663676416), clock 30, endpoint 3389346929 + 3486784401 z. -/
def route863 : Chain :=
  ⟨⟨9393626962, 9663676416⟩, 30, [], 30⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9393626962 9663676416 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 8154382 (mod 8388608): B = 9393848146 (mod 9663676416), clock 30, endpoint 125534324 + 129140163 z. -/
def route864 : Chain :=
  ⟨⟨9393848146, 9663676416⟩, 30, [], 30⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9393848146 9663676416 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 8154457 (mod 8388608): B = 9393934546 (mod 9663676416), clock 30, endpoint 1129819304 + 1162261467 z. -/
def route865 : Chain :=
  ⟨⟨9393934546, 9663676416⟩, 30, [], 30⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9393934546 9663676416 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 8154570 (mod 8388608): B = 9394064722 (mod 9663676416), clock 30, endpoint 3389504879 + 3486784401 z. -/
def route866 : Chain :=
  ⟨⟨9394064722, 9663676416⟩, 30, [], 30⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9394064722 9663676416 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 8155793 (mod 8388608): B = 9395473618 (mod 9663676416), clock 30, endpoint 376668137 + 387420489 z. -/
def route867 : Chain :=
  ⟨⟨9395473618, 9663676416⟩, 30, [], 30⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9395473618 9663676416 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 8157027 (mod 8388608): B = 9396895186 (mod 9663676416), clock 30, endpoint 13952783 + 14348907 z. -/
def route868 : Chain :=
  ⟨⟨9396895186, 9663676416⟩, 30, [], 30⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9396895186 9663676416 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 8157541 (mod 8388608): B = 9397487314 (mod 9663676416), clock 30, endpoint 376748867 + 387420489 z. -/
def route869 : Chain :=
  ⟨⟨9397487314, 9663676416⟩, 30, [], 30⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9397487314 9663676416 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 8157614 (mod 8388608): B = 9397571410 (mod 9663676416), clock 30, endpoint 1130256713 + 1162261467 z. -/
def route870 : Chain :=
  ⟨⟨9397571410, 9663676416⟩, 30, [], 30⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9397571410 9663676416 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 8158271 (mod 8388608): B = 9398328274 (mod 9663676416), clock 30, endpoint 376782581 + 387420489 z. -/
def route871 : Chain :=
  ⟨⟨9398328274, 9663676416⟩, 30, [], 30⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9398328274 9663676416 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 8158309 (mod 8388608): B = 9398372050 (mod 9663676416), clock 30, endpoint 376784336 + 387420489 z. -/
def route872 : Chain :=
  ⟨⟨9398372050, 9663676416⟩, 30, [], 30⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9398372050 9663676416 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 8158374 (mod 8388608): B = 9398446930 (mod 9663676416), clock 30, endpoint 1130362013 + 1162261467 z. -/
def route873 : Chain :=
  ⟨⟨9398446930, 9663676416⟩, 30, [], 30⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9398446930 9663676416 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 8158602 (mod 8388608): B = 9398709586 (mod 9663676416), clock 30, endpoint 1130393603 + 1162261467 z. -/
def route874 : Chain :=
  ⟨⟨9398709586, 9663676416⟩, 30, [], 30⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9398709586 9663676416 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 8158955 (mod 8388608): B = 9399116242 (mod 9663676416), clock 30, endpoint 376814171 + 387420489 z. -/
def route875 : Chain :=
  ⟨⟨9399116242, 9663676416⟩, 30, [], 30⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9399116242 9663676416 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 8158961 (mod 8388608): B = 9399123154 (mod 9663676416), clock 30, endpoint 376814450 + 387420489 z. -/
def route876 : Chain :=
  ⟨⟨9399123154, 9663676416⟩, 30, [], 30⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9399123154 9663676416 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 8159058 (mod 8388608): B = 9399234898 (mod 9663676416), clock 30, endpoint 1130456783 + 1162261467 z. -/
def route877 : Chain :=
  ⟨⟨9399234898, 9663676416⟩, 30, [], 30⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9399234898 9663676416 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 8159335 (mod 8388608): B = 9399554002 (mod 9663676416), clock 30, endpoint 376831721 + 387420489 z. -/
def route878 : Chain :=
  ⟨⟨9399554002, 9663676416⟩, 30, [], 30⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9399554002 9663676416 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 8159601 (mod 8388608): B = 9399860434 (mod 9663676416), clock 30, endpoint 376844006 + 387420489 z. -/
def route879 : Chain :=
  ⟨⟨9399860434, 9663676416⟩, 30, [], 30⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9399860434 9663676416 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 8159645 (mod 8388608): B = 9399911122 (mod 9663676416), clock 30, endpoint 376846040 + 387420489 z. -/
def route880 : Chain :=
  ⟨⟨9399911122, 9663676416⟩, 30, [], 30⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9399911122 9663676416 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 8159823 (mod 8388608): B = 9400116178 (mod 9663676416), clock 30, endpoint 125618087 + 129140163 z. -/
def route881 : Chain :=
  ⟨⟨9400116178, 9663676416⟩, 30, [], 30⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9400116178 9663676416 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 8159928 (mod 8388608): B = 9400237138 (mod 9663676416), clock 30, endpoint 376859108 + 387420489 z. -/
def route882 : Chain :=
  ⟨⟨9400237138, 9663676416⟩, 30, [], 30⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9400237138 9663676416 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 8160041 (mod 8388608): B = 9400367314 (mod 9663676416), clock 30, endpoint 1130592980 + 1162261467 z. -/
def route883 : Chain :=
  ⟨⟨9400367314, 9663676416⟩, 30, [], 30⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9400367314 9663676416 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 8160439 (mod 8388608): B = 9400825810 (mod 9663676416), clock 30, endpoint 10175833109 + 10460353203 z. -/
def route884 : Chain :=
  ⟨⟨9400825810, 9663676416⟩, 30, [], 30⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9400825810 9663676416 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 8161101 (mod 8388608): B = 9401588434 (mod 9663676416), clock 30, endpoint 125637761 + 129140163 z. -/
def route885 : Chain :=
  ⟨⟨9401588434, 9663676416⟩, 30, [], 30⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9401588434 9663676416 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 8161875 (mod 8388608): B = 9402480082 (mod 9663676416), clock 30, endpoint 125649677 + 129140163 z. -/
def route886 : Chain :=
  ⟨⟨9402480082, 9663676416⟩, 30, [], 30⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9402480082 9663676416 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 8162157 (mod 8388608): B = 9402804946 (mod 9663676416), clock 30, endpoint 13961558 + 14348907 z. -/
def route887 : Chain :=
  ⟨⟨9402804946, 9663676416⟩, 30, [], 30⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9402804946 9663676416 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 8162567 (mod 8388608): B = 9403277266 (mod 9663676416), clock 30, endpoint 1130942963 + 1162261467 z. -/
def route888 : Chain :=
  ⟨⟨9403277266, 9663676416⟩, 30, [], 30⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9403277266 9663676416 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 8162973 (mod 8388608): B = 9403744978 (mod 9663676416), clock 30, endpoint 376999739 + 387420489 z. -/
def route889 : Chain :=
  ⟨⟨9403744978, 9663676416⟩, 30, [], 30⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9403744978 9663676416 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 8163246 (mod 8388608): B = 9404059474 (mod 9663676416), clock 30, endpoint 1131037040 + 1162261467 z. -/
def route890 : Chain :=
  ⟨⟨9404059474, 9663676416⟩, 30, [], 30⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9404059474 9663676416 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 8163495 (mod 8388608): B = 9404346322 (mod 9663676416), clock 30, endpoint 125674616 + 129140163 z. -/
def route891 : Chain :=
  ⟨⟨9404346322, 9663676416⟩, 30, [], 30⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9404346322 9663676416 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 8164070 (mod 8388608): B = 9405008722 (mod 9663676416), clock 30, endpoint 377050403 + 387420489 z. -/
def route892 : Chain :=
  ⟨⟨9405008722, 9663676416⟩, 30, [], 30⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9405008722 9663676416 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 8164179 (mod 8388608): B = 9405134290 (mod 9663676416), clock 30, endpoint 125685146 + 129140163 z. -/
def route893 : Chain :=
  ⟨⟨9405134290, 9663676416⟩, 30, [], 30⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9405134290 9663676416 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 8164184 (mod 8388608): B = 9405140050 (mod 9663676416), clock 30, endpoint 377055668 + 387420489 z. -/
def route894 : Chain :=
  ⟨⟨9405140050, 9663676416⟩, 30, [], 30⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9405140050 9663676416 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 8164360 (mod 8388608): B = 9405342802 (mod 9663676416), clock 30, endpoint 1131191387 + 1162261467 z. -/
def route895 : Chain :=
  ⟨⟨9405342802, 9663676416⟩, 30, [], 30⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9405342802 9663676416 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 8165066 (mod 8388608): B = 9406156114 (mod 9663676416), clock 30, endpoint 377096402 + 387420489 z. -/
def route896 : Chain :=
  ⟨⟨9406156114, 9663676416⟩, 30, [], 30⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9406156114 9663676416 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 8165120 (mod 8388608): B = 9406218322 (mod 9663676416), clock 30, endpoint 1131296687 + 1162261467 z. -/
def route897 : Chain :=
  ⟨⟨9406218322, 9663676416⟩, 30, [], 30⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9406218322 9663676416 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 8165335 (mod 8388608): B = 9406466002 (mod 9663676416), clock 30, endpoint 3393979427 + 3486784401 z. -/
def route898 : Chain :=
  ⟨⟨9406466002, 9663676416⟩, 30, [], 30⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9406466002 9663676416 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 8165431 (mod 8388608): B = 9406576594 (mod 9663676416), clock 30, endpoint 3394019333 + 3486784401 z. -/
def route899 : Chain :=
  ⟨⟨9406576594, 9663676416⟩, 30, [], 30⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9406576594 9663676416 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 8165609 (mod 8388608): B = 9406781650 (mod 9663676416), clock 30, endpoint 1131364442 + 1162261467 z. -/
def route900 : Chain :=
  ⟨⟨9406781650, 9663676416⟩, 30, [], 30⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9406781650 9663676416 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 8165810 (mod 8388608): B = 9407013202 (mod 9663676416), clock 30, endpoint 1131392288 + 1162261467 z. -/
def route901 : Chain :=
  ⟨⟨9407013202, 9663676416⟩, 30, [], 30⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9407013202 9663676416 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 8165848 (mod 8388608): B = 9407056978 (mod 9663676416), clock 30, endpoint 1131397553 + 1162261467 z. -/
def route902 : Chain :=
  ⟨⟨9407056978, 9663676416⟩, 30, [], 30⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9407056978 9663676416 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 8165938 (mod 8388608): B = 9407160658 (mod 9663676416), clock 30, endpoint 3394230068 + 3486784401 z. -/
def route903 : Chain :=
  ⟨⟨9407160658, 9663676416⟩, 30, [], 30⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9407160658 9663676416 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 8165940 (mod 8388608): B = 9407162962 (mod 9663676416), clock 30, endpoint 377136767 + 387420489 z. -/
def route904 : Chain :=
  ⟨⟨9407162962, 9663676416⟩, 30, [], 30⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9407162962 9663676416 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 8165957 (mod 8388608): B = 9407182546 (mod 9663676416), clock 30, endpoint 41904173 + 43046721 z. -/
def route905 : Chain :=
  ⟨⟨9407182546, 9663676416⟩, 30, [], 30⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9407182546 9663676416 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 8166054 (mod 8388608): B = 9407294290 (mod 9663676416), clock 30, endpoint 377142032 + 387420489 z. -/
def route906 : Chain :=
  ⟨⟨9407294290, 9663676416⟩, 30, [], 30⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9407294290 9663676416 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 8166210 (mod 8388608): B = 9407474002 (mod 9663676416), clock 30, endpoint 1131447710 + 1162261467 z. -/
def route907 : Chain :=
  ⟨⟨9407474002, 9663676416⟩, 30, [], 30⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9407474002 9663676416 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 8166446 (mod 8388608): B = 9407745874 (mod 9663676416), clock 30, endpoint 10183323665 + 10460353203 z. -/
def route908 : Chain :=
  ⟨⟨9407745874, 9663676416⟩, 30, [], 30⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9407745874 9663676416 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 8167224 (mod 8388608): B = 9408642130 (mod 9663676416), clock 30, endpoint 377196068 + 387420489 z. -/
def route909 : Chain :=
  ⟨⟨9408642130, 9663676416⟩, 30, [], 30⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9408642130 9663676416 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 8168049 (mod 8388608): B = 9409592530 (mod 9663676416), clock 30, endpoint 3395107520 + 3486784401 z. -/
def route910 : Chain :=
  ⟨⟨9409592530, 9663676416⟩, 30, [], 30⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9409592530 9663676416 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 8168471 (mod 8388608): B = 9410078674 (mod 9663676416), clock 30, endpoint 377253659 + 387420489 z. -/
def route911 : Chain :=
  ⟨⟨9410078674, 9663676416⟩, 30, [], 30⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9410078674 9663676416 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 8168687 (mod 8388608): B = 9410327506 (mod 9663676416), clock 30, endpoint 1131790907 + 1162261467 z. -/
def route912 : Chain :=
  ⟨⟨9410327506, 9663676416⟩, 30, [], 30⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9410327506 9663676416 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 8169261 (mod 8388608): B = 9410988754 (mod 9663676416), clock 30, endpoint 377290145 + 387420489 z. -/
def route913 : Chain :=
  ⟨⟨9410988754, 9663676416⟩, 30, [], 30⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9410988754 9663676416 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 8169278 (mod 8388608): B = 9411008338 (mod 9663676416), clock 30, endpoint 125763644 + 129140163 z. -/
def route914 : Chain :=
  ⟨⟨9411008338, 9663676416⟩, 30, [], 30⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9411008338 9663676416 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 8169339 (mod 8388608): B = 9411078610 (mod 9663676416), clock 30, endpoint 13973843 + 14348907 z. -/
def route915 : Chain :=
  ⟨⟨9411078610, 9663676416⟩, 30, [], 30⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9411078610 9663676416 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 8169362 (mod 8388608): B = 9411105106 (mod 9663676416), clock 30, endpoint 1131884426 + 1162261467 z. -/
def route916 : Chain :=
  ⟨⟨9411105106, 9663676416⟩, 30, [], 30⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9411105106 9663676416 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 8169514 (mod 8388608): B = 9411280210 (mod 9663676416), clock 30, endpoint 1131905486 + 1162261467 z. -/
def route917 : Chain :=
  ⟨⟨9411280210, 9663676416⟩, 30, [], 30⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9411280210 9663676416 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 8169634 (mod 8388608): B = 9411418450 (mod 9663676416), clock 30, endpoint 125769125 + 129140163 z. -/
def route918 : Chain :=
  ⟨⟨9411418450, 9663676416⟩, 30, [], 30⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9411418450 9663676416 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 8169790 (mod 8388608): B = 9411598162 (mod 9663676416), clock 30, endpoint 1131943727 + 1162261467 z. -/
def route919 : Chain :=
  ⟨⟨9411598162, 9663676416⟩, 30, [], 30⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9411598162 9663676416 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 8169878 (mod 8388608): B = 9411699538 (mod 9663676416), clock 30, endpoint 1131955919 + 1162261467 z. -/
def route920 : Chain :=
  ⟨⟨9411699538, 9663676416⟩, 30, [], 30⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9411699538 9663676416 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 8169894 (mod 8388608): B = 9411717970 (mod 9663676416), clock 30, endpoint 1131958136 + 1162261467 z. -/
def route921 : Chain :=
  ⟨⟨9411717970, 9663676416⟩, 30, [], 30⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9411717970 9663676416 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 8169970 (mod 8388608): B = 9411805522 (mod 9663676416), clock 30, endpoint 1131968666 + 1162261467 z. -/
def route922 : Chain :=
  ⟨⟨9411805522, 9663676416⟩, 30, [], 30⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9411805522 9663676416 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 8170166 (mod 8388608): B = 9412031314 (mod 9663676416), clock 30, endpoint 377331941 + 387420489 z. -/
def route923 : Chain :=
  ⟨⟨9412031314, 9663676416⟩, 30, [], 30⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9412031314 9663676416 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 8170214 (mod 8388608): B = 9412086610 (mod 9663676416), clock 30, endpoint 125778053 + 129140163 z. -/
def route924 : Chain :=
  ⟨⟨9412086610, 9663676416⟩, 30, [], 30⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9412086610 9663676416 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 8170345 (mod 8388608): B = 9412237522 (mod 9663676416), clock 30, endpoint 10188185609 + 10460353203 z. -/
def route925 : Chain :=
  ⟨⟨9412237522, 9663676416⟩, 30, [], 30⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9412237522 9663676416 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 8171476 (mod 8388608): B = 9413540434 (mod 9663676416), clock 30, endpoint 3396531977 + 3486784401 z. -/
def route926 : Chain :=
  ⟨⟨9413540434, 9663676416⟩, 30, [], 30⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9413540434 9663676416 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 8172401 (mod 8388608): B = 9414606034 (mod 9663676416), clock 30, endpoint 3396916460 + 3486784401 z. -/
def route927 : Chain :=
  ⟨⟨9414606034, 9663676416⟩, 30, [], 30⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9414606034 9663676416 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 8172447 (mod 8388608): B = 9414659026 (mod 9663676416), clock 30, endpoint 1132311860 + 1162261467 z. -/
def route928 : Chain :=
  ⟨⟨9414659026, 9663676416⟩, 30, [], 30⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9414659026 9663676416 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 8172741 (mod 8388608): B = 9414997714 (mod 9663676416), clock 30, endpoint 377450867 + 387420489 z. -/
def route929 : Chain :=
  ⟨⟨9414997714, 9663676416⟩, 30, [], 30⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9414997714 9663676416 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 8173176 (mod 8388608): B = 9415498834 (mod 9663676416), clock 30, endpoint 3397238597 + 3486784401 z. -/
def route930 : Chain :=
  ⟨⟨9415498834, 9663676416⟩, 30, [], 30⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9415498834 9663676416 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 8173223 (mod 8388608): B = 9415552978 (mod 9663676416), clock 30, endpoint 1132419377 + 1162261467 z. -/
def route931 : Chain :=
  ⟨⟨9415552978, 9663676416⟩, 30, [], 30⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9415552978 9663676416 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 8173382 (mod 8388608): B = 9415736146 (mod 9663676416), clock 30, endpoint 125826824 + 129140163 z. -/
def route932 : Chain :=
  ⟨⟨9415736146, 9663676416⟩, 30, [], 30⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9415736146 9663676416 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 8173527 (mod 8388608): B = 9415903186 (mod 9663676416), clock 30, endpoint 1132461497 + 1162261467 z. -/
def route933 : Chain :=
  ⟨⟨9415903186, 9663676416⟩, 30, [], 30⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9415903186 9663676416 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 8173563 (mod 8388608): B = 9415944658 (mod 9663676416), clock 30, endpoint 377488829 + 387420489 z. -/
def route934 : Chain :=
  ⟨⟨9415944658, 9663676416⟩, 30, [], 30⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9415944658 9663676416 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 8173715 (mod 8388608): B = 9416119762 (mod 9663676416), clock 30, endpoint 377495849 + 387420489 z. -/
def route935 : Chain :=
  ⟨⟨9416119762, 9663676416⟩, 30, [], 30⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9416119762 9663676416 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 8173761 (mod 8388608): B = 9416172754 (mod 9663676416), clock 30, endpoint 377497973 + 387420489 z. -/
def route936 : Chain :=
  ⟨⟨9416172754, 9663676416⟩, 30, [], 30⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9416172754 9663676416 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 8173893 (mod 8388608): B = 9416324818 (mod 9663676416), clock 30, endpoint 41944898 + 43046721 z. -/
def route937 : Chain :=
  ⟨⟨9416324818, 9663676416⟩, 30, [], 30⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9416324818 9663676416 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 8173923 (mod 8388608): B = 9416359378 (mod 9663676416), clock 30, endpoint 41945051 + 43046721 z. -/
def route938 : Chain :=
  ⟨⟨9416359378, 9663676416⟩, 30, [], 30⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9416359378 9663676416 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 8174103 (mod 8388608): B = 9416566738 (mod 9663676416), clock 30, endpoint 377513768 + 387420489 z. -/
def route939 : Chain :=
  ⟨⟨9416566738, 9663676416⟩, 30, [], 30⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9416566738 9663676416 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 8174107 (mod 8388608): B = 9416571346 (mod 9663676416), clock 30, endpoint 1132541858 + 1162261467 z. -/
def route940 : Chain :=
  ⟨⟨9416571346, 9663676416⟩, 30, [], 30⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9416571346 9663676416 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 8174130 (mod 8388608): B = 9416597842 (mod 9663676416), clock 30, endpoint 1132545044 + 1162261467 z. -/
def route941 : Chain :=
  ⟨⟨9416597842, 9663676416⟩, 30, [], 30⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9416597842 9663676416 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 8174597 (mod 8388608): B = 9417135826 (mod 9663676416), clock 30, endpoint 377536583 + 387420489 z. -/
def route942 : Chain :=
  ⟨⟨9417135826, 9663676416⟩, 30, [], 30⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9417135826 9663676416 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 8174607 (mod 8388608): B = 9417147346 (mod 9663676416), clock 30, endpoint 41948561 + 43046721 z. -/
def route943 : Chain :=
  ⟨⟨9417147346, 9663676416⟩, 30, [], 30⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9417147346 9663676416 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 8174627 (mod 8388608): B = 9417170386 (mod 9663676416), clock 30, endpoint 377537969 + 387420489 z. -/
def route944 : Chain :=
  ⟨⟨9417170386, 9663676416⟩, 30, [], 30⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9417170386 9663676416 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 8174629 (mod 8388608): B = 9417172690 (mod 9663676416), clock 30, endpoint 125846021 + 129140163 z. -/
def route945 : Chain :=
  ⟨⟨9417172690, 9663676416⟩, 30, [], 30⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9417172690 9663676416 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 8175217 (mod 8388608): B = 9417850066 (mod 9663676416), clock 30, endpoint 1132695650 + 1162261467 z. -/
def route946 : Chain :=
  ⟨⟨9417850066, 9663676416⟩, 30, [], 30⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9417850066 9663676416 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 8175874 (mod 8388608): B = 9418606930 (mod 9663676416), clock 30, endpoint 377595560 + 387420489 z. -/
def route947 : Chain :=
  ⟨⟨9418606930, 9663676416⟩, 30, [], 30⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9418606930 9663676416 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 8176363 (mod 8388608): B = 9419170258 (mod 9663676416), clock 30, endpoint 125872715 + 129140163 z. -/
def route948 : Chain :=
  ⟨⟨9419170258, 9663676416⟩, 30, [], 30⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9419170258 9663676416 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 8176376 (mod 8388608): B = 9419185234 (mod 9663676416), clock 30, endpoint 3398568698 + 3486784401 z. -/
def route949 : Chain :=
  ⟨⟨9419185234, 9663676416⟩, 30, [], 30⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9419185234 9663676416 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 8176423 (mod 8388608): B = 9419239378 (mod 9663676416), clock 30, endpoint 10195764698 + 10460353203 z. -/
def route950 : Chain :=
  ⟨⟨9419239378, 9663676416⟩, 30, [], 30⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9419239378 9663676416 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 8176438 (mod 8388608): B = 9419256658 (mod 9663676416), clock 30, endpoint 1132864823 + 1162261467 z. -/
def route951 : Chain :=
  ⟨⟨9419256658, 9663676416⟩, 30, [], 30⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9419256658 9663676416 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 8176640 (mod 8388608): B = 9419489362 (mod 9663676416), clock 30, endpoint 1132892810 + 1162261467 z. -/
def route952 : Chain :=
  ⟨⟨9419489362, 9663676416⟩, 30, [], 30⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9419489362 9663676416 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 8177143 (mod 8388608): B = 9420068818 (mod 9663676416), clock 30, endpoint 377654168 + 387420489 z. -/
def route953 : Chain :=
  ⟨⟨9420068818, 9663676416⟩, 30, [], 30⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9420068818 9663676416 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 8177237 (mod 8388608): B = 9420177106 (mod 9663676416), clock 30, endpoint 125886170 + 129140163 z. -/
def route954 : Chain :=
  ⟨⟨9420177106, 9663676416⟩, 30, [], 30⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9420177106 9663676416 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 8177685 (mod 8388608): B = 9420693202 (mod 9663676416), clock 30, endpoint 41964356 + 43046721 z. -/
def route955 : Chain :=
  ⟨⟨9420693202, 9663676416⟩, 30, [], 30⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9420693202 9663676416 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 8177907 (mod 8388608): B = 9420948946 (mod 9663676416), clock 30, endpoint 1133068358 + 1162261467 z. -/
def route956 : Chain :=
  ⟨⟨9420948946, 9663676416⟩, 30, [], 30⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9420948946 9663676416 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 8177959 (mod 8388608): B = 9421008850 (mod 9663676416), clock 30, endpoint 125897285 + 129140163 z. -/
def route957 : Chain :=
  ⟨⟨9421008850, 9663676416⟩, 30, [], 30⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9421008850 9663676416 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 8178307 (mod 8388608): B = 9421409746 (mod 9663676416), clock 30, endpoint 1133123777 + 1162261467 z. -/
def route958 : Chain :=
  ⟨⟨9421409746, 9663676416⟩, 30, [], 30⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9421409746 9663676416 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 8178643 (mod 8388608): B = 9421796818 (mod 9663676416), clock 30, endpoint 125907815 + 129140163 z. -/
def route959 : Chain :=
  ⟨⟨9421796818, 9663676416⟩, 30, [], 30⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9421796818 9663676416 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 8178733 (mod 8388608): B = 9421900498 (mod 9663676416), clock 30, endpoint 125909201 + 129140163 z. -/
def route960 : Chain :=
  ⟨⟨9421900498, 9663676416⟩, 30, [], 30⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9421900498 9663676416 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 8179978 (mod 8388608): B = 9423334738 (mod 9663676416), clock 30, endpoint 377785100 + 387420489 z. -/
def route961 : Chain :=
  ⟨⟨9423334738, 9663676416⟩, 30, [], 30⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9423334738 9663676416 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 8180655 (mod 8388608): B = 9424114642 (mod 9663676416), clock 30, endpoint 3400347296 + 3486784401 z. -/
def route962 : Chain :=
  ⟨⟨9424114642, 9663676416⟩, 30, [], 30⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9424114642 9663676416 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 8181006 (mod 8388608): B = 9424518994 (mod 9663676416), clock 30, endpoint 125944193 + 129140163 z. -/
def route963 : Chain :=
  ⟨⟨9424518994, 9663676416⟩, 30, [], 30⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9424518994 9663676416 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 8181240 (mod 8388608): B = 9424788562 (mod 9663676416), clock 30, endpoint 377843384 + 387420489 z. -/
def route964 : Chain :=
  ⟨⟨9424788562, 9663676416⟩, 30, [], 30⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9424788562 9663676416 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 8181392 (mod 8388608): B = 9424963666 (mod 9663676416), clock 30, endpoint 377850404 + 387420489 z. -/
def route965 : Chain :=
  ⟨⟨9424963666, 9663676416⟩, 30, [], 30⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9424963666 9663676416 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 8181586 (mod 8388608): B = 9425187154 (mod 9663676416), clock 30, endpoint 1133578091 + 1162261467 z. -/
def route966 : Chain :=
  ⟨⟨9425187154, 9663676416⟩, 30, [], 30⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9425187154 9663676416 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 8181814 (mod 8388608): B = 9425449810 (mod 9663676416), clock 30, endpoint 1133609681 + 1162261467 z. -/
def route967 : Chain :=
  ⟨⟨9425449810, 9663676416⟩, 30, [], 30⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9425449810 9663676416 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 8181854 (mod 8388608): B = 9425495890 (mod 9663676416), clock 30, endpoint 377871743 + 387420489 z. -/
def route968 : Chain :=
  ⟨⟨9425495890, 9663676416⟩, 30, [], 30⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9425495890 9663676416 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 8181886 (mod 8388608): B = 9425532754 (mod 9663676416), clock 30, endpoint 377873219 + 387420489 z. -/
def route969 : Chain :=
  ⟨⟨9425532754, 9663676416⟩, 30, [], 30⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9425532754 9663676416 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 8181960 (mod 8388608): B = 9425618002 (mod 9663676416), clock 30, endpoint 3400889726 + 3486784401 z. -/
def route970 : Chain :=
  ⟨⟨9425618002, 9663676416⟩, 30, [], 30⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9425618002 9663676416 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 8182120 (mod 8388608): B = 9425802322 (mod 9663676416), clock 30, endpoint 1133652077 + 1162261467 z. -/
def route971 : Chain :=
  ⟨⟨9425802322, 9663676416⟩, 30, [], 30⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9425802322 9663676416 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 8182354 (mod 8388608): B = 9426071890 (mod 9663676416), clock 30, endpoint 10203160484 + 10460353203 z. -/
def route972 : Chain :=
  ⟨⟨9426071890, 9663676416⟩, 30, [], 30⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9426071890 9663676416 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 8182790 (mod 8388608): B = 9426574162 (mod 9663676416), clock 30, endpoint 377914970 + 387420489 z. -/
def route973 : Chain :=
  ⟨⟨9426574162, 9663676416⟩, 30, [], 30⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9426574162 9663676416 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 8182836 (mod 8388608): B = 9426627154 (mod 9663676416), clock 30, endpoint 377917094 + 387420489 z. -/
def route974 : Chain :=
  ⟨⟨9426627154, 9663676416⟩, 30, [], 30⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9426627154 9663676416 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 8183102 (mod 8388608): B = 9426933586 (mod 9663676416), clock 30, endpoint 377929379 + 387420489 z. -/
def route975 : Chain :=
  ⟨⟨9426933586, 9663676416⟩, 30, [], 30⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9426933586 9663676416 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 8183217 (mod 8388608): B = 9427066066 (mod 9663676416), clock 30, endpoint 1133804069 + 1162261467 z. -/
def route976 : Chain :=
  ⟨⟨9427066066, 9663676416⟩, 30, [], 30⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9427066066 9663676416 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 8183279 (mod 8388608): B = 9427137490 (mod 9663676416), clock 30, endpoint 125979185 + 129140163 z. -/
def route977 : Chain :=
  ⟨⟨9427137490, 9663676416⟩, 30, [], 30⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9427137490 9663676416 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 8183319 (mod 8388608): B = 9427183570 (mod 9663676416), clock 30, endpoint 1133818202 + 1162261467 z. -/
def route978 : Chain :=
  ⟨⟨9427183570, 9663676416⟩, 30, [], 30⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9427183570 9663676416 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 8183406 (mod 8388608): B = 9427283794 (mod 9663676416), clock 30, endpoint 377943419 + 387420489 z. -/
def route979 : Chain :=
  ⟨⟨9427283794, 9663676416⟩, 30, [], 30⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9427283794 9663676416 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 8184094 (mod 8388608): B = 9428076370 (mod 9663676416), clock 30, endpoint 1133925581 + 1162261467 z. -/
def route980 : Chain :=
  ⟨⟨9428076370, 9663676416⟩, 30, [], 30⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9428076370 9663676416 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 8184911 (mod 8388608): B = 9429017554 (mod 9663676416), clock 30, endpoint 3402116336 + 3486784401 z. -/
def route981 : Chain :=
  ⟨⟨9429017554, 9663676416⟩, 30, [], 30⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9429017554 9663676416 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 8185243 (mod 8388608): B = 9429400018 (mod 9663676416), clock 30, endpoint 378028259 + 387420489 z. -/
def route982 : Chain :=
  ⟨⟨9429400018, 9663676416⟩, 30, [], 30⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9429400018 9663676416 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 8185748 (mod 8388608): B = 9429981778 (mod 9663676416), clock 30, endpoint 1134154745 + 1162261467 z. -/
def route983 : Chain :=
  ⟨⟨9429981778, 9663676416⟩, 30, [], 30⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9429981778 9663676416 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 8185802 (mod 8388608): B = 9430043986 (mod 9663676416), clock 30, endpoint 1134162227 + 1162261467 z. -/
def route984 : Chain :=
  ⟨⟨9430043986, 9663676416⟩, 30, [], 30⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9430043986 9663676416 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 8185894 (mod 8388608): B = 9430149970 (mod 9663676416), clock 30, endpoint 126019442 + 129140163 z. -/
def route985 : Chain :=
  ⟨⟨9430149970, 9663676416⟩, 30, [], 30⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9430149970 9663676416 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 8185939 (mod 8388608): B = 9430201810 (mod 9663676416), clock 30, endpoint 126020135 + 129140163 z. -/
def route986 : Chain :=
  ⟨⟨9430201810, 9663676416⟩, 30, [], 30⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9430201810 9663676416 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 8186215 (mod 8388608): B = 9430519762 (mod 9663676416), clock 30, endpoint 10207975043 + 10460353203 z. -/
def route987 : Chain :=
  ⟨⟨9430519762, 9663676416⟩, 30, [], 30⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9430519762 9663676416 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 8186918 (mod 8388608): B = 9431329618 (mod 9663676416), clock 30, endpoint 3402950555 + 3486784401 z. -/
def route988 : Chain :=
  ⟨⟨9431329618, 9663676416⟩, 30, [], 30⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9431329618 9663676416 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 8187592 (mod 8388608): B = 9432106066 (mod 9663676416), clock 30, endpoint 3403230707 + 3486784401 z. -/
def route989 : Chain :=
  ⟨⟨9432106066, 9663676416⟩, 30, [], 30⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9432106066 9663676416 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 8188287 (mod 8388608): B = 9432906706 (mod 9663676416), clock 30, endpoint 42018761 + 43046721 z. -/
def route990 : Chain :=
  ⟨⟨9432906706, 9663676416⟩, 30, [], 30⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9432906706 9663676416 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 8188323 (mod 8388608): B = 9432948178 (mod 9663676416), clock 30, endpoint 126056837 + 129140163 z. -/
def route991 : Chain :=
  ⟨⟨9432948178, 9663676416⟩, 30, [], 30⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9432948178 9663676416 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 8188565 (mod 8388608): B = 9433226962 (mod 9663676416), clock 30, endpoint 126060563 + 129140163 z. -/
def route992 : Chain :=
  ⟨⟨9433226962, 9663676416⟩, 30, [], 30⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9433226962 9663676416 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 8189060 (mod 8388608): B = 9433797202 (mod 9663676416), clock 30, endpoint 1134613631 + 1162261467 z. -/
def route993 : Chain :=
  ⟨⟨9433797202, 9663676416⟩, 30, [], 30⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9433797202 9663676416 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 8189407 (mod 8388608): B = 9434196946 (mod 9663676416), clock 30, endpoint 1134661709 + 1162261467 z. -/
def route994 : Chain :=
  ⟨⟨9434196946, 9663676416⟩, 30, [], 30⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9434196946 9663676416 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 8189478 (mod 8388608): B = 9434278738 (mod 9663676416), clock 30, endpoint 378223850 + 387420489 z. -/
def route995 : Chain :=
  ⟨⟨9434278738, 9663676416⟩, 30, [], 30⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9434278738 9663676416 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 8189863 (mod 8388608): B = 9434722258 (mod 9663676416), clock 30, endpoint 1134724889 + 1162261467 z. -/
def route996 : Chain :=
  ⟨⟨9434722258, 9663676416⟩, 30, [], 30⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9434722258 9663676416 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 8190015 (mod 8388608): B = 9434897362 (mod 9663676416), clock 30, endpoint 1134745949 + 1162261467 z. -/
def route997 : Chain :=
  ⟨⟨9434897362, 9663676416⟩, 30, [], 30⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9434897362 9663676416 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 8190231 (mod 8388608): B = 9435146194 (mod 9663676416), clock 30, endpoint 378258626 + 387420489 z. -/
def route998 : Chain :=
  ⟨⟨9435146194, 9663676416⟩, 30, [], 30⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9435146194 9663676416 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 8190264 (mod 8388608): B = 9435184210 (mod 9663676416), clock 30, endpoint 126086717 + 129140163 z. -/
def route999 : Chain :=
  ⟨⟨9435184210, 9663676416⟩, 30, [], 30⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9435184210 9663676416 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 8190608 (mod 8388608): B = 9435580498 (mod 9663676416), clock 30, endpoint 1134828110 + 1162261467 z. -/
def route1000 : Chain :=
  ⟨⟨9435580498, 9663676416⟩, 30, [], 30⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9435580498 9663676416 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 8190722 (mod 8388608): B = 9435711826 (mod 9663676416), clock 30, endpoint 1134843905 + 1162261467 z. -/
def route1001 : Chain :=
  ⟨⟨9435711826, 9663676416⟩, 30, [], 30⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9435711826 9663676416 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 8190927 (mod 8388608): B = 9435947986 (mod 9663676416), clock 30, endpoint 1134872309 + 1162261467 z. -/
def route1002 : Chain :=
  ⟨⟨9435947986, 9663676416⟩, 30, [], 30⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9435947986 9663676416 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 8191359 (mod 8388608): B = 9436445650 (mod 9663676416), clock 30, endpoint 1134932168 + 1162261467 z. -/
def route1003 : Chain :=
  ⟨⟨9436445650, 9663676416⟩, 30, [], 30⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9436445650 9663676416 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 8191928 (mod 8388608): B = 9437101138 (mod 9663676416), clock 30, endpoint 1135010999 + 1162261467 z. -/
def route1004 : Chain :=
  ⟨⟨9437101138, 9663676416⟩, 30, [], 30⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9437101138 9663676416 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 8192499 (mod 8388608): B = 9437758930 (mod 9663676416), clock 30, endpoint 126121124 + 129140163 z. -/
def route1005 : Chain :=
  ⟨⟨9437758930, 9663676416⟩, 30, [], 30⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9437758930 9663676416 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 8193074 (mod 8388608): B = 9438421330 (mod 9663676416), clock 30, endpoint 378389927 + 387420489 z. -/
def route1006 : Chain :=
  ⟨⟨9438421330, 9663676416⟩, 30, [], 30⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9438421330 9663676416 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 8193787 (mod 8388608): B = 9439242706 (mod 9663676416), clock 30, endpoint 42046985 + 43046721 z. -/
def route1007 : Chain :=
  ⟨⟨9439242706, 9663676416⟩, 30, [], 30⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9439242706 9663676416 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 8194543 (mod 8388608): B = 9440113618 (mod 9663676416), clock 30, endpoint 42050864 + 43046721 z. -/
def route1008 : Chain :=
  ⟨⟨9440113618, 9663676416⟩, 30, [], 30⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9440113618 9663676416 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 8195290 (mod 8388608): B = 9440974162 (mod 9663676416), clock 30, endpoint 1135476812 + 1162261467 z. -/
def route1009 : Chain :=
  ⟨⟨9440974162, 9663676416⟩, 30, [], 30⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9440974162 9663676416 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 8195689 (mod 8388608): B = 9441433810 (mod 9663676416), clock 30, endpoint 3406596284 + 3486784401 z. -/
def route1010 : Chain :=
  ⟨⟨9441433810, 9663676416⟩, 30, [], 30⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9441433810 9663676416 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 8195926 (mod 8388608): B = 9441706834 (mod 9663676416), clock 30, endpoint 1135564931 + 1162261467 z. -/
def route1011 : Chain :=
  ⟨⟨9441706834, 9663676416⟩, 30, [], 30⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9441706834 9663676416 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 8196290 (mod 8388608): B = 9442126162 (mod 9663676416), clock 30, endpoint 1135615364 + 1162261467 z. -/
def route1012 : Chain :=
  ⟨⟨9442126162, 9663676416⟩, 30, [], 30⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9442126162 9663676416 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 8196311 (mod 8388608): B = 9442150354 (mod 9663676416), clock 30, endpoint 378539426 + 387420489 z. -/
def route1013 : Chain :=
  ⟨⟨9442150354, 9663676416⟩, 30, [], 30⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9442150354 9663676416 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 8196434 (mod 8388608): B = 9442292050 (mod 9663676416), clock 30, endpoint 3406905947 + 3486784401 z. -/
def route1014 : Chain :=
  ⟨⟨9442292050, 9663676416⟩, 30, [], 30⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9442292050 9663676416 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 8196646 (mod 8388608): B = 9442536274 (mod 9663676416), clock 30, endpoint 378554897 + 387420489 z. -/
def route1015 : Chain :=
  ⟨⟨9442536274, 9663676416⟩, 30, [], 30⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9442536274 9663676416 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 8196768 (mod 8388608): B = 9442676818 (mod 9663676416), clock 30, endpoint 378560531 + 387420489 z. -/
def route1016 : Chain :=
  ⟨⟨9442676818, 9663676416⟩, 30, [], 30⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9442676818 9663676416 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 8196869 (mod 8388608): B = 9442793170 (mod 9663676416), clock 30, endpoint 126188399 + 129140163 z. -/
def route1017 : Chain :=
  ⟨⟨9442793170, 9663676416⟩, 30, [], 30⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9442793170 9663676416 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 8197059 (mod 8388608): B = 9443012050 (mod 9663676416), clock 30, endpoint 126191324 + 129140163 z. -/
def route1018 : Chain :=
  ⟨⟨9443012050, 9663676416⟩, 30, [], 30⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9443012050 9663676416 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 8197102 (mod 8388608): B = 9443061586 (mod 9663676416), clock 30, endpoint 378575957 + 387420489 z. -/
def route1019 : Chain :=
  ⟨⟨9443061586, 9663676416⟩, 30, [], 30⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9443061586 9663676416 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 8197634 (mod 8388608): B = 9443674450 (mod 9663676416), clock 30, endpoint 378600527 + 387420489 z. -/
def route1020 : Chain :=
  ⟨⟨9443674450, 9663676416⟩, 30, [], 30⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9443674450 9663676416 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 8197646 (mod 8388608): B = 9443688274 (mod 9663676416), clock 30, endpoint 1135803242 + 1162261467 z. -/
def route1021 : Chain :=
  ⟨⟨9443688274, 9663676416⟩, 30, [], 30⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9443688274 9663676416 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 8197952 (mod 8388608): B = 9444040786 (mod 9663676416), clock 30, endpoint 1135845638 + 1162261467 z. -/
def route1022 : Chain :=
  ⟨⟨9444040786, 9663676416⟩, 30, [], 30⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9444040786 9663676416 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 8198186 (mod 8388608): B = 9444310354 (mod 9663676416), clock 30, endpoint 10222902533 + 10460353203 z. -/
def route1023 : Chain :=
  ⟨⟨9444310354, 9663676416⟩, 30, [], 30⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9444310354 9663676416 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 8198239 (mod 8388608): B = 9444371410 (mod 9663676416), clock 30, endpoint 1135885403 + 1162261467 z. -/
def route1024 : Chain :=
  ⟨⟨9444371410, 9663676416⟩, 30, [], 30⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9444371410 9663676416 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 8198338 (mod 8388608): B = 9444485458 (mod 9663676416), clock 30, endpoint 10223092073 + 10460353203 z. -/
def route1025 : Chain :=
  ⟨⟨9444485458, 9663676416⟩, 30, [], 30⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9444485458 9663676416 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 8198351 (mod 8388608): B = 9444500434 (mod 9663676416), clock 30, endpoint 126211214 + 129140163 z. -/
def route1026 : Chain :=
  ⟨⟨9444500434, 9663676416⟩, 30, [], 30⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9444500434 9663676416 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 8198558 (mod 8388608): B = 9444738898 (mod 9663676416), clock 30, endpoint 1135929602 + 1162261467 z. -/
def route1027 : Chain :=
  ⟨⟨9444738898, 9663676416⟩, 30, [], 30⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9444738898 9663676416 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 8198771 (mod 8388608): B = 9444984274 (mod 9663676416), clock 30, endpoint 1135959113 + 1162261467 z. -/
def route1028 : Chain :=
  ⟨⟨9444984274, 9663676416⟩, 30, [], 30⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9444984274 9663676416 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 8199047 (mod 8388608): B = 9445302226 (mod 9663676416), clock 30, endpoint 378665786 + 387420489 z. -/
def route1029 : Chain :=
  ⟨⟨9445302226, 9663676416⟩, 30, [], 30⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9445302226 9663676416 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 8199314 (mod 8388608): B = 9445609810 (mod 9663676416), clock 30, endpoint 378678116 + 387420489 z. -/
def route1030 : Chain :=
  ⟨⟨9445609810, 9663676416⟩, 30, [], 30⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9445609810 9663676416 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 8199759 (mod 8388608): B = 9446122450 (mod 9663676416), clock 30, endpoint 1136096003 + 1162261467 z. -/
def route1031 : Chain :=
  ⟨⟨9446122450, 9663676416⟩, 30, [], 30⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9446122450 9663676416 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 8200168 (mod 8388608): B = 9446593618 (mod 9663676416), clock 30, endpoint 126239186 + 129140163 z. -/
def route1032 : Chain :=
  ⟨⟨9446593618, 9663676416⟩, 30, [], 30⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9446593618 9663676416 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 8200243 (mod 8388608): B = 9446680018 (mod 9663676416), clock 30, endpoint 1136163062 + 1162261467 z. -/
def route1033 : Chain :=
  ⟨⟨9446680018, 9663676416⟩, 30, [], 30⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9446680018 9663676416 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 8200295 (mod 8388608): B = 9446739922 (mod 9663676416), clock 30, endpoint 3408510800 + 3486784401 z. -/
def route1034 : Chain :=
  ⟨⟨9446739922, 9663676416⟩, 30, [], 30⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9446739922 9663676416 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 8200367 (mod 8388608): B = 9446822866 (mod 9663676416), clock 30, endpoint 1136180243 + 1162261467 z. -/
def route1035 : Chain :=
  ⟨⟨9446822866, 9663676416⟩, 30, [], 30⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9446822866 9663676416 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 8200689 (mod 8388608): B = 9447193810 (mod 9663676416), clock 30, endpoint 1136224856 + 1162261467 z. -/
def route1036 : Chain :=
  ⟨⟨9447193810, 9663676416⟩, 30, [], 30⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9447193810 9663676416 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 8200850 (mod 8388608): B = 9447379282 (mod 9663676416), clock 30, endpoint 30678673394 + 31381059609 z. -/
def route1037 : Chain :=
  ⟨⟨9447379282, 9663676416⟩, 30, [], 30⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9447379282 9663676416 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 8201047 (mod 8388608): B = 9447606226 (mod 9663676416), clock 30, endpoint 378758153 + 387420489 z. -/
def route1038 : Chain :=
  ⟨⟨9447606226, 9663676416⟩, 30, [], 30⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9447606226 9663676416 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 8201308 (mod 8388608): B = 9447906898 (mod 9663676416), clock 30, endpoint 126256736 + 129140163 z. -/
def route1039 : Chain :=
  ⟨⟨9447906898, 9663676416⟩, 30, [], 30⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9447906898 9663676416 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 8201454 (mod 8388608): B = 9448075090 (mod 9663676416), clock 30, endpoint 1136330849 + 1162261467 z. -/
def route1040 : Chain :=
  ⟨⟨9448075090, 9663676416⟩, 30, [], 30⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9448075090 9663676416 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 8201890 (mod 8388608): B = 9448577362 (mod 9663676416), clock 30, endpoint 378797087 + 387420489 z. -/
def route1041 : Chain :=
  ⟨⟨9448577362, 9663676416⟩, 30, [], 30⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9448577362 9663676416 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 8201968 (mod 8388608): B = 9448667218 (mod 9663676416), clock 30, endpoint 126266897 + 129140163 z. -/
def route1042 : Chain :=
  ⟨⟨9448667218, 9663676416⟩, 30, [], 30⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9448667218 9663676416 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 8201976 (mod 8388608): B = 9448676434 (mod 9663676416), clock 30, endpoint 1136403173 + 1162261467 z. -/
def route1043 : Chain :=
  ⟨⟨9448676434, 9663676416⟩, 30, [], 30⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9448676434 9663676416 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 8202047 (mod 8388608): B = 9448758226 (mod 9663676416), clock 30, endpoint 10227717092 + 10460353203 z. -/
def route1044 : Chain :=
  ⟨⟨9448758226, 9663676416⟩, 30, [], 30⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9448758226 9663676416 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 8202356 (mod 8388608): B = 9449114194 (mod 9663676416), clock 30, endpoint 1136455823 + 1162261467 z. -/
def route1045 : Chain :=
  ⟨⟨9449114194, 9663676416⟩, 30, [], 30⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9449114194 9663676416 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 8202370 (mod 8388608): B = 9449130322 (mod 9663676416), clock 30, endpoint 3409373288 + 3486784401 z. -/
def route1046 : Chain :=
  ⟨⟨9449130322, 9663676416⟩, 30, [], 30⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9449130322 9663676416 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 8202813 (mod 8388608): B = 9449640658 (mod 9663676416), clock 30, endpoint 14031101 + 14348907 z. -/
def route1047 : Chain :=
  ⟨⟨9449640658, 9663676416⟩, 30, [], 30⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9449640658 9663676416 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 8202935 (mod 8388608): B = 9449781202 (mod 9663676416), clock 30, endpoint 3409608134 + 3486784401 z. -/
def route1048 : Chain :=
  ⟨⟨9449781202, 9663676416⟩, 30, [], 30⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9449781202 9663676416 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 8203935 (mod 8388608): B = 9450933202 (mod 9663676416), clock 30, endpoint 378891533 + 387420489 z. -/
def route1049 : Chain :=
  ⟨⟨9450933202, 9663676416⟩, 30, [], 30⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9450933202 9663676416 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 8204011 (mod 8388608): B = 9451020754 (mod 9663676416), clock 30, endpoint 378895043 + 387420489 z. -/
def route1050 : Chain :=
  ⟨⟨9451020754, 9663676416⟩, 30, [], 30⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9451020754 9663676416 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 8204049 (mod 8388608): B = 9451064530 (mod 9663676416), clock 30, endpoint 378896798 + 387420489 z. -/
def route1051 : Chain :=
  ⟨⟨9451064530, 9663676416⟩, 30, [], 30⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9451064530 9663676416 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 8204272 (mod 8388608): B = 9451321426 (mod 9663676416), clock 30, endpoint 126302366 + 129140163 z. -/
def route1052 : Chain :=
  ⟨⟨9451321426, 9663676416⟩, 30, [], 30⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9451321426 9663676416 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 8204863 (mod 8388608): B = 9452002258 (mod 9663676416), clock 30, endpoint 3410409521 + 3486784401 z. -/
def route1053 : Chain :=
  ⟨⟨9452002258, 9663676416⟩, 30, [], 30⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9452002258 9663676416 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 8205099 (mod 8388608): B = 9452274130 (mod 9663676416), clock 30, endpoint 1136835872 + 1162261467 z. -/
def route1054 : Chain :=
  ⟨⟨9452274130, 9663676416⟩, 30, [], 30⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9452274130 9663676416 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 8205139 (mod 8388608): B = 9452320210 (mod 9663676416), clock 30, endpoint 1136841419 + 1162261467 z. -/
def route1055 : Chain :=
  ⟨⟨9452320210, 9663676416⟩, 30, [], 30⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9452320210 9663676416 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 8205303 (mod 8388608): B = 9452509138 (mod 9663676416), clock 30, endpoint 378954713 + 387420489 z. -/
def route1056 : Chain :=
  ⟨⟨9452509138, 9663676416⟩, 30, [], 30⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9452509138 9663676416 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 8205379 (mod 8388608): B = 9452596690 (mod 9663676416), clock 30, endpoint 378958223 + 387420489 z. -/
def route1057 : Chain :=
  ⟨⟨9452596690, 9663676416⟩, 30, [], 30⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9452596690 9663676416 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 8205505 (mod 8388608): B = 9452741842 (mod 9663676416), clock 30, endpoint 1136892125 + 1162261467 z. -/
def route1058 : Chain :=
  ⟨⟨9452741842, 9663676416⟩, 30, [], 30⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9452741842 9663676416 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 8205619 (mod 8388608): B = 9452873170 (mod 9663676416), clock 30, endpoint 1136907920 + 1162261467 z. -/
def route1059 : Chain :=
  ⟨⟨9452873170, 9663676416⟩, 30, [], 30⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9452873170 9663676416 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 8205767 (mod 8388608): B = 9453043666 (mod 9663676416), clock 30, endpoint 378976142 + 387420489 z. -/
def route1060 : Chain :=
  ⟨⟨9453043666, 9663676416⟩, 30, [], 30⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9453043666 9663676416 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 8206063 (mod 8388608): B = 9453384658 (mod 9663676416), clock 30, endpoint 378989813 + 387420489 z. -/
def route1061 : Chain :=
  ⟨⟨9453384658, 9663676416⟩, 30, [], 30⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9453384658 9663676416 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 8206065 (mod 8388608): B = 9453386962 (mod 9663676416), clock 30, endpoint 126329969 + 129140163 z. -/
def route1062 : Chain :=
  ⟨⟨9453386962, 9663676416⟩, 30, [], 30⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9453386962 9663676416 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 8206136 (mod 8388608): B = 9453468754 (mod 9663676416), clock 30, endpoint 1136979551 + 1162261467 z. -/
def route1063 : Chain :=
  ⟨⟨9453468754, 9663676416⟩, 30, [], 30⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9453468754 9663676416 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 8206407 (mod 8388608): B = 9453780946 (mod 9663676416), clock 30, endpoint 126335234 + 129140163 z. -/
def route1064 : Chain :=
  ⟨⟨9453780946, 9663676416⟩, 30, [], 30⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9453780946 9663676416 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 8206440 (mod 8388608): B = 9453818962 (mod 9663676416), clock 30, endpoint 1137021671 + 1162261467 z. -/
def route1065 : Chain :=
  ⟨⟨9453818962, 9663676416⟩, 30, [], 30⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9453818962 9663676416 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 8206478 (mod 8388608): B = 9453862738 (mod 9663676416), clock 30, endpoint 1137026936 + 1162261467 z. -/
def route1066 : Chain :=
  ⟨⟨9453862738, 9663676416⟩, 30, [], 30⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9453862738 9663676416 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 8206782 (mod 8388608): B = 9454212946 (mod 9663676416), clock 30, endpoint 1137069056 + 1162261467 z. -/
def route1067 : Chain :=
  ⟨⟨9454212946, 9663676416⟩, 30, [], 30⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9454212946 9663676416 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 8206975 (mod 8388608): B = 9454435282 (mod 9663676416), clock 30, endpoint 379031933 + 387420489 z. -/
def route1068 : Chain :=
  ⟨⟨9454435282, 9663676416⟩, 30, [], 30⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9454435282 9663676416 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 8207318 (mod 8388608): B = 9454830418 (mod 9663676416), clock 30, endpoint 3411429959 + 3486784401 z. -/
def route1069 : Chain :=
  ⟨⟨9454830418, 9663676416⟩, 30, [], 30⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9454830418 9663676416 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 8207390 (mod 8388608): B = 9454913362 (mod 9663676416), clock 30, endpoint 1137153296 + 1162261467 z. -/
def route1070 : Chain :=
  ⟨⟨9454913362, 9663676416⟩, 30, [], 30⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9454913362 9663676416 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 8208107 (mod 8388608): B = 9455739346 (mod 9663676416), clock 30, endpoint 1137252638 + 1162261467 z. -/
def route1071 : Chain :=
  ⟨⟨9455739346, 9663676416⟩, 30, [], 30⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9455739346 9663676416 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 8208731 (mod 8388608): B = 9456458194 (mod 9663676416), clock 30, endpoint 379113032 + 387420489 z. -/
def route1072 : Chain :=
  ⟨⟨9456458194, 9663676416⟩, 30, [], 30⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9456458194 9663676416 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 8208858 (mod 8388608): B = 9456604498 (mod 9663676416), clock 30, endpoint 10236210209 + 10460353203 z. -/
def route1073 : Chain :=
  ⟨⟨9456604498, 9663676416⟩, 30, [], 30⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9456604498 9663676416 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 8208986 (mod 8388608): B = 9456751954 (mod 9663676416), clock 30, endpoint 3412123274 + 3486784401 z. -/
def route1074 : Chain :=
  ⟨⟨9456751954, 9663676416⟩, 30, [], 30⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9456751954 9663676416 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 8209349 (mod 8388608): B = 9457170130 (mod 9663676416), clock 30, endpoint 42126842 + 43046721 z. -/
def route1075 : Chain :=
  ⟨⟨9457170130, 9663676416⟩, 30, [], 30⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9457170130 9663676416 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 8209414 (mod 8388608): B = 9457245010 (mod 9663676416), clock 30, endpoint 379144577 + 387420489 z. -/
def route1076 : Chain :=
  ⟨⟨9457245010, 9663676416⟩, 30, [], 30⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9457245010 9663676416 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 8209571 (mod 8388608): B = 9457425874 (mod 9663676416), clock 30, endpoint 1137455480 + 1162261467 z. -/
def route1077 : Chain :=
  ⟨⟨9457425874, 9663676416⟩, 30, [], 30⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9457425874 9663676416 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 8210255 (mod 8388608): B = 9458213842 (mod 9663676416), clock 30, endpoint 1137550250 + 1162261467 z. -/
def route1078 : Chain :=
  ⟨⟨9458213842, 9663676416⟩, 30, [], 30⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9458213842 9663676416 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 8210383 (mod 8388608): B = 9458361298 (mod 9663676416), clock 30, endpoint 126396443 + 129140163 z. -/
def route1079 : Chain :=
  ⟨⟨9458361298, 9663676416⟩, 30, [], 30⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9458361298 9663676416 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 8210991 (mod 8388608): B = 9459061714 (mod 9663676416), clock 30, endpoint 126405803 + 129140163 z. -/
def route1080 : Chain :=
  ⟨⟨9459061714, 9663676416⟩, 30, [], 30⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9459061714 9663676416 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 8211300 (mod 8388608): B = 9459417682 (mod 9663676416), clock 30, endpoint 379231679 + 387420489 z. -/
def route1081 : Chain :=
  ⟨⟨9459417682, 9663676416⟩, 30, [], 30⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9459417682 9663676416 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 8211376 (mod 8388608): B = 9459505234 (mod 9663676416), clock 30, endpoint 379235189 + 387420489 z. -/
def route1082 : Chain :=
  ⟨⟨9459505234, 9663676416⟩, 30, [], 30⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9459505234 9663676416 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 8211399 (mod 8388608): B = 9459531730 (mod 9663676416), clock 30, endpoint 379236251 + 387420489 z. -/
def route1083 : Chain :=
  ⟨⟨9459531730, 9663676416⟩, 30, [], 30⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9459531730 9663676416 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 8211635 (mod 8388608): B = 9459803602 (mod 9663676416), clock 30, endpoint 3413224352 + 3486784401 z. -/
def route1084 : Chain :=
  ⟨⟨9459803602, 9663676416⟩, 30, [], 30⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9459803602 9663676416 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 8212098 (mod 8388608): B = 9460336978 (mod 9663676416), clock 30, endpoint 379268534 + 387420489 z. -/
def route1085 : Chain :=
  ⟨⟨9460336978, 9663676416⟩, 30, [], 30⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9460336978 9663676416 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 8212122 (mod 8388608): B = 9460364626 (mod 9663676416), clock 30, endpoint 1137808925 + 1162261467 z. -/
def route1086 : Chain :=
  ⟨⟨9460364626, 9663676416⟩, 30, [], 30⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9460364626 9663676416 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 8212131 (mod 8388608): B = 9460374994 (mod 9663676416), clock 30, endpoint 126423353 + 129140163 z. -/
def route1087 : Chain :=
  ⟨⟨9460374994, 9663676416⟩, 30, [], 30⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9460374994 9663676416 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 8212207 (mod 8388608): B = 9460462546 (mod 9663676416), clock 30, endpoint 126424523 + 129140163 z. -/
def route1088 : Chain :=
  ⟨⟨9460462546, 9663676416⟩, 30, [], 30⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9460462546 9663676416 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 8212359 (mod 8388608): B = 9460637650 (mod 9663676416), clock 30, endpoint 126426863 + 129140163 z. -/
def route1089 : Chain :=
  ⟨⟨9460637650, 9663676416⟩, 30, [], 30⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9460637650 9663676416 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 8212562 (mod 8388608): B = 9460871506 (mod 9663676416), clock 30, endpoint 379289963 + 387420489 z. -/
def route1090 : Chain :=
  ⟨⟨9460871506, 9663676416⟩, 30, [], 30⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9460871506 9663676416 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 8212585 (mod 8388608): B = 9460898002 (mod 9663676416), clock 30, endpoint 3413619227 + 3486784401 z. -/
def route1091 : Chain :=
  ⟨⟨9460898002, 9663676416⟩, 30, [], 30⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9460898002 9663676416 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 8212714 (mod 8388608): B = 9461046610 (mod 9663676416), clock 30, endpoint 379296983 + 387420489 z. -/
def route1092 : Chain :=
  ⟨⟨9461046610, 9663676416⟩, 30, [], 30⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9461046610 9663676416 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 8213352 (mod 8388608): B = 9461781586 (mod 9663676416), clock 30, endpoint 379326449 + 387420489 z. -/
def route1093 : Chain :=
  ⟨⟨9461781586, 9663676416⟩, 30, [], 30⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9461781586 9663676416 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 8213550 (mod 8388608): B = 9462009682 (mod 9663676416), clock 30, endpoint 379335593 + 387420489 z. -/
def route1094 : Chain :=
  ⟨⟨9462009682, 9663676416⟩, 30, [], 30⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9462009682 9663676416 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 8213554 (mod 8388608): B = 9462014290 (mod 9663676416), clock 30, endpoint 1138007333 + 1162261467 z. -/
def route1095 : Chain :=
  ⟨⟨9462014290, 9663676416⟩, 30, [], 30⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9462014290 9663676416 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 8213892 (mod 8388608): B = 9462403666 (mod 9663676416), clock 30, endpoint 379351388 + 387420489 z. -/
def route1096 : Chain :=
  ⟨⟨9462403666, 9663676416⟩, 30, [], 30⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9462403666 9663676416 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 8214272 (mod 8388608): B = 9462841426 (mod 9663676416), clock 30, endpoint 379368938 + 387420489 z. -/
def route1097 : Chain :=
  ⟨⟨9462841426, 9663676416⟩, 30, [], 30⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9462841426 9663676416 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 8214386 (mod 8388608): B = 9462972754 (mod 9663676416), clock 30, endpoint 379374203 + 387420489 z. -/
def route1098 : Chain :=
  ⟨⟨9462972754, 9663676416⟩, 30, [], 30⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9462972754 9663676416 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 8214641 (mod 8388608): B = 9463266514 (mod 9663676416), clock 30, endpoint 1138157939 + 1162261467 z. -/
def route1099 : Chain :=
  ⟨⟨9463266514, 9663676416⟩, 30, [], 30⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9463266514 9663676416 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 8214677 (mod 8388608): B = 9463307986 (mod 9663676416), clock 30, endpoint 126462548 + 129140163 z. -/
def route1100 : Chain :=
  ⟨⟨9463307986, 9663676416⟩, 30, [], 30⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9463307986 9663676416 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 8214846 (mod 8388608): B = 9463502674 (mod 9663676416), clock 30, endpoint 1138186343 + 1162261467 z. -/
def route1101 : Chain :=
  ⟨⟨9463502674, 9663676416⟩, 30, [], 30⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9463502674 9663676416 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 8214983 (mod 8388608): B = 9463660498 (mod 9663676416), clock 30, endpoint 1138205324 + 1162261467 z. -/
def route1102 : Chain :=
  ⟨⟨9463660498, 9663676416⟩, 30, [], 30⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9463660498 9663676416 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 8215070 (mod 8388608): B = 9463760722 (mod 9663676416), clock 30, endpoint 379405793 + 387420489 z. -/
def route1103 : Chain :=
  ⟨⟨9463760722, 9663676416⟩, 30, [], 30⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9463760722 9663676416 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 8215095 (mod 8388608): B = 9463789522 (mod 9663676416), clock 30, endpoint 126468983 + 129140163 z. -/
def route1104 : Chain :=
  ⟨⟨9463789522, 9663676416⟩, 30, [], 30⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9463789522 9663676416 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 8215473 (mod 8388608): B = 9464224978 (mod 9663676416), clock 30, endpoint 379424405 + 387420489 z. -/
def route1105 : Chain :=
  ⟨⟨9464224978, 9663676416⟩, 30, [], 30⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9464224978 9663676416 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 8215551 (mod 8388608): B = 9464314834 (mod 9663676416), clock 30, endpoint 126476003 + 129140163 z. -/
def route1106 : Chain :=
  ⟨⟨9464314834, 9663676416⟩, 30, [], 30⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9464314834 9663676416 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 8215606 (mod 8388608): B = 9464378194 (mod 9663676416), clock 30, endpoint 1138291643 + 1162261467 z. -/
def route1107 : Chain :=
  ⟨⟨9464378194, 9663676416⟩, 30, [], 30⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9464378194 9663676416 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 8215967 (mod 8388608): B = 9464794066 (mod 9663676416), clock 30, endpoint 379447220 + 387420489 z. -/
def route1108 : Chain :=
  ⟨⟨9464794066, 9663676416⟩, 30, [], 30⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9464794066 9663676416 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 8216114 (mod 8388608): B = 9464963410 (mod 9663676416), clock 30, endpoint 126484670 + 129140163 z. -/
def route1109 : Chain :=
  ⟨⟨9464963410, 9663676416⟩, 30, [], 30⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9464963410 9663676416 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 8216655 (mod 8388608): B = 9465586642 (mod 9663676416), clock 30, endpoint 1138436984 + 1162261467 z. -/
def route1110 : Chain :=
  ⟨⟨9465586642, 9663676416⟩, 30, [], 30⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9465586642 9663676416 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 8217140 (mod 8388608): B = 9466145362 (mod 9663676416), clock 30, endpoint 126500465 + 129140163 z. -/
def route1111 : Chain :=
  ⟨⟨9466145362, 9663676416⟩, 30, [], 30⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9466145362 9663676416 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 8217146 (mod 8388608): B = 9466152274 (mod 9663676416), clock 30, endpoint 1138505012 + 1162261467 z. -/
def route1112 : Chain :=
  ⟨⟨9466152274, 9663676416⟩, 30, [], 30⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9466152274 9663676416 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 8217458 (mod 8388608): B = 9466511698 (mod 9663676416), clock 30, endpoint 126505361 + 129140163 z. -/
def route1113 : Chain :=
  ⟨⟨9466511698, 9663676416⟩, 30, [], 30⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9466511698 9663676416 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 8217716 (mod 8388608): B = 9466808914 (mod 9663676416), clock 30, endpoint 1138583987 + 1162261467 z. -/
def route1114 : Chain :=
  ⟨⟨9466808914, 9663676416⟩, 30, [], 30⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9466808914 9663676416 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 8217776 (mod 8388608): B = 9466878034 (mod 9663676416), clock 30, endpoint 379530767 + 387420489 z. -/
def route1115 : Chain :=
  ⟨⟨9466878034, 9663676416⟩, 30, [], 30⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9466878034 9663676416 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 8217841 (mod 8388608): B = 9466952914 (mod 9663676416), clock 30, endpoint 10247411756 + 10460353203 z. -/
def route1116 : Chain :=
  ⟨⟨9466952914, 9663676416⟩, 30, [], 30⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9466952914 9663676416 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 8218582 (mod 8388608): B = 9467806546 (mod 9663676416), clock 30, endpoint 3416111921 + 3486784401 z. -/
def route1117 : Chain :=
  ⟨⟨9467806546, 9663676416⟩, 30, [], 30⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9467806546 9663676416 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 8219038 (mod 8388608): B = 9468331858 (mod 9663676416), clock 30, endpoint 3416301461 + 3486784401 z. -/
def route1118 : Chain :=
  ⟨⟨9468331858, 9663676416⟩, 30, [], 30⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9468331858 9663676416 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 8219045 (mod 8388608): B = 9468339922 (mod 9663676416), clock 30, endpoint 379589375 + 387420489 z. -/
def route1119 : Chain :=
  ⟨⟨9468339922, 9663676416⟩, 30, [], 30⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9468339922 9663676416 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 8219078 (mod 8388608): B = 9468377938 (mod 9663676416), clock 30, endpoint 126530300 + 129140163 z. -/
def route1120 : Chain :=
  ⟨⟨9468377938, 9663676416⟩, 30, [], 30⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9468377938 9663676416 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 8220223 (mod 8388608): B = 9469696978 (mod 9663676416), clock 30, endpoint 379643780 + 387420489 z. -/
def route1121 : Chain :=
  ⟨⟨9469696978, 9663676416⟩, 30, [], 30⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9469696978 9663676416 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 8220230 (mod 8388608): B = 9469705042 (mod 9663676416), clock 30, endpoint 379644104 + 387420489 z. -/
def route1122 : Chain :=
  ⟨⟨9469705042, 9663676416⟩, 30, [], 30⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9469705042 9663676416 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 8220400 (mod 8388608): B = 9469900882 (mod 9663676416), clock 30, endpoint 42183551 + 43046721 z. -/
def route1123 : Chain :=
  ⟨⟨9469900882, 9663676416⟩, 30, [], 30⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9469900882 9663676416 :=
  path (face J) hinv route1123 (by decide +kernel)

/-- n = 8220560 (mod 8388608): B = 9470085202 (mod 9663676416), clock 30, endpoint 126553115 + 129140163 z. -/
def route1124 : Chain :=
  ⟨⟨9470085202, 9663676416⟩, 30, [], 30⟩

theorem line1124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9470085202 9663676416 :=
  path (face J) hinv route1124 (by decide +kernel)

/-- n = 8220690 (mod 8388608): B = 9470234962 (mod 9663676416), clock 30, endpoint 3416988125 + 3486784401 z. -/
def route1125 : Chain :=
  ⟨⟨9470234962, 9663676416⟩, 30, [], 30⟩

theorem line1125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9470234962 9663676416 :=
  path (face J) hinv route1125 (by decide +kernel)

/-- n = 8220767 (mod 8388608): B = 9470323666 (mod 9663676416), clock 30, endpoint 1139006711 + 1162261467 z. -/
def route1126 : Chain :=
  ⟨⟨9470323666, 9663676416⟩, 30, [], 30⟩

theorem line1126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9470323666 9663676416 :=
  path (face J) hinv route1126 (by decide +kernel)

/-- n = 8220931 (mod 8388608): B = 9470512594 (mod 9663676416), clock 30, endpoint 1139029433 + 1162261467 z. -/
def route1127 : Chain :=
  ⟨⟨9470512594, 9663676416⟩, 30, [], 30⟩

theorem line1127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9470512594 9663676416 :=
  path (face J) hinv route1127 (by decide +kernel)

/-- n = 8221778 (mod 8388608): B = 9471488338 (mod 9663676416), clock 30, endpoint 1139146787 + 1162261467 z. -/
def route1128 : Chain :=
  ⟨⟨9471488338, 9663676416⟩, 30, [], 30⟩

theorem line1128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9471488338 9663676416 :=
  path (face J) hinv route1128 (by decide +kernel)

/-- n = 8222017 (mod 8388608): B = 9471763666 (mod 9663676416), clock 30, endpoint 379726634 + 387420489 z. -/
def route1129 : Chain :=
  ⟨⟨9471763666, 9663676416⟩, 30, [], 30⟩

theorem line1129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9471763666 9663676416 :=
  path (face J) hinv route1129 (by decide +kernel)

/-- n = 8222123 (mod 8388608): B = 9471885778 (mod 9663676416), clock 30, endpoint 379731530 + 387420489 z. -/
def route1130 : Chain :=
  ⟨⟨9471885778, 9663676416⟩, 30, [], 30⟩

theorem line1130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9471885778 9663676416 :=
  path (face J) hinv route1130 (by decide +kernel)

/-- n = 8222331 (mod 8388608): B = 9472125394 (mod 9663676416), clock 30, endpoint 42193460 + 43046721 z. -/
def route1131 : Chain :=
  ⟨⟨9472125394, 9663676416⟩, 30, [], 30⟩

theorem line1131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9472125394 9663676416 :=
  path (face J) hinv route1131 (by decide +kernel)

/-- n = 8222766 (mod 8388608): B = 9472626514 (mod 9663676416), clock 30, endpoint 1139283677 + 1162261467 z. -/
def route1132 : Chain :=
  ⟨⟨9472626514, 9663676416⟩, 30, [], 30⟩

theorem line1132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9472626514 9663676416 :=
  path (face J) hinv route1132 (by decide +kernel)

/-- n = 8222770 (mod 8388608): B = 9472631122 (mod 9663676416), clock 30, endpoint 3417852692 + 3486784401 z. -/
def route1133 : Chain :=
  ⟨⟨9472631122, 9663676416⟩, 30, [], 30⟩

theorem line1133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9472631122 9663676416 :=
  path (face J) hinv route1133 (by decide +kernel)

/-- n = 8222933 (mod 8388608): B = 9472818898 (mod 9663676416), clock 30, endpoint 1139306816 + 1162261467 z. -/
def route1134 : Chain :=
  ⟨⟨9472818898, 9663676416⟩, 30, [], 30⟩

theorem line1134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9472818898 9663676416 :=
  path (face J) hinv route1134 (by decide +kernel)

/-- n = 8223023 (mod 8388608): B = 9472922578 (mod 9663676416), clock 30, endpoint 1139319290 + 1162261467 z. -/
def route1135 : Chain :=
  ⟨⟨9472922578, 9663676416⟩, 30, [], 30⟩

theorem line1135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9472922578 9663676416 :=
  path (face J) hinv route1135 (by decide +kernel)

/-- n = 8223150 (mod 8388608): B = 9473068882 (mod 9663676416), clock 30, endpoint 3418010642 + 3486784401 z. -/
def route1136 : Chain :=
  ⟨⟨9473068882, 9663676416⟩, 30, [], 30⟩

theorem line1136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9473068882 9663676416 :=
  path (face J) hinv route1136 (by decide +kernel)

/-- n = 8223256 (mod 8388608): B = 9473190994 (mod 9663676416), clock 30, endpoint 379783856 + 387420489 z. -/
def route1137 : Chain :=
  ⟨⟨9473190994, 9663676416⟩, 30, [], 30⟩

theorem line1137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9473190994 9663676416 :=
  path (face J) hinv route1137 (by decide +kernel)

/-- n = 8223598 (mod 8388608): B = 9473584978 (mod 9663676416), clock 30, endpoint 379799651 + 387420489 z. -/
def route1138 : Chain :=
  ⟨⟨9473584978, 9663676416⟩, 30, [], 30⟩

theorem line1138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9473584978 9663676416 :=
  path (face J) hinv route1138 (by decide +kernel)

/-- n = 8223614 (mod 8388608): B = 9473603410 (mod 9663676416), clock 30, endpoint 126600131 + 129140163 z. -/
def route1139 : Chain :=
  ⟨⟨9473603410, 9663676416⟩, 30, [], 30⟩

theorem line1139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9473603410 9663676416 :=
  path (face J) hinv route1139 (by decide +kernel)

/-- n = 8224054 (mod 8388608): B = 9474110290 (mod 9663676416), clock 30, endpoint 379820711 + 387420489 z. -/
def route1140 : Chain :=
  ⟨⟨9474110290, 9663676416⟩, 30, [], 30⟩

theorem line1140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9474110290 9663676416 :=
  path (face J) hinv route1140 (by decide +kernel)

/-- n = 8224175 (mod 8388608): B = 9474249682 (mod 9663676416), clock 30, endpoint 379826300 + 387420489 z. -/
def route1141 : Chain :=
  ⟨⟨9474249682, 9663676416⟩, 30, [], 30⟩

theorem line1141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9474249682 9663676416 :=
  path (face J) hinv route1141 (by decide +kernel)

/-- n = 8224497 (mod 8388608): B = 9474620626 (mod 9663676416), clock 30, endpoint 42204575 + 43046721 z. -/
def route1142 : Chain :=
  ⟨⟨9474620626, 9663676416⟩, 30, [], 30⟩

theorem line1142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9474620626 9663676416 :=
  path (face J) hinv route1142 (by decide +kernel)

/-- n = 8224666 (mod 8388608): B = 9474815314 (mod 9663676416), clock 30, endpoint 3418640777 + 3486784401 z. -/
def route1143 : Chain :=
  ⟨⟨9474815314, 9663676416⟩, 30, [], 30⟩

theorem line1143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9474815314 9663676416 :=
  path (face J) hinv route1143 (by decide +kernel)

/-- n = 8224867 (mod 8388608): B = 9475046866 (mod 9663676416), clock 30, endpoint 42206474 + 43046721 z. -/
def route1144 : Chain :=
  ⟨⟨9475046866, 9663676416⟩, 30, [], 30⟩

theorem line1144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9475046866 9663676416 :=
  path (face J) hinv route1144 (by decide +kernel)

/-- n = 8225181 (mod 8388608): B = 9475408594 (mod 9663676416), clock 30, endpoint 42208085 + 43046721 z. -/
def route1145 : Chain :=
  ⟨⟨9475408594, 9663676416⟩, 30, [], 30⟩

theorem line1145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9475408594 9663676416 :=
  path (face J) hinv route1145 (by decide +kernel)

/-- n = 8225715 (mod 8388608): B = 9476023762 (mod 9663676416), clock 30, endpoint 1139692268 + 1162261467 z. -/
def route1146 : Chain :=
  ⟨⟨9476023762, 9663676416⟩, 30, [], 30⟩

theorem line1146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9476023762 9663676416 :=
  path (face J) hinv route1146 (by decide +kernel)

/-- n = 8226025 (mod 8388608): B = 9476380882 (mod 9663676416), clock 30, endpoint 126637247 + 129140163 z. -/
def route1147 : Chain :=
  ⟨⟨9476380882, 9663676416⟩, 30, [], 30⟩

theorem line1147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9476380882 9663676416 :=
  path (face J) hinv route1147 (by decide +kernel)

/-- n = 8226047 (mod 8388608): B = 9476406226 (mod 9663676416), clock 30, endpoint 1139738267 + 1162261467 z. -/
def route1148 : Chain :=
  ⟨⟨9476406226, 9663676416⟩, 30, [], 30⟩

theorem line1148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9476406226 9663676416 :=
  path (face J) hinv route1148 (by decide +kernel)

/-- n = 8226087 (mod 8388608): B = 9476452306 (mod 9663676416), clock 30, endpoint 1139743811 + 1162261467 z. -/
def route1149 : Chain :=
  ⟨⟨9476452306, 9663676416⟩, 30, [], 30⟩

theorem line1149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9476452306 9663676416 :=
  path (face J) hinv route1149 (by decide +kernel)

/-- n = 8226139 (mod 8388608): B = 9476512210 (mod 9663676416), clock 30, endpoint 126639002 + 129140163 z. -/
def route1150 : Chain :=
  ⟨⟨9476512210, 9663676416⟩, 30, [], 30⟩

theorem line1150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9476512210 9663676416 :=
  path (face J) hinv route1150 (by decide +kernel)

/-- n = 8226448 (mod 8388608): B = 9476868178 (mod 9663676416), clock 30, endpoint 379931276 + 387420489 z. -/
def route1151 : Chain :=
  ⟨⟨9476868178, 9663676416⟩, 30, [], 30⟩

theorem line1151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9476868178 9663676416 :=
  path (face J) hinv route1151 (by decide +kernel)

/-- n = 8228053 (mod 8388608): B = 9478717138 (mod 9663676416), clock 30, endpoint 126668468 + 129140163 z. -/
def route1152 : Chain :=
  ⟨⟨9478717138, 9663676416⟩, 30, [], 30⟩

theorem line1152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9478717138 9663676416 :=
  path (face J) hinv route1152 (by decide +kernel)

/-- n = 8228394 (mod 8388608): B = 9479109970 (mod 9663676416), clock 30, endpoint 380021150 + 387420489 z. -/
def route1153 : Chain :=
  ⟨⟨9479109970, 9663676416⟩, 30, [], 30⟩

theorem line1153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9479109970 9663676416 :=
  path (face J) hinv route1153 (by decide +kernel)

/-- n = 8228882 (mod 8388608): B = 9479672146 (mod 9663676416), clock 30, endpoint 1140131063 + 1162261467 z. -/
def route1154 : Chain :=
  ⟨⟨9479672146, 9663676416⟩, 30, [], 30⟩

theorem line1154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9479672146 9663676416 :=
  path (face J) hinv route1154 (by decide +kernel)

/-- n = 8228956 (mod 8388608): B = 9479757394 (mod 9663676416), clock 30, endpoint 380047106 + 387420489 z. -/
def route1155 : Chain :=
  ⟨⟨9479757394, 9663676416⟩, 30, [], 30⟩

theorem line1155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9479757394 9663676416 :=
  path (face J) hinv route1155 (by decide +kernel)

/-- n = 8229184 (mod 8388608): B = 9480020050 (mod 9663676416), clock 30, endpoint 380057636 + 387420489 z. -/
def route1156 : Chain :=
  ⟨⟨9480020050, 9663676416⟩, 30, [], 30⟩

theorem line1156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9480020050 9663676416 :=
  path (face J) hinv route1156 (by decide +kernel)

/-- n = 8229428 (mod 8388608): B = 9480301138 (mod 9663676416), clock 30, endpoint 3420620138 + 3486784401 z. -/
def route1157 : Chain :=
  ⟨⟨9480301138, 9663676416⟩, 30, [], 30⟩

theorem line1157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9480301138 9663676416 :=
  path (face J) hinv route1157 (by decide +kernel)

/-- n = 8229610 (mod 8388608): B = 9480510802 (mod 9663676416), clock 30, endpoint 380077310 + 387420489 z. -/
def route1158 : Chain :=
  ⟨⟨9480510802, 9663676416⟩, 30, [], 30⟩

theorem line1158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9480510802 9663676416 :=
  path (face J) hinv route1158 (by decide +kernel)

/-- n = 8229800 (mod 8388608): B = 9480729682 (mod 9663676416), clock 30, endpoint 380086085 + 387420489 z. -/
def route1159 : Chain :=
  ⟨⟨9480729682, 9663676416⟩, 30, [], 30⟩

theorem line1159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9480729682 9663676416 :=
  path (face J) hinv route1159 (by decide +kernel)

/-- n = 8229982 (mod 8388608): B = 9480939346 (mod 9663676416), clock 30, endpoint 380094491 + 387420489 z. -/
def route1160 : Chain :=
  ⟨⟨9480939346, 9663676416⟩, 30, [], 30⟩

theorem line1160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9480939346 9663676416 :=
  path (face J) hinv route1160 (by decide +kernel)

/-- n = 8230015 (mod 8388608): B = 9480977362 (mod 9663676416), clock 30, endpoint 126698672 + 129140163 z. -/
def route1161 : Chain :=
  ⟨⟨9480977362, 9663676416⟩, 30, [], 30⟩

theorem line1161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9480977362 9663676416 :=
  path (face J) hinv route1161 (by decide +kernel)

/-- n = 8230055 (mod 8388608): B = 9481023442 (mod 9663676416), clock 30, endpoint 1140293585 + 1162261467 z. -/
def route1162 : Chain :=
  ⟨⟨9481023442, 9663676416⟩, 30, [], 30⟩

theorem line1162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9481023442 9663676416 :=
  path (face J) hinv route1162 (by decide +kernel)

/-- n = 8230131 (mod 8388608): B = 9481110994 (mod 9663676416), clock 30, endpoint 1140304115 + 1162261467 z. -/
def route1163 : Chain :=
  ⟨⟨9481110994, 9663676416⟩, 30, [], 30⟩

theorem line1163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9481110994 9663676416 :=
  path (face J) hinv route1163 (by decide +kernel)

/-- n = 8230210 (mod 8388608): B = 9481202002 (mod 9663676416), clock 30, endpoint 380105021 + 387420489 z. -/
def route1164 : Chain :=
  ⟨⟨9481202002, 9663676416⟩, 30, [], 30⟩

theorem line1164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9481202002 9663676416 :=
  path (face J) hinv route1164 (by decide +kernel)

/-- n = 8230355 (mod 8388608): B = 9481369042 (mod 9663676416), clock 30, endpoint 3421005455 + 3486784401 z. -/
def route1165 : Chain :=
  ⟨⟨9481369042, 9663676416⟩, 30, [], 30⟩

theorem line1165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9481369042 9663676416 :=
  path (face J) hinv route1165 (by decide +kernel)

/-- n = 8230772 (mod 8388608): B = 9481849426 (mod 9663676416), clock 30, endpoint 1140392927 + 1162261467 z. -/
def route1166 : Chain :=
  ⟨⟨9481849426, 9663676416⟩, 30, [], 30⟩

theorem line1166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9481849426 9663676416 :=
  path (face J) hinv route1166 (by decide +kernel)

/-- n = 8230788 (mod 8388608): B = 9481867858 (mod 9663676416), clock 30, endpoint 380131715 + 387420489 z. -/
def route1167 : Chain :=
  ⟨⟨9481867858, 9663676416⟩, 30, [], 30⟩

theorem line1167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9481867858 9663676416 :=
  path (face J) hinv route1167 (by decide +kernel)

/-- n = 8231016 (mod 8388608): B = 9482130514 (mod 9663676416), clock 30, endpoint 380142245 + 387420489 z. -/
def route1168 : Chain :=
  ⟨⟨9482130514, 9663676416⟩, 30, [], 30⟩

theorem line1168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9482130514 9663676416 :=
  path (face J) hinv route1168 (by decide +kernel)

/-- n = 8231039 (mod 8388608): B = 9482157010 (mod 9663676416), clock 30, endpoint 3421289765 + 3486784401 z. -/
def route1169 : Chain :=
  ⟨⟨9482157010, 9663676416⟩, 30, [], 30⟩

theorem line1169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9482157010 9663676416 :=
  path (face J) hinv route1169 (by decide +kernel)

/-- n = 8231043 (mod 8388608): B = 9482161618 (mod 9663676416), clock 30, endpoint 1140430475 + 1162261467 z. -/
def route1170 : Chain :=
  ⟨⟨9482161618, 9663676416⟩, 30, [], 30⟩

theorem line1170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9482161618 9663676416 :=
  path (face J) hinv route1170 (by decide +kernel)

/-- n = 8231053 (mod 8388608): B = 9482173138 (mod 9663676416), clock 30, endpoint 380143955 + 387420489 z. -/
def route1171 : Chain :=
  ⟨⟨9482173138, 9663676416⟩, 30, [], 30⟩

theorem line1171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9482173138 9663676416 :=
  path (face J) hinv route1171 (by decide +kernel)

/-- n = 8231358 (mod 8388608): B = 9482524498 (mod 9663676416), clock 30, endpoint 380158040 + 387420489 z. -/
def route1172 : Chain :=
  ⟨⟨9482524498, 9663676416⟩, 30, [], 30⟩

theorem line1172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9482524498 9663676416 :=
  path (face J) hinv route1172 (by decide +kernel)

/-- n = 8231395 (mod 8388608): B = 9482567122 (mod 9663676416), clock 30, endpoint 380159750 + 387420489 z. -/
def route1173 : Chain :=
  ⟨⟨9482567122, 9663676416⟩, 30, [], 30⟩

theorem line1173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9482567122 9663676416 :=
  path (face J) hinv route1173 (by decide +kernel)

/-- n = 8231647 (mod 8388608): B = 9482857426 (mod 9663676416), clock 30, endpoint 380171387 + 387420489 z. -/
def route1174 : Chain :=
  ⟨⟨9482857426, 9663676416⟩, 30, [], 30⟩

theorem line1174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9482857426 9663676416 :=
  path (face J) hinv route1174 (by decide +kernel)

/-- n = 8232015 (mod 8388608): B = 9483281362 (mod 9663676416), clock 30, endpoint 1140565151 + 1162261467 z. -/
def route1175 : Chain :=
  ⟨⟨9483281362, 9663676416⟩, 30, [], 30⟩

theorem line1175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9483281362 9663676416 :=
  path (face J) hinv route1175 (by decide +kernel)

/-- n = 8232744 (mod 8388608): B = 9484121170 (mod 9663676416), clock 30, endpoint 126740684 + 129140163 z. -/
def route1176 : Chain :=
  ⟨⟨9484121170, 9663676416⟩, 30, [], 30⟩

theorem line1176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9484121170 9663676416 :=
  path (face J) hinv route1176 (by decide +kernel)

/-- n = 8233298 (mod 8388608): B = 9484759378 (mod 9663676416), clock 30, endpoint 1140742910 + 1162261467 z. -/
def route1177 : Chain :=
  ⟨⟨9484759378, 9663676416⟩, 30, [], 30⟩

theorem line1177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9484759378 9663676416 :=
  path (face J) hinv route1177 (by decide +kernel)

/-- n = 8233395 (mod 8388608): B = 9484871122 (mod 9663676416), clock 30, endpoint 380252117 + 387420489 z. -/
def route1178 : Chain :=
  ⟨⟨9484871122, 9663676416⟩, 30, [], 30⟩

theorem line1178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9484871122 9663676416 :=
  path (face J) hinv route1178 (by decide +kernel)

/-- n = 8233586 (mod 8388608): B = 9485091154 (mod 9663676416), clock 30, endpoint 1140782813 + 1162261467 z. -/
def route1179 : Chain :=
  ⟨⟨9485091154, 9663676416⟩, 30, [], 30⟩

theorem line1179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9485091154 9663676416 :=
  path (face J) hinv route1179 (by decide +kernel)

/-- n = 8233630 (mod 8388608): B = 9485141842 (mod 9663676416), clock 30, endpoint 10267100183 + 10460353203 z. -/
def route1180 : Chain :=
  ⟨⟨9485141842, 9663676416⟩, 30, [], 30⟩

theorem line1180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9485141842 9663676416 :=
  path (face J) hinv route1180 (by decide +kernel)

/-- n = 8233806 (mod 8388608): B = 9485344594 (mod 9663676416), clock 30, endpoint 3422439884 + 3486784401 z. -/
def route1181 : Chain :=
  ⟨⟨9485344594, 9663676416⟩, 30, [], 30⟩

theorem line1181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9485344594 9663676416 :=
  path (face J) hinv route1181 (by decide +kernel)

/-- n = 8233896 (mod 8388608): B = 9485448274 (mod 9663676416), clock 30, endpoint 380275256 + 387420489 z. -/
def route1182 : Chain :=
  ⟨⟨9485448274, 9663676416⟩, 30, [], 30⟩

theorem line1182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9485448274 9663676416 :=
  path (face J) hinv route1182 (by decide +kernel)

/-- n = 8234072 (mod 8388608): B = 9485651026 (mod 9663676416), clock 30, endpoint 3422550449 + 3486784401 z. -/
def route1183 : Chain :=
  ⟨⟨9485651026, 9663676416⟩, 30, [], 30⟩

theorem line1183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9485651026 9663676416 :=
  path (face J) hinv route1183 (by decide +kernel)

/-- n = 8234226 (mod 8388608): B = 9485828434 (mod 9663676416), clock 30, endpoint 126763499 + 129140163 z. -/
def route1184 : Chain :=
  ⟨⟨9485828434, 9663676416⟩, 30, [], 30⟩

theorem line1184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9485828434 9663676416 :=
  path (face J) hinv route1184 (by decide +kernel)

/-- n = 8235430 (mod 8388608): B = 9487215442 (mod 9663676416), clock 30, endpoint 3423114911 + 3486784401 z. -/
def route1185 : Chain :=
  ⟨⟨9487215442, 9663676416⟩, 30, [], 30⟩

theorem line1185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9487215442 9663676416 :=
  path (face J) hinv route1185 (by decide +kernel)

/-- n = 8235872 (mod 8388608): B = 9487724626 (mod 9663676416), clock 30, endpoint 1141099544 + 1162261467 z. -/
def route1186 : Chain :=
  ⟨⟨9487724626, 9663676416⟩, 30, [], 30⟩

theorem line1186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9487724626 9663676416 :=
  path (face J) hinv route1186 (by decide +kernel)

/-- n = 8236090 (mod 8388608): B = 9487975762 (mod 9663676416), clock 30, endpoint 1141129748 + 1162261467 z. -/
def route1187 : Chain :=
  ⟨⟨9487975762, 9663676416⟩, 30, [], 30⟩

theorem line1187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9487975762 9663676416 :=
  path (face J) hinv route1187 (by decide +kernel)

/-- n = 8236453 (mod 8388608): B = 9488393938 (mod 9663676416), clock 30, endpoint 42265928 + 43046721 z. -/
def route1188 : Chain :=
  ⟨⟨9488393938, 9663676416⟩, 30, [], 30⟩

theorem line1188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9488393938 9663676416 :=
  path (face J) hinv route1188 (by decide +kernel)

/-- n = 8236754 (mod 8388608): B = 9488740690 (mod 9663676416), clock 30, endpoint 3423665240 + 3486784401 z. -/
def route1189 : Chain :=
  ⟨⟨9488740690, 9663676416⟩, 30, [], 30⟩

theorem line1189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9488740690 9663676416 :=
  path (face J) hinv route1189 (by decide +kernel)

/-- n = 8237005 (mod 8388608): B = 9489029842 (mod 9663676416), clock 30, endpoint 380418842 + 387420489 z. -/
def route1190 : Chain :=
  ⟨⟨9489029842, 9663676416⟩, 30, [], 30⟩

theorem line1190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9489029842 9663676416 :=
  path (face J) hinv route1190 (by decide +kernel)

/-- n = 8237105 (mod 8388608): B = 9489145042 (mod 9663676416), clock 30, endpoint 1141270379 + 1162261467 z. -/
def route1191 : Chain :=
  ⟨⟨9489145042, 9663676416⟩, 30, [], 30⟩

theorem line1191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9489145042 9663676416 :=
  path (face J) hinv route1191 (by decide +kernel)

/-- n = 8237251 (mod 8388608): B = 9489313234 (mod 9663676416), clock 30, endpoint 42270023 + 43046721 z. -/
def route1192 : Chain :=
  ⟨⟨9489313234, 9663676416⟩, 30, [], 30⟩

theorem line1192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9489313234 9663676416 :=
  path (face J) hinv route1192 (by decide +kernel)

/-- n = 8237610 (mod 8388608): B = 9489726802 (mod 9663676416), clock 30, endpoint 1141340348 + 1162261467 z. -/
def route1193 : Chain :=
  ⟨⟨9489726802, 9663676416⟩, 30, [], 30⟩

theorem line1193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9489726802 9663676416 :=
  path (face J) hinv route1193 (by decide +kernel)

/-- n = 8237739 (mod 8388608): B = 9489875410 (mod 9663676416), clock 30, endpoint 1141358222 + 1162261467 z. -/
def route1194 : Chain :=
  ⟨⟨9489875410, 9663676416⟩, 30, [], 30⟩

theorem line1194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9489875410 9663676416 :=
  path (face J) hinv route1194 (by decide +kernel)

/-- n = 8237762 (mod 8388608): B = 9489901906 (mod 9663676416), clock 30, endpoint 1141361408 + 1162261467 z. -/
def route1195 : Chain :=
  ⟨⟨9489901906, 9663676416⟩, 30, [], 30⟩

theorem line1195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9489901906 9663676416 :=
  path (face J) hinv route1195 (by decide +kernel)

/-- n = 8237811 (mod 8388608): B = 9489958354 (mod 9663676416), clock 30, endpoint 380456066 + 387420489 z. -/
def route1196 : Chain :=
  ⟨⟨9489958354, 9663676416⟩, 30, [], 30⟩

theorem line1196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9489958354 9663676416 :=
  path (face J) hinv route1196 (by decide +kernel)

/-- n = 8238039 (mod 8388608): B = 9490221010 (mod 9663676416), clock 30, endpoint 380466596 + 387420489 z. -/
def route1197 : Chain :=
  ⟨⟨9490221010, 9663676416⟩, 30, [], 30⟩

theorem line1197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9490221010 9663676416 :=
  path (face J) hinv route1197 (by decide +kernel)

/-- n = 8238066 (mod 8388608): B = 9490252114 (mod 9663676416), clock 30, endpoint 1141403528 + 1162261467 z. -/
def route1198 : Chain :=
  ⟨⟨9490252114, 9663676416⟩, 30, [], 30⟩

theorem line1198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9490252114 9663676416 :=
  path (face J) hinv route1198 (by decide +kernel)

/-- n = 8238277 (mod 8388608): B = 9490495186 (mod 9663676416), clock 30, endpoint 42275288 + 43046721 z. -/
def route1199 : Chain :=
  ⟨⟨9490495186, 9663676416⟩, 30, [], 30⟩

theorem line1199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9490495186 9663676416 :=
  path (face J) hinv route1199 (by decide +kernel)

/-- n = 8238298 (mod 8388608): B = 9490519378 (mod 9663676416), clock 30, endpoint 3424307015 + 3486784401 z. -/
def route1200 : Chain :=
  ⟨⟨9490519378, 9663676416⟩, 30, [], 30⟩

theorem line1200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9490519378 9663676416 :=
  path (face J) hinv route1200 (by decide +kernel)

/-- n = 8238309 (mod 8388608): B = 9490532050 (mod 9663676416), clock 30, endpoint 1141437197 + 1162261467 z. -/
def route1201 : Chain :=
  ⟨⟨9490532050, 9663676416⟩, 30, [], 30⟩

theorem line1201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9490532050 9663676416 :=
  path (face J) hinv route1201 (by decide +kernel)

/-- n = 8238456 (mod 8388608): B = 9490701394 (mod 9663676416), clock 30, endpoint 380485856 + 387420489 z. -/
def route1202 : Chain :=
  ⟨⟨9490701394, 9663676416⟩, 30, [], 30⟩

theorem line1202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9490701394 9663676416 :=
  path (face J) hinv route1202 (by decide +kernel)

/-- n = 8238474 (mod 8388608): B = 9490722130 (mod 9663676416), clock 30, endpoint 1141460057 + 1162261467 z. -/
def route1203 : Chain :=
  ⟨⟨9490722130, 9663676416⟩, 30, [], 30⟩

theorem line1203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9490722130 9663676416 :=
  path (face J) hinv route1203 (by decide +kernel)

/-- n = 8238805 (mod 8388608): B = 9491103442 (mod 9663676416), clock 30, endpoint 380501975 + 387420489 z. -/
def route1204 : Chain :=
  ⟨⟨9491103442, 9663676416⟩, 30, [], 30⟩

theorem line1204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9491103442 9663676416 :=
  path (face J) hinv route1204 (by decide +kernel)

/-- n = 8239016 (mod 8388608): B = 9491346514 (mod 9663676416), clock 30, endpoint 1141535153 + 1162261467 z. -/
def route1205 : Chain :=
  ⟨⟨9491346514, 9663676416⟩, 30, [], 30⟩

theorem line1205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9491346514 9663676416 :=
  path (face J) hinv route1205 (by decide +kernel)

/-- n = 8239096 (mod 8388608): B = 9491438674 (mod 9663676416), clock 30, endpoint 3424638710 + 3486784401 z. -/
def route1206 : Chain :=
  ⟨⟨9491438674, 9663676416⟩, 30, [], 30⟩

theorem line1206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9491438674 9663676416 :=
  path (face J) hinv route1206 (by decide +kernel)

/-- n = 8239369 (mod 8388608): B = 9491753170 (mod 9663676416), clock 30, endpoint 380528021 + 387420489 z. -/
def route1207 : Chain :=
  ⟨⟨9491753170, 9663676416⟩, 30, [], 30⟩

theorem line1207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9491753170 9663676416 :=
  path (face J) hinv route1207 (by decide +kernel)

/-- n = 8239449 (mod 8388608): B = 9491845330 (mod 9663676416), clock 30, endpoint 1141595147 + 1162261467 z. -/
def route1208 : Chain :=
  ⟨⟨9491845330, 9663676416⟩, 30, [], 30⟩

theorem line1208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9491845330 9663676416 :=
  path (face J) hinv route1208 (by decide +kernel)

/-- n = 8239544 (mod 8388608): B = 9491954770 (mod 9663676416), clock 30, endpoint 380536103 + 387420489 z. -/
def route1209 : Chain :=
  ⟨⟨9491954770, 9663676416⟩, 30, [], 30⟩

theorem line1209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9491954770 9663676416 :=
  path (face J) hinv route1209 (by decide +kernel)

/-- n = 8239635 (mod 8388608): B = 9492059602 (mod 9663676416), clock 30, endpoint 380540306 + 387420489 z. -/
def route1210 : Chain :=
  ⟨⟨9492059602, 9663676416⟩, 30, [], 30⟩

theorem line1210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9492059602 9663676416 :=
  path (face J) hinv route1210 (by decide +kernel)

/-- n = 8239662 (mod 8388608): B = 9492090706 (mod 9663676416), clock 30, endpoint 1141624658 + 1162261467 z. -/
def route1211 : Chain :=
  ⟨⟨9492090706, 9663676416⟩, 30, [], 30⟩

theorem line1211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9492090706 9663676416 :=
  path (face J) hinv route1211 (by decide +kernel)

/-- n = 8239667 (mod 8388608): B = 9492096466 (mod 9663676416), clock 30, endpoint 126847262 + 129140163 z. -/
def route1212 : Chain :=
  ⟨⟨9492096466, 9663676416⟩, 30, [], 30⟩

theorem line1212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9492096466 9663676416 :=
  path (face J) hinv route1212 (by decide +kernel)

/-- n = 8240007 (mod 8388608): B = 9492488146 (mod 9663676416), clock 30, endpoint 380557487 + 387420489 z. -/
def route1213 : Chain :=
  ⟨⟨9492488146, 9663676416⟩, 30, [], 30⟩

theorem line1213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9492488146 9663676416 :=
  path (face J) hinv route1213 (by decide +kernel)

/-- n = 8240198 (mod 8388608): B = 9492708178 (mod 9663676416), clock 30, endpoint 3425096765 + 3486784401 z. -/
def route1214 : Chain :=
  ⟨⟨9492708178, 9663676416⟩, 30, [], 30⟩

theorem line1214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9492708178 9663676416 :=
  path (face J) hinv route1214 (by decide +kernel)

/-- n = 8240450 (mod 8388608): B = 9492998482 (mod 9663676416), clock 30, endpoint 1141733837 + 1162261467 z. -/
def route1215 : Chain :=
  ⟨⟨9492998482, 9663676416⟩, 30, [], 30⟩

theorem line1215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9492998482 9663676416 :=
  path (face J) hinv route1215 (by decide +kernel)

/-- n = 8240471 (mod 8388608): B = 9493022674 (mod 9663676416), clock 30, endpoint 380578916 + 387420489 z. -/
def route1216 : Chain :=
  ⟨⟨9493022674, 9663676416⟩, 30, [], 30⟩

theorem line1216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9493022674 9663676416 :=
  path (face J) hinv route1216 (by decide +kernel)

/-- n = 8240615 (mod 8388608): B = 9493188562 (mod 9663676416), clock 30, endpoint 3425270105 + 3486784401 z. -/
def route1217 : Chain :=
  ⟨⟨9493188562, 9663676416⟩, 30, [], 30⟩

theorem line1217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9493188562 9663676416 :=
  path (face J) hinv route1217 (by decide +kernel)

/-- n = 8240798 (mod 8388608): B = 9493399378 (mod 9663676416), clock 30, endpoint 380594018 + 387420489 z. -/
def route1218 : Chain :=
  ⟨⟨9493399378, 9663676416⟩, 30, [], 30⟩

theorem line1218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9493399378 9663676416 :=
  path (face J) hinv route1218 (by decide +kernel)

/-- n = 8241007 (mod 8388608): B = 9493640146 (mod 9663676416), clock 30, endpoint 1141811012 + 1162261467 z. -/
def route1219 : Chain :=
  ⟨⟨9493640146, 9663676416⟩, 30, [], 30⟩

theorem line1219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9493640146 9663676416 :=
  path (face J) hinv route1219 (by decide +kernel)

/-- n = 8241363 (mod 8388608): B = 9494050258 (mod 9663676416), clock 30, endpoint 126873371 + 129140163 z. -/
def route1220 : Chain :=
  ⟨⟨9494050258, 9663676416⟩, 30, [], 30⟩

theorem line1220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9494050258 9663676416 :=
  path (face J) hinv route1220 (by decide +kernel)

/-- n = 8241727 (mod 8388608): B = 9494469586 (mod 9663676416), clock 30, endpoint 1141910768 + 1162261467 z. -/
def route1221 : Chain :=
  ⟨⟨9494469586, 9663676416⟩, 30, [], 30⟩

theorem line1221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9494469586 9663676416 :=
  path (face J) hinv route1221 (by decide +kernel)

/-- n = 8241919 (mod 8388608): B = 9494690770 (mod 9663676416), clock 30, endpoint 1141937372 + 1162261467 z. -/
def route1222 : Chain :=
  ⟨⟨9494690770, 9663676416⟩, 30, [], 30⟩

theorem line1222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9494690770 9663676416 :=
  path (face J) hinv route1222 (by decide +kernel)

/-- n = 8241923 (mod 8388608): B = 9494695378 (mod 9663676416), clock 30, endpoint 380645975 + 387420489 z. -/
def route1223 : Chain :=
  ⟨⟨9494695378, 9663676416⟩, 30, [], 30⟩

theorem line1223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9494695378 9663676416 :=
  path (face J) hinv route1223 (by decide +kernel)

/-- n = 8242039 (mod 8388608): B = 9494829010 (mod 9663676416), clock 30, endpoint 42294593 + 43046721 z. -/
def route1224 : Chain :=
  ⟨⟨9494829010, 9663676416⟩, 30, [], 30⟩

theorem line1224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9494829010 9663676416 :=
  path (face J) hinv route1224 (by decide +kernel)

/-- n = 8242389 (mod 8388608): B = 9495232210 (mod 9663676416), clock 30, endpoint 126889166 + 129140163 z. -/
def route1225 : Chain :=
  ⟨⟨9495232210, 9663676416⟩, 30, [], 30⟩

theorem line1225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9495232210 9663676416 :=
  path (face J) hinv route1225 (by decide +kernel)

/-- n = 8242503 (mod 8388608): B = 9495363538 (mod 9663676416), clock 30, endpoint 126890921 + 129140163 z. -/
def route1226 : Chain :=
  ⟨⟨9495363538, 9663676416⟩, 30, [], 30⟩

theorem line1226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9495363538 9663676416 :=
  path (face J) hinv route1226 (by decide +kernel)

/-- n = 8242578 (mod 8388608): B = 9495449938 (mod 9663676416), clock 30, endpoint 3426086027 + 3486784401 z. -/
def route1227 : Chain :=
  ⟨⟨9495449938, 9663676416⟩, 30, [], 30⟩

theorem line1227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9495449938 9663676416 :=
  path (face J) hinv route1227 (by decide +kernel)

/-- n = 8243301 (mod 8388608): B = 9496282834 (mod 9663676416), clock 30, endpoint 126903206 + 129140163 z. -/
def route1228 : Chain :=
  ⟨⟨9496282834, 9663676416⟩, 30, [], 30⟩

theorem line1228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9496282834 9663676416 :=
  path (face J) hinv route1228 (by decide +kernel)

/-- n = 8244638 (mod 8388608): B = 9497823058 (mod 9663676416), clock 30, endpoint 1142314094 + 1162261467 z. -/
def route1229 : Chain :=
  ⟨⟨9497823058, 9663676416⟩, 30, [], 30⟩

theorem line1229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9497823058 9663676416 :=
  path (face J) hinv route1229 (by decide +kernel)

/-- n = 8244686 (mod 8388608): B = 9497878354 (mod 9663676416), clock 30, endpoint 1142320745 + 1162261467 z. -/
def route1230 : Chain :=
  ⟨⟨9497878354, 9663676416⟩, 30, [], 30⟩

theorem line1230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9497878354 9663676416 :=
  path (face J) hinv route1230 (by decide +kernel)

/-- n = 8244948 (mod 8388608): B = 9498180178 (mod 9663676416), clock 30, endpoint 380785682 + 387420489 z. -/
def route1231 : Chain :=
  ⟨⟨9498180178, 9663676416⟩, 30, [], 30⟩

theorem line1231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9498180178 9663676416 :=
  path (face J) hinv route1231 (by decide +kernel)

/-- n = 8244958 (mod 8388608): B = 9498191698 (mod 9663676416), clock 30, endpoint 14103191 + 14348907 z. -/
def route1232 : Chain :=
  ⟨⟨9498191698, 9663676416⟩, 30, [], 30⟩

theorem line1232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9498191698 9663676416 :=
  path (face J) hinv route1232 (by decide +kernel)

/-- n = 8244964 (mod 8388608): B = 9498198610 (mod 9663676416), clock 30, endpoint 1142359262 + 1162261467 z. -/
def route1233 : Chain :=
  ⟨⟨9498198610, 9663676416⟩, 30, [], 30⟩

theorem line1233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9498198610 9663676416 :=
  path (face J) hinv route1233 (by decide +kernel)

/-- n = 8245442 (mod 8388608): B = 9498749266 (mod 9663676416), clock 30, endpoint 380808497 + 387420489 z. -/
def route1234 : Chain :=
  ⟨⟨9498749266, 9663676416⟩, 30, [], 30⟩

theorem line1234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9498749266 9663676416 :=
  path (face J) hinv route1234 (by decide +kernel)

/-- n = 8245518 (mod 8388608): B = 9498836818 (mod 9663676416), clock 30, endpoint 380812007 + 387420489 z. -/
def route1235 : Chain :=
  ⟨⟨9498836818, 9663676416⟩, 30, [], 30⟩

theorem line1235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9498836818 9663676416 :=
  path (face J) hinv route1235 (by decide +kernel)

/-- n = 8245556 (mod 8388608): B = 9498880594 (mod 9663676416), clock 30, endpoint 380813762 + 387420489 z. -/
def route1236 : Chain :=
  ⟨⟨9498880594, 9663676416⟩, 30, [], 30⟩

theorem line1236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9498880594 9663676416 :=
  path (face J) hinv route1236 (by decide +kernel)

/-- n = 8245578 (mod 8388608): B = 9498905938 (mod 9663676416), clock 30, endpoint 1142444333 + 1162261467 z. -/
def route1237 : Chain :=
  ⟨⟨9498905938, 9663676416⟩, 30, [], 30⟩

theorem line1237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9498905938 9663676416 :=
  path (face J) hinv route1237 (by decide +kernel)

/-- n = 8245898 (mod 8388608): B = 9499274578 (mod 9663676416), clock 30, endpoint 380829557 + 387420489 z. -/
def route1238 : Chain :=
  ⟨⟨9499274578, 9663676416⟩, 30, [], 30⟩

theorem line1238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9499274578 9663676416 :=
  path (face J) hinv route1238 (by decide +kernel)

/-- n = 8245928 (mod 8388608): B = 9499309138 (mod 9663676416), clock 30, endpoint 380830943 + 387420489 z. -/
def route1239 : Chain :=
  ⟨⟨9499309138, 9663676416⟩, 30, [], 30⟩

theorem line1239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9499309138 9663676416 :=
  path (face J) hinv route1239 (by decide +kernel)

/-- n = 8246143 (mod 8388608): B = 9499556818 (mod 9663676416), clock 30, endpoint 42315653 + 43046721 z. -/
def route1240 : Chain :=
  ⟨⟨9499556818, 9663676416⟩, 30, [], 30⟩

theorem line1240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9499556818 9663676416 :=
  path (face J) hinv route1240 (by decide +kernel)

/-- n = 8246392 (mod 8388608): B = 9499843666 (mod 9663676416), clock 30, endpoint 380852372 + 387420489 z. -/
def route1241 : Chain :=
  ⟨⟨9499843666, 9663676416⟩, 30, [], 30⟩

theorem line1241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9499843666 9663676416 :=
  path (face J) hinv route1241 (by decide +kernel)

/-- n = 8246738 (mod 8388608): B = 9500242258 (mod 9663676416), clock 30, endpoint 1142605055 + 1162261467 z. -/
def route1242 : Chain :=
  ⟨⟨9500242258, 9663676416⟩, 30, [], 30⟩

theorem line1242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9500242258 9663676416 :=
  path (face J) hinv route1242 (by decide +kernel)

/-- n = 8246755 (mod 8388608): B = 9500261842 (mod 9663676416), clock 30, endpoint 42318794 + 43046721 z. -/
def route1243 : Chain :=
  ⟨⟨9500261842, 9663676416⟩, 30, [], 30⟩

theorem line1243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9500261842 9663676416 :=
  path (face J) hinv route1243 (by decide +kernel)

/-- n = 8247327 (mod 8388608): B = 9500920786 (mod 9663676416), clock 30, endpoint 380895554 + 387420489 z. -/
def route1244 : Chain :=
  ⟨⟨9500920786, 9663676416⟩, 30, [], 30⟩

theorem line1244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9500920786 9663676416 :=
  path (face J) hinv route1244 (by decide +kernel)

/-- n = 8247390 (mod 8388608): B = 9500993362 (mod 9663676416), clock 30, endpoint 42322052 + 43046721 z. -/
def route1245 : Chain :=
  ⟨⟨9500993362, 9663676416⟩, 30, [], 30⟩

theorem line1245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9500993362 9663676416 :=
  path (face J) hinv route1245 (by decide +kernel)

/-- n = 8247411 (mod 8388608): B = 9501017554 (mod 9663676416), clock 30, endpoint 3428094899 + 3486784401 z. -/
def route1246 : Chain :=
  ⟨⟨9501017554, 9663676416⟩, 30, [], 30⟩

theorem line1246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9501017554 9663676416 :=
  path (face J) hinv route1246 (by decide +kernel)

/-- n = 8248049 (mod 8388608): B = 9501752530 (mod 9663676416), clock 30, endpoint 380928899 + 387420489 z. -/
def route1247 : Chain :=
  ⟨⟨9501752530, 9663676416⟩, 30, [], 30⟩

theorem line1247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9501752530 9663676416 :=
  path (face J) hinv route1247 (by decide +kernel)

/-- n = 8248638 (mod 8388608): B = 9502431058 (mod 9663676416), clock 30, endpoint 1142868305 + 1162261467 z. -/
def route1248 : Chain :=
  ⟨⟨9502431058, 9663676416⟩, 30, [], 30⟩

theorem line1248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9502431058 9663676416 :=
  path (face J) hinv route1248 (by decide +kernel)

/-- n = 8249151 (mod 8388608): B = 9503022034 (mod 9663676416), clock 30, endpoint 380979794 + 387420489 z. -/
def route1249 : Chain :=
  ⟨⟨9503022034, 9663676416⟩, 30, [], 30⟩

theorem line1249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9503022034 9663676416 :=
  path (face J) hinv route1249 (by decide +kernel)

/-- n = 8249234 (mod 8388608): B = 9503117650 (mod 9663676416), clock 30, endpoint 10286557922 + 10460353203 z. -/
def route1250 : Chain :=
  ⟨⟨9503117650, 9663676416⟩, 30, [], 30⟩

theorem line1250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9503117650 9663676416 :=
  path (face J) hinv route1250 (by decide +kernel)

/-- n = 8249486 (mod 8388608): B = 9503407954 (mod 9663676416), clock 30, endpoint 30860616485 + 31381059609 z. -/
def route1251 : Chain :=
  ⟨⟨9503407954, 9663676416⟩, 30, [], 30⟩

theorem line1251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9503407954 9663676416 :=
  path (face J) hinv route1251 (by decide +kernel)

/-- n = 8249621 (mod 8388608): B = 9503563474 (mod 9663676416), clock 30, endpoint 381001502 + 387420489 z. -/
def route1252 : Chain :=
  ⟨⟨9503563474, 9663676416⟩, 30, [], 30⟩

theorem line1252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9503563474 9663676416 :=
  path (face J) hinv route1252 (by decide +kernel)

/-- n = 8250514 (mod 8388608): B = 9504592210 (mod 9663676416), clock 30, endpoint 127014248 + 129140163 z. -/
def route1253 : Chain :=
  ⟨⟨9504592210, 9663676416⟩, 30, [], 30⟩

theorem line1253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9504592210 9663676416 :=
  path (face J) hinv route1253 (by decide +kernel)

/-- n = 8250705 (mod 8388608): B = 9504812242 (mod 9663676416), clock 30, endpoint 1143154691 + 1162261467 z. -/
def route1254 : Chain :=
  ⟨⟨9504812242, 9663676416⟩, 30, [], 30⟩

theorem line1254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9504812242 9663676416 :=
  path (face J) hinv route1254 (by decide +kernel)

/-- n = 8251768 (mod 8388608): B = 9506036818 (mod 9663676416), clock 30, endpoint 127033553 + 129140163 z. -/
def route1255 : Chain :=
  ⟨⟨9506036818, 9663676416⟩, 30, [], 30⟩

theorem line1255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9506036818 9663676416 :=
  path (face J) hinv route1255 (by decide +kernel)

/-- n = 8251998 (mod 8388608): B = 9506301778 (mod 9663676416), clock 30, endpoint 10290004553 + 10460353203 z. -/
def route1256 : Chain :=
  ⟨⟨9506301778, 9663676416⟩, 30, [], 30⟩

theorem line1256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9506301778 9663676416 :=
  path (face J) hinv route1256 (by decide +kernel)

/-- n = 8252839 (mod 8388608): B = 9507270610 (mod 9663676416), clock 30, endpoint 1143450362 + 1162261467 z. -/
def route1257 : Chain :=
  ⟨⟨9507270610, 9663676416⟩, 30, [], 30⟩

theorem line1257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9507270610 9663676416 :=
  path (face J) hinv route1257 (by decide +kernel)

/-- n = 8253083 (mod 8388608): B = 9507551698 (mod 9663676416), clock 30, endpoint 42351266 + 43046721 z. -/
def route1258 : Chain :=
  ⟨⟨9507551698, 9663676416⟩, 30, [], 30⟩

theorem line1258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9507551698 9663676416 :=
  path (face J) hinv route1258 (by decide +kernel)

/-- n = 8253478 (mod 8388608): B = 9508006738 (mod 9663676416), clock 30, endpoint 127059878 + 129140163 z. -/
def route1259 : Chain :=
  ⟨⟨9508006738, 9663676416⟩, 30, [], 30⟩

theorem line1259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9508006738 9663676416 :=
  path (face J) hinv route1259 (by decide +kernel)

/-- n = 8253643 (mod 8388608): B = 9508196818 (mod 9663676416), clock 30, endpoint 381187253 + 387420489 z. -/
def route1260 : Chain :=
  ⟨⟨9508196818, 9663676416⟩, 30, [], 30⟩

theorem line1260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9508196818 9663676416 :=
  path (face J) hinv route1260 (by decide +kernel)

/-- n = 8253898 (mod 8388608): B = 9508490578 (mod 9663676416), clock 30, endpoint 1143597089 + 1162261467 z. -/
def route1261 : Chain :=
  ⟨⟨9508490578, 9663676416⟩, 30, [], 30⟩

theorem line1261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9508490578 9663676416 :=
  path (face J) hinv route1261 (by decide +kernel)

/-- n = 8254392 (mod 8388608): B = 9509059666 (mod 9663676416), clock 30, endpoint 1143665534 + 1162261467 z. -/
def route1262 : Chain :=
  ⟨⟨9509059666, 9663676416⟩, 30, [], 30⟩

theorem line1262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9509059666 9663676416 :=
  path (face J) hinv route1262 (by decide +kernel)

/-- n = 8254783 (mod 8388608): B = 9509510098 (mod 9663676416), clock 30, endpoint 381239903 + 387420489 z. -/
def route1263 : Chain :=
  ⟨⟨9509510098, 9663676416⟩, 30, [], 30⟩

theorem line1263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9509510098 9663676416 :=
  path (face J) hinv route1263 (by decide +kernel)

/-- n = 8254925 (mod 8388608): B = 9509673682 (mod 9663676416), clock 30, endpoint 381246461 + 387420489 z. -/
def route1264 : Chain :=
  ⟨⟨9509673682, 9663676416⟩, 30, [], 30⟩

theorem line1264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9509673682 9663676416 :=
  path (face J) hinv route1264 (by decide +kernel)

/-- n = 8255239 (mod 8388608): B = 9510035410 (mod 9663676416), clock 30, endpoint 381260963 + 387420489 z. -/
def route1265 : Chain :=
  ⟨⟨9510035410, 9663676416⟩, 30, [], 30⟩

theorem line1265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9510035410 9663676416 :=
  path (face J) hinv route1265 (by decide +kernel)

/-- n = 8255315 (mod 8388608): B = 9510122962 (mod 9663676416), clock 30, endpoint 381264473 + 387420489 z. -/
def route1266 : Chain :=
  ⟨⟨9510122962, 9663676416⟩, 30, [], 30⟩

theorem line1266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9510122962 9663676416 :=
  path (face J) hinv route1266 (by decide +kernel)

/-- n = 8256207 (mod 8388608): B = 9511150546 (mod 9663676416), clock 30, endpoint 127101890 + 129140163 z. -/
def route1267 : Chain :=
  ⟨⟨9511150546, 9663676416⟩, 30, [], 30⟩

theorem line1267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9511150546 9663676416 :=
  path (face J) hinv route1267 (by decide +kernel)

/-- n = 8256389 (mod 8388608): B = 9511360210 (mod 9663676416), clock 30, endpoint 42368231 + 43046721 z. -/
def route1268 : Chain :=
  ⟨⟨9511360210, 9663676416⟩, 30, [], 30⟩

theorem line1268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9511360210 9663676416 :=
  path (face J) hinv route1268 (by decide +kernel)

/-- n = 8256497 (mod 8388608): B = 9511484626 (mod 9663676416), clock 30, endpoint 1143957188 + 1162261467 z. -/
def route1269 : Chain :=
  ⟨⟨9511484626, 9663676416⟩, 30, [], 30⟩

theorem line1269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9511484626 9663676416 :=
  path (face J) hinv route1269 (by decide +kernel)

/-- n = 8256839 (mod 8388608): B = 9511878610 (mod 9663676416), clock 30, endpoint 1144004573 + 1162261467 z. -/
def route1270 : Chain :=
  ⟨⟨9511878610, 9663676416⟩, 30, [], 30⟩

theorem line1270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9511878610 9663676416 :=
  path (face J) hinv route1270 (by decide +kernel)

/-- n = 8256867 (mod 8388608): B = 9511910866 (mod 9663676416), clock 30, endpoint 127112051 + 129140163 z. -/
def route1271 : Chain :=
  ⟨⟨9511910866, 9663676416⟩, 30, [], 30⟩

theorem line1271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9511910866 9663676416 :=
  path (face J) hinv route1271 (by decide +kernel)

/-- n = 8257415 (mod 8388608): B = 9512542162 (mod 9663676416), clock 30, endpoint 42373496 + 43046721 z. -/
def route1272 : Chain :=
  ⟨⟨9512542162, 9663676416⟩, 30, [], 30⟩

theorem line1272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9512542162 9663676416 :=
  path (face J) hinv route1272 (by decide +kernel)

/-- n = 8257559 (mod 8388608): B = 9512708050 (mod 9663676416), clock 30, endpoint 1144104329 + 1162261467 z. -/
def route1273 : Chain :=
  ⟨⟨9512708050, 9663676416⟩, 30, [], 30⟩

theorem line1273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9512708050 9663676416 :=
  path (face J) hinv route1273 (by decide +kernel)

/-- n = 8258675 (mod 8388608): B = 9513993682 (mod 9663676416), clock 30, endpoint 3432776861 + 3486784401 z. -/
def route1274 : Chain :=
  ⟨⟨9513993682, 9663676416⟩, 30, [], 30⟩

theorem line1274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9513993682 9663676416 :=
  path (face J) hinv route1274 (by decide +kernel)

/-- n = 8258705 (mod 8388608): B = 9514028242 (mod 9663676416), clock 30, endpoint 381421037 + 387420489 z. -/
def route1275 : Chain :=
  ⟨⟨9514028242, 9663676416⟩, 30, [], 30⟩

theorem line1275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9514028242 9663676416 :=
  path (face J) hinv route1275 (by decide +kernel)

/-- n = 8259288 (mod 8388608): B = 9514699858 (mod 9663676416), clock 30, endpoint 3433031657 + 3486784401 z. -/
def route1276 : Chain :=
  ⟨⟨9514699858, 9663676416⟩, 30, [], 30⟩

theorem line1276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9514699858 9663676416 :=
  path (face J) hinv route1276 (by decide +kernel)

/-- n = 8260197 (mod 8388608): B = 9515747026 (mod 9663676416), clock 30, endpoint 127163315 + 129140163 z. -/
def route1277 : Chain :=
  ⟨⟨9515747026, 9663676416⟩, 30, [], 30⟩

theorem line1277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9515747026 9663676416 :=
  path (face J) hinv route1277 (by decide +kernel)

/-- n = 8260242 (mod 8388608): B = 9515798866 (mod 9663676416), clock 30, endpoint 1144476065 + 1162261467 z. -/
def route1278 : Chain :=
  ⟨⟨9515798866, 9663676416⟩, 30, [], 30⟩

theorem line1278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9515798866 9663676416 :=
  path (face J) hinv route1278 (by decide +kernel)

/-- n = 8260746 (mod 8388608): B = 9516379474 (mod 9663676416), clock 30, endpoint 1144545896 + 1162261467 z. -/
def route1279 : Chain :=
  ⟨⟨9516379474, 9663676416⟩, 30, [], 30⟩

theorem line1279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9516379474 9663676416 :=
  path (face J) hinv route1279 (by decide +kernel)

/-- n = 8261071 (mod 8388608): B = 9516753874 (mod 9663676416), clock 30, endpoint 127176770 + 129140163 z. -/
def route1280 : Chain :=
  ⟨⟨9516753874, 9663676416⟩, 30, [], 30⟩

theorem line1280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9516753874 9663676416 :=
  path (face J) hinv route1280 (by decide +kernel)

/-- n = 8261272 (mod 8388608): B = 9516985426 (mod 9663676416), clock 30, endpoint 3433856321 + 3486784401 z. -/
def route1281 : Chain :=
  ⟨⟨9516985426, 9663676416⟩, 30, [], 30⟩

theorem line1281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9516985426 9663676416 :=
  path (face J) hinv route1281 (by decide +kernel)

/-- n = 8261274 (mod 8388608): B = 9516987730 (mod 9663676416), clock 30, endpoint 381539684 + 387420489 z. -/
def route1282 : Chain :=
  ⟨⟨9516987730, 9663676416⟩, 30, [], 30⟩

theorem line1282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9516987730 9663676416 :=
  path (face J) hinv route1282 (by decide +kernel)

/-- n = 8261388 (mod 8388608): B = 9517119058 (mod 9663676416), clock 30, endpoint 381544949 + 387420489 z. -/
def route1283 : Chain :=
  ⟨⟨9517119058, 9663676416⟩, 30, [], 30⟩

theorem line1283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9517119058 9663676416 :=
  path (face J) hinv route1283 (by decide +kernel)

/-- n = 8261958 (mod 8388608): B = 9517775698 (mod 9663676416), clock 30, endpoint 381571274 + 387420489 z. -/
def route1284 : Chain :=
  ⟨⟨9517775698, 9663676416⟩, 30, [], 30⟩

theorem line1284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9517775698 9663676416 :=
  path (face J) hinv route1284 (by decide +kernel)

/-- n = 8261973 (mod 8388608): B = 9517792978 (mod 9663676416), clock 30, endpoint 381571967 + 387420489 z. -/
def route1285 : Chain :=
  ⟨⟨9517792978, 9663676416⟩, 30, [], 30⟩

theorem line1285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9517792978 9663676416 :=
  path (face J) hinv route1285 (by decide +kernel)

/-- n = 8262798 (mod 8388608): B = 9518743378 (mod 9663676416), clock 30, endpoint 1144830206 + 1162261467 z. -/
def route1286 : Chain :=
  ⟨⟨9518743378, 9663676416⟩, 30, [], 30⟩

theorem line1286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9518743378 9663676416 :=
  path (face J) hinv route1286 (by decide +kernel)

/-- n = 8262933 (mod 8388608): B = 9518898898 (mod 9663676416), clock 30, endpoint 127205435 + 129140163 z. -/
def route1287 : Chain :=
  ⟨⟨9518898898, 9663676416⟩, 30, [], 30⟩

theorem line1287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9518898898 9663676416 :=
  path (face J) hinv route1287 (by decide +kernel)

/-- n = 8263047 (mod 8388608): B = 9519030226 (mod 9663676416), clock 30, endpoint 127207190 + 129140163 z. -/
def route1288 : Chain :=
  ⟨⟨9519030226, 9663676416⟩, 30, [], 30⟩

theorem line1288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9519030226 9663676416 :=
  path (face J) hinv route1288 (by decide +kernel)

/-- n = 8264147 (mod 8388608): B = 9520297426 (mod 9663676416), clock 30, endpoint 381672371 + 387420489 z. -/
def route1289 : Chain :=
  ⟨⟨9520297426, 9663676416⟩, 30, [], 30⟩

theorem line1289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9520297426 9663676416 :=
  path (face J) hinv route1289 (by decide +kernel)

/-- n = 8265054 (mod 8388608): B = 9521342290 (mod 9663676416), clock 30, endpoint 127238087 + 129140163 z. -/
def route1290 : Chain :=
  ⟨⟨9521342290, 9663676416⟩, 30, [], 30⟩

theorem line1290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9521342290 9663676416 :=
  path (face J) hinv route1290 (by decide +kernel)

/-- n = 8265304 (mod 8388608): B = 9521630290 (mod 9663676416), clock 30, endpoint 1145177417 + 1162261467 z. -/
def route1291 : Chain :=
  ⟨⟨9521630290, 9663676416⟩, 30, [], 30⟩

theorem line1291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9521630290 9663676416 :=
  path (face J) hinv route1291 (by decide +kernel)

/-- n = 8265364 (mod 8388608): B = 9521699410 (mod 9663676416), clock 30, endpoint 1145185730 + 1162261467 z. -/
def route1292 : Chain :=
  ⟨⟨9521699410, 9663676416⟩, 30, [], 30⟩

theorem line1292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9521699410 9663676416 :=
  path (face J) hinv route1292 (by decide +kernel)

/-- n = 8265554 (mod 8388608): B = 9521918290 (mod 9663676416), clock 30, endpoint 1145212055 + 1162261467 z. -/
def route1293 : Chain :=
  ⟨⟨9521918290, 9663676416⟩, 30, [], 30⟩

theorem line1293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9521918290 9663676416 :=
  path (face J) hinv route1293 (by decide +kernel)

/-- n = 8265684 (mod 8388608): B = 9522068050 (mod 9663676416), clock 30, endpoint 1145230067 + 1162261467 z. -/
def route1294 : Chain :=
  ⟨⟨9522068050, 9663676416⟩, 30, [], 30⟩

theorem line1294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9522068050 9663676416 :=
  path (face J) hinv route1294 (by decide +kernel)

/-- n = 8266382 (mod 8388608): B = 9522872146 (mod 9663676416), clock 30, endpoint 3435980330 + 3486784401 z. -/
def route1295 : Chain :=
  ⟨⟨9522872146, 9663676416⟩, 30, [], 30⟩

theorem line1295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9522872146 9663676416 :=
  path (face J) hinv route1295 (by decide +kernel)

/-- n = 8266863 (mod 8388608): B = 9523426258 (mod 9663676416), clock 30, endpoint 42421979 + 43046721 z. -/
def route1296 : Chain :=
  ⟨⟨9523426258, 9663676416⟩, 30, [], 30⟩

theorem line1296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9523426258 9663676416 :=
  path (face J) hinv route1296 (by decide +kernel)

/-- n = 8267301 (mod 8388608): B = 9523930834 (mod 9663676416), clock 30, endpoint 381818036 + 387420489 z. -/
def route1297 : Chain :=
  ⟨⟨9523930834, 9663676416⟩, 30, [], 30⟩

theorem line1297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9523930834 9663676416 :=
  path (face J) hinv route1297 (by decide +kernel)

/-- n = 8267536 (mod 8388608): B = 9524201554 (mod 9663676416), clock 30, endpoint 1145486666 + 1162261467 z. -/
def route1298 : Chain :=
  ⟨⟨9524201554, 9663676416⟩, 30, [], 30⟩

theorem line1298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9524201554 9663676416 :=
  path (face J) hinv route1298 (by decide +kernel)

/-- n = 8267567 (mod 8388608): B = 9524237266 (mod 9663676416), clock 30, endpoint 381830321 + 387420489 z. -/
def route1299 : Chain :=
  ⟨⟨9524237266, 9663676416⟩, 30, [], 30⟩

theorem line1299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9524237266 9663676416 :=
  path (face J) hinv route1299 (by decide +kernel)

/-- n = 8267925 (mod 8388608): B = 9524649682 (mod 9663676416), clock 30, endpoint 127282286 + 129140163 z. -/
def route1300 : Chain :=
  ⟨⟨9524649682, 9663676416⟩, 30, [], 30⟩

theorem line1300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9524649682 9663676416 :=
  path (face J) hinv route1300 (by decide +kernel)

/-- n = 8268038 (mod 8388608): B = 9524779858 (mod 9663676416), clock 30, endpoint 42428009 + 43046721 z. -/
def route1301 : Chain :=
  ⟨⟨9524779858, 9663676416⟩, 30, [], 30⟩

theorem line1301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9524779858 9663676416 :=
  path (face J) hinv route1301 (by decide +kernel)

/-- n = 8268398 (mod 8388608): B = 9525194578 (mod 9663676416), clock 30, endpoint 127289567 + 129140163 z. -/
def route1302 : Chain :=
  ⟨⟨9525194578, 9663676416⟩, 30, [], 30⟩

theorem line1302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9525194578 9663676416 :=
  path (face J) hinv route1302 (by decide +kernel)

/-- n = 8268638 (mod 8388608): B = 9525471058 (mod 9663676416), clock 30, endpoint 381879785 + 387420489 z. -/
def route1303 : Chain :=
  ⟨⟨9525471058, 9663676416⟩, 30, [], 30⟩

theorem line1303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9525471058 9663676416 :=
  path (face J) hinv route1303 (by decide +kernel)

/-- n = 8268688 (mod 8388608): B = 9525528658 (mod 9663676416), clock 30, endpoint 1145646281 + 1162261467 z. -/
def route1304 : Chain :=
  ⟨⟨9525528658, 9663676416⟩, 30, [], 30⟩

theorem line1304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9525528658 9663676416 :=
  path (face J) hinv route1304 (by decide +kernel)

/-- n = 8269274 (mod 8388608): B = 9526203730 (mod 9663676416), clock 30, endpoint 1145727470 + 1162261467 z. -/
def route1305 : Chain :=
  ⟨⟨9526203730, 9663676416⟩, 30, [], 30⟩

theorem line1305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9526203730 9663676416 :=
  path (face J) hinv route1305 (by decide +kernel)

/-- n = 8269361 (mod 8388608): B = 9526303954 (mod 9663676416), clock 30, endpoint 381913175 + 387420489 z. -/
def route1306 : Chain :=
  ⟨⟨9526303954, 9663676416⟩, 30, [], 30⟩

theorem line1306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9526303954 9663676416 :=
  path (face J) hinv route1306 (by decide +kernel)

/-- n = 8269391 (mod 8388608): B = 9526338514 (mod 9663676416), clock 30, endpoint 381914561 + 387420489 z. -/
def route1307 : Chain :=
  ⟨⟨9526338514, 9663676416⟩, 30, [], 30⟩

theorem line1307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9526338514 9663676416 :=
  path (face J) hinv route1307 (by decide +kernel)

/-- n = 8269479 (mod 8388608): B = 9526439890 (mod 9663676416), clock 30, endpoint 1145755874 + 1162261467 z. -/
def route1308 : Chain :=
  ⟨⟨9526439890, 9663676416⟩, 30, [], 30⟩

theorem line1308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9526439890 9663676416 :=
  path (face J) hinv route1308 (by decide +kernel)

/-- n = 8269621 (mod 8388608): B = 9526603474 (mod 9663676416), clock 30, endpoint 127308395 + 129140163 z. -/
def route1309 : Chain :=
  ⟨⟨9526603474, 9663676416⟩, 30, [], 30⟩

theorem line1309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9526603474 9663676416 :=
  path (face J) hinv route1309 (by decide +kernel)

/-- n = 8269768 (mod 8388608): B = 9526772818 (mod 9663676416), clock 30, endpoint 1145795915 + 1162261467 z. -/
def route1310 : Chain :=
  ⟨⟨9526772818, 9663676416⟩, 30, [], 30⟩

theorem line1310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9526772818 9663676416 :=
  path (face J) hinv route1310 (by decide +kernel)

/-- n = 8269779 (mod 8388608): B = 9526785490 (mod 9663676416), clock 30, endpoint 381932480 + 387420489 z. -/
def route1311 : Chain :=
  ⟨⟨9526785490, 9663676416⟩, 30, [], 30⟩

theorem line1311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9526785490 9663676416 :=
  path (face J) hinv route1311 (by decide +kernel)

/-- n = 8269999 (mod 8388608): B = 9527038930 (mod 9663676416), clock 30, endpoint 381942641 + 387420489 z. -/
def route1312 : Chain :=
  ⟨⟨9527038930, 9663676416⟩, 30, [], 30⟩

theorem line1312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9527038930 9663676416 :=
  path (face J) hinv route1312 (by decide +kernel)

/-- n = 8270072 (mod 8388608): B = 9527123026 (mod 9663676416), clock 30, endpoint 1145838035 + 1162261467 z. -/
def route1313 : Chain :=
  ⟨⟨9527123026, 9663676416⟩, 30, [], 30⟩

theorem line1313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9527123026 9663676416 :=
  path (face J) hinv route1313 (by decide +kernel)

/-- n = 8270419 (mod 8388608): B = 9527522770 (mod 9663676416), clock 30, endpoint 127320680 + 129140163 z. -/
def route1314 : Chain :=
  ⟨⟨9527522770, 9663676416⟩, 30, [], 30⟩

theorem line1314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9527522770 9663676416 :=
  path (face J) hinv route1314 (by decide +kernel)

/-- n = 8270680 (mod 8388608): B = 9527823442 (mod 9663676416), clock 30, endpoint 1145922275 + 1162261467 z. -/
def route1315 : Chain :=
  ⟨⟨9527823442, 9663676416⟩, 30, [], 30⟩

theorem line1315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9527823442 9663676416 :=
  path (face J) hinv route1315 (by decide +kernel)

/-- n = 8270767 (mod 8388608): B = 9527923666 (mod 9663676416), clock 30, endpoint 381978110 + 387420489 z. -/
def route1316 : Chain :=
  ⟨⟨9527923666, 9663676416⟩, 30, [], 30⟩

theorem line1316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9527923666 9663676416 :=
  path (face J) hinv route1316 (by decide +kernel)

/-- n = 8270999 (mod 8388608): B = 9528190930 (mod 9663676416), clock 30, endpoint 1145966474 + 1162261467 z. -/
def route1317 : Chain :=
  ⟨⟨9528190930, 9663676416⟩, 30, [], 30⟩

theorem line1317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9528190930 9663676416 :=
  path (face J) hinv route1317 (by decide +kernel)

/-- n = 8271032 (mod 8388608): B = 9528228946 (mod 9663676416), clock 30, endpoint 3437913134 + 3486784401 z. -/
def route1318 : Chain :=
  ⟨⟨9528228946, 9663676416⟩, 30, [], 30⟩

theorem line1318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9528228946 9663676416 :=
  path (face J) hinv route1318 (by decide +kernel)

/-- n = 8271169 (mod 8388608): B = 9528386770 (mod 9663676416), clock 30, endpoint 1145990027 + 1162261467 z. -/
def route1319 : Chain :=
  ⟨⟨9528386770, 9663676416⟩, 30, [], 30⟩

theorem line1319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9528386770 9663676416 :=
  path (face J) hinv route1319 (by decide +kernel)

/-- n = 8271195 (mod 8388608): B = 9528416722 (mod 9663676416), clock 30, endpoint 42444209 + 43046721 z. -/
def route1320 : Chain :=
  ⟨⟨9528416722, 9663676416⟩, 30, [], 30⟩

theorem line1320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9528416722 9663676416 :=
  path (face J) hinv route1320 (by decide +kernel)

/-- n = 8271278 (mod 8388608): B = 9528512338 (mod 9663676416), clock 30, endpoint 1146005129 + 1162261467 z. -/
def route1321 : Chain :=
  ⟨⟨9528512338, 9663676416⟩, 30, [], 30⟩

theorem line1321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9528512338 9663676416 :=
  path (face J) hinv route1321 (by decide +kernel)

/-- n = 8271506 (mod 8388608): B = 9528774994 (mod 9663676416), clock 30, endpoint 1146036719 + 1162261467 z. -/
def route1322 : Chain :=
  ⟨⟨9528774994, 9663676416⟩, 30, [], 30⟩

theorem line1322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9528774994 9663676416 :=
  path (face J) hinv route1322 (by decide +kernel)

/-- n = 8271717 (mod 8388608): B = 9529018066 (mod 9663676416), clock 30, endpoint 382021985 + 387420489 z. -/
def route1323 : Chain :=
  ⟨⟨9529018066, 9663676416⟩, 30, [], 30⟩

theorem line1323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9529018066 9663676416 :=
  path (face J) hinv route1323 (by decide +kernel)

/-- n = 8271928 (mod 8388608): B = 9529261138 (mod 9663676416), clock 30, endpoint 3438285563 + 3486784401 z. -/
def route1324 : Chain :=
  ⟨⟨9529261138, 9663676416⟩, 30, [], 30⟩

theorem line1324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9529261138 9663676416 :=
  path (face J) hinv route1324 (by decide +kernel)

/-- n = 8272439 (mod 8388608): B = 9529849810 (mod 9663676416), clock 30, endpoint 382055330 + 387420489 z. -/
def route1325 : Chain :=
  ⟨⟨9529849810, 9663676416⟩, 30, [], 30⟩

theorem line1325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9529849810 9663676416 :=
  path (face J) hinv route1325 (by decide +kernel)

/-- n = 8273063 (mod 8388608): B = 9530568658 (mod 9663676416), clock 30, endpoint 30948816008 + 31381059609 z. -/
def route1326 : Chain :=
  ⟨⟨9530568658, 9663676416⟩, 30, [], 30⟩

theorem line1326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9530568658 9663676416 :=
  path (face J) hinv route1326 (by decide +kernel)

/-- n = 8273241 (mod 8388608): B = 9530773714 (mod 9663676416), clock 30, endpoint 1146277109 + 1162261467 z. -/
def route1327 : Chain :=
  ⟨⟨9530773714, 9663676416⟩, 30, [], 30⟩

theorem line1327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9530773714 9663676416 :=
  path (face J) hinv route1327 (by decide +kernel)

/-- n = 8273766 (mod 8388608): B = 9531378514 (mod 9663676416), clock 30, endpoint 10317148625 + 10460353203 z. -/
def route1328 : Chain :=
  ⟨⟨9531378514, 9663676416⟩, 30, [], 30⟩

theorem line1328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9531378514 9663676416 :=
  path (face J) hinv route1328 (by decide +kernel)

/-- n = 8273977 (mod 8388608): B = 9531621586 (mod 9663676416), clock 30, endpoint 127375454 + 129140163 z. -/
def route1329 : Chain :=
  ⟨⟨9531621586, 9663676416⟩, 30, [], 30⟩

theorem line1329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9531621586 9663676416 :=
  path (face J) hinv route1329 (by decide +kernel)

/-- n = 8274267 (mod 8388608): B = 9531955666 (mod 9663676416), clock 30, endpoint 1146419264 + 1162261467 z. -/
def route1330 : Chain :=
  ⟨⟨9531955666, 9663676416⟩, 30, [], 30⟩

theorem line1330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9531955666 9663676416 :=
  path (face J) hinv route1330 (by decide +kernel)

/-- n = 8274955 (mod 8388608): B = 9532748242 (mod 9663676416), clock 30, endpoint 382171529 + 387420489 z. -/
def route1331 : Chain :=
  ⟨⟨9532748242, 9663676416⟩, 30, [], 30⟩

theorem line1331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9532748242 9663676416 :=
  path (face J) hinv route1331 (by decide +kernel)

/-- n = 8275571 (mod 8388608): B = 9533457874 (mod 9663676416), clock 30, endpoint 3439799804 + 3486784401 z. -/
def route1332 : Chain :=
  ⟨⟨9533457874, 9663676416⟩, 30, [], 30⟩

theorem line1332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9533457874 9663676416 :=
  path (face J) hinv route1332 (by decide +kernel)

/-- n = 8275640 (mod 8388608): B = 9533537362 (mod 9663676416), clock 30, endpoint 1146609494 + 1162261467 z. -/
def route1333 : Chain :=
  ⟨⟨9533537362, 9663676416⟩, 30, [], 30⟩

theorem line1333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9533537362 9663676416 :=
  path (face J) hinv route1333 (by decide +kernel)

/-- n = 8275801 (mod 8388608): B = 9533722834 (mod 9663676416), clock 30, endpoint 127403534 + 129140163 z. -/
def route1334 : Chain :=
  ⟨⟨9533722834, 9663676416⟩, 30, [], 30⟩

theorem line1334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9533722834 9663676416 :=
  path (face J) hinv route1334 (by decide +kernel)

/-- n = 8275922 (mod 8388608): B = 9533862226 (mod 9663676416), clock 30, endpoint 1146648566 + 1162261467 z. -/
def route1335 : Chain :=
  ⟨⟨9533862226, 9663676416⟩, 30, [], 30⟩

theorem line1335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9533862226 9663676416 :=
  path (face J) hinv route1335 (by decide +kernel)

/-- n = 8276110 (mod 8388608): B = 9534078802 (mod 9663676416), clock 30, endpoint 382224872 + 387420489 z. -/
def route1336 : Chain :=
  ⟨⟨9534078802, 9663676416⟩, 30, [], 30⟩

theorem line1336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9534078802 9663676416 :=
  path (face J) hinv route1336 (by decide +kernel)

/-- n = 8276278 (mod 8388608): B = 9534272338 (mod 9663676416), clock 30, endpoint 3440093672 + 3486784401 z. -/
def route1337 : Chain :=
  ⟨⟨9534272338, 9663676416⟩, 30, [], 30⟩

theorem line1337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9534272338 9663676416 :=
  path (face J) hinv route1337 (by decide +kernel)

/-- n = 8276325 (mod 8388608): B = 9534326482 (mod 9663676416), clock 30, endpoint 42470534 + 43046721 z. -/
def route1338 : Chain :=
  ⟨⟨9534326482, 9663676416⟩, 30, [], 30⟩

theorem line1338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9534326482 9663676416 :=
  path (face J) hinv route1338 (by decide +kernel)

/-- n = 8276599 (mod 8388608): B = 9534642130 (mod 9663676416), clock 30, endpoint 127415819 + 129140163 z. -/
def route1339 : Chain :=
  ⟨⟨9534642130, 9663676416⟩, 30, [], 30⟩

theorem line1339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9534642130 9663676416 :=
  path (face J) hinv route1339 (by decide +kernel)

/-- n = 8277022 (mod 8388608): B = 9535129426 (mod 9663676416), clock 30, endpoint 382266992 + 387420489 z. -/
def route1340 : Chain :=
  ⟨⟨9535129426, 9663676416⟩, 30, [], 30⟩

theorem line1340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9535129426 9663676416 :=
  path (face J) hinv route1340 (by decide +kernel)

/-- n = 8277025 (mod 8388608): B = 9535132882 (mod 9663676416), clock 30, endpoint 127422377 + 129140163 z. -/
def route1341 : Chain :=
  ⟨⟨9535132882, 9663676416⟩, 30, [], 30⟩

theorem line1341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9535132882 9663676416 :=
  path (face J) hinv route1341 (by decide +kernel)

/-- n = 8277106 (mod 8388608): B = 9535226194 (mod 9663676416), clock 30, endpoint 382270871 + 387420489 z. -/
def route1342 : Chain :=
  ⟨⟨9535226194, 9663676416⟩, 30, [], 30⟩

theorem line1342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9535226194 9663676416 :=
  path (face J) hinv route1342 (by decide +kernel)

/-- n = 8277486 (mod 8388608): B = 9535663954 (mod 9663676416), clock 30, endpoint 382288421 + 387420489 z. -/
def route1343 : Chain :=
  ⟨⟨9535663954, 9663676416⟩, 30, [], 30⟩

theorem line1343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9535663954 9663676416 :=
  path (face J) hinv route1343 (by decide +kernel)

/-- n = 8278018 (mod 8388608): B = 9536276818 (mod 9663676416), clock 30, endpoint 382312991 + 387420489 z. -/
def route1344 : Chain :=
  ⟨⟨9536276818, 9663676416⟩, 30, [], 30⟩

theorem line1344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9536276818 9663676416 :=
  path (face J) hinv route1344 (by decide +kernel)

/-- n = 8278086 (mod 8388608): B = 9536355154 (mod 9663676416), clock 30, endpoint 382316132 + 387420489 z. -/
def route1345 : Chain :=
  ⟨⟨9536355154, 9663676416⟩, 30, [], 30⟩

theorem line1345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9536355154 9663676416 :=
  path (face J) hinv route1345 (by decide +kernel)

/-- n = 8278162 (mod 8388608): B = 9536442706 (mod 9663676416), clock 30, endpoint 382319642 + 387420489 z. -/
def route1346 : Chain :=
  ⟨⟨9536442706, 9663676416⟩, 30, [], 30⟩

theorem line1346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9536442706 9663676416 :=
  path (face J) hinv route1346 (by decide +kernel)

/-- n = 8278360 (mod 8388608): B = 9536670802 (mod 9663676416), clock 30, endpoint 382328786 + 387420489 z. -/
def route1347 : Chain :=
  ⟨⟨9536670802, 9663676416⟩, 30, [], 30⟩

theorem line1347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9536670802 9663676416 :=
  path (face J) hinv route1347 (by decide +kernel)

/-- n = 8278919 (mod 8388608): B = 9537314770 (mod 9663676416), clock 30, endpoint 1147063808 + 1162261467 z. -/
def route1348 : Chain :=
  ⟨⟨9537314770, 9663676416⟩, 30, [], 30⟩

theorem line1348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9537314770 9663676416 :=
  path (face J) hinv route1348 (by decide +kernel)

/-- n = 8279011 (mod 8388608): B = 9537420754 (mod 9663676416), clock 30, endpoint 127452953 + 129140163 z. -/
def route1349 : Chain :=
  ⟨⟨9537420754, 9663676416⟩, 30, [], 30⟩

theorem line1349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9537420754 9663676416 :=
  path (face J) hinv route1349 (by decide +kernel)

/-- n = 8279859 (mod 8388608): B = 9538397650 (mod 9663676416), clock 30, endpoint 1147194047 + 1162261467 z. -/
def route1350 : Chain :=
  ⟨⟨9538397650, 9663676416⟩, 30, [], 30⟩

theorem line1350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9538397650 9663676416 :=
  path (face J) hinv route1350 (by decide +kernel)

/-- n = 8280087 (mod 8388608): B = 9538660306 (mod 9663676416), clock 30, endpoint 1147225637 + 1162261467 z. -/
def route1351 : Chain :=
  ⟨⟨9538660306, 9663676416⟩, 30, [], 30⟩

theorem line1351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9538660306 9663676416 :=
  path (face J) hinv route1351 (by decide +kernel)

/-- n = 8281288 (mod 8388608): B = 9540043858 (mod 9663676416), clock 30, endpoint 1147392038 + 1162261467 z. -/
def route1352 : Chain :=
  ⟨⟨9540043858, 9663676416⟩, 30, [], 30⟩

theorem line1352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9540043858 9663676416 :=
  path (face J) hinv route1352 (by decide +kernel)

/-- n = 8281498 (mod 8388608): B = 9540285778 (mod 9663676416), clock 30, endpoint 3442263401 + 3486784401 z. -/
def route1353 : Chain :=
  ⟨⟨9540285778, 9663676416⟩, 30, [], 30⟩

theorem line1353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9540285778 9663676416 :=
  path (face J) hinv route1353 (by decide +kernel)

/-- n = 8281592 (mod 8388608): B = 9540394066 (mod 9663676416), clock 30, endpoint 1147434158 + 1162261467 z. -/
def route1354 : Chain :=
  ⟨⟨9540394066, 9663676416⟩, 30, [], 30⟩

theorem line1354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9540394066 9663676416 :=
  path (face J) hinv route1354 (by decide +kernel)

/-- n = 8281682 (mod 8388608): B = 9540497746 (mod 9663676416), clock 30, endpoint 3442339883 + 3486784401 z. -/
def route1355 : Chain :=
  ⟨⟨9540497746, 9663676416⟩, 30, [], 30⟩

theorem line1355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9540497746 9663676416 :=
  path (face J) hinv route1355 (by decide +kernel)

/-- n = 8281912 (mod 8388608): B = 9540762706 (mod 9663676416), clock 30, endpoint 127497611 + 129140163 z. -/
def route1356 : Chain :=
  ⟨⟨9540762706, 9663676416⟩, 30, [], 30⟩

theorem line1356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9540762706 9663676416 :=
  path (face J) hinv route1356 (by decide +kernel)

/-- n = 8282834 (mod 8388608): B = 9541824850 (mod 9663676416), clock 30, endpoint 3442818719 + 3486784401 z. -/
def route1357 : Chain :=
  ⟨⟨9541824850, 9663676416⟩, 30, [], 30⟩

theorem line1357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9541824850 9663676416 :=
  path (face J) hinv route1357 (by decide +kernel)

/-- n = 8282937 (mod 8388608): B = 9541943506 (mod 9663676416), clock 30, endpoint 42504464 + 43046721 z. -/
def route1358 : Chain :=
  ⟨⟨9541943506, 9663676416⟩, 30, [], 30⟩

theorem line1358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9541943506 9663676416 :=
  path (face J) hinv route1358 (by decide +kernel)

/-- n = 8283502 (mod 8388608): B = 9542594386 (mod 9663676416), clock 30, endpoint 3443096378 + 3486784401 z. -/
def route1359 : Chain :=
  ⟨⟨9542594386, 9663676416⟩, 30, [], 30⟩

theorem line1359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9542594386 9663676416 :=
  path (face J) hinv route1359 (by decide +kernel)

/-- n = 8283658 (mod 8388608): B = 9542774098 (mod 9663676416), clock 30, endpoint 3443161223 + 3486784401 z. -/
def route1360 : Chain :=
  ⟨⟨9542774098, 9663676416⟩, 30, [], 30⟩

theorem line1360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9542774098 9663676416 :=
  path (face J) hinv route1360 (by decide +kernel)

/-- n = 8283715 (mod 8388608): B = 9542839762 (mod 9663676416), clock 30, endpoint 10329554747 + 10460353203 z. -/
def route1361 : Chain :=
  ⟨⟨9542839762, 9663676416⟩, 30, [], 30⟩

theorem line1361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9542839762 9663676416 :=
  path (face J) hinv route1361 (by decide +kernel)

/-- n = 8283888 (mod 8388608): B = 9543039058 (mod 9663676416), clock 30, endpoint 127528031 + 129140163 z. -/
def route1362 : Chain :=
  ⟨⟨9543039058, 9663676416⟩, 30, [], 30⟩

theorem line1362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9543039058 9663676416 :=
  path (face J) hinv route1362 (by decide +kernel)

/-- n = 8283969 (mod 8388608): B = 9543132370 (mod 9663676416), clock 30, endpoint 382587833 + 387420489 z. -/
def route1363 : Chain :=
  ⟨⟨9543132370, 9663676416⟩, 30, [], 30⟩

theorem line1363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9543132370 9663676416 :=
  path (face J) hinv route1363 (by decide +kernel)

/-- n = 8284427 (mod 8388608): B = 9543659986 (mod 9663676416), clock 30, endpoint 127536329 + 129140163 z. -/
def route1364 : Chain :=
  ⟨⟨9543659986, 9663676416⟩, 30, [], 30⟩

theorem line1364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9543659986 9663676416 :=
  path (face J) hinv route1364 (by decide +kernel)

/-- n = 8284975 (mod 8388608): B = 9544291282 (mod 9663676416), clock 30, endpoint 42514922 + 43046721 z. -/
def route1365 : Chain :=
  ⟨⟨9544291282, 9663676416⟩, 30, [], 30⟩

theorem line1365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9544291282 9663676416 :=
  path (face J) hinv route1365 (by decide +kernel)

/-- n = 8285142 (mod 8388608): B = 9544483666 (mod 9663676416), clock 30, endpoint 127547336 + 129140163 z. -/
def route1366 : Chain :=
  ⟨⟨9544483666, 9663676416⟩, 30, [], 30⟩

theorem line1366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9544483666 9663676416 :=
  path (face J) hinv route1366 (by decide +kernel)

/-- n = 8285448 (mod 8388608): B = 9544836178 (mod 9663676416), clock 30, endpoint 1147968416 + 1162261467 z. -/
def route1367 : Chain :=
  ⟨⟨9544836178, 9663676416⟩, 30, [], 30⟩

theorem line1367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9544836178 9663676416 :=
  path (face J) hinv route1367 (by decide +kernel)

/-- n = 8285831 (mod 8388608): B = 9545277394 (mod 9663676416), clock 30, endpoint 382673828 + 387420489 z. -/
def route1368 : Chain :=
  ⟨⟨9545277394, 9663676416⟩, 30, [], 30⟩

theorem line1368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9545277394 9663676416 :=
  path (face J) hinv route1368 (by decide +kernel)

/-- n = 8285953 (mod 8388608): B = 9545417938 (mod 9663676416), clock 30, endpoint 382679462 + 387420489 z. -/
def route1369 : Chain :=
  ⟨⟨9545417938, 9663676416⟩, 30, [], 30⟩

theorem line1369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9545417938 9663676416 :=
  path (face J) hinv route1369 (by decide +kernel)

/-- n = 8286094 (mod 8388608): B = 9545580370 (mod 9663676416), clock 30, endpoint 1148057921 + 1162261467 z. -/
def route1370 : Chain :=
  ⟨⟨9545580370, 9663676416⟩, 30, [], 30⟩

theorem line1370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9545580370 9663676416 :=
  path (face J) hinv route1370 (by decide +kernel)

/-- n = 8286143 (mod 8388608): B = 9545636818 (mod 9663676416), clock 30, endpoint 382688237 + 387420489 z. -/
def route1371 : Chain :=
  ⟨⟨9545636818, 9663676416⟩, 30, [], 30⟩

theorem line1371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9545636818 9663676416 :=
  path (face J) hinv route1371 (by decide +kernel)

/-- n = 8286257 (mod 8388608): B = 9545768146 (mod 9663676416), clock 30, endpoint 382693502 + 387420489 z. -/
def route1372 : Chain :=
  ⟨⟨9545768146, 9663676416⟩, 30, [], 30⟩

theorem line1372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9545768146 9663676416 :=
  path (face J) hinv route1372 (by decide +kernel)

/-- n = 8286679 (mod 8388608): B = 9546254290 (mod 9663676416), clock 30, endpoint 1148138975 + 1162261467 z. -/
def route1373 : Chain :=
  ⟨⟨9546254290, 9663676416⟩, 30, [], 30⟩

theorem line1373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9546254290 9663676416 :=
  path (face J) hinv route1373 (by decide +kernel)

/-- n = 8286819 (mod 8388608): B = 9546415570 (mod 9663676416), clock 30, endpoint 382719458 + 387420489 z. -/
def route1374 : Chain :=
  ⟨⟨9546415570, 9663676416⟩, 30, [], 30⟩

theorem line1374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9546415570 9663676416 :=
  path (face J) hinv route1374 (by decide +kernel)

/-- n = 8287490 (mod 8388608): B = 9547188562 (mod 9663676416), clock 30, endpoint 1148251340 + 1162261467 z. -/
def route1375 : Chain :=
  ⟨⟨9547188562, 9663676416⟩, 30, [], 30⟩

theorem line1375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9547188562 9663676416 :=
  path (face J) hinv route1375 (by decide +kernel)

/-- n = 8287757 (mod 8388608): B = 9547496146 (mod 9663676416), clock 30, endpoint 127587593 + 129140163 z. -/
def route1376 : Chain :=
  ⟨⟨9547496146, 9663676416⟩, 30, [], 30⟩

theorem line1376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9547496146 9663676416 :=
  path (face J) hinv route1376 (by decide +kernel)

/-- n = 8288717 (mod 8388608): B = 9548602066 (mod 9663676416), clock 30, endpoint 382807115 + 387420489 z. -/
def route1377 : Chain :=
  ⟨⟨9548602066, 9663676416⟩, 30, [], 30⟩

theorem line1377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9548602066 9663676416 :=
  path (face J) hinv route1377 (by decide +kernel)

/-- n = 8289215 (mod 8388608): B = 9549175762 (mod 9663676416), clock 30, endpoint 127610039 + 129140163 z. -/
def route1378 : Chain :=
  ⟨⟨9549175762, 9663676416⟩, 30, [], 30⟩

theorem line1378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9549175762 9663676416 :=
  path (face J) hinv route1378 (by decide +kernel)

/-- n = 8289221 (mod 8388608): B = 9549182674 (mod 9663676416), clock 30, endpoint 42536711 + 43046721 z. -/
def route1379 : Chain :=
  ⟨⟨9549182674, 9663676416⟩, 30, [], 30⟩

theorem line1379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9549182674 9663676416 :=
  path (face J) hinv route1379 (by decide +kernel)

/-- n = 8289315 (mod 8388608): B = 9549290962 (mod 9663676416), clock 30, endpoint 127611578 + 129140163 z. -/
def route1380 : Chain :=
  ⟨⟨9549290962, 9663676416⟩, 30, [], 30⟩

theorem line1380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9549290962 9663676416 :=
  path (face J) hinv route1380 (by decide +kernel)

/-- n = 8289557 (mod 8388608): B = 9549569746 (mod 9663676416), clock 30, endpoint 127615304 + 129140163 z. -/
def route1381 : Chain :=
  ⟨⟨9549569746, 9663676416⟩, 30, [], 30⟩

theorem line1381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9549569746 9663676416 :=
  path (face J) hinv route1381 (by decide +kernel)

/-- n = 8289815 (mod 8388608): B = 9549866962 (mod 9663676416), clock 30, endpoint 1148573474 + 1162261467 z. -/
def route1382 : Chain :=
  ⟨⟨9549866962, 9663676416⟩, 30, [], 30⟩

theorem line1382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9549866962 9663676416 :=
  path (face J) hinv route1382 (by decide +kernel)

/-- n = 8289831 (mod 8388608): B = 9549885394 (mod 9663676416), clock 30, endpoint 1148575691 + 1162261467 z. -/
def route1383 : Chain :=
  ⟨⟨9549885394, 9663676416⟩, 30, [], 30⟩

theorem line1383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9549885394 9663676416 :=
  path (face J) hinv route1383 (by decide +kernel)

/-- n = 8290151 (mod 8388608): B = 9550254034 (mod 9663676416), clock 30, endpoint 127624448 + 129140163 z. -/
def route1384 : Chain :=
  ⟨⟨9550254034, 9663676416⟩, 30, [], 30⟩

theorem line1384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9550254034 9663676416 :=
  path (face J) hinv route1384 (by decide +kernel)

/-- n = 8290581 (mod 8388608): B = 9550749394 (mod 9663676416), clock 30, endpoint 382893203 + 387420489 z. -/
def route1385 : Chain :=
  ⟨⟨9550749394, 9663676416⟩, 30, [], 30⟩

theorem line1385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9550749394 9663676416 :=
  path (face J) hinv route1385 (by decide +kernel)

/-- n = 8290835 (mod 8388608): B = 9551042002 (mod 9663676416), clock 30, endpoint 127634978 + 129140163 z. -/
def route1386 : Chain :=
  ⟨⟨9551042002, 9663676416⟩, 30, [], 30⟩

theorem line1386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9551042002 9663676416 :=
  path (face J) hinv route1386 (by decide +kernel)

/-- n = 8291519 (mod 8388608): B = 9551829970 (mod 9663676416), clock 30, endpoint 127645508 + 129140163 z. -/
def route1387 : Chain :=
  ⟨⟨9551829970, 9663676416⟩, 30, [], 30⟩

theorem line1387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9551829970 9663676416 :=
  path (face J) hinv route1387 (by decide +kernel)

/-- n = 8291583 (mod 8388608): B = 9551903698 (mod 9663676416), clock 30, endpoint 3446455304 + 3486784401 z. -/
def route1388 : Chain :=
  ⟨⟨9551903698, 9663676416⟩, 30, [], 30⟩

theorem line1388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9551903698 9663676416 :=
  path (face J) hinv route1388 (by decide +kernel)

/-- n = 8291638 (mod 8388608): B = 9551967058 (mod 9663676416), clock 30, endpoint 382942019 + 387420489 z. -/
def route1389 : Chain :=
  ⟨⟨9551967058, 9663676416⟩, 30, [], 30⟩

theorem line1389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9551967058 9663676416 :=
  path (face J) hinv route1389 (by decide +kernel)

/-- n = 8291747 (mod 8388608): B = 9552092626 (mod 9663676416), clock 30, endpoint 127649018 + 129140163 z. -/
def route1390 : Chain :=
  ⟨⟨9552092626, 9663676416⟩, 30, [], 30⟩

theorem line1390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9552092626 9663676416 :=
  path (face J) hinv route1390 (by decide +kernel)

/-- n = 8291929 (mod 8388608): B = 9552302290 (mod 9663676416), clock 30, endpoint 42550607 + 43046721 z. -/
def route1391 : Chain :=
  ⟨⟨9552302290, 9663676416⟩, 30, [], 30⟩

theorem line1391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9552302290 9663676416 :=
  path (face J) hinv route1391 (by decide +kernel)

/-- n = 8291942 (mod 8388608): B = 9552317266 (mod 9663676416), clock 30, endpoint 382956059 + 387420489 z. -/
def route1392 : Chain :=
  ⟨⟨9552317266, 9663676416⟩, 30, [], 30⟩

theorem line1392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9552317266 9663676416 :=
  path (face J) hinv route1392 (by decide +kernel)

/-- n = 8292368 (mod 8388608): B = 9552808018 (mod 9663676416), clock 30, endpoint 382975733 + 387420489 z. -/
def route1393 : Chain :=
  ⟨⟨9552808018, 9663676416⟩, 30, [], 30⟩

theorem line1393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9552808018 9663676416 :=
  path (face J) hinv route1393 (by decide +kernel)

/-- n = 8292613 (mod 8388608): B = 9553090258 (mod 9663676416), clock 30, endpoint 42554117 + 43046721 z. -/
def route1394 : Chain :=
  ⟨⟨9553090258, 9663676416⟩, 30, [], 30⟩

theorem line1394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9553090258 9663676416 :=
  path (face J) hinv route1394 (by decide +kernel)

/-- n = 8294039 (mod 8388608): B = 9554733010 (mod 9663676416), clock 30, endpoint 383052908 + 387420489 z. -/
def route1395 : Chain :=
  ⟨⟨9554733010, 9663676416⟩, 30, [], 30⟩

theorem line1395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9554733010 9663676416 :=
  path (face J) hinv route1395 (by decide +kernel)

/-- n = 8294196 (mod 8388608): B = 9554913874 (mod 9663676416), clock 30, endpoint 10342624259 + 10460353203 z. -/
def route1396 : Chain :=
  ⟨⟨9554913874, 9663676416⟩, 30, [], 30⟩

theorem line1396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9554913874 9663676416 :=
  path (face J) hinv route1396 (by decide +kernel)

/-- n = 8294257 (mod 8388608): B = 9554984146 (mod 9663676416), clock 30, endpoint 1149188924 + 1162261467 z. -/
def route1397 : Chain :=
  ⟨⟨9554984146, 9663676416⟩, 30, [], 30⟩

theorem line1397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9554984146 9663676416 :=
  path (face J) hinv route1397 (by decide +kernel)

/-- n = 8294447 (mod 8388608): B = 9555203026 (mod 9663676416), clock 30, endpoint 1149215249 + 1162261467 z. -/
def route1398 : Chain :=
  ⟨⟨9555203026, 9663676416⟩, 30, [], 30⟩

theorem line1398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9555203026 9663676416 :=
  path (face J) hinv route1398 (by decide +kernel)

/-- n = 8295397 (mod 8388608): B = 9556297426 (mod 9663676416), clock 30, endpoint 1149346874 + 1162261467 z. -/
def route1399 : Chain :=
  ⟨⟨9556297426, 9663676416⟩, 30, [], 30⟩

theorem line1399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9556297426 9663676416 :=
  path (face J) hinv route1399 (by decide +kernel)

/-- n = 8295463 (mod 8388608): B = 9556373458 (mod 9663676416), clock 30, endpoint 1149356018 + 1162261467 z. -/
def route1400 : Chain :=
  ⟨⟨9556373458, 9663676416⟩, 30, [], 30⟩

theorem line1400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9556373458 9663676416 :=
  path (face J) hinv route1400 (by decide +kernel)

/-- n = 8295749 (mod 8388608): B = 9556702930 (mod 9663676416), clock 30, endpoint 383131883 + 387420489 z. -/
def route1401 : Chain :=
  ⟨⟨9556702930, 9663676416⟩, 30, [], 30⟩

theorem line1401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9556702930 9663676416 :=
  path (face J) hinv route1401 (by decide +kernel)

/-- n = 8295990 (mod 8388608): B = 9556980562 (mod 9663676416), clock 30, endpoint 1149429035 + 1162261467 z. -/
def route1402 : Chain :=
  ⟨⟨9556980562, 9663676416⟩, 30, [], 30⟩

theorem line1402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9556980562 9663676416 :=
  path (face J) hinv route1402 (by decide +kernel)

/-- n = 8296038 (mod 8388608): B = 9557035858 (mod 9663676416), clock 30, endpoint 1149435686 + 1162261467 z. -/
def route1403 : Chain :=
  ⟨⟨9557035858, 9663676416⟩, 30, [], 30⟩

theorem line1403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9557035858 9663676416 :=
  path (face J) hinv route1403 (by decide +kernel)

/-- n = 8297218 (mod 8388608): B = 9558395218 (mod 9663676416), clock 30, endpoint 1149599177 + 1162261467 z. -/
def route1404 : Chain :=
  ⟨⟨9558395218, 9663676416⟩, 30, [], 30⟩

theorem line1404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9558395218 9663676416 :=
  path (face J) hinv route1404 (by decide +kernel)

/-- n = 8297514 (mod 8388608): B = 9558736210 (mod 9663676416), clock 30, endpoint 3448920566 + 3486784401 z. -/
def route1405 : Chain :=
  ⟨⟨9558736210, 9663676416⟩, 30, [], 30⟩

theorem line1405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9558736210 9663676416 :=
  path (face J) hinv route1405 (by decide +kernel)

/-- n = 8297970 (mod 8388608): B = 9559261522 (mod 9663676416), clock 30, endpoint 3449110106 + 3486784401 z. -/
def route1406 : Chain :=
  ⟨⟨9559261522, 9663676416⟩, 30, [], 30⟩

theorem line1406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9559261522 9663676416 :=
  path (face J) hinv route1406 (by decide +kernel)

/-- n = 8297976 (mod 8388608): B = 9559268434 (mod 9663676416), clock 30, endpoint 3449112599 + 3486784401 z. -/
def route1407 : Chain :=
  ⟨⟨9559268434, 9663676416⟩, 30, [], 30⟩

theorem line1407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9559268434 9663676416 :=
  path (face J) hinv route1407 (by decide +kernel)

/-- n = 8298489 (mod 8388608): B = 9559859410 (mod 9663676416), clock 30, endpoint 14194757 + 14348907 z. -/
def route1408 : Chain :=
  ⟨⟨9559859410, 9663676416⟩, 30, [], 30⟩

theorem line1408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9559859410 9663676416 :=
  path (face J) hinv route1408 (by decide +kernel)

/-- n = 8298535 (mod 8388608): B = 9559912402 (mod 9663676416), clock 30, endpoint 3449344952 + 3486784401 z. -/
def route1409 : Chain :=
  ⟨⟨9559912402, 9663676416⟩, 30, [], 30⟩

theorem line1409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9559912402 9663676416 :=
  path (face J) hinv route1409 (by decide +kernel)

/-- n = 8298706 (mod 8388608): B = 9560109394 (mod 9663676416), clock 30, endpoint 383268449 + 387420489 z. -/
def route1410 : Chain :=
  ⟨⟨9560109394, 9663676416⟩, 30, [], 30⟩

theorem line1410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9560109394 9663676416 :=
  path (face J) hinv route1410 (by decide +kernel)

/-- n = 8298863 (mod 8388608): B = 9560290258 (mod 9663676416), clock 30, endpoint 10348443866 + 10460353203 z. -/
def route1411 : Chain :=
  ⟨⟨9560290258, 9663676416⟩, 30, [], 30⟩

theorem line1411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9560290258 9663676416 :=
  path (face J) hinv route1411 (by decide +kernel)

/-- n = 8299832 (mod 8388608): B = 9561406546 (mod 9663676416), clock 30, endpoint 3449884061 + 3486784401 z. -/
def route1412 : Chain :=
  ⟨⟨9561406546, 9663676416⟩, 30, [], 30⟩

theorem line1412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9561406546 9663676416 :=
  path (face J) hinv route1412 (by decide +kernel)

/-- n = 8299895 (mod 8388608): B = 9561479122 (mod 9663676416), clock 30, endpoint 42591485 + 43046721 z. -/
def route1413 : Chain :=
  ⟨⟨9561479122, 9663676416⟩, 30, [], 30⟩

theorem line1413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9561479122 9663676416 :=
  path (face J) hinv route1413 (by decide +kernel)

/-- n = 8300371 (mod 8388608): B = 9562027474 (mod 9663676416), clock 30, endpoint 383345345 + 387420489 z. -/
def route1414 : Chain :=
  ⟨⟨9562027474, 9663676416⟩, 30, [], 30⟩

theorem line1414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9562027474 9663676416 :=
  path (face J) hinv route1414 (by decide +kernel)

/-- n = 8300737 (mod 8388608): B = 9562449106 (mod 9663676416), clock 30, endpoint 1150086743 + 1162261467 z. -/
def route1415 : Chain :=
  ⟨⟨9562449106, 9663676416⟩, 30, [], 30⟩

theorem line1415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9562449106 9663676416 :=
  path (face J) hinv route1415 (by decide +kernel)

/-- n = 8300974 (mod 8388608): B = 9562722130 (mod 9663676416), clock 30, endpoint 3450358739 + 3486784401 z. -/
def route1416 : Chain :=
  ⟨⟨9562722130, 9663676416⟩, 30, [], 30⟩

theorem line1416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9562722130 9663676416 :=
  path (face J) hinv route1416 (by decide +kernel)

/-- n = 8301055 (mod 8388608): B = 9562815442 (mod 9663676416), clock 30, endpoint 383376935 + 387420489 z. -/
def route1417 : Chain :=
  ⟨⟨9562815442, 9663676416⟩, 30, [], 30⟩

theorem line1417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9562815442 9663676416 :=
  path (face J) hinv route1417 (by decide +kernel)

/-- n = 8301204 (mod 8388608): B = 9562987090 (mod 9663676416), clock 30, endpoint 1150151447 + 1162261467 z. -/
def route1418 : Chain :=
  ⟨⟨9562987090, 9663676416⟩, 30, [], 30⟩

theorem line1418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9562987090 9663676416 :=
  path (face J) hinv route1418 (by decide +kernel)

/-- n = 8301605 (mod 8388608): B = 9563449042 (mod 9663676416), clock 30, endpoint 42600260 + 43046721 z. -/
def route1419 : Chain :=
  ⟨⟨9563449042, 9663676416⟩, 30, [], 30⟩

theorem line1419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9563449042 9663676416 :=
  path (face J) hinv route1419 (by decide +kernel)

/-- n = 8301774 (mod 8388608): B = 9563643730 (mod 9663676416), clock 30, endpoint 1150230422 + 1162261467 z. -/
def route1420 : Chain :=
  ⟨⟨9563643730, 9663676416⟩, 30, [], 30⟩

theorem line1420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9563643730 9663676416 :=
  path (face J) hinv route1420 (by decide +kernel)

/-- n = 8302051 (mod 8388608): B = 9563962834 (mod 9663676416), clock 30, endpoint 14200850 + 14348907 z. -/
def route1421 : Chain :=
  ⟨⟨9563962834, 9663676416⟩, 30, [], 30⟩

theorem line1421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9563962834 9663676416 :=
  path (face J) hinv route1421 (by decide +kernel)

/-- n = 8302078 (mod 8388608): B = 9563993938 (mod 9663676416), clock 30, endpoint 1150272542 + 1162261467 z. -/
def route1422 : Chain :=
  ⟨⟨9563993938, 9663676416⟩, 30, [], 30⟩

theorem line1422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9563993938 9663676416 :=
  path (face J) hinv route1422 (by decide +kernel)

/-- n = 8302431 (mod 8388608): B = 9564400594 (mod 9663676416), clock 30, endpoint 383440484 + 387420489 z. -/
def route1423 : Chain :=
  ⟨⟨9564400594, 9663676416⟩, 30, [], 30⟩

theorem line1423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9564400594 9663676416 :=
  path (face J) hinv route1423 (by decide +kernel)

/-- n = 8302899 (mod 8388608): B = 9564939730 (mod 9663676416), clock 30, endpoint 1150386293 + 1162261467 z. -/
def route1424 : Chain :=
  ⟨⟨9564939730, 9663676416⟩, 30, [], 30⟩

theorem line1424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9564939730 9663676416 :=
  path (face J) hinv route1424 (by decide +kernel)

/-- n = 8302990 (mod 8388608): B = 9565044562 (mod 9663676416), clock 30, endpoint 1150398902 + 1162261467 z. -/
def route1425 : Chain :=
  ⟨⟨9565044562, 9663676416⟩, 30, [], 30⟩

theorem line1425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9565044562 9663676416 :=
  path (face J) hinv route1425 (by decide +kernel)

/-- n = 8302995 (mod 8388608): B = 9565050322 (mod 9663676416), clock 30, endpoint 127822178 + 129140163 z. -/
def route1426 : Chain :=
  ⟨⟨9565050322, 9663676416⟩, 30, [], 30⟩

theorem line1426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9565050322 9663676416 :=
  path (face J) hinv route1426 (by decide +kernel)

/-- n = 8303062 (mod 8388608): B = 9565127506 (mod 9663676416), clock 30, endpoint 383469626 + 387420489 z. -/
def route1427 : Chain :=
  ⟨⟨9565127506, 9663676416⟩, 30, [], 30⟩

theorem line1427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9565127506 9663676416 :=
  path (face J) hinv route1427 (by decide +kernel)

/-- n = 8303381 (mod 8388608): B = 9565494994 (mod 9663676416), clock 30, endpoint 383484359 + 387420489 z. -/
def route1428 : Chain :=
  ⟨⟨9565494994, 9663676416⟩, 30, [], 30⟩

theorem line1428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9565494994 9663676416 :=
  path (face J) hinv route1428 (by decide +kernel)

/-- n = 8303518 (mod 8388608): B = 9565652818 (mod 9663676416), clock 30, endpoint 383490686 + 387420489 z. -/
def route1429 : Chain :=
  ⟨⟨9565652818, 9663676416⟩, 30, [], 30⟩

theorem line1429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9565652818 9663676416 :=
  path (face J) hinv route1429 (by decide +kernel)

/-- n = 8304019 (mod 8388608): B = 9566229970 (mod 9663676416), clock 30, endpoint 383513825 + 387420489 z. -/
def route1430 : Chain :=
  ⟨⟨9566229970, 9663676416⟩, 30, [], 30⟩

theorem line1430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9566229970 9663676416 :=
  path (face J) hinv route1430 (by decide +kernel)

/-- n = 8304341 (mod 8388608): B = 9566600914 (mod 9663676416), clock 30, endpoint 42614300 + 43046721 z. -/
def route1431 : Chain :=
  ⟨⟨9566600914, 9663676416⟩, 30, [], 30⟩

theorem line1431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9566600914 9663676416 :=
  path (face J) hinv route1431 (by decide +kernel)

/-- n = 8304467 (mod 8388608): B = 9566746066 (mod 9663676416), clock 30, endpoint 1150603544 + 1162261467 z. -/
def route1432 : Chain :=
  ⟨⟨9566746066, 9663676416⟩, 30, [], 30⟩

theorem line1432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9566746066 9663676416 :=
  path (face J) hinv route1432 (by decide +kernel)

/-- n = 8304501 (mod 8388608): B = 9566785234 (mod 9663676416), clock 30, endpoint 127845362 + 129140163 z. -/
def route1433 : Chain :=
  ⟨⟨9566785234, 9663676416⟩, 30, [], 30⟩

theorem line1433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9566785234 9663676416 :=
  path (face J) hinv route1433 (by decide +kernel)

/-- n = 8304905 (mod 8388608): B = 9567250642 (mod 9663676416), clock 30, endpoint 1150664231 + 1162261467 z. -/
def route1434 : Chain :=
  ⟨⟨9567250642, 9663676416⟩, 30, [], 30⟩

theorem line1434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9567250642 9663676416 :=
  path (face J) hinv route1434 (by decide +kernel)

/-- n = 8305403 (mod 8388608): B = 9567824338 (mod 9663676416), clock 30, endpoint 127859249 + 129140163 z. -/
def route1435 : Chain :=
  ⟨⟨9567824338, 9663676416⟩, 30, [], 30⟩

theorem line1435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9567824338 9663676416 :=
  path (face J) hinv route1435 (by decide +kernel)

/-- n = 8305696 (mod 8388608): B = 9568161874 (mod 9663676416), clock 30, endpoint 10356964418 + 10460353203 z. -/
def route1436 : Chain :=
  ⟨⟨9568161874, 9663676416⟩, 30, [], 30⟩

theorem line1436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9568161874 9663676416 :=
  path (face J) hinv route1436 (by decide +kernel)

/-- n = 8305703 (mod 8388608): B = 9568169938 (mod 9663676416), clock 30, endpoint 1150774796 + 1162261467 z. -/
def route1437 : Chain :=
  ⟨⟨9568169938, 9663676416⟩, 30, [], 30⟩

theorem line1437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9568169938 9663676416 :=
  path (face J) hinv route1437 (by decide +kernel)

/-- n = 8305815 (mod 8388608): B = 9568298962 (mod 9663676416), clock 30, endpoint 1150790312 + 1162261467 z. -/
def route1438 : Chain :=
  ⟨⟨9568298962, 9663676416⟩, 30, [], 30⟩

theorem line1438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9568298962 9663676416 :=
  path (face J) hinv route1438 (by decide +kernel)

/-- n = 8306119 (mod 8388608): B = 9568649170 (mod 9663676416), clock 30, endpoint 1150832432 + 1162261467 z. -/
def route1439 : Chain :=
  ⟨⟨9568649170, 9663676416⟩, 30, [], 30⟩

theorem line1439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9568649170 9663676416 :=
  path (face J) hinv route1439 (by decide +kernel)

/-- n = 8306421 (mod 8388608): B = 9568997074 (mod 9663676416), clock 30, endpoint 42624974 + 43046721 z. -/
def route1440 : Chain :=
  ⟨⟨9568997074, 9663676416⟩, 30, [], 30⟩

theorem line1440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9568997074 9663676416 :=
  path (face J) hinv route1440 (by decide +kernel)

/-- n = 8306439 (mod 8388608): B = 9569017810 (mod 9663676416), clock 30, endpoint 127875197 + 129140163 z. -/
def route1441 : Chain :=
  ⟨⟨9569017810, 9663676416⟩, 30, [], 30⟩

theorem line1441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9569017810 9663676416 :=
  path (face J) hinv route1441 (by decide +kernel)

/-- n = 8306771 (mod 8388608): B = 9569400274 (mod 9663676416), clock 30, endpoint 127880309 + 129140163 z. -/
def route1442 : Chain :=
  ⟨⟨9569400274, 9663676416⟩, 30, [], 30⟩

theorem line1442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9569400274 9663676416 :=
  path (face J) hinv route1442 (by decide +kernel)

/-- n = 8306793 (mod 8388608): B = 9569425618 (mod 9663676416), clock 30, endpoint 383641940 + 387420489 z. -/
def route1443 : Chain :=
  ⟨⟨9569425618, 9663676416⟩, 30, [], 30⟩

theorem line1443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9569425618 9663676416 :=
  path (face J) hinv route1443 (by decide +kernel)

/-- n = 8306829 (mod 8388608): B = 9569467090 (mod 9663676416), clock 30, endpoint 383643602 + 387420489 z. -/
def route1444 : Chain :=
  ⟨⟨9569467090, 9663676416⟩, 30, [], 30⟩

theorem line1444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9569467090 9663676416 :=
  path (face J) hinv route1444 (by decide +kernel)

/-- n = 8306963 (mod 8388608): B = 9569621458 (mod 9663676416), clock 30, endpoint 42627755 + 43046721 z. -/
def route1445 : Chain :=
  ⟨⟨9569621458, 9663676416⟩, 30, [], 30⟩

theorem line1445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9569621458 9663676416 :=
  path (face J) hinv route1445 (by decide +kernel)

/-- n = 8307009 (mod 8388608): B = 9569674450 (mod 9663676416), clock 30, endpoint 127883972 + 129140163 z. -/
def route1446 : Chain :=
  ⟨⟨9569674450, 9663676416⟩, 30, [], 30⟩

theorem line1446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9569674450 9663676416 :=
  path (face J) hinv route1446 (by decide +kernel)

/-- n = 8307204 (mod 8388608): B = 9569899090 (mod 9663676416), clock 30, endpoint 383660921 + 387420489 z. -/
def route1447 : Chain :=
  ⟨⟨9569899090, 9663676416⟩, 30, [], 30⟩

theorem line1447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9569899090 9663676416 :=
  path (face J) hinv route1447 (by decide +kernel)

/-- n = 8307432 (mod 8388608): B = 9570161746 (mod 9663676416), clock 30, endpoint 383671451 + 387420489 z. -/
def route1448 : Chain :=
  ⟨⟨9570161746, 9663676416⟩, 30, [], 30⟩

theorem line1448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9570161746 9663676416 :=
  path (face J) hinv route1448 (by decide +kernel)

/-- n = 8307465 (mod 8388608): B = 9570199762 (mod 9663676416), clock 30, endpoint 127890992 + 129140163 z. -/
def route1449 : Chain :=
  ⟨⟨9570199762, 9663676416⟩, 30, [], 30⟩

theorem line1449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9570199762 9663676416 :=
  path (face J) hinv route1449 (by decide +kernel)

/-- n = 8307470 (mod 8388608): B = 9570205522 (mod 9663676416), clock 30, endpoint 383673206 + 387420489 z. -/
def route1450 : Chain :=
  ⟨⟨9570205522, 9663676416⟩, 30, [], 30⟩

theorem line1450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9570205522 9663676416 :=
  path (face J) hinv route1450 (by decide +kernel)

/-- n = 8307477 (mod 8388608): B = 9570213586 (mod 9663676416), clock 30, endpoint 383673530 + 387420489 z. -/
def route1451 : Chain :=
  ⟨⟨9570213586, 9663676416⟩, 30, [], 30⟩

theorem line1451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9570213586 9663676416 :=
  path (face J) hinv route1451 (by decide +kernel)

/-- n = 8307608 (mod 8388608): B = 9570364498 (mod 9663676416), clock 30, endpoint 1151038736 + 1162261467 z. -/
def route1452 : Chain :=
  ⟨⟨9570364498, 9663676416⟩, 30, [], 30⟩

theorem line1452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9570364498 9663676416 :=
  path (face J) hinv route1452 (by decide +kernel)

/-- n = 8308458 (mod 8388608): B = 9571343698 (mod 9663676416), clock 30, endpoint 383718836 + 387420489 z. -/
def route1453 : Chain :=
  ⟨⟨9571343698, 9663676416⟩, 30, [], 30⟩

theorem line1453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9571343698 9663676416 :=
  path (face J) hinv route1453 (by decide +kernel)

/-- n = 8308656 (mod 8388608): B = 9571571794 (mod 9663676416), clock 30, endpoint 383727980 + 387420489 z. -/
def route1454 : Chain :=
  ⟨⟨9571571794, 9663676416⟩, 30, [], 30⟩

theorem line1454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9571571794 9663676416 :=
  path (face J) hinv route1454 (by decide +kernel)

/-- n = 8308862 (mod 8388608): B = 9571809106 (mod 9663676416), clock 30, endpoint 1151212481 + 1162261467 z. -/
def route1455 : Chain :=
  ⟨⟨9571809106, 9663676416⟩, 30, [], 30⟩

theorem line1455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9571809106 9663676416 :=
  path (face J) hinv route1455 (by decide +kernel)

/-- n = 8309266 (mod 8388608): B = 9572274514 (mod 9663676416), clock 30, endpoint 3453805367 + 3486784401 z. -/
def route1456 : Chain :=
  ⟨⟨9572274514, 9663676416⟩, 30, [], 30⟩

theorem line1456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9572274514 9663676416 :=
  path (face J) hinv route1456 (by decide +kernel)

/-- n = 8309460 (mod 8388608): B = 9572498002 (mod 9663676416), clock 30, endpoint 1151295335 + 1162261467 z. -/
def route1457 : Chain :=
  ⟨⟨9572498002, 9663676416⟩, 30, [], 30⟩

theorem line1457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9572498002 9663676416 :=
  path (face J) hinv route1457 (by decide +kernel)

/-- n = 8309606 (mod 8388608): B = 9572666194 (mod 9663676416), clock 30, endpoint 383771855 + 387420489 z. -/
def route1458 : Chain :=
  ⟨⟨9572666194, 9663676416⟩, 30, [], 30⟩

theorem line1458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9572666194 9663676416 :=
  path (face J) hinv route1458 (by decide +kernel)

/-- n = 8310062 (mod 8388608): B = 9573191506 (mod 9663676416), clock 30, endpoint 383792915 + 387420489 z. -/
def route1459 : Chain :=
  ⟨⟨9573191506, 9663676416⟩, 30, [], 30⟩

theorem line1459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9573191506 9663676416 :=
  path (face J) hinv route1459 (by decide +kernel)

/-- n = 8310366 (mod 8388608): B = 9573541714 (mod 9663676416), clock 30, endpoint 383806955 + 387420489 z. -/
def route1460 : Chain :=
  ⟨⟨9573541714, 9663676416⟩, 30, [], 30⟩

theorem line1460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9573541714 9663676416 :=
  path (face J) hinv route1460 (by decide +kernel)

/-- n = 8310431 (mod 8388608): B = 9573616594 (mod 9663676416), clock 30, endpoint 1151429870 + 1162261467 z. -/
def route1461 : Chain :=
  ⟨⟨9573616594, 9663676416⟩, 30, [], 30⟩

theorem line1461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9573616594 9663676416 :=
  path (face J) hinv route1461 (by decide +kernel)

/-- n = 8310822 (mod 8388608): B = 9574067026 (mod 9663676416), clock 30, endpoint 383828015 + 387420489 z. -/
def route1462 : Chain :=
  ⟨⟨9574067026, 9663676416⟩, 30, [], 30⟩

theorem line1462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9574067026 9663676416 :=
  path (face J) hinv route1462 (by decide +kernel)

/-- n = 8311039 (mod 8388608): B = 9574317010 (mod 9663676416), clock 30, endpoint 1151514110 + 1162261467 z. -/
def route1463 : Chain :=
  ⟨⟨9574317010, 9663676416⟩, 30, [], 30⟩

theorem line1463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9574317010 9663676416 :=
  path (face J) hinv route1463 (by decide +kernel)

/-- n = 8311109 (mod 8388608): B = 9574397650 (mod 9663676416), clock 30, endpoint 42649031 + 43046721 z. -/
def route1464 : Chain :=
  ⟨⟨9574397650, 9663676416⟩, 30, [], 30⟩

theorem line1464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9574397650 9663676416 :=
  path (face J) hinv route1464 (by decide +kernel)

/-- n = 8311175 (mod 8388608): B = 9574473682 (mod 9663676416), clock 30, endpoint 1151532956 + 1162261467 z. -/
def route1465 : Chain :=
  ⟨⟨9574473682, 9663676416⟩, 30, [], 30⟩

theorem line1465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9574473682 9663676416 :=
  path (face J) hinv route1465 (by decide +kernel)

/-- n = 8311263 (mod 8388608): B = 9574575058 (mod 9663676416), clock 30, endpoint 383848382 + 387420489 z. -/
def route1466 : Chain :=
  ⟨⟨9574575058, 9663676416⟩, 30, [], 30⟩

theorem line1466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9574575058 9663676416 :=
  path (face J) hinv route1466 (by decide +kernel)

/-- n = 8311600 (mod 8388608): B = 9574963282 (mod 9663676416), clock 30, endpoint 127954649 + 129140163 z. -/
def route1467 : Chain :=
  ⟨⟨9574963282, 9663676416⟩, 30, [], 30⟩

theorem line1467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9574963282 9663676416 :=
  path (face J) hinv route1467 (by decide +kernel)

/-- n = 8311624 (mod 8388608): B = 9574990930 (mod 9663676416), clock 30, endpoint 1151595164 + 1162261467 z. -/
def route1468 : Chain :=
  ⟨⟨9574990930, 9663676416⟩, 30, [], 30⟩

theorem line1468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9574990930 9663676416 :=
  path (face J) hinv route1468 (by decide +kernel)

/-- n = 8311719 (mod 8388608): B = 9575100370 (mod 9663676416), clock 30, endpoint 383869442 + 387420489 z. -/
def route1469 : Chain :=
  ⟨⟨9575100370, 9663676416⟩, 30, [], 30⟩

theorem line1469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9575100370 9663676416 :=
  path (face J) hinv route1469 (by decide +kernel)

/-- n = 8311799 (mod 8388608): B = 9575192530 (mod 9663676416), clock 30, endpoint 1151619410 + 1162261467 z. -/
def route1470 : Chain :=
  ⟨⟨9575192530, 9663676416⟩, 30, [], 30⟩

theorem line1470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9575192530 9663676416 :=
  path (face J) hinv route1470 (by decide +kernel)

/-- n = 8311822 (mod 8388608): B = 9575219026 (mod 9663676416), clock 30, endpoint 1151622596 + 1162261467 z. -/
def route1471 : Chain :=
  ⟨⟨9575219026, 9663676416⟩, 30, [], 30⟩

theorem line1471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9575219026 9663676416 :=
  path (face J) hinv route1471 (by decide +kernel)

/-- n = 8311942 (mod 8388608): B = 9575357266 (mod 9663676416), clock 30, endpoint 127959914 + 129140163 z. -/
def route1472 : Chain :=
  ⟨⟨9575357266, 9663676416⟩, 30, [], 30⟩

theorem line1472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9575357266 9663676416 :=
  path (face J) hinv route1472 (by decide +kernel)

/-- n = 8312942 (mod 8388608): B = 9576509266 (mod 9663676416), clock 30, endpoint 10365999968 + 10460353203 z. -/
def route1473 : Chain :=
  ⟨⟨9576509266, 9663676416⟩, 30, [], 30⟩

theorem line1473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9576509266 9663676416 :=
  path (face J) hinv route1473 (by decide +kernel)

/-- n = 8313066 (mod 8388608): B = 9576652114 (mod 9663676416), clock 30, endpoint 1151794955 + 1162261467 z. -/
def route1474 : Chain :=
  ⟨⟨9576652114, 9663676416⟩, 30, [], 30⟩

theorem line1474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9576652114 9663676416 :=
  path (face J) hinv route1474 (by decide +kernel)

/-- n = 8313142 (mod 8388608): B = 9576739666 (mod 9663676416), clock 30, endpoint 1151805485 + 1162261467 z. -/
def route1475 : Chain :=
  ⟨⟨9576739666, 9663676416⟩, 30, [], 30⟩

theorem line1475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9576739666 9663676416 :=
  path (face J) hinv route1475 (by decide +kernel)

/-- n = 8313158 (mod 8388608): B = 9576758098 (mod 9663676416), clock 30, endpoint 127978634 + 129140163 z. -/
def route1476 : Chain :=
  ⟨⟨9576758098, 9663676416⟩, 30, [], 30⟩

theorem line1476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9576758098 9663676416 :=
  path (face J) hinv route1476 (by decide +kernel)

/-- n = 8313261 (mod 8388608): B = 9576876754 (mod 9663676416), clock 30, endpoint 42660074 + 43046721 z. -/
def route1477 : Chain :=
  ⟨⟨9576876754, 9663676416⟩, 30, [], 30⟩

theorem line1477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9576876754 9663676416 :=
  path (face J) hinv route1477 (by decide +kernel)

/-- n = 8313802 (mod 8388608): B = 9577499986 (mod 9663676416), clock 30, endpoint 3455690789 + 3486784401 z. -/
def route1478 : Chain :=
  ⟨⟨9577499986, 9663676416⟩, 30, [], 30⟩

theorem line1478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9577499986 9663676416 :=
  path (face J) hinv route1478 (by decide +kernel)

/-- n = 8314602 (mod 8388608): B = 9578421586 (mod 9663676416), clock 30, endpoint 128000864 + 129140163 z. -/
def route1479 : Chain :=
  ⟨⟨9578421586, 9663676416⟩, 30, [], 30⟩

theorem line1479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9578421586 9663676416 :=
  path (face J) hinv route1479 (by decide +kernel)

/-- n = 8315512 (mod 8388608): B = 9579469906 (mod 9663676416), clock 30, endpoint 3456401564 + 3486784401 z. -/
def route1480 : Chain :=
  ⟨⟨9579469906, 9663676416⟩, 30, [], 30⟩

theorem line1480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9579469906 9663676416 :=
  path (face J) hinv route1480 (by decide +kernel)

/-- n = 8315846 (mod 8388608): B = 9579854674 (mod 9663676416), clock 30, endpoint 384060044 + 387420489 z. -/
def route1481 : Chain :=
  ⟨⟨9579854674, 9663676416⟩, 30, [], 30⟩

theorem line1481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9579854674 9663676416 :=
  path (face J) hinv route1481 (by decide +kernel)

/-- n = 8316366 (mod 8388608): B = 9580453714 (mod 9663676416), clock 30, endpoint 3456756533 + 3486784401 z. -/
def route1482 : Chain :=
  ⟨⟨9580453714, 9663676416⟩, 30, [], 30⟩

theorem line1482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9580453714 9663676416 :=
  path (face J) hinv route1482 (by decide +kernel)

/-- n = 8316481 (mod 8388608): B = 9580586194 (mod 9663676416), clock 30, endpoint 1152268112 + 1162261467 z. -/
def route1483 : Chain :=
  ⟨⟨9580586194, 9663676416⟩, 30, [], 30⟩

theorem line1483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9580586194 9663676416 :=
  path (face J) hinv route1483 (by decide +kernel)

/-- n = 8316889 (mod 8388608): B = 9581056210 (mod 9663676416), clock 30, endpoint 128036072 + 129140163 z. -/
def route1484 : Chain :=
  ⟨⟨9581056210, 9663676416⟩, 30, [], 30⟩

theorem line1484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9581056210 9663676416 :=
  path (face J) hinv route1484 (by decide +kernel)

/-- n = 8317226 (mod 8388608): B = 9581444434 (mod 9663676416), clock 30, endpoint 1152371333 + 1162261467 z. -/
def route1485 : Chain :=
  ⟨⟨9581444434, 9663676416⟩, 30, [], 30⟩

theorem line1485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9581444434 9663676416 :=
  path (face J) hinv route1485 (by decide +kernel)

/-- n = 8317459 (mod 8388608): B = 9581712850 (mod 9663676416), clock 30, endpoint 1152403616 + 1162261467 z. -/
def route1486 : Chain :=
  ⟨⟨9581712850, 9663676416⟩, 30, [], 30⟩

theorem line1486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9581712850 9663676416 :=
  path (face J) hinv route1486 (by decide +kernel)

/-- n = 8317495 (mod 8388608): B = 9581754322 (mod 9663676416), clock 30, endpoint 384136202 + 387420489 z. -/
def route1487 : Chain :=
  ⟨⟨9581754322, 9663676416⟩, 30, [], 30⟩

theorem line1487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9581754322 9663676416 :=
  path (face J) hinv route1487 (by decide +kernel)

/-- n = 8317507 (mod 8388608): B = 9581768146 (mod 9663676416), clock 30, endpoint 1152410267 + 1162261467 z. -/
def route1488 : Chain :=
  ⟨⟨9581768146, 9663676416⟩, 30, [], 30⟩

theorem line1488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9581768146 9663676416 :=
  path (face J) hinv route1488 (by decide +kernel)

/-- n = 8317682 (mod 8388608): B = 9581969746 (mod 9663676416), clock 30, endpoint 1152434513 + 1162261467 z. -/
def route1489 : Chain :=
  ⟨⟨9581969746, 9663676416⟩, 30, [], 30⟩

theorem line1489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9581969746 9663676416 :=
  path (face J) hinv route1489 (by decide +kernel)

/-- n = 8317786 (mod 8388608): B = 9582089554 (mod 9663676416), clock 30, endpoint 1152448922 + 1162261467 z. -/
def route1490 : Chain :=
  ⟨⟨9582089554, 9663676416⟩, 30, [], 30⟩

theorem line1490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9582089554 9663676416 :=
  path (face J) hinv route1490 (by decide +kernel)

/-- n = 8317811 (mod 8388608): B = 9582118354 (mod 9663676416), clock 30, endpoint 1152452387 + 1162261467 z. -/
def route1491 : Chain :=
  ⟨⟨9582118354, 9663676416⟩, 30, [], 30⟩

theorem line1491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9582118354 9663676416 :=
  path (face J) hinv route1491 (by decide +kernel)

/-- n = 8318415 (mod 8388608): B = 9582814162 (mod 9663676416), clock 30, endpoint 384178691 + 387420489 z. -/
def route1492 : Chain :=
  ⟨⟨9582814162, 9663676416⟩, 30, [], 30⟩

theorem line1492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9582814162 9663676416 :=
  path (face J) hinv route1492 (by decide +kernel)

/-- n = 8318691 (mod 8388608): B = 9583132114 (mod 9663676416), clock 30, endpoint 42687938 + 43046721 z. -/
def route1493 : Chain :=
  ⟨⟨9583132114, 9663676416⟩, 30, [], 30⟩

theorem line1493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9583132114 9663676416 :=
  path (face J) hinv route1493 (by decide +kernel)

/-- n = 8318991 (mod 8388608): B = 9583477714 (mod 9663676416), clock 30, endpoint 384205295 + 387420489 z. -/
def route1494 : Chain :=
  ⟨⟨9583477714, 9663676416⟩, 30, [], 30⟩

theorem line1494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9583477714 9663676416 :=
  path (face J) hinv route1494 (by decide +kernel)

/-- n = 8319407 (mod 8388608): B = 9583956946 (mod 9663676416), clock 30, endpoint 1152673517 + 1162261467 z. -/
def route1495 : Chain :=
  ⟨⟨9583956946, 9663676416⟩, 30, [], 30⟩

theorem line1495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9583956946 9663676416 :=
  path (face J) hinv route1495 (by decide +kernel)

/-- n = 8319957 (mod 8388608): B = 9584590546 (mod 9663676416), clock 30, endpoint 1152749720 + 1162261467 z. -/
def route1496 : Chain :=
  ⟨⟨9584590546, 9663676416⟩, 30, [], 30⟩

theorem line1496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9584590546 9663676416 :=
  path (face J) hinv route1496 (by decide +kernel)

/-- n = 8320561 (mod 8388608): B = 9585286354 (mod 9663676416), clock 30, endpoint 128092601 + 129140163 z. -/
def route1497 : Chain :=
  ⟨⟨9585286354, 9663676416⟩, 30, [], 30⟩

theorem line1497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9585286354 9663676416 :=
  path (face J) hinv route1497 (by decide +kernel)

/-- n = 8320642 (mod 8388608): B = 9585379666 (mod 9663676416), clock 30, endpoint 384281543 + 387420489 z. -/
def route1498 : Chain :=
  ⟨⟨9585379666, 9663676416⟩, 30, [], 30⟩

theorem line1498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9585379666 9663676416 :=
  path (face J) hinv route1498 (by decide +kernel)

/-- n = 8321131 (mod 8388608): B = 9585942994 (mod 9663676416), clock 30, endpoint 128101376 + 129140163 z. -/
def route1499 : Chain :=
  ⟨⟨9585942994, 9663676416⟩, 30, [], 30⟩

theorem line1499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9585942994 9663676416 :=
  path (face J) hinv route1499 (by decide +kernel)

/-- n = 8321137 (mod 8388608): B = 9585949906 (mod 9663676416), clock 30, endpoint 1152913211 + 1162261467 z. -/
def route1500 : Chain :=
  ⟨⟨9585949906, 9663676416⟩, 30, [], 30⟩

theorem line1500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9585949906 9663676416 :=
  path (face J) hinv route1500 (by decide +kernel)

/-- n = 8321221 (mod 8388608): B = 9586046674 (mod 9663676416), clock 30, endpoint 128102762 + 129140163 z. -/
def route1501 : Chain :=
  ⟨⟨9586046674, 9663676416⟩, 30, [], 30⟩

theorem line1501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9586046674 9663676416 :=
  path (face J) hinv route1501 (by decide +kernel)

/-- n = 8321391 (mod 8388608): B = 9586242514 (mod 9663676416), clock 30, endpoint 1152948404 + 1162261467 z. -/
def route1502 : Chain :=
  ⟨⟨9586242514, 9663676416⟩, 30, [], 30⟩

theorem line1502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9586242514 9663676416 :=
  path (face J) hinv route1502 (by decide +kernel)

/-- n = 8321479 (mod 8388608): B = 9586343890 (mod 9663676416), clock 30, endpoint 1152960596 + 1162261467 z. -/
def route1503 : Chain :=
  ⟨⟨9586343890, 9663676416⟩, 30, [], 30⟩

theorem line1503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9586343890 9663676416 :=
  path (face J) hinv route1503 (by decide +kernel)

/-- n = 8322043 (mod 8388608): B = 9586993618 (mod 9663676416), clock 30, endpoint 128115416 + 129140163 z. -/
def route1504 : Chain :=
  ⟨⟨9586993618, 9663676416⟩, 30, [], 30⟩

theorem line1504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9586993618 9663676416 :=
  path (face J) hinv route1504 (by decide +kernel)

/-- n = 8322199 (mod 8388608): B = 9587173330 (mod 9663676416), clock 30, endpoint 3459181061 + 3486784401 z. -/
def route1505 : Chain :=
  ⟨⟨9587173330, 9663676416⟩, 30, [], 30⟩

theorem line1505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9587173330 9663676416 :=
  path (face J) hinv route1505 (by decide +kernel)

/-- n = 8322499 (mod 8388608): B = 9587518930 (mod 9663676416), clock 30, endpoint 128122436 + 129140163 z. -/
def route1506 : Chain :=
  ⟨⟨9587518930, 9663676416⟩, 30, [], 30⟩

theorem line1506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9587518930 9663676416 :=
  path (face J) hinv route1506 (by decide +kernel)

/-- n = 8322511 (mod 8388608): B = 9587532754 (mod 9663676416), clock 30, endpoint 384367862 + 387420489 z. -/
def route1507 : Chain :=
  ⟨⟨9587532754, 9663676416⟩, 30, [], 30⟩

theorem line1507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9587532754 9663676416 :=
  path (face J) hinv route1507 (by decide +kernel)

/-- n = 8322907 (mod 8388608): B = 9587988946 (mod 9663676416), clock 30, endpoint 384386150 + 387420489 z. -/
def route1508 : Chain :=
  ⟨⟨9587988946, 9663676416⟩, 30, [], 30⟩

theorem line1508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9587988946 9663676416 :=
  path (face J) hinv route1508 (by decide +kernel)

/-- n = 8323188 (mod 8388608): B = 9588312658 (mod 9663676416), clock 30, endpoint 384399128 + 387420489 z. -/
def route1509 : Chain :=
  ⟨⟨9588312658, 9663676416⟩, 30, [], 30⟩

theorem line1509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9588312658 9663676416 :=
  path (face J) hinv route1509 (by decide +kernel)

/-- n = 8323266 (mod 8388608): B = 9588402514 (mod 9663676416), clock 30, endpoint 1153208189 + 1162261467 z. -/
def route1510 : Chain :=
  ⟨⟨9588402514, 9663676416⟩, 30, [], 30⟩

theorem line1510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9588402514 9663676416 :=
  path (face J) hinv route1510 (by decide +kernel)

/-- n = 8323409 (mod 8388608): B = 9588567250 (mod 9663676416), clock 30, endpoint 3459684008 + 3486784401 z. -/
def route1511 : Chain :=
  ⟨⟨9588567250, 9663676416⟩, 30, [], 30⟩

theorem line1511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9588567250 9663676416 :=
  path (face J) hinv route1511 (by decide +kernel)

/-- n = 8323525 (mod 8388608): B = 9588700882 (mod 9663676416), clock 30, endpoint 128138231 + 129140163 z. -/
def route1512 : Chain :=
  ⟨⟨9588700882, 9663676416⟩, 30, [], 30⟩

theorem line1512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9588700882 9663676416 :=
  path (face J) hinv route1512 (by decide +kernel)

/-- n = 8323651 (mod 8388608): B = 9588846034 (mod 9663676416), clock 30, endpoint 384420512 + 387420489 z. -/
def route1513 : Chain :=
  ⟨⟨9588846034, 9663676416⟩, 30, [], 30⟩

theorem line1513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9588846034 9663676416 :=
  path (face J) hinv route1513 (by decide +kernel)

/-- n = 8323689 (mod 8388608): B = 9588889810 (mod 9663676416), clock 30, endpoint 1153266797 + 1162261467 z. -/
def route1514 : Chain :=
  ⟨⟨9588889810, 9663676416⟩, 30, [], 30⟩

theorem line1514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9588889810 9663676416 :=
  path (face J) hinv route1514 (by decide +kernel)

/-- n = 8324435 (mod 8388608): B = 9589749202 (mod 9663676416), clock 30, endpoint 3460110473 + 3486784401 z. -/
def route1515 : Chain :=
  ⟨⟨9589749202, 9663676416⟩, 30, [], 30⟩

theorem line1515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9589749202 9663676416 :=
  path (face J) hinv route1515 (by decide +kernel)

/-- n = 8324564 (mod 8388608): B = 9589897810 (mod 9663676416), clock 30, endpoint 384462677 + 387420489 z. -/
def route1516 : Chain :=
  ⟨⟨9589897810, 9663676416⟩, 30, [], 30⟩

theorem line1516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9589897810 9663676416 :=
  path (face J) hinv route1516 (by decide +kernel)

/-- n = 8324741 (mod 8388608): B = 9590101714 (mod 9663676416), clock 30, endpoint 128156951 + 129140163 z. -/
def route1517 : Chain :=
  ⟨⟨9590101714, 9663676416⟩, 30, [], 30⟩

theorem line1517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9590101714 9663676416 :=
  path (face J) hinv route1517 (by decide +kernel)

/-- n = 8325235 (mod 8388608): B = 9590670802 (mod 9663676416), clock 30, endpoint 128164556 + 129140163 z. -/
def route1518 : Chain :=
  ⟨⟨9590670802, 9663676416⟩, 30, [], 30⟩

theorem line1518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9590670802 9663676416 :=
  path (face J) hinv route1518 (by decide +kernel)

/-- n = 8325442 (mod 8388608): B = 9590909266 (mod 9663676416), clock 30, endpoint 1153509680 + 1162261467 z. -/
def route1519 : Chain :=
  ⟨⟨9590909266, 9663676416⟩, 30, [], 30⟩

theorem line1519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9590909266 9663676416 :=
  path (face J) hinv route1519 (by decide +kernel)

/-- n = 8325446 (mod 8388608): B = 9590913874 (mod 9663676416), clock 30, endpoint 3460530701 + 3486784401 z. -/
def route1520 : Chain :=
  ⟨⟨9590913874, 9663676416⟩, 30, [], 30⟩

theorem line1520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9590913874 9663676416 :=
  path (face J) hinv route1520 (by decide +kernel)

/-- n = 8325514 (mod 8388608): B = 9590992210 (mod 9663676416), clock 30, endpoint 384506552 + 387420489 z. -/
def route1521 : Chain :=
  ⟨⟨9590992210, 9663676416⟩, 30, [], 30⟩

theorem line1521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9590992210 9663676416 :=
  path (face J) hinv route1521 (by decide +kernel)

/-- n = 8325529 (mod 8388608): B = 9591009490 (mod 9663676416), clock 30, endpoint 384507245 + 387420489 z. -/
def route1522 : Chain :=
  ⟨⟨9591009490, 9663676416⟩, 30, [], 30⟩

theorem line1522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9591009490 9663676416 :=
  path (face J) hinv route1522 (by decide +kernel)

/-- n = 8325544 (mod 8388608): B = 9591026770 (mod 9663676416), clock 30, endpoint 384507938 + 387420489 z. -/
def route1523 : Chain :=
  ⟨⟨9591026770, 9663676416⟩, 30, [], 30⟩

theorem line1523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9591026770 9663676416 :=
  path (face J) hinv route1523 (by decide +kernel)

/-- n = 8325670 (mod 8388608): B = 9591171922 (mod 9663676416), clock 30, endpoint 1153541270 + 1162261467 z. -/
def route1524 : Chain :=
  ⟨⟨9591171922, 9663676416⟩, 30, [], 30⟩

theorem line1524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9591171922 9663676416 :=
  path (face J) hinv route1524 (by decide +kernel)

/-- n = 8326350 (mod 8388608): B = 9591955282 (mod 9663676416), clock 30, endpoint 384545162 + 387420489 z. -/
def route1525 : Chain :=
  ⟨⟨9591955282, 9663676416⟩, 30, [], 30⟩

theorem line1525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9591955282 9663676416 :=
  path (face J) hinv route1525 (by decide +kernel)

/-- n = 8327262 (mod 8388608): B = 9593005906 (mod 9663676416), clock 30, endpoint 384587282 + 387420489 z. -/
def route1526 : Chain :=
  ⟨⟨9593005906, 9663676416⟩, 30, [], 30⟩

theorem line1526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9593005906 9663676416 :=
  path (face J) hinv route1526 (by decide +kernel)

/-- n = 8327399 (mod 8388608): B = 9593163730 (mod 9663676416), clock 30, endpoint 3461342483 + 3486784401 z. -/
def route1527 : Chain :=
  ⟨⟨9593163730, 9663676416⟩, 30, [], 30⟩

theorem line1527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9593163730 9663676416 :=
  path (face J) hinv route1527 (by decide +kernel)

/-- n = 8327616 (mod 8388608): B = 9593413714 (mod 9663676416), clock 30, endpoint 1153810892 + 1162261467 z. -/
def route1528 : Chain :=
  ⟨⟨9593413714, 9663676416⟩, 30, [], 30⟩

theorem line1528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9593413714 9663676416 :=
  path (face J) hinv route1528 (by decide +kernel)

/-- n = 8327783 (mod 8388608): B = 9593606098 (mod 9663676416), clock 30, endpoint 1153834031 + 1162261467 z. -/
def route1529 : Chain :=
  ⟨⟨9593606098, 9663676416⟩, 30, [], 30⟩

theorem line1529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9593606098 9663676416 :=
  path (face J) hinv route1529 (by decide +kernel)

/-- n = 8328039 (mod 8388608): B = 9593901010 (mod 9663676416), clock 30, endpoint 1153869500 + 1162261467 z. -/
def route1530 : Chain :=
  ⟨⟨9593901010, 9663676416⟩, 30, [], 30⟩

theorem line1530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9593901010 9663676416 :=
  path (face J) hinv route1530 (by decide +kernel)

/-- n = 8328224 (mod 8388608): B = 9594114130 (mod 9663676416), clock 30, endpoint 1153895132 + 1162261467 z. -/
def route1531 : Chain :=
  ⟨⟨9594114130, 9663676416⟩, 30, [], 30⟩

theorem line1531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9594114130 9663676416 :=
  path (face J) hinv route1531 (by decide +kernel)

/-- n = 8328306 (mod 8388608): B = 9594208594 (mod 9663676416), clock 30, endpoint 128211833 + 129140163 z. -/
def route1532 : Chain :=
  ⟨⟨9594208594, 9663676416⟩, 30, [], 30⟩

theorem line1532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9594208594 9663676416 :=
  path (face J) hinv route1532 (by decide +kernel)

/-- n = 8328382 (mod 8388608): B = 9594296146 (mod 9663676416), clock 30, endpoint 128213003 + 129140163 z. -/
def route1533 : Chain :=
  ⟨⟨9594296146, 9663676416⟩, 30, [], 30⟩

theorem line1533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9594296146 9663676416 :=
  path (face J) hinv route1533 (by decide +kernel)

/-- n = 8328824 (mod 8388608): B = 9594805330 (mod 9663676416), clock 30, endpoint 1153978265 + 1162261467 z. -/
def route1534 : Chain :=
  ⟨⟨9594805330, 9663676416⟩, 30, [], 30⟩

theorem line1534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9594805330 9663676416 :=
  path (face J) hinv route1534 (by decide +kernel)

/-- n = 8329093 (mod 8388608): B = 9595115218 (mod 9663676416), clock 30, endpoint 42741317 + 43046721 z. -/
def route1535 : Chain :=
  ⟨⟨9595115218, 9663676416⟩, 30, [], 30⟩

theorem line1535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9595115218 9663676416 :=
  path (face J) hinv route1535 (by decide +kernel)

/-- n = 8329126 (mod 8388608): B = 9595153234 (mod 9663676416), clock 30, endpoint 1154020106 + 1162261467 z. -/
def route1536 : Chain :=
  ⟨⟨9595153234, 9663676416⟩, 30, [], 30⟩

theorem line1536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9595153234 9663676416 :=
  path (face J) hinv route1536 (by decide +kernel)

/-- n = 8329202 (mod 8388608): B = 9595240786 (mod 9663676416), clock 30, endpoint 1154030636 + 1162261467 z. -/
def route1537 : Chain :=
  ⟨⟨9595240786, 9663676416⟩, 30, [], 30⟩

theorem line1537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9595240786 9663676416 :=
  path (face J) hinv route1537 (by decide +kernel)

/-- n = 8329218 (mod 8388608): B = 9595259218 (mod 9663676416), clock 30, endpoint 128225873 + 129140163 z. -/
def route1538 : Chain :=
  ⟨⟨9595259218, 9663676416⟩, 30, [], 30⟩

theorem line1538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9595259218 9663676416 :=
  path (face J) hinv route1538 (by decide +kernel)

/-- n = 8329224 (mod 8388608): B = 9595266130 (mod 9663676416), clock 30, endpoint 1154033684 + 1162261467 z. -/
def route1539 : Chain :=
  ⟨⟨9595266130, 9663676416⟩, 30, [], 30⟩

theorem line1539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9595266130 9663676416 :=
  path (face J) hinv route1539 (by decide +kernel)

/-- n = 8329354 (mod 8388608): B = 9595415890 (mod 9663676416), clock 30, endpoint 1154051696 + 1162261467 z. -/
def route1540 : Chain :=
  ⟨⟨9595415890, 9663676416⟩, 30, [], 30⟩

theorem line1540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9595415890 9663676416 :=
  path (face J) hinv route1540 (by decide +kernel)

/-- n = 8329493 (mod 8388608): B = 9595576018 (mod 9663676416), clock 30, endpoint 1154070956 + 1162261467 z. -/
def route1541 : Chain :=
  ⟨⟨9595576018, 9663676416⟩, 30, [], 30⟩

theorem line1541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9595576018 9663676416 :=
  path (face J) hinv route1541 (by decide +kernel)

/-- n = 8330153 (mod 8388608): B = 9596336338 (mod 9663676416), clock 30, endpoint 14248919 + 14348907 z. -/
def route1542 : Chain :=
  ⟨⟨9596336338, 9663676416⟩, 30, [], 30⟩

theorem line1542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9596336338 9663676416 :=
  path (face J) hinv route1542 (by decide +kernel)

/-- n = 8330619 (mod 8388608): B = 9596873170 (mod 9663676416), clock 30, endpoint 384742325 + 387420489 z. -/
def route1543 : Chain :=
  ⟨⟨9596873170, 9663676416⟩, 30, [], 30⟩

theorem line1543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9596873170 9663676416 :=
  path (face J) hinv route1543 (by decide +kernel)

/-- n = 8330705 (mod 8388608): B = 9596972242 (mod 9663676416), clock 30, endpoint 384746294 + 387420489 z. -/
def route1544 : Chain :=
  ⟨⟨9596972242, 9663676416⟩, 30, [], 30⟩

theorem line1544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9596972242 9663676416 :=
  path (face J) hinv route1544 (by decide +kernel)

/-- n = 8330814 (mod 8388608): B = 9597097810 (mod 9663676416), clock 30, endpoint 128250443 + 129140163 z. -/
def route1545 : Chain :=
  ⟨⟨9597097810, 9663676416⟩, 30, [], 30⟩

theorem line1545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9597097810 9663676416 :=
  path (face J) hinv route1545 (by decide +kernel)

/-- n = 8331092 (mod 8388608): B = 9597418066 (mod 9663676416), clock 30, endpoint 1154292500 + 1162261467 z. -/
def route1546 : Chain :=
  ⟨⟨9597418066, 9663676416⟩, 30, [], 30⟩

theorem line1546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9597418066 9663676416 :=
  path (face J) hinv route1546 (by decide +kernel)

/-- n = 8331118 (mod 8388608): B = 9597448018 (mod 9663676416), clock 30, endpoint 128255123 + 129140163 z. -/
def route1547 : Chain :=
  ⟨⟨9597448018, 9663676416⟩, 30, [], 30⟩

theorem line1547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9597448018 9663676416 :=
  path (face J) hinv route1547 (by decide +kernel)

/-- n = 8331396 (mod 8388608): B = 9597768274 (mod 9663676416), clock 30, endpoint 384778208 + 387420489 z. -/
def route1548 : Chain :=
  ⟨⟨9597768274, 9663676416⟩, 30, [], 30⟩

theorem line1548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9597768274 9663676416 :=
  path (face J) hinv route1548 (by decide +kernel)

/-- n = 8331679 (mod 8388608): B = 9598094290 (mod 9663676416), clock 30, endpoint 1154373830 + 1162261467 z. -/
def route1549 : Chain :=
  ⟨⟨9598094290, 9663676416⟩, 30, [], 30⟩

theorem line1549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9598094290 9663676416 :=
  path (face J) hinv route1549 (by decide +kernel)

/-- n = 8332503 (mod 8388608): B = 9599043538 (mod 9663676416), clock 30, endpoint 1154487998 + 1162261467 z. -/
def route1550 : Chain :=
  ⟨⟨9599043538, 9663676416⟩, 30, [], 30⟩

theorem line1550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9599043538 9663676416 :=
  path (face J) hinv route1550 (by decide +kernel)

/-- n = 8332651 (mod 8388608): B = 9599214034 (mod 9663676416), clock 30, endpoint 384836168 + 387420489 z. -/
def route1551 : Chain :=
  ⟨⟨9599214034, 9663676416⟩, 30, [], 30⟩

theorem line1551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9599214034 9663676416 :=
  path (face J) hinv route1551 (by decide +kernel)

/-- n = 8332849 (mod 8388608): B = 9599442130 (mod 9663676416), clock 30, endpoint 3463607810 + 3486784401 z. -/
def route1552 : Chain :=
  ⟨⟨9599442130, 9663676416⟩, 30, [], 30⟩

theorem line1552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9599442130 9663676416 :=
  path (face J) hinv route1552 (by decide +kernel)

/-- n = 8332959 (mod 8388608): B = 9599568850 (mod 9663676416), clock 30, endpoint 1154551178 + 1162261467 z. -/
def route1553 : Chain :=
  ⟨⟨9599568850, 9663676416⟩, 30, [], 30⟩

theorem line1553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9599568850 9663676416 :=
  path (face J) hinv route1553 (by decide +kernel)

/-- n = 8333155 (mod 8388608): B = 9599794642 (mod 9663676416), clock 30, endpoint 42762161 + 43046721 z. -/
def route1554 : Chain :=
  ⟨⟨9599794642, 9663676416⟩, 30, [], 30⟩

theorem line1554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9599794642 9663676416 :=
  path (face J) hinv route1554 (by decide +kernel)

/-- n = 8333362 (mod 8388608): B = 9600033106 (mod 9663676416), clock 30, endpoint 1154607014 + 1162261467 z. -/
def route1555 : Chain :=
  ⟨⟨9600033106, 9663676416⟩, 30, [], 30⟩

theorem line1555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9600033106 9663676416 :=
  path (face J) hinv route1555 (by decide +kernel)

/-- n = 8333400 (mod 8388608): B = 9600076882 (mod 9663676416), clock 30, endpoint 1154612279 + 1162261467 z. -/
def route1556 : Chain :=
  ⟨⟨9600076882, 9663676416⟩, 30, [], 30⟩

theorem line1556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9600076882 9663676416 :=
  path (face J) hinv route1556 (by decide +kernel)

/-- n = 8333633 (mod 8388608): B = 9600345298 (mod 9663676416), clock 30, endpoint 128293841 + 129140163 z. -/
def route1557 : Chain :=
  ⟨⟨9600345298, 9663676416⟩, 30, [], 30⟩

theorem line1557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9600345298 9663676416 :=
  path (face J) hinv route1557 (by decide +kernel)

/-- n = 8333871 (mod 8388608): B = 9600619474 (mod 9663676416), clock 30, endpoint 1154677538 + 1162261467 z. -/
def route1558 : Chain :=
  ⟨⟨9600619474, 9663676416⟩, 30, [], 30⟩

theorem line1558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9600619474 9663676416 :=
  path (face J) hinv route1558 (by decide +kernel)

/-- n = 8334087 (mod 8388608): B = 9600868306 (mod 9663676416), clock 30, endpoint 384902489 + 387420489 z. -/
def route1559 : Chain :=
  ⟨⟨9600868306, 9663676416⟩, 30, [], 30⟩

theorem line1559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9600868306 9663676416 :=
  path (face J) hinv route1559 (by decide +kernel)

/-- n = 8334354 (mod 8388608): B = 9601175890 (mod 9663676416), clock 30, endpoint 3464233373 + 3486784401 z. -/
def route1560 : Chain :=
  ⟨⟨9601175890, 9663676416⟩, 30, [], 30⟩

theorem line1560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9601175890 9663676416 :=
  path (face J) hinv route1560 (by decide +kernel)

/-- n = 8334999 (mod 8388608): B = 9601918930 (mod 9663676416), clock 30, endpoint 384944609 + 387420489 z. -/
def route1561 : Chain :=
  ⟨⟨9601918930, 9663676416⟩, 30, [], 30⟩

theorem line1561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9601918930 9663676416 :=
  path (face J) hinv route1561 (by decide +kernel)

/-- n = 8335001 (mod 8388608): B = 9601921234 (mod 9663676416), clock 30, endpoint 128314901 + 129140163 z. -/
def route1562 : Chain :=
  ⟨⟨9601921234, 9663676416⟩, 30, [], 30⟩

theorem line1562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9601921234 9663676416 :=
  path (face J) hinv route1562 (by decide +kernel)

/-- n = 8335105 (mod 8388608): B = 9602041042 (mod 9663676416), clock 30, endpoint 1154848511 + 1162261467 z. -/
def route1563 : Chain :=
  ⟨⟨9602041042, 9663676416⟩, 30, [], 30⟩

theorem line1563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9602041042 9663676416 :=
  path (face J) hinv route1563 (by decide +kernel)

/-- n = 8335106 (mod 8388608): B = 9602042194 (mod 9663676416), clock 30, endpoint 384949550 + 387420489 z. -/
def route1564 : Chain :=
  ⟨⟨9602042194, 9663676416⟩, 30, [], 30⟩

theorem line1564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9602042194 9663676416 :=
  path (face J) hinv route1564 (by decide +kernel)

/-- n = 8335273 (mod 8388608): B = 9602234578 (mod 9663676416), clock 30, endpoint 384957263 + 387420489 z. -/
def route1565 : Chain :=
  ⟨⟨9602234578, 9663676416⟩, 30, [], 30⟩

theorem line1565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9602234578 9663676416 :=
  path (face J) hinv route1565 (by decide +kernel)

/-- n = 8335518 (mod 8388608): B = 9602516818 (mod 9663676416), clock 30, endpoint 1154905733 + 1162261467 z. -/
def route1566 : Chain :=
  ⟨⟨9602516818, 9663676416⟩, 30, [], 30⟩

theorem line1566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9602516818 9663676416 :=
  path (face J) hinv route1566 (by decide +kernel)

/-- n = 8335670 (mod 8388608): B = 9602691922 (mod 9663676416), clock 30, endpoint 1154926793 + 1162261467 z. -/
def route1567 : Chain :=
  ⟨⟨9602691922, 9663676416⟩, 30, [], 30⟩

theorem line1567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9602691922 9663676416 :=
  path (face J) hinv route1567 (by decide +kernel)

/-- n = 8336697 (mod 8388608): B = 9603875026 (mod 9663676416), clock 30, endpoint 128341010 + 129140163 z. -/
def route1568 : Chain :=
  ⟨⟨9603875026, 9663676416⟩, 30, [], 30⟩

theorem line1568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9603875026 9663676416 :=
  path (face J) hinv route1568 (by decide +kernel)

/-- n = 8336811 (mod 8388608): B = 9604006354 (mod 9663676416), clock 30, endpoint 128342765 + 129140163 z. -/
def route1569 : Chain :=
  ⟨⟨9604006354, 9663676416⟩, 30, [], 30⟩

theorem line1569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9604006354 9663676416 :=
  path (face J) hinv route1569 (by decide +kernel)

/-- n = 8336963 (mod 8388608): B = 9604181458 (mod 9663676416), clock 30, endpoint 128345105 + 129140163 z. -/
def route1570 : Chain :=
  ⟨⟨9604181458, 9663676416⟩, 30, [], 30⟩

theorem line1570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9604181458 9663676416 :=
  path (face J) hinv route1570 (by decide +kernel)

/-- n = 8337059 (mod 8388608): B = 9604292050 (mod 9663676416), clock 30, endpoint 42782195 + 43046721 z. -/
def route1571 : Chain :=
  ⟨⟨9604292050, 9663676416⟩, 30, [], 30⟩

theorem line1571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9604292050 9663676416 :=
  path (face J) hinv route1571 (by decide +kernel)

/-- n = 8337203 (mod 8388608): B = 9604457938 (mod 9663676416), clock 30, endpoint 10396252739 + 10460353203 z. -/
def route1572 : Chain :=
  ⟨⟨9604457938, 9663676416⟩, 30, [], 30⟩

theorem line1572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9604457938 9663676416 :=
  path (face J) hinv route1572 (by decide +kernel)

/-- n = 8337253 (mod 8388608): B = 9604515538 (mod 9663676416), clock 30, endpoint 1155146123 + 1162261467 z. -/
def route1573 : Chain :=
  ⟨⟨9604515538, 9663676416⟩, 30, [], 30⟩

theorem line1573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9604515538 9663676416 :=
  path (face J) hinv route1573 (by decide +kernel)

/-- n = 8337273 (mod 8388608): B = 9604538578 (mod 9663676416), clock 30, endpoint 42783293 + 43046721 z. -/
def route1574 : Chain :=
  ⟨⟨9604538578, 9663676416⟩, 30, [], 30⟩

theorem line1574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9604538578 9663676416 :=
  path (face J) hinv route1574 (by decide +kernel)

/-- n = 8337311 (mod 8388608): B = 9604582354 (mod 9663676416), clock 30, endpoint 1155154157 + 1162261467 z. -/
def route1575 : Chain :=
  ⟨⟨9604582354, 9663676416⟩, 30, [], 30⟩

theorem line1575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9604582354 9663676416 :=
  path (face J) hinv route1575 (by decide +kernel)

/-- n = 8337539 (mod 8388608): B = 9604845010 (mod 9663676416), clock 30, endpoint 1155185747 + 1162261467 z. -/
def route1576 : Chain :=
  ⟨⟨9604845010, 9663676416⟩, 30, [], 30⟩

theorem line1576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9604845010 9663676416 :=
  path (face J) hinv route1576 (by decide +kernel)

/-- n = 8338279 (mod 8388608): B = 9605697490 (mod 9663676416), clock 30, endpoint 1155288278 + 1162261467 z. -/
def route1577 : Chain :=
  ⟨⟨9605697490, 9663676416⟩, 30, [], 30⟩

theorem line1577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9605697490 9663676416 :=
  path (face J) hinv route1577 (by decide +kernel)

/-- n = 8338735 (mod 8388608): B = 9606222802 (mod 9663676416), clock 30, endpoint 1155351458 + 1162261467 z. -/
def route1578 : Chain :=
  ⟨⟨9606222802, 9663676416⟩, 30, [], 30⟩

theorem line1578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9606222802 9663676416 :=
  path (face J) hinv route1578 (by decide +kernel)

/-- n = 8338863 (mod 8388608): B = 9606370258 (mod 9663676416), clock 30, endpoint 128374355 + 129140163 z. -/
def route1579 : Chain :=
  ⟨⟨9606370258, 9663676416⟩, 30, [], 30⟩

theorem line1579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9606370258 9663676416 :=
  path (face J) hinv route1579 (by decide +kernel)

/-- n = 8338866 (mod 8388608): B = 9606373714 (mod 9663676416), clock 30, endpoint 3466108817 + 3486784401 z. -/
def route1580 : Chain :=
  ⟨⟨9606373714, 9663676416⟩, 30, [], 30⟩

theorem line1580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9606373714 9663676416 :=
  path (face J) hinv route1580 (by decide +kernel)

/-- n = 8338963 (mod 8388608): B = 9606485458 (mod 9663676416), clock 30, endpoint 1155383048 + 1162261467 z. -/
def route1581 : Chain :=
  ⟨⟨9606485458, 9663676416⟩, 30, [], 30⟩

theorem line1581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9606485458 9663676416 :=
  path (face J) hinv route1581 (by decide +kernel)

/-- n = 8339416 (mod 8388608): B = 9607007314 (mod 9663676416), clock 30, endpoint 3466337429 + 3486784401 z. -/
def route1582 : Chain :=
  ⟨⟨9607007314, 9663676416⟩, 30, [], 30⟩

theorem line1582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9607007314 9663676416 :=
  path (face J) hinv route1582 (by decide +kernel)

/-- n = 8339521 (mod 8388608): B = 9607128274 (mod 9663676416), clock 30, endpoint 1155460358 + 1162261467 z. -/
def route1583 : Chain :=
  ⟨⟨9607128274, 9663676416⟩, 30, [], 30⟩

theorem line1583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9607128274 9663676416 :=
  path (face J) hinv route1583 (by decide +kernel)

/-- n = 8339711 (mod 8388608): B = 9607347154 (mod 9663676416), clock 30, endpoint 385162229 + 387420489 z. -/
def route1584 : Chain :=
  ⟨⟨9607347154, 9663676416⟩, 30, [], 30⟩

theorem line1584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9607347154 9663676416 :=
  path (face J) hinv route1584 (by decide +kernel)

/-- n = 8339754 (mod 8388608): B = 9607396690 (mod 9663676416), clock 30, endpoint 1155492641 + 1162261467 z. -/
def route1585 : Chain :=
  ⟨⟨9607396690, 9663676416⟩, 30, [], 30⟩

theorem line1585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9607396690 9663676416 :=
  path (face J) hinv route1585 (by decide +kernel)

/-- n = 8339977 (mod 8388608): B = 9607653586 (mod 9663676416), clock 30, endpoint 1155523538 + 1162261467 z. -/
def route1586 : Chain :=
  ⟨⟨9607653586, 9663676416⟩, 30, [], 30⟩

theorem line1586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9607653586 9663676416 :=
  path (face J) hinv route1586 (by decide +kernel)

/-- n = 8340109 (mod 8388608): B = 9607805650 (mod 9663676416), clock 30, endpoint 42797846 + 43046721 z. -/
def route1587 : Chain :=
  ⟨⟨9607805650, 9663676416⟩, 30, [], 30⟩

theorem line1587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9607805650 9663676416 :=
  path (face J) hinv route1587 (by decide +kernel)

/-- n = 8340464 (mod 8388608): B = 9608214610 (mod 9663676416), clock 30, endpoint 385197005 + 387420489 z. -/
def route1588 : Chain :=
  ⟨⟨9608214610, 9663676416⟩, 30, [], 30⟩

theorem line1588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9608214610 9663676416 :=
  path (face J) hinv route1588 (by decide +kernel)

/-- n = 8340852 (mod 8388608): B = 9608661586 (mod 9663676416), clock 30, endpoint 385214924 + 387420489 z. -/
def route1589 : Chain :=
  ⟨⟨9608661586, 9663676416⟩, 30, [], 30⟩

theorem line1589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9608661586 9663676416 :=
  path (face J) hinv route1589 (by decide +kernel)

/-- n = 8340950 (mod 8388608): B = 9608774482 (mod 9663676416), clock 30, endpoint 1155658349 + 1162261467 z. -/
def route1590 : Chain :=
  ⟨⟨9608774482, 9663676416⟩, 30, [], 30⟩

theorem line1590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9608774482 9663676416 :=
  path (face J) hinv route1590 (by decide +kernel)

/-- n = 8340953 (mod 8388608): B = 9608777938 (mod 9663676416), clock 30, endpoint 128406530 + 129140163 z. -/
def route1591 : Chain :=
  ⟨⟨9608777938, 9663676416⟩, 30, [], 30⟩

theorem line1591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9608777938 9663676416 :=
  path (face J) hinv route1591 (by decide +kernel)

/-- n = 8341751 (mod 8388608): B = 9609697234 (mod 9663676416), clock 30, endpoint 128418815 + 129140163 z. -/
def route1592 : Chain :=
  ⟨⟨9609697234, 9663676416⟩, 30, [], 30⟩

theorem line1592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9609697234 9663676416 :=
  path (face J) hinv route1592 (by decide +kernel)

/-- n = 8342449 (mod 8388608): B = 9610501330 (mod 9663676416), clock 30, endpoint 1155866039 + 1162261467 z. -/
def route1593 : Chain :=
  ⟨⟨9610501330, 9663676416⟩, 30, [], 30⟩

theorem line1593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9610501330 9663676416 :=
  path (face J) hinv route1593 (by decide +kernel)

/-- n = 8342486 (mod 8388608): B = 9610543954 (mod 9663676416), clock 30, endpoint 385290389 + 387420489 z. -/
def route1594 : Chain :=
  ⟨⟨9610543954, 9663676416⟩, 30, [], 30⟩

theorem line1594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9610543954 9663676416 :=
  path (face J) hinv route1594 (by decide +kernel)

/-- n = 8343058 (mod 8388608): B = 9611202898 (mod 9663676416), clock 30, endpoint 10403553755 + 10460353203 z. -/
def route1595 : Chain :=
  ⟨⟨9611202898, 9663676416⟩, 30, [], 30⟩

theorem line1595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9611202898 9663676416 :=
  path (face J) hinv route1595 (by decide +kernel)

/-- n = 8343365 (mod 8388608): B = 9611556562 (mod 9663676416), clock 30, endpoint 128443664 + 129140163 z. -/
def route1596 : Chain :=
  ⟨⟨9611556562, 9663676416⟩, 30, [], 30⟩

theorem line1596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9611556562 9663676416 :=
  path (face J) hinv route1596 (by decide +kernel)

/-- n = 8343398 (mod 8388608): B = 9611594578 (mod 9663676416), clock 30, endpoint 385332509 + 387420489 z. -/
def route1597 : Chain :=
  ⟨⟨9611594578, 9663676416⟩, 30, [], 30⟩

theorem line1597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9611594578 9663676416 :=
  path (face J) hinv route1597 (by decide +kernel)

/-- n = 8343644 (mod 8388608): B = 9611877970 (mod 9663676416), clock 30, endpoint 128447957 + 129140163 z. -/
def route1598 : Chain :=
  ⟨⟨9611877970, 9663676416⟩, 30, [], 30⟩

theorem line1598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9611877970 9663676416 :=
  path (face J) hinv route1598 (by decide +kernel)

/-- n = 8344116 (mod 8388608): B = 9612421714 (mod 9663676416), clock 30, endpoint 1156097006 + 1162261467 z. -/
def route1599 : Chain :=
  ⟨⟨9612421714, 9663676416⟩, 30, [], 30⟩

theorem line1599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9612421714 9663676416 :=
  path (face J) hinv route1599 (by decide +kernel)

/-- n = 8344431 (mod 8388608): B = 9612784594 (mod 9663676416), clock 30, endpoint 1156140650 + 1162261467 z. -/
def route1600 : Chain :=
  ⟨⟨9612784594, 9663676416⟩, 30, [], 30⟩

theorem line1600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9612784594 9663676416 :=
  path (face J) hinv route1600 (by decide +kernel)

/-- n = 8344730 (mod 8388608): B = 9613129042 (mod 9663676416), clock 30, endpoint 1156182077 + 1162261467 z. -/
def route1601 : Chain :=
  ⟨⟨9613129042, 9663676416⟩, 30, [], 30⟩

theorem line1601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9613129042 9663676416 :=
  path (face J) hinv route1601 (by decide +kernel)

/-- n = 8344898 (mod 8388608): B = 9613322578 (mod 9663676416), clock 30, endpoint 128467262 + 129140163 z. -/
def route1602 : Chain :=
  ⟨⟨9613322578, 9663676416⟩, 30, [], 30⟩

theorem line1602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9613322578 9663676416 :=
  path (face J) hinv route1602 (by decide +kernel)

/-- n = 8345034 (mod 8388608): B = 9613479250 (mod 9663676416), clock 30, endpoint 1156224197 + 1162261467 z. -/
def route1603 : Chain :=
  ⟨⟨9613479250, 9663676416⟩, 30, [], 30⟩

theorem line1603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9613479250 9663676416 :=
  path (face J) hinv route1603 (by decide +kernel)

/-- n = 8345186 (mod 8388608): B = 9613654354 (mod 9663676416), clock 30, endpoint 1156245257 + 1162261467 z. -/
def route1604 : Chain :=
  ⟨⟨9613654354, 9663676416⟩, 30, [], 30⟩

theorem line1604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9613654354 9663676416 :=
  path (face J) hinv route1604 (by decide +kernel)

/-- n = 8346026 (mod 8388608): B = 9614622034 (mod 9663676416), clock 30, endpoint 3469084922 + 3486784401 z. -/
def route1605 : Chain :=
  ⟨⟨9614622034, 9663676416⟩, 30, [], 30⟩

theorem line1605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9614622034 9663676416 :=
  path (face J) hinv route1605 (by decide +kernel)

/-- n = 8346031 (mod 8388608): B = 9614627794 (mod 9663676416), clock 30, endpoint 3469087001 + 3486784401 z. -/
def route1606 : Chain :=
  ⟨⟨9614627794, 9663676416⟩, 30, [], 30⟩

theorem line1606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9614627794 9663676416 :=
  path (face J) hinv route1606 (by decide +kernel)

/-- n = 8346430 (mod 8388608): B = 9615087442 (mod 9663676416), clock 30, endpoint 385472540 + 387420489 z. -/
def route1607 : Chain :=
  ⟨⟨9615087442, 9663676416⟩, 30, [], 30⟩

theorem line1607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9615087442 9663676416 :=
  path (face J) hinv route1607 (by decide +kernel)

/-- n = 8347444 (mod 8388608): B = 9616255570 (mod 9663676416), clock 30, endpoint 128506457 + 129140163 z. -/
def route1608 : Chain :=
  ⟨⟨9616255570, 9663676416⟩, 30, [], 30⟩

theorem line1608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9616255570 9663676416 :=
  path (face J) hinv route1608 (by decide +kernel)

/-- n = 8347563 (mod 8388608): B = 9616392658 (mod 9663676416), clock 30, endpoint 385524866 + 387420489 z. -/
def route1609 : Chain :=
  ⟨⟨9616392658, 9663676416⟩, 30, [], 30⟩

theorem line1609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9616392658 9663676416 :=
  path (face J) hinv route1609 (by decide +kernel)

/-- n = 8348069 (mod 8388608): B = 9616975570 (mod 9663676416), clock 30, endpoint 10409802338 + 10460353203 z. -/
def route1610 : Chain :=
  ⟨⟨9616975570, 9663676416⟩, 30, [], 30⟩

theorem line1610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9616975570 9663676416 :=
  path (face J) hinv route1610 (by decide +kernel)

/-- n = 8348987 (mod 8388608): B = 9618033106 (mod 9663676416), clock 30, endpoint 42843404 + 43046721 z. -/
def route1611 : Chain :=
  ⟨⟨9618033106, 9663676416⟩, 30, [], 30⟩

theorem line1611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9618033106 9663676416 :=
  path (face J) hinv route1611 (by decide +kernel)

/-- n = 8349151 (mod 8388608): B = 9618222034 (mod 9663676416), clock 30, endpoint 1156794617 + 1162261467 z. -/
def route1612 : Chain :=
  ⟨⟨9618222034, 9663676416⟩, 30, [], 30⟩

theorem line1612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9618222034 9663676416 :=
  path (face J) hinv route1612 (by decide +kernel)

/-- n = 8349395 (mod 8388608): B = 9618503122 (mod 9663676416), clock 30, endpoint 385609475 + 387420489 z. -/
def route1613 : Chain :=
  ⟨⟨9618503122, 9663676416⟩, 30, [], 30⟩

theorem line1613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9618503122 9663676416 :=
  path (face J) hinv route1613 (by decide +kernel)

/-- n = 8349615 (mod 8388608): B = 9618756562 (mod 9663676416), clock 30, endpoint 385619636 + 387420489 z. -/
def route1614 : Chain :=
  ⟨⟨9618756562, 9663676416⟩, 30, [], 30⟩

theorem line1614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9618756562 9663676416 :=
  path (face J) hinv route1614 (by decide +kernel)

/-- n = 8349688 (mod 8388608): B = 9618840658 (mod 9663676416), clock 30, endpoint 1156869020 + 1162261467 z. -/
def route1615 : Chain :=
  ⟨⟨9618840658, 9663676416⟩, 30, [], 30⟩

theorem line1615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9618840658 9663676416 :=
  path (face J) hinv route1615 (by decide +kernel)

/-- n = 8349691 (mod 8388608): B = 9618844114 (mod 9663676416), clock 30, endpoint 385623146 + 387420489 z. -/
def route1616 : Chain :=
  ⟨⟨9618844114, 9663676416⟩, 30, [], 30⟩

theorem line1616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9618844114 9663676416 :=
  path (face J) hinv route1616 (by decide +kernel)

/-- n = 8350041 (mod 8388608): B = 9619247314 (mod 9663676416), clock 30, endpoint 385639310 + 387420489 z. -/
def route1617 : Chain :=
  ⟨⟨9619247314, 9663676416⟩, 30, [], 30⟩

theorem line1617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9619247314 9663676416 :=
  path (face J) hinv route1617 (by decide +kernel)

/-- n = 8350307 (mod 8388608): B = 9619553746 (mod 9663676416), clock 30, endpoint 385651595 + 387420489 z. -/
def route1618 : Chain :=
  ⟨⟨9619553746, 9663676416⟩, 30, [], 30⟩

theorem line1618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9619553746 9663676416 :=
  path (face J) hinv route1618 (by decide +kernel)

/-- n = 8350725 (mod 8388608): B = 9620035282 (mod 9663676416), clock 30, endpoint 385670900 + 387420489 z. -/
def route1619 : Chain :=
  ⟨⟨9620035282, 9663676416⟩, 30, [], 30⟩

theorem line1619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9620035282 9663676416 :=
  path (face J) hinv route1619 (by decide +kernel)

/-- n = 8350947 (mod 8388608): B = 9620291026 (mod 9663676416), clock 30, endpoint 128560385 + 129140163 z. -/
def route1620 : Chain :=
  ⟨⟨9620291026, 9663676416⟩, 30, [], 30⟩

theorem line1620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9620291026 9663676416 :=
  path (face J) hinv route1620 (by decide +kernel)

/-- n = 8351071 (mod 8388608): B = 9620433874 (mod 9663676416), clock 30, endpoint 1157060639 + 1162261467 z. -/
def route1621 : Chain :=
  ⟨⟨9620433874, 9663676416⟩, 30, [], 30⟩

theorem line1621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9620433874 9663676416 :=
  path (face J) hinv route1621 (by decide +kernel)

/-- n = 8351146 (mod 8388608): B = 9620520274 (mod 9663676416), clock 30, endpoint 3471213086 + 3486784401 z. -/
def route1622 : Chain :=
  ⟨⟨9620520274, 9663676416⟩, 30, [], 30⟩

theorem line1622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9620520274 9663676416 :=
  path (face J) hinv route1622 (by decide +kernel)

/-- n = 8351160 (mod 8388608): B = 9620536402 (mod 9663676416), clock 30, endpoint 1157072969 + 1162261467 z. -/
def route1623 : Chain :=
  ⟨⟨9620536402, 9663676416⟩, 30, [], 30⟩

theorem line1623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9620536402 9663676416 :=
  path (face J) hinv route1623 (by decide +kernel)

/-- n = 8351173 (mod 8388608): B = 9620551378 (mod 9663676416), clock 30, endpoint 385691591 + 387420489 z. -/
def route1624 : Chain :=
  ⟨⟨9620551378, 9663676416⟩, 30, [], 30⟩

theorem line1624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9620551378 9663676416 :=
  path (face J) hinv route1624 (by decide +kernel)

/-- n = 8351189 (mod 8388608): B = 9620569810 (mod 9663676416), clock 30, endpoint 128564111 + 129140163 z. -/
def route1625 : Chain :=
  ⟨⟨9620569810, 9663676416⟩, 30, [], 30⟩

theorem line1625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9620569810 9663676416 :=
  path (face J) hinv route1625 (by decide +kernel)

/-- n = 8351717 (mod 8388608): B = 9621178066 (mod 9663676416), clock 30, endpoint 1157150144 + 1162261467 z. -/
def route1626 : Chain :=
  ⟨⟨9621178066, 9663676416⟩, 30, [], 30⟩

theorem line1626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9621178066 9663676416 :=
  path (face J) hinv route1626 (by decide +kernel)

/-- n = 8353365 (mod 8388608): B = 9623076562 (mod 9663676416), clock 30, endpoint 128597609 + 129140163 z. -/
def route1627 : Chain :=
  ⟨⟨9623076562, 9663676416⟩, 30, [], 30⟩

theorem line1627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9623076562 9663676416 :=
  path (face J) hinv route1627 (by decide +kernel)

/-- n = 8353366 (mod 8388608): B = 9623077714 (mod 9663676416), clock 30, endpoint 1157378615 + 1162261467 z. -/
def route1628 : Chain :=
  ⟨⟨9623077714, 9663676416⟩, 30, [], 30⟩

theorem line1628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9623077714 9663676416 :=
  path (face J) hinv route1628 (by decide +kernel)

/-- n = 8354695 (mod 8388608): B = 9624608722 (mod 9663676416), clock 30, endpoint 128618084 + 129140163 z. -/
def route1629 : Chain :=
  ⟨⟨9624608722, 9663676416⟩, 30, [], 30⟩

theorem line1629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9624608722 9663676416 :=
  path (face J) hinv route1629 (by decide +kernel)

/-- n = 8355151 (mod 8388608): B = 9625134034 (mod 9663676416), clock 30, endpoint 128625104 + 129140163 z. -/
def route1630 : Chain :=
  ⟨⟨9625134034, 9663676416⟩, 30, [], 30⟩

theorem line1630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9625134034 9663676416 :=
  path (face J) hinv route1630 (by decide +kernel)

/-- n = 8355379 (mod 8388608): B = 9625396690 (mod 9663676416), clock 30, endpoint 128628614 + 129140163 z. -/
def route1631 : Chain :=
  ⟨⟨9625396690, 9663676416⟩, 30, [], 30⟩

theorem line1631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9625396690 9663676416 :=
  path (face J) hinv route1631 (by decide +kernel)

/-- n = 8355485 (mod 8388608): B = 9625518802 (mod 9663676416), clock 30, endpoint 42876749 + 43046721 z. -/
def route1632 : Chain :=
  ⟨⟨9625518802, 9663676416⟩, 30, [], 30⟩

theorem line1632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9625518802 9663676416 :=
  path (face J) hinv route1632 (by decide +kernel)

/-- n = 8355987 (mod 8388608): B = 9626097106 (mod 9663676416), clock 30, endpoint 128637974 + 129140163 z. -/
def route1633 : Chain :=
  ⟨⟨9626097106, 9663676416⟩, 30, [], 30⟩

theorem line1633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9626097106 9663676416 :=
  path (face J) hinv route1633 (by decide +kernel)

/-- n = 8356379 (mod 8388608): B = 9626548690 (mod 9663676416), clock 30, endpoint 1157796074 + 1162261467 z. -/
def route1634 : Chain :=
  ⟨⟨9626548690, 9663676416⟩, 30, [], 30⟩

theorem line1634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9626548690 9663676416 :=
  path (face J) hinv route1634 (by decide +kernel)

/-- n = 8356536 (mod 8388608): B = 9626729554 (mod 9663676416), clock 30, endpoint 1157817827 + 1162261467 z. -/
def route1635 : Chain :=
  ⟨⟨9626729554, 9663676416⟩, 30, [], 30⟩

theorem line1635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9626729554 9663676416 :=
  path (face J) hinv route1635 (by decide +kernel)

/-- n = 8356619 (mod 8388608): B = 9626825170 (mod 9663676416), clock 30, endpoint 1157829329 + 1162261467 z. -/
def route1636 : Chain :=
  ⟨⟨9626825170, 9663676416⟩, 30, [], 30⟩

theorem line1636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9626825170 9663676416 :=
  path (face J) hinv route1636 (by decide +kernel)

/-- n = 8356866 (mod 8388608): B = 9627109714 (mod 9663676416), clock 30, endpoint 385954517 + 387420489 z. -/
def route1637 : Chain :=
  ⟨⟨9627109714, 9663676416⟩, 30, [], 30⟩

theorem line1637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9627109714 9663676416 :=
  path (face J) hinv route1637 (by decide +kernel)

/-- n = 8356899 (mod 8388608): B = 9627147730 (mod 9663676416), clock 30, endpoint 128652014 + 129140163 z. -/
def route1638 : Chain :=
  ⟨⟨9627147730, 9663676416⟩, 30, [], 30⟩

theorem line1638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9627147730 9663676416 :=
  path (face J) hinv route1638 (by decide +kernel)

/-- n = 8356950 (mod 8388608): B = 9627206482 (mod 9663676416), clock 30, endpoint 385958396 + 387420489 z. -/
def route1639 : Chain :=
  ⟨⟨9627206482, 9663676416⟩, 30, [], 30⟩

theorem line1639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9627206482 9663676416 :=
  path (face J) hinv route1639 (by decide +kernel)

/-- n = 8357064 (mod 8388608): B = 9627337810 (mod 9663676416), clock 30, endpoint 385963661 + 387420489 z. -/
def route1640 : Chain :=
  ⟨⟨9627337810, 9663676416⟩, 30, [], 30⟩

theorem line1640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9627337810 9663676416 :=
  path (face J) hinv route1640 (by decide +kernel)

/-- n = 8357106 (mod 8388608): B = 9627386194 (mod 9663676416), clock 30, endpoint 1157896802 + 1162261467 z. -/
def route1641 : Chain :=
  ⟨⟨9627386194, 9663676416⟩, 30, [], 30⟩

theorem line1641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9627386194 9663676416 :=
  path (face J) hinv route1641 (by decide +kernel)

/-- n = 8357208 (mod 8388608): B = 9627503698 (mod 9663676416), clock 30, endpoint 385970312 + 387420489 z. -/
def route1642 : Chain :=
  ⟨⟨9627503698, 9663676416⟩, 30, [], 30⟩

theorem line1642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9627503698 9663676416 :=
  path (face J) hinv route1642 (by decide +kernel)

/-- n = 8357253 (mod 8388608): B = 9627555538 (mod 9663676416), clock 30, endpoint 385972391 + 387420489 z. -/
def route1643 : Chain :=
  ⟨⟨9627555538, 9663676416⟩, 30, [], 30⟩

theorem line1643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9627555538 9663676416 :=
  path (face J) hinv route1643 (by decide +kernel)

/-- n = 8357266 (mod 8388608): B = 9627570514 (mod 9663676416), clock 30, endpoint 10421270723 + 10460353203 z. -/
def route1644 : Chain :=
  ⟨⟨9627570514, 9663676416⟩, 30, [], 30⟩

theorem line1644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9627570514 9663676416 :=
  path (face J) hinv route1644 (by decide +kernel)

/-- n = 8357406 (mod 8388608): B = 9627731794 (mod 9663676416), clock 30, endpoint 385979456 + 387420489 z. -/
def route1645 : Chain :=
  ⟨⟨9627731794, 9663676416⟩, 30, [], 30⟩

theorem line1645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9627731794 9663676416 :=
  path (face J) hinv route1645 (by decide +kernel)

/-- n = 8357737 (mod 8388608): B = 9628113106 (mod 9663676416), clock 30, endpoint 1157984228 + 1162261467 z. -/
def route1646 : Chain :=
  ⟨⟨9628113106, 9663676416⟩, 30, [], 30⟩

theorem line1646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9628113106 9663676416 :=
  path (face J) hinv route1646 (by decide +kernel)

/-- n = 8357894 (mod 8388608): B = 9628293970 (mod 9663676416), clock 30, endpoint 128667332 + 129140163 z. -/
def route1647 : Chain :=
  ⟨⟨9628293970, 9663676416⟩, 30, [], 30⟩

theorem line1647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9628293970 9663676416 :=
  path (face J) hinv route1647 (by decide +kernel)

/-- n = 8358318 (mod 8388608): B = 9628782418 (mod 9663676416), clock 30, endpoint 386021576 + 387420489 z. -/
def route1648 : Chain :=
  ⟨⟨9628782418, 9663676416⟩, 30, [], 30⟩

theorem line1648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9628782418 9663676416 :=
  path (face J) hinv route1648 (by decide +kernel)

/-- n = 8358470 (mod 8388608): B = 9628957522 (mod 9663676416), clock 30, endpoint 386028596 + 387420489 z. -/
def route1649 : Chain :=
  ⟨⟨9628957522, 9663676416⟩, 30, [], 30⟩

theorem line1649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9628957522 9663676416 :=
  path (face J) hinv route1649 (by decide +kernel)

/-- n = 8358535 (mod 8388608): B = 9629032402 (mod 9663676416), clock 30, endpoint 1158094793 + 1162261467 z. -/
def route1650 : Chain :=
  ⟨⟨9629032402, 9663676416⟩, 30, [], 30⟩

theorem line1650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9629032402 9663676416 :=
  path (face J) hinv route1650 (by decide +kernel)

/-- n = 8358735 (mod 8388608): B = 9629262802 (mod 9663676416), clock 30, endpoint 386040836 + 387420489 z. -/
def route1651 : Chain :=
  ⟨⟨9629262802, 9663676416⟩, 30, [], 30⟩

theorem line1651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9629262802 9663676416 :=
  path (face J) hinv route1651 (by decide +kernel)

/-- n = 8358808 (mod 8388608): B = 9629346898 (mod 9663676416), clock 30, endpoint 1158132617 + 1162261467 z. -/
def route1652 : Chain :=
  ⟨⟨9629346898, 9663676416⟩, 30, [], 30⟩

theorem line1652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9629346898 9663676416 :=
  path (face J) hinv route1652 (by decide +kernel)

/-- n = 8358919 (mod 8388608): B = 9629474770 (mod 9663676416), clock 30, endpoint 3474443990 + 3486784401 z. -/
def route1653 : Chain :=
  ⟨⟨9629474770, 9663676416⟩, 30, [], 30⟩

theorem line1653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9629474770 9663676416 :=
  path (face J) hinv route1653 (by decide +kernel)

/-- n = 8359527 (mod 8388608): B = 9630175186 (mod 9663676416), clock 30, endpoint 3474696710 + 3486784401 z. -/
def route1654 : Chain :=
  ⟨⟨9630175186, 9663676416⟩, 30, [], 30⟩

theorem line1654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9630175186 9663676416 :=
  path (face J) hinv route1654 (by decide +kernel)

/-- n = 8359590 (mod 8388608): B = 9630247762 (mod 9663676416), clock 30, endpoint 128693441 + 129140163 z. -/
def route1655 : Chain :=
  ⟨⟨9630247762, 9663676416⟩, 30, [], 30⟩

theorem line1655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9630247762 9663676416 :=
  path (face J) hinv route1655 (by decide +kernel)

/-- n = 8359921 (mod 8388608): B = 9630629074 (mod 9663676416), clock 30, endpoint 1158286826 + 1162261467 z. -/
def route1656 : Chain :=
  ⟨⟨9630629074, 9663676416⟩, 30, [], 30⟩

theorem line1656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9630629074 9663676416 :=
  path (face J) hinv route1656 (by decide +kernel)

/-- n = 8359983 (mod 8388608): B = 9630700498 (mod 9663676416), clock 30, endpoint 3474886250 + 3486784401 z. -/
def route1657 : Chain :=
  ⟨⟨9630700498, 9663676416⟩, 30, [], 30⟩

theorem line1657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9630700498 9663676416 :=
  path (face J) hinv route1657 (by decide +kernel)

/-- n = 8360165 (mod 8388608): B = 9630910162 (mod 9663676416), clock 30, endpoint 386106878 + 387420489 z. -/
def route1658 : Chain :=
  ⟨⟨9630910162, 9663676416⟩, 30, [], 30⟩

theorem line1658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9630910162 9663676416 :=
  path (face J) hinv route1658 (by decide +kernel)

/-- n = 8360616 (mod 8388608): B = 9631429714 (mod 9663676416), clock 30, endpoint 128709236 + 129140163 z. -/
def route1659 : Chain :=
  ⟨⟨9631429714, 9663676416⟩, 30, [], 30⟩

theorem line1659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9631429714 9663676416 :=
  path (face J) hinv route1659 (by decide +kernel)

/-- n = 8360888 (mod 8388608): B = 9631743058 (mod 9663676416), clock 30, endpoint 1158420806 + 1162261467 z. -/
def route1660 : Chain :=
  ⟨⟨9631743058, 9663676416⟩, 30, [], 30⟩

theorem line1660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9631743058 9663676416 :=
  path (face J) hinv route1660 (by decide +kernel)

/-- n = 8361086 (mod 8388608): B = 9631971154 (mod 9663676416), clock 30, endpoint 128716472 + 129140163 z. -/
def route1661 : Chain :=
  ⟨⟨9631971154, 9663676416⟩, 30, [], 30⟩

theorem line1661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9631971154 9663676416 :=
  path (face J) hinv route1661 (by decide +kernel)

/-- n = 8361114 (mod 8388608): B = 9632003410 (mod 9663676416), clock 30, endpoint 3475356356 + 3486784401 z. -/
def route1662 : Chain :=
  ⟨⟨9632003410, 9663676416⟩, 30, [], 30⟩

theorem line1662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9632003410 9663676416 :=
  path (face J) hinv route1662 (by decide +kernel)

/-- n = 8361122 (mod 8388608): B = 9632012626 (mod 9663676416), clock 30, endpoint 386151077 + 387420489 z. -/
def route1663 : Chain :=
  ⟨⟨9632012626, 9663676416⟩, 30, [], 30⟩

theorem line1663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9632012626 9663676416 :=
  path (face J) hinv route1663 (by decide +kernel)

/-- n = 8361279 (mod 8388608): B = 9632193490 (mod 9663676416), clock 30, endpoint 10426274822 + 10460353203 z. -/
def route1664 : Chain :=
  ⟨⟨9632193490, 9663676416⟩, 30, [], 30⟩

theorem line1664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9632193490 9663676416 :=
  path (face J) hinv route1664 (by decide +kernel)

/-- n = 8361982 (mod 8388608): B = 9633003346 (mod 9663676416), clock 30, endpoint 3475717148 + 3486784401 z. -/
def route1665 : Chain :=
  ⟨⟨9633003346, 9663676416⟩, 30, [], 30⟩

theorem line1665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9633003346 9663676416 :=
  path (face J) hinv route1665 (by decide +kernel)

/-- n = 8362544 (mod 8388608): B = 9633650770 (mod 9663676416), clock 30, endpoint 386216750 + 387420489 z. -/
def route1666 : Chain :=
  ⟨⟨9633650770, 9663676416⟩, 30, [], 30⟩

theorem line1666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9633650770 9663676416 :=
  path (face J) hinv route1666 (by decide +kernel)

/-- n = 8362818 (mod 8388608): B = 9633966418 (mod 9663676416), clock 30, endpoint 3476064638 + 3486784401 z. -/
def route1667 : Chain :=
  ⟨⟨9633966418, 9663676416⟩, 30, [], 30⟩

theorem line1667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9633966418 9663676416 :=
  path (face J) hinv route1667 (by decide +kernel)

/-- n = 8363544 (mod 8388608): B = 9634802770 (mod 9663676416), clock 30, endpoint 1158788801 + 1162261467 z. -/
def route1668 : Chain :=
  ⟨⟨9634802770, 9663676416⟩, 30, [], 30⟩

theorem line1668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9634802770 9663676416 :=
  path (face J) hinv route1668 (by decide +kernel)

/-- n = 8363929 (mod 8388608): B = 9635246290 (mod 9663676416), clock 30, endpoint 128760239 + 129140163 z. -/
def route1669 : Chain :=
  ⟨⟨9635246290, 9663676416⟩, 30, [], 30⟩

theorem line1669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9635246290 9663676416 :=
  path (face J) hinv route1669 (by decide +kernel)

/-- n = 8364383 (mod 8388608): B = 9635769298 (mod 9663676416), clock 30, endpoint 386301683 + 387420489 z. -/
def route1670 : Chain :=
  ⟨⟨9635769298, 9663676416⟩, 30, [], 30⟩

theorem line1670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9635769298 9663676416 :=
  path (face J) hinv route1670 (by decide +kernel)

/-- n = 8364421 (mod 8388608): B = 9635813074 (mod 9663676416), clock 30, endpoint 386303438 + 387420489 z. -/
def route1671 : Chain :=
  ⟨⟨9635813074, 9663676416⟩, 30, [], 30⟩

theorem line1671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9635813074 9663676416 :=
  path (face J) hinv route1671 (by decide +kernel)

/-- n = 8364435 (mod 8388608): B = 9635829202 (mod 9663676416), clock 30, endpoint 386304086 + 387420489 z. -/
def route1672 : Chain :=
  ⟨⟨9635829202, 9663676416⟩, 30, [], 30⟩

theorem line1672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9635829202 9663676416 :=
  path (face J) hinv route1672 (by decide +kernel)

/-- n = 8364611 (mod 8388608): B = 9636031954 (mod 9663676416), clock 30, endpoint 386312213 + 387420489 z. -/
def route1673 : Chain :=
  ⟨⟨9636031954, 9663676416⟩, 30, [], 30⟩

theorem line1673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9636031954 9663676416 :=
  path (face J) hinv route1673 (by decide +kernel)

/-- n = 8364819 (mod 8388608): B = 9636271570 (mod 9663676416), clock 30, endpoint 42924647 + 43046721 z. -/
def route1674 : Chain :=
  ⟨⟨9636271570, 9663676416⟩, 30, [], 30⟩

theorem line1674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9636271570 9663676416 :=
  path (face J) hinv route1674 (by decide +kernel)

/-- n = 8365411 (mod 8388608): B = 9636953554 (mod 9663676416), clock 30, endpoint 128783054 + 129140163 z. -/
def route1675 : Chain :=
  ⟨⟨9636953554, 9663676416⟩, 30, [], 30⟩

theorem line1675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9636953554 9663676416 :=
  path (face J) hinv route1675 (by decide +kernel)

/-- n = 8365607 (mod 8388608): B = 9637179346 (mod 9663676416), clock 30, endpoint 386358212 + 387420489 z. -/
def route1676 : Chain :=
  ⟨⟨9637179346, 9663676416⟩, 30, [], 30⟩

theorem line1676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9637179346 9663676416 :=
  path (face J) hinv route1676 (by decide +kernel)

/-- n = 8365797 (mod 8388608): B = 9637398226 (mod 9663676416), clock 30, endpoint 386366987 + 387420489 z. -/
def route1677 : Chain :=
  ⟨⟨9637398226, 9663676416⟩, 30, [], 30⟩

theorem line1677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9637398226 9663676416 :=
  path (face J) hinv route1677 (by decide +kernel)

/-- n = 8365866 (mod 8388608): B = 9637477714 (mod 9663676416), clock 30, endpoint 3477331559 + 3486784401 z. -/
def route1678 : Chain :=
  ⟨⟨9637477714, 9663676416⟩, 30, [], 30⟩

theorem line1678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9637477714 9663676416 :=
  path (face J) hinv route1678 (by decide +kernel)

/-- n = 8366187 (mod 8388608): B = 9637847506 (mod 9663676416), clock 30, endpoint 42931667 + 43046721 z. -/
def route1679 : Chain :=
  ⟨⟨9637847506, 9663676416⟩, 30, [], 30⟩

theorem line1679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9637847506 9663676416 :=
  path (face J) hinv route1679 (by decide +kernel)

/-- n = 8366229 (mod 8388608): B = 9637895890 (mod 9663676416), clock 30, endpoint 42931883 + 43046721 z. -/
def route1680 : Chain :=
  ⟨⟨9637895890, 9663676416⟩, 30, [], 30⟩

theorem line1680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9637895890 9663676416 :=
  path (face J) hinv route1680 (by decide +kernel)

/-- n = 8366405 (mod 8388608): B = 9638098642 (mod 9663676416), clock 30, endpoint 14310929 + 14348907 z. -/
def route1681 : Chain :=
  ⟨⟨9638098642, 9663676416⟩, 30, [], 30⟩

theorem line1681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9638098642 9663676416 :=
  path (face J) hinv route1681 (by decide +kernel)

/-- n = 8366437 (mod 8388608): B = 9638135506 (mod 9663676416), clock 30, endpoint 128798849 + 129140163 z. -/
def route1682 : Chain :=
  ⟨⟨9638135506, 9663676416⟩, 30, [], 30⟩

theorem line1682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9638135506 9663676416 :=
  path (face J) hinv route1682 (by decide +kernel)

/-- n = 8366468 (mod 8388608): B = 9638171218 (mod 9663676416), clock 30, endpoint 128799326 + 129140163 z. -/
def route1683 : Chain :=
  ⟨⟨9638171218, 9663676416⟩, 30, [], 30⟩

theorem line1683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9638171218 9663676416 :=
  path (face J) hinv route1683 (by decide +kernel)

/-- n = 8366878 (mod 8388608): B = 9638643538 (mod 9663676416), clock 30, endpoint 1159250735 + 1162261467 z. -/
def route1684 : Chain :=
  ⟨⟨9638643538, 9663676416⟩, 30, [], 30⟩

theorem line1684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9638643538 9663676416 :=
  path (face J) hinv route1684 (by decide +kernel)

/-- n = 8367106 (mod 8388608): B = 9638906194 (mod 9663676416), clock 30, endpoint 1159282325 + 1162261467 z. -/
def route1685 : Chain :=
  ⟨⟨9638906194, 9663676416⟩, 30, [], 30⟩

theorem line1685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9638906194 9663676416 :=
  path (face J) hinv route1685 (by decide +kernel)

/-- n = 8367127 (mod 8388608): B = 9638930386 (mod 9663676416), clock 30, endpoint 386428412 + 387420489 z. -/
def route1686 : Chain :=
  ⟨⟨9638930386, 9663676416⟩, 30, [], 30⟩

theorem line1686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9638930386 9663676416 :=
  path (face J) hinv route1686 (by decide +kernel)

/-- n = 8367448 (mod 8388608): B = 9639300178 (mod 9663676416), clock 30, endpoint 1159329710 + 1162261467 z. -/
def route1687 : Chain :=
  ⟨⟨9639300178, 9663676416⟩, 30, [], 30⟩

theorem line1687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9639300178 9663676416 :=
  path (face J) hinv route1687 (by decide +kernel)

/-- n = 8367454 (mod 8388608): B = 9639307090 (mod 9663676416), clock 30, endpoint 386443514 + 387420489 z. -/
def route1688 : Chain :=
  ⟨⟨9639307090, 9663676416⟩, 30, [], 30⟩

theorem line1688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9639307090 9663676416 :=
  path (face J) hinv route1688 (by decide +kernel)

/-- n = 8367834 (mod 8388608): B = 9639744850 (mod 9663676416), clock 30, endpoint 386461064 + 387420489 z. -/
def route1689 : Chain :=
  ⟨⟨9639744850, 9663676416⟩, 30, [], 30⟩

theorem line1689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9639744850 9663676416 :=
  path (face J) hinv route1689 (by decide +kernel)

/-- n = 8368233 (mod 8388608): B = 9640204498 (mod 9663676416), clock 30, endpoint 1159438475 + 1162261467 z. -/
def route1690 : Chain :=
  ⟨⟨9640204498, 9663676416⟩, 30, [], 30⟩

theorem line1690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9640204498 9663676416 :=
  path (face J) hinv route1690 (by decide +kernel)

/-- n = 8368991 (mod 8388608): B = 9641077714 (mod 9663676416), clock 30, endpoint 1159543496 + 1162261467 z. -/
def route1691 : Chain :=
  ⟨⟨9641077714, 9663676416⟩, 30, [], 30⟩

theorem line1691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9641077714 9663676416 :=
  path (face J) hinv route1691 (by decide +kernel)

/-- n = 8369274 (mod 8388608): B = 9641403730 (mod 9663676416), clock 30, endpoint 1159582706 + 1162261467 z. -/
def route1692 : Chain :=
  ⟨⟨9641403730, 9663676416⟩, 30, [], 30⟩

theorem line1692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9641403730 9663676416 :=
  path (face J) hinv route1692 (by decide +kernel)

/-- n = 8369311 (mod 8388608): B = 9641446354 (mod 9663676416), clock 30, endpoint 128843093 + 129140163 z. -/
def route1693 : Chain :=
  ⟨⟨9641446354, 9663676416⟩, 30, [], 30⟩

theorem line1693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9641446354 9663676416 :=
  path (face J) hinv route1693 (by decide +kernel)

/-- n = 8369950 (mod 8388608): B = 9642182482 (mod 9663676416), clock 30, endpoint 3479029103 + 3486784401 z. -/
def route1694 : Chain :=
  ⟨⟨9642182482, 9663676416⟩, 30, [], 30⟩

theorem line1694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9642182482 9663676416 :=
  path (face J) hinv route1694 (by decide +kernel)

/-- n = 8370071 (mod 8388608): B = 9642321874 (mod 9663676416), clock 30, endpoint 128854793 + 129140163 z. -/
def route1695 : Chain :=
  ⟨⟨9642321874, 9663676416⟩, 30, [], 30⟩

theorem line1695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9642321874 9663676416 :=
  path (face J) hinv route1695 (by decide +kernel)

/-- n = 8370131 (mod 8388608): B = 9642390994 (mod 9663676416), clock 30, endpoint 1159701446 + 1162261467 z. -/
def route1696 : Chain :=
  ⟨⟨9642390994, 9663676416⟩, 30, [], 30⟩

theorem line1696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9642390994 9663676416 :=
  path (face J) hinv route1696 (by decide +kernel)

/-- n = 8370183 (mod 8388608): B = 9642450898 (mod 9663676416), clock 30, endpoint 3479125952 + 3486784401 z. -/
def route1697 : Chain :=
  ⟨⟨9642450898, 9663676416⟩, 30, [], 30⟩

theorem line1697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9642450898 9663676416 :=
  path (face J) hinv route1697 (by decide +kernel)

/-- n = 8371026 (mod 8388608): B = 9643422034 (mod 9663676416), clock 30, endpoint 386608484 + 387420489 z. -/
def route1698 : Chain :=
  ⟨⟨9643422034, 9663676416⟩, 30, [], 30⟩

theorem line1698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9643422034 9663676416 :=
  path (face J) hinv route1698 (by decide +kernel)

/-- n = 8371278 (mod 8388608): B = 9643712338 (mod 9663676416), clock 30, endpoint 1159860365 + 1162261467 z. -/
def route1699 : Chain :=
  ⟨⟨9643712338, 9663676416⟩, 30, [], 30⟩

theorem line1699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9643712338 9663676416 :=
  path (face J) hinv route1699 (by decide +kernel)

/-- n = 8371384 (mod 8388608): B = 9643834450 (mod 9663676416), clock 30, endpoint 3479625155 + 3486784401 z. -/
def route1700 : Chain :=
  ⟨⟨9643834450, 9663676416⟩, 30, [], 30⟩

theorem line1700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9643834450 9663676416 :=
  path (face J) hinv route1700 (by decide +kernel)

/-- n = 8371598 (mod 8388608): B = 9644080978 (mod 9663676416), clock 30, endpoint 1159904702 + 1162261467 z. -/
def route1701 : Chain :=
  ⟨⟨9644080978, 9663676416⟩, 30, [], 30⟩

theorem line1701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9644080978 9663676416 :=
  path (face J) hinv route1701 (by decide +kernel)

/-- n = 8371924 (mod 8388608): B = 9644456530 (mod 9663676416), clock 30, endpoint 1159949870 + 1162261467 z. -/
def route1702 : Chain :=
  ⟨⟨9644456530, 9663676416⟩, 30, [], 30⟩

theorem line1702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9644456530 9663676416 :=
  path (face J) hinv route1702 (by decide +kernel)

/-- n = 8372047 (mod 8388608): B = 9644598226 (mod 9663676416), clock 30, endpoint 128885213 + 129140163 z. -/
def route1703 : Chain :=
  ⟨⟨9644598226, 9663676416⟩, 30, [], 30⟩

theorem line1703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9644598226 9663676416 :=
  path (face J) hinv route1703 (by decide +kernel)

/-- n = 8372280 (mod 8388608): B = 9644866642 (mod 9663676416), clock 30, endpoint 386666399 + 387420489 z. -/
def route1704 : Chain :=
  ⟨⟨9644866642, 9663676416⟩, 30, [], 30⟩

theorem line1704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9644866642 9663676416 :=
  path (face J) hinv route1704 (by decide +kernel)

/-- n = 8372356 (mod 8388608): B = 9644954194 (mod 9663676416), clock 30, endpoint 386669909 + 387420489 z. -/
def route1705 : Chain :=
  ⟨⟨9644954194, 9663676416⟩, 30, [], 30⟩

theorem line1705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9644954194 9663676416 :=
  path (face J) hinv route1705 (by decide +kernel)

/-- n = 8372503 (mod 8388608): B = 9645123538 (mod 9663676416), clock 30, endpoint 128892233 + 129140163 z. -/
def route1706 : Chain :=
  ⟨⟨9645123538, 9663676416⟩, 30, [], 30⟩

theorem line1706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9645123538 9663676416 :=
  path (face J) hinv route1706 (by decide +kernel)

/-- n = 8372532 (mod 8388608): B = 9645156946 (mod 9663676416), clock 30, endpoint 1160034110 + 1162261467 z. -/
def route1707 : Chain :=
  ⟨⟨9645156946, 9663676416⟩, 30, [], 30⟩

theorem line1707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9645156946 9663676416 :=
  path (face J) hinv route1707 (by decide +kernel)

/-- n = 8372622 (mod 8388608): B = 9645260626 (mod 9663676416), clock 30, endpoint 386682194 + 387420489 z. -/
def route1708 : Chain :=
  ⟨⟨9645260626, 9663676416⟩, 30, [], 30⟩

theorem line1708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9645260626 9663676416 :=
  path (face J) hinv route1708 (by decide +kernel)

/-- n = 8372628 (mod 8388608): B = 9645267538 (mod 9663676416), clock 30, endpoint 3480142232 + 3486784401 z. -/
def route1709 : Chain :=
  ⟨⟨9645267538, 9663676416⟩, 30, [], 30⟩

theorem line1709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9645267538 9663676416 :=
  path (face J) hinv route1709 (by decide +kernel)

/-- n = 8372782 (mod 8388608): B = 9645444946 (mod 9663676416), clock 30, endpoint 386689583 + 387420489 z. -/
def route1710 : Chain :=
  ⟨⟨9645444946, 9663676416⟩, 30, [], 30⟩

theorem line1710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9645444946 9663676416 :=
  path (face J) hinv route1710 (by decide +kernel)

/-- n = 8372894 (mod 8388608): B = 9645573970 (mod 9663676416), clock 30, endpoint 3480252797 + 3486784401 z. -/
def route1711 : Chain :=
  ⟨⟨9645573970, 9663676416⟩, 30, [], 30⟩

theorem line1711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9645573970 9663676416 :=
  path (face J) hinv route1711 (by decide +kernel)

/-- n = 8373199 (mod 8388608): B = 9645925330 (mod 9663676416), clock 30, endpoint 386708843 + 387420489 z. -/
def route1712 : Chain :=
  ⟨⟨9645925330, 9663676416⟩, 30, [], 30⟩

theorem line1712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9645925330 9663676416 :=
  path (face J) hinv route1712 (by decide +kernel)

/-- n = 8373602 (mod 8388608): B = 9646389586 (mod 9663676416), clock 30, endpoint 1160182361 + 1162261467 z. -/
def route1713 : Chain :=
  ⟨⟨9646389586, 9663676416⟩, 30, [], 30⟩

theorem line1713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9646389586 9663676416 :=
  path (face J) hinv route1713 (by decide +kernel)

/-- n = 8373607 (mod 8388608): B = 9646395346 (mod 9663676416), clock 30, endpoint 1160183054 + 1162261467 z. -/
def route1714 : Chain :=
  ⟨⟨9646395346, 9663676416⟩, 30, [], 30⟩

theorem line1714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9646395346 9663676416 :=
  path (face J) hinv route1714 (by decide +kernel)

/-- n = 8373883 (mod 8388608): B = 9646713298 (mod 9663676416), clock 30, endpoint 386740433 + 387420489 z. -/
def route1715 : Chain :=
  ⟨⟨9646713298, 9663676416⟩, 30, [], 30⟩

theorem line1715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9646713298 9663676416 :=
  path (face J) hinv route1715 (by decide +kernel)

/-- n = 8373911 (mod 8388608): B = 9646745554 (mod 9663676416), clock 30, endpoint 1160225174 + 1162261467 z. -/
def route1716 : Chain :=
  ⟨⟨9646745554, 9663676416⟩, 30, [], 30⟩

theorem line1716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9646745554 9663676416 :=
  path (face J) hinv route1716 (by decide +kernel)

/-- n = 8374068 (mod 8388608): B = 9646926418 (mod 9663676416), clock 30, endpoint 128916326 + 129140163 z. -/
def route1717 : Chain :=
  ⟨⟨9646926418, 9663676416⟩, 30, [], 30⟩

theorem line1717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9646926418 9663676416 :=
  path (face J) hinv route1717 (by decide +kernel)

/-- n = 8374590 (mod 8388608): B = 9647527762 (mod 9663676416), clock 30, endpoint 1160319251 + 1162261467 z. -/
def route1718 : Chain :=
  ⟨⟨9647527762, 9663676416⟩, 30, [], 30⟩

theorem line1718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9647527762 9663676416 :=
  path (face J) hinv route1718 (by decide +kernel)

/-- n = 8374674 (mod 8388608): B = 9647624530 (mod 9663676416), clock 30, endpoint 3480992666 + 3486784401 z. -/
def route1719 : Chain :=
  ⟨⟨9647624530, 9663676416⟩, 30, [], 30⟩

theorem line1719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9647624530 9663676416 :=
  path (face J) hinv route1719 (by decide +kernel)

/-- n = 8374823 (mod 8388608): B = 9647796178 (mod 9663676416), clock 30, endpoint 1160351534 + 1162261467 z. -/
def route1720 : Chain :=
  ⟨⟨9647796178, 9663676416⟩, 30, [], 30⟩

theorem line1720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9647796178 9663676416 :=
  path (face J) hinv route1720 (by decide +kernel)

/-- n = 8375187 (mod 8388608): B = 9648215506 (mod 9663676416), clock 30, endpoint 1160401970 + 1162261467 z. -/
def route1721 : Chain :=
  ⟨⟨9648215506, 9663676416⟩, 30, [], 30⟩

theorem line1721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9648215506 9663676416 :=
  path (face J) hinv route1721 (by decide +kernel)

/-- n = 8375731 (mod 8388608): B = 9648842194 (mod 9663676416), clock 30, endpoint 386825780 + 387420489 z. -/
def route1722 : Chain :=
  ⟨⟨9648842194, 9663676416⟩, 30, [], 30⟩

theorem line1722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9648842194 9663676416 :=
  path (face J) hinv route1722 (by decide +kernel)

/-- n = 8376134 (mod 8388608): B = 9649306450 (mod 9663676416), clock 30, endpoint 128948132 + 129140163 z. -/
def route1723 : Chain :=
  ⟨⟨9649306450, 9663676416⟩, 30, [], 30⟩

theorem line1723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9649306450 9663676416 :=
  path (face J) hinv route1723 (by decide +kernel)

/-- n = 8376372 (mod 8388608): B = 9649580626 (mod 9663676416), clock 30, endpoint 128951795 + 129140163 z. -/
def route1724 : Chain :=
  ⟨⟨9649580626, 9663676416⟩, 30, [], 30⟩

theorem line1724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9649580626 9663676416 :=
  path (face J) hinv route1724 (by decide +kernel)

/-- n = 8376486 (mod 8388608): B = 9649711954 (mod 9663676416), clock 30, endpoint 128953550 + 129140163 z. -/
def route1725 : Chain :=
  ⟨⟨9649711954, 9663676416⟩, 30, [], 30⟩

theorem line1725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9649711954 9663676416 :=
  path (face J) hinv route1725 (by decide +kernel)

/-- n = 8376632 (mod 8388608): B = 9649880146 (mod 9663676416), clock 30, endpoint 1160602175 + 1162261467 z. -/
def route1726 : Chain :=
  ⟨⟨9649880146, 9663676416⟩, 30, [], 30⟩

theorem line1726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9649880146 9663676416 :=
  path (face J) hinv route1726 (by decide +kernel)

/-- n = 8377346 (mod 8388608): B = 9650702674 (mod 9663676416), clock 30, endpoint 1160701103 + 1162261467 z. -/
def route1727 : Chain :=
  ⟨⟨9650702674, 9663676416⟩, 30, [], 30⟩

theorem line1727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9650702674 9663676416 :=
  path (face J) hinv route1727 (by decide +kernel)

/-- n = 8377398 (mod 8388608): B = 9650762578 (mod 9663676416), clock 30, endpoint 128967590 + 129140163 z. -/
def route1728 : Chain :=
  ⟨⟨9650762578, 9663676416⟩, 30, [], 30⟩

theorem line1728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9650762578 9663676416 :=
  path (face J) hinv route1728 (by decide +kernel)

/-- n = 8377695 (mod 8388608): B = 9651104722 (mod 9663676416), clock 30, endpoint 3482248367 + 3486784401 z. -/
def route1729 : Chain :=
  ⟨⟨9651104722, 9663676416⟩, 30, [], 30⟩

theorem line1729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9651104722 9663676416 :=
  path (face J) hinv route1729 (by decide +kernel)

/-- n = 8378233 (mod 8388608): B = 9651724498 (mod 9663676416), clock 30, endpoint 14331161 + 14348907 z. -/
def route1730 : Chain :=
  ⟨⟨9651724498, 9663676416⟩, 30, [], 30⟩

theorem line1730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9651724498 9663676416 :=
  path (face J) hinv route1730 (by decide +kernel)

/-- n = 8378602 (mod 8388608): B = 9652149586 (mod 9663676416), clock 30, endpoint 3482625368 + 3486784401 z. -/
def route1731 : Chain :=
  ⟨⟨9652149586, 9663676416⟩, 30, [], 30⟩

theorem line1731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9652149586 9663676416 :=
  path (face J) hinv route1731 (by decide +kernel)

/-- n = 8378613 (mod 8388608): B = 9652162258 (mod 9663676416), clock 30, endpoint 42995432 + 43046721 z. -/
def route1732 : Chain :=
  ⟨⟨9652162258, 9663676416⟩, 30, [], 30⟩

theorem line1732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9652162258 9663676416 :=
  path (face J) hinv route1732 (by decide +kernel)

/-- n = 8379077 (mod 8388608): B = 9652696786 (mod 9663676416), clock 30, endpoint 128993438 + 129140163 z. -/
def route1733 : Chain :=
  ⟨⟨9652696786, 9663676416⟩, 30, [], 30⟩

theorem line1733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9652696786 9663676416 :=
  path (face J) hinv route1733 (by decide +kernel)

/-- n = 8379174 (mod 8388608): B = 9652808530 (mod 9663676416), clock 30, endpoint 386984792 + 387420489 z. -/
def route1734 : Chain :=
  ⟨⟨9652808530, 9663676416⟩, 30, [], 30⟩

theorem line1734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9652808530 9663676416 :=
  path (face J) hinv route1734 (by decide +kernel)

/-- n = 8379455 (mod 8388608): B = 9653132242 (mod 9663676416), clock 30, endpoint 386997770 + 387420489 z. -/
def route1735 : Chain :=
  ⟨⟨9653132242, 9663676416⟩, 30, [], 30⟩

theorem line1735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9653132242 9663676416 :=
  path (face J) hinv route1735 (by decide +kernel)

/-- n = 8379699 (mod 8388608): B = 9653413330 (mod 9663676416), clock 30, endpoint 3483081344 + 3486784401 z. -/
def route1736 : Chain :=
  ⟨⟨9653413330, 9663676416⟩, 30, [], 30⟩

theorem line1736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9653413330 9663676416 :=
  path (face J) hinv route1736 (by decide +kernel)

/-- n = 8379906 (mod 8388608): B = 9653651794 (mod 9663676416), clock 30, endpoint 129006200 + 129140163 z. -/
def route1737 : Chain :=
  ⟨⟨9653651794, 9663676416⟩, 30, [], 30⟩

theorem line1737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9653651794 9663676416 :=
  path (face J) hinv route1737 (by decide +kernel)

/-- n = 8380103 (mod 8388608): B = 9653878738 (mod 9663676416), clock 30, endpoint 129009233 + 129140163 z. -/
def route1738 : Chain :=
  ⟨⟨9653878738, 9663676416⟩, 30, [], 30⟩

theorem line1738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9653878738 9663676416 :=
  path (face J) hinv route1738 (by decide +kernel)

/-- n = 8380329 (mod 8388608): B = 9654139090 (mod 9663676416), clock 30, endpoint 387038135 + 387420489 z. -/
def route1739 : Chain :=
  ⟨⟨9654139090, 9663676416⟩, 30, [], 30⟩

theorem line1739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9654139090 9663676416 :=
  path (face J) hinv route1739 (by decide +kernel)

/-- n = 8380702 (mod 8388608): B = 9654568786 (mod 9663676416), clock 30, endpoint 3483498251 + 3486784401 z. -/
def route1740 : Chain :=
  ⟨⟨9654568786, 9663676416⟩, 30, [], 30⟩

theorem line1740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9654568786 9663676416 :=
  path (face J) hinv route1740 (by decide +kernel)

/-- n = 8380759 (mod 8388608): B = 9654634450 (mod 9663676416), clock 30, endpoint 10450565831 + 10460353203 z. -/
def route1741 : Chain :=
  ⟨⟨9654634450, 9663676416⟩, 30, [], 30⟩

theorem line1741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9654634450 9663676416 :=
  path (face J) hinv route1741 (by decide +kernel)

/-- n = 8380907 (mod 8388608): B = 9654804946 (mod 9663676416), clock 30, endpoint 387064829 + 387420489 z. -/
def route1742 : Chain :=
  ⟨⟨9654804946, 9663676416⟩, 30, [], 30⟩

theorem line1742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9654804946 9663676416 :=
  path (face J) hinv route1742 (by decide +kernel)

/-- n = 8381086 (mod 8388608): B = 9655011154 (mod 9663676416), clock 30, endpoint 1161219287 + 1162261467 z. -/
def route1743 : Chain :=
  ⟨⟨9655011154, 9663676416⟩, 30, [], 30⟩

theorem line1743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9655011154 9663676416 :=
  path (face J) hinv route1743 (by decide +kernel)

/-- n = 8381272 (mod 8388608): B = 9655225426 (mod 9663676416), clock 30, endpoint 3483735176 + 3486784401 z. -/
def route1744 : Chain :=
  ⟨⟨9655225426, 9663676416⟩, 30, [], 30⟩

theorem line1744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9655225426 9663676416 :=
  path (face J) hinv route1744 (by decide +kernel)

/-- n = 8381390 (mod 8388608): B = 9655361362 (mod 9663676416), clock 30, endpoint 1161261407 + 1162261467 z. -/
def route1745 : Chain :=
  ⟨⟨9655361362, 9663676416⟩, 30, [], 30⟩

theorem line1745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9655361362 9663676416 :=
  path (face J) hinv route1745 (by decide +kernel)

/-- n = 8381467 (mod 8388608): B = 9655450066 (mod 9663676416), clock 30, endpoint 387090692 + 387420489 z. -/
def route1746 : Chain :=
  ⟨⟨9655450066, 9663676416⟩, 30, [], 30⟩

theorem line1746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9655450066 9663676416 :=
  path (face J) hinv route1746 (by decide +kernel)

/-- n = 8381575 (mod 8388608): B = 9655574482 (mod 9663676416), clock 30, endpoint 1161287039 + 1162261467 z. -/
def route1747 : Chain :=
  ⟨⟨9655574482, 9663676416⟩, 30, [], 30⟩

theorem line1747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9655574482 9663676416 :=
  path (face J) hinv route1747 (by decide +kernel)

/-- n = 8381656 (mod 8388608): B = 9655667794 (mod 9663676416), clock 30, endpoint 1161298262 + 1162261467 z. -/
def route1748 : Chain :=
  ⟨⟨9655667794, 9663676416⟩, 30, [], 30⟩

theorem line1748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9655667794 9663676416 :=
  path (face J) hinv route1748 (by decide +kernel)

/-- n = 8381826 (mod 8388608): B = 9655863634 (mod 9663676416), clock 30, endpoint 10451896337 + 10460353203 z. -/
def route1749 : Chain :=
  ⟨⟨9655863634, 9663676416⟩, 30, [], 30⟩

theorem line1749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9655863634 9663676416 :=
  path (face J) hinv route1749 (by decide +kernel)

/-- n = 8381861 (mod 8388608): B = 9655903954 (mod 9663676416), clock 30, endpoint 1161326666 + 1162261467 z. -/
def route1750 : Chain :=
  ⟨⟨9655903954, 9663676416⟩, 30, [], 30⟩

theorem line1750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9655903954 9663676416 :=
  path (face J) hinv route1750 (by decide +kernel)

/-- n = 8381925 (mod 8388608): B = 9655977682 (mod 9663676416), clock 30, endpoint 387111845 + 387420489 z. -/
def route1751 : Chain :=
  ⟨⟨9655977682, 9663676416⟩, 30, [], 30⟩

theorem line1751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9655977682 9663676416 :=
  path (face J) hinv route1751 (by decide +kernel)

/-- n = 8381937 (mod 8388608): B = 9655991506 (mod 9663676416), clock 30, endpoint 3484011584 + 3486784401 z. -/
def route1752 : Chain :=
  ⟨⟨9655991506, 9663676416⟩, 30, [], 30⟩

theorem line1752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9655991506 9663676416 :=
  path (face J) hinv route1752 (by decide +kernel)

/-- n = 8382229 (mod 8388608): B = 9656327890 (mod 9663676416), clock 30, endpoint 387125885 + 387420489 z. -/
def route1753 : Chain :=
  ⟨⟨9656327890, 9663676416⟩, 30, [], 30⟩

theorem line1753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9656327890 9663676416 :=
  path (face J) hinv route1753 (by decide +kernel)

/-- n = 8382279 (mod 8388608): B = 9656385490 (mod 9663676416), clock 30, endpoint 1161384581 + 1162261467 z. -/
def route1754 : Chain :=
  ⟨⟨9656385490, 9663676416⟩, 30, [], 30⟩

theorem line1754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9656385490 9663676416 :=
  path (face J) hinv route1754 (by decide +kernel)

/-- n = 8382579 (mod 8388608): B = 9656731090 (mod 9663676416), clock 30, endpoint 387142049 + 387420489 z. -/
def route1755 : Chain :=
  ⟨⟨9656731090, 9663676416⟩, 30, [], 30⟩

theorem line1755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9656731090 9663676416 :=
  path (face J) hinv route1755 (by decide +kernel)

/-- n = 8382686 (mod 8388608): B = 9656854354 (mod 9663676416), clock 30, endpoint 3484322912 + 3486784401 z. -/
def route1756 : Chain :=
  ⟨⟨9656854354, 9663676416⟩, 30, [], 30⟩

theorem line1756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9656854354 9663676416 :=
  path (face J) hinv route1756 (by decide +kernel)

/-- n = 8382871 (mod 8388608): B = 9657067474 (mod 9663676416), clock 30, endpoint 3484399808 + 3486784401 z. -/
def route1757 : Chain :=
  ⟨⟨9657067474, 9663676416⟩, 30, [], 30⟩

theorem line1757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9657067474 9663676416 :=
  path (face J) hinv route1757 (by decide +kernel)

/-- n = 8383045 (mod 8388608): B = 9657267922 (mod 9663676416), clock 30, endpoint 43018175 + 43046721 z. -/
def route1758 : Chain :=
  ⟨⟨9657267922, 9663676416⟩, 30, [], 30⟩

theorem line1758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9657267922 9663676416 :=
  path (face J) hinv route1758 (by decide +kernel)

/-- n = 8383128 (mod 8388608): B = 9657363538 (mod 9663676416), clock 30, endpoint 1161502211 + 1162261467 z. -/
def route1759 : Chain :=
  ⟨⟨9657363538, 9663676416⟩, 30, [], 30⟩

theorem line1759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9657363538 9663676416 :=
  path (face J) hinv route1759 (by decide +kernel)

/-- n = 8383134 (mod 8388608): B = 9657370450 (mod 9663676416), clock 30, endpoint 387167681 + 387420489 z. -/
def route1760 : Chain :=
  ⟨⟨9657370450, 9663676416⟩, 30, [], 30⟩

theorem line1760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9657370450 9663676416 :=
  path (face J) hinv route1760 (by decide +kernel)

/-- n = 8383218 (mod 8388608): B = 9657467218 (mod 9663676416), clock 30, endpoint 3484544042 + 3486784401 z. -/
def route1761 : Chain :=
  ⟨⟨9657467218, 9663676416⟩, 30, [], 30⟩

theorem line1761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9657467218 9663676416 :=
  path (face J) hinv route1761 (by decide +kernel)

/-- n = 8383699 (mod 8388608): B = 9658021330 (mod 9663676416), clock 30, endpoint 129064592 + 129140163 z. -/
def route1762 : Chain :=
  ⟨⟨9658021330, 9663676416⟩, 30, [], 30⟩

theorem line1762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9658021330 9663676416 :=
  path (face J) hinv route1762 (by decide +kernel)

/-- n = 8383833 (mod 8388608): B = 9658175698 (mod 9663676416), clock 30, endpoint 387199964 + 387420489 z. -/
def route1763 : Chain :=
  ⟨⟨9658175698, 9663676416⟩, 30, [], 30⟩

theorem line1763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9658175698 9663676416 :=
  path (face J) hinv route1763 (by decide +kernel)

/-- n = 8383921 (mod 8388608): B = 9658277074 (mod 9663676416), clock 30, endpoint 1161612083 + 1162261467 z. -/
def route1764 : Chain :=
  ⟨⟨9658277074, 9663676416⟩, 30, [], 30⟩

theorem line1764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9658277074 9663676416 :=
  path (face J) hinv route1764 (by decide +kernel)

/-- n = 8384213 (mod 8388608): B = 9658613458 (mod 9663676416), clock 30, endpoint 43024169 + 43046721 z. -/
def route1765 : Chain :=
  ⟨⟨9658613458, 9663676416⟩, 30, [], 30⟩

theorem line1765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9658613458 9663676416 :=
  path (face J) hinv route1765 (by decide +kernel)

/-- n = 8384312 (mod 8388608): B = 9658727506 (mod 9663676416), clock 30, endpoint 387222086 + 387420489 z. -/
def route1766 : Chain :=
  ⟨⟨9658727506, 9663676416⟩, 30, [], 30⟩

theorem line1766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9658727506 9663676416 :=
  path (face J) hinv route1766 (by decide +kernel)

/-- n = 8384519 (mod 8388608): B = 9658965970 (mod 9663676416), clock 30, endpoint 1161694937 + 1162261467 z. -/
def route1767 : Chain :=
  ⟨⟨9658965970, 9663676416⟩, 30, [], 30⟩

theorem line1767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9658965970 9663676416 :=
  path (face J) hinv route1767 (by decide +kernel)

/-- n = 8384527 (mod 8388608): B = 9658975186 (mod 9663676416), clock 30, endpoint 43025780 + 43046721 z. -/
def route1768 : Chain :=
  ⟨⟨9658975186, 9663676416⟩, 30, [], 30⟩

theorem line1768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9658975186 9663676416 :=
  path (face J) hinv route1768 (by decide +kernel)

/-- n = 8385173 (mod 8388608): B = 9659719378 (mod 9663676416), clock 30, endpoint 14343032 + 14348907 z. -/
def route1769 : Chain :=
  ⟨⟨9659719378, 9663676416⟩, 30, [], 30⟩

theorem line1769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9659719378 9663676416 :=
  path (face J) hinv route1769 (by decide +kernel)

/-- n = 8385375 (mod 8388608): B = 9659952082 (mod 9663676416), clock 30, endpoint 3485440613 + 3486784401 z. -/
def route1770 : Chain :=
  ⟨⟨9659952082, 9663676416⟩, 30, [], 30⟩

theorem line1770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9659952082 9663676416 :=
  path (face J) hinv route1770 (by decide +kernel)

/-- n = 8385583 (mod 8388608): B = 9660191698 (mod 9663676416), clock 30, endpoint 1161842357 + 1162261467 z. -/
def route1771 : Chain :=
  ⟨⟨9660191698, 9663676416⟩, 30, [], 30⟩

theorem line1771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9660191698 9663676416 :=
  path (face J) hinv route1771 (by decide +kernel)

/-- n = 8385768 (mod 8388608): B = 9660404818 (mod 9663676416), clock 30, endpoint 10456811903 + 10460353203 z. -/
def route1772 : Chain :=
  ⟨⟨9660404818, 9663676416⟩, 30, [], 30⟩

theorem line1772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9660404818 9663676416 :=
  path (face J) hinv route1772 (by decide +kernel)

/-- n = 8385903 (mod 8388608): B = 9660560338 (mod 9663676416), clock 30, endpoint 129098522 + 129140163 z. -/
def route1773 : Chain :=
  ⟨⟨9660560338, 9663676416⟩, 30, [], 30⟩

theorem line1773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9660560338 9663676416 :=
  path (face J) hinv route1773 (by decide +kernel)

/-- n = 8386511 (mod 8388608): B = 9661260754 (mod 9663676416), clock 30, endpoint 129107882 + 129140163 z. -/
def route1774 : Chain :=
  ⟨⟨9661260754, 9663676416⟩, 30, [], 30⟩

theorem line1774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9661260754 9663676416 :=
  path (face J) hinv route1774 (by decide +kernel)

/-- n = 8387399 (mod 8388608): B = 9662283730 (mod 9663676416), clock 30, endpoint 129121553 + 129140163 z. -/
def route1775 : Chain :=
  ⟨⟨9662283730, 9663676416⟩, 30, [], 30⟩

theorem line1775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9662283730 9663676416 :=
  path (face J) hinv route1775 (by decide +kernel)

/-- n = 8388005 (mod 8388608): B = 9662981842 (mod 9663676416), clock 30, endpoint 387392645 + 387420489 z. -/
def route1776 : Chain :=
  ⟨⟨9662981842, 9663676416⟩, 30, [], 30⟩

theorem line1776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9662981842 9663676416 :=
  path (face J) hinv route1776 (by decide +kernel)

/-- n = 8388022 (mod 8388608): B = 9663001426 (mod 9663676416), clock 30, endpoint 1162180286 + 1162261467 z. -/
def route1777 : Chain :=
  ⟨⟨9663001426, 9663676416⟩, 30, [], 30⟩

theorem line1777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9663001426 9663676416 :=
  path (face J) hinv route1777 (by decide +kernel)

/-- n = 8388082 (mod 8388608): B = 9663070546 (mod 9663676416), clock 30, endpoint 387396200 + 387420489 z. -/
def route1778 : Chain :=
  ⟨⟨9663070546, 9663676416⟩, 30, [], 30⟩

theorem line1778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9663070546 9663676416 :=
  path (face J) hinv route1778 (by decide +kernel)

/-- n = 8388200 (mod 8388608): B = 9663206482 (mod 9663676416), clock 30, endpoint 1162204949 + 1162261467 z. -/
def route1779 : Chain :=
  ⟨⟨9663206482, 9663676416⟩, 30, [], 30⟩

theorem line1779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9663206482 9663676416 :=
  path (face J) hinv route1779 (by decide +kernel)

/-- n = 8388226 (mod 8388608): B = 9663236434 (mod 9663676416), clock 30, endpoint 387402851 + 387420489 z. -/
def route1780 : Chain :=
  ⟨⟨9663236434, 9663676416⟩, 30, [], 30⟩

theorem line1780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9663236434 9663676416 :=
  path (face J) hinv route1780 (by decide +kernel)

/-- n = 8388335 (mod 8388608): B = 9663362002 (mod 9663676416), clock 30, endpoint 129135962 + 129140163 z. -/
def route1781 : Chain :=
  ⟨⟨9663362002, 9663676416⟩, 30, [], 30⟩

theorem line1781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9663362002 9663676416 :=
  path (face J) hinv route1781 (by decide +kernel)

/-- n = 8388498 (mod 8388608): B = 9663549778 (mod 9663676416), clock 30, endpoint 3486738710 + 3486784401 z. -/
def route1782 : Chain :=
  ⟨⟨9663549778, 9663676416⟩, 30, [], 30⟩

theorem line1782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9663549778 9663676416 :=
  path (face J) hinv route1782 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow1Depth23R
