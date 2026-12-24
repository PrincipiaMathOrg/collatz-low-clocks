import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,1) depth 23 C: 1796 of 32315 merged classes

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

namespace CollatzConjecture.UnifiedMergedRow1Depth23C
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 916711 (mod 8388608): B = 1056051154 (mod 9663676416), clock 30, endpoint 42337496 + 387420489 z. -/
def route0 : Chain :=
  ⟨⟨1056051154, 9663676416⟩, 30, [], 30⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1056051154 9663676416 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 916734 (mod 8388608): B = 1056077650 (mod 9663676416), clock 30, endpoint 381047024 + 3486784401 z. -/
def route1 : Chain :=
  ⟨⟨1056077650, 9663676416⟩, 30, [], 30⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1056077650 9663676416 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 916825 (mod 8388608): B = 1056182482 (mod 9663676416), clock 30, endpoint 42342761 + 387420489 z. -/
def route2 : Chain :=
  ⟨⟨1056182482, 9663676416⟩, 30, [], 30⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1056182482 9663676416 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 916931 (mod 8388608): B = 1056304594 (mod 9663676416), clock 30, endpoint 42347657 + 387420489 z. -/
def route3 : Chain :=
  ⟨⟨1056304594, 9663676416⟩, 30, [], 30⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1056304594 9663676416 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 916933 (mod 8388608): B = 1056306898 (mod 9663676416), clock 30, endpoint 14115917 + 129140163 z. -/
def route4 : Chain :=
  ⟨⟨1056306898, 9663676416⟩, 30, [], 30⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1056306898 9663676416 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 917253 (mod 8388608): B = 1056675538 (mod 9663676416), clock 30, endpoint 4706948 + 43046721 z. -/
def route5 : Chain :=
  ⟨⟨1056675538, 9663676416⟩, 30, [], 30⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1056675538 9663676416 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 917319 (mod 8388608): B = 1056751570 (mod 9663676416), clock 30, endpoint 42365576 + 387420489 z. -/
def route6 : Chain :=
  ⟨⟨1056751570, 9663676416⟩, 30, [], 30⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1056751570 9663676416 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 917368 (mod 8388608): B = 1056808018 (mod 9663676416), clock 30, endpoint 127103519 + 1162261467 z. -/
def route7 : Chain :=
  ⟨⟨1056808018, 9663676416⟩, 30, [], 30⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1056808018 9663676416 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 917687 (mod 8388608): B = 1057175506 (mod 9663676416), clock 30, endpoint 381443141 + 3486784401 z. -/
def route8 : Chain :=
  ⟨⟨1057175506, 9663676416⟩, 30, [], 30⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1057175506 9663676416 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 917957 (mod 8388608): B = 1057486546 (mod 9663676416), clock 30, endpoint 42395042 + 387420489 z. -/
def route9 : Chain :=
  ⟨⟨1057486546, 9663676416⟩, 30, [], 30⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1057486546 9663676416 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 917983 (mod 8388608): B = 1057516498 (mod 9663676416), clock 30, endpoint 14132081 + 129140163 z. -/
def route10 : Chain :=
  ⟨⟨1057516498, 9663676416⟩, 30, [], 30⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1057516498 9663676416 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 919026 (mod 8388608): B = 1058718034 (mod 9663676416), clock 30, endpoint 1145999117 + 10460353203 z. -/
def route11 : Chain :=
  ⟨⟨1058718034, 9663676416⟩, 30, [], 30⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1058718034 9663676416 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 919406 (mod 8388608): B = 1059155794 (mod 9663676416), clock 30, endpoint 1146472967 + 10460353203 z. -/
def route12 : Chain :=
  ⟨⟨1059155794, 9663676416⟩, 30, [], 30⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1059155794 9663676416 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 919513 (mod 8388608): B = 1059279058 (mod 9663676416), clock 30, endpoint 42466904 + 387420489 z. -/
def route13 : Chain :=
  ⟨⟨1059279058, 9663676416⟩, 30, [], 30⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1059279058 9663676416 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 919921 (mod 8388608): B = 1059749074 (mod 9663676416), clock 30, endpoint 14161916 + 129140163 z. -/
def route14 : Chain :=
  ⟨⟨1059749074, 9663676416⟩, 30, [], 30⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1059749074 9663676416 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 920019 (mod 8388608): B = 1059861970 (mod 9663676416), clock 30, endpoint 127470818 + 1162261467 z. -/
def route15 : Chain :=
  ⟨⟨1059861970, 9663676416⟩, 30, [], 30⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1059861970 9663676416 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 920111 (mod 8388608): B = 1059967954 (mod 9663676416), clock 30, endpoint 14164841 + 129140163 z. -/
def route16 : Chain :=
  ⟨⟨1059967954, 9663676416⟩, 30, [], 30⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1059967954 9663676416 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 920552 (mod 8388608): B = 1060475986 (mod 9663676416), clock 30, endpoint 4723877 + 43046721 z. -/
def route17 : Chain :=
  ⟨⟨1060475986, 9663676416⟩, 30, [], 30⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1060475986 9663676416 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 920894 (mod 8388608): B = 1060869970 (mod 9663676416), clock 30, endpoint 4725632 + 43046721 z. -/
def route18 : Chain :=
  ⟨⟨1060869970, 9663676416⟩, 30, [], 30⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1060869970 9663676416 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 921135 (mod 8388608): B = 1061147602 (mod 9663676416), clock 30, endpoint 382876328 + 3486784401 z. -/
def route19 : Chain :=
  ⟨⟨1061147602, 9663676416⟩, 30, [], 30⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1061147602 9663676416 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 921812 (mod 8388608): B = 1061927506 (mod 9663676416), clock 30, endpoint 127719242 + 1162261467 z. -/
def route20 : Chain :=
  ⟨⟨1061927506, 9663676416⟩, 30, [], 30⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1061927506 9663676416 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 922518 (mod 8388608): B = 1062740818 (mod 9663676416), clock 30, endpoint 42605687 + 387420489 z. -/
def route21 : Chain :=
  ⟨⟨1062740818, 9663676416⟩, 30, [], 30⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1062740818 9663676416 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 922534 (mod 8388608): B = 1062759250 (mod 9663676416), clock 30, endpoint 127819277 + 1162261467 z. -/
def route22 : Chain :=
  ⟨⟨1062759250, 9663676416⟩, 30, [], 30⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1062759250 9663676416 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 922738 (mod 8388608): B = 1062994258 (mod 9663676416), clock 30, endpoint 42615848 + 387420489 z. -/
def route23 : Chain :=
  ⟨⟨1062994258, 9663676416⟩, 30, [], 30⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1062994258 9663676416 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 923012 (mod 8388608): B = 1063309906 (mod 9663676416), clock 30, endpoint 42628502 + 387420489 z. -/
def route24 : Chain :=
  ⟨⟨1063309906, 9663676416⟩, 30, [], 30⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1063309906 9663676416 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 923506 (mod 8388608): B = 1063878994 (mod 9663676416), clock 30, endpoint 42651317 + 387420489 z. -/
def route25 : Chain :=
  ⟨⟨1063878994, 9663676416⟩, 30, [], 30⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1063878994 9663676416 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 923560 (mod 8388608): B = 1063941202 (mod 9663676416), clock 30, endpoint 127961432 + 1162261467 z. -/
def route26 : Chain :=
  ⟨⟨1063941202, 9663676416⟩, 30, [], 30⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1063941202 9663676416 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 923650 (mod 8388608): B = 1064044882 (mod 9663676416), clock 30, endpoint 42657968 + 387420489 z. -/
def route27 : Chain :=
  ⟨⟨1064044882, 9663676416⟩, 30, [], 30⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1064044882 9663676416 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 923764 (mod 8388608): B = 1064176210 (mod 9663676416), clock 30, endpoint 42663233 + 387420489 z. -/
def route28 : Chain :=
  ⟨⟨1064176210, 9663676416⟩, 30, [], 30⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1064176210 9663676416 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 923886 (mod 8388608): B = 1064316754 (mod 9663676416), clock 30, endpoint 42668867 + 387420489 z. -/
def route29 : Chain :=
  ⟨⟨1064316754, 9663676416⟩, 30, [], 30⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1064316754 9663676416 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 924190 (mod 8388608): B = 1064666962 (mod 9663676416), clock 30, endpoint 42682907 + 387420489 z. -/
def route30 : Chain :=
  ⟨⟨1064666962, 9663676416⟩, 30, [], 30⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1064666962 9663676416 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 924511 (mod 8388608): B = 1065036754 (mod 9663676416), clock 30, endpoint 128093195 + 1162261467 z. -/
def route31 : Chain :=
  ⟨⟨1065036754, 9663676416⟩, 30, [], 30⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1065036754 9663676416 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 924696 (mod 8388608): B = 1065249874 (mod 9663676416), clock 30, endpoint 128118827 + 1162261467 z. -/
def route32 : Chain :=
  ⟨⟨1065249874, 9663676416⟩, 30, [], 30⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1065249874 9663676416 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 924798 (mod 8388608): B = 1065367378 (mod 9663676416), clock 30, endpoint 42710987 + 387420489 z. -/
def route33 : Chain :=
  ⟨⟨1065367378, 9663676416⟩, 30, [], 30⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1065367378 9663676416 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 924813 (mod 8388608): B = 1065384658 (mod 9663676416), clock 30, endpoint 14237228 + 129140163 z. -/
def route34 : Chain :=
  ⟨⟨1065384658, 9663676416⟩, 30, [], 30⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1065384658 9663676416 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 925461 (mod 8388608): B = 1066131154 (mod 9663676416), clock 30, endpoint 4749068 + 43046721 z. -/
def route35 : Chain :=
  ⟨⟨1066131154, 9663676416⟩, 30, [], 30⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1066131154 9663676416 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 925927 (mod 8388608): B = 1066667986 (mod 9663676416), clock 30, endpoint 128289386 + 1162261467 z. -/
def route36 : Chain :=
  ⟨⟨1066667986, 9663676416⟩, 30, [], 30⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1066667986 9663676416 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 926611 (mod 8388608): B = 1067455954 (mod 9663676416), clock 30, endpoint 128384156 + 1162261467 z. -/
def route37 : Chain :=
  ⟨⟨1067455954, 9663676416⟩, 30, [], 30⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1067455954 9663676416 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 926949 (mod 8388608): B = 1067845330 (mod 9663676416), clock 30, endpoint 42810329 + 387420489 z. -/
def route38 : Chain :=
  ⟨⟨1067845330, 9663676416⟩, 30, [], 30⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1067845330 9663676416 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 927330 (mod 8388608): B = 1068284242 (mod 9663676416), clock 30, endpoint 128483774 + 1162261467 z. -/
def route39 : Chain :=
  ⟨⟨1068284242, 9663676416⟩, 30, [], 30⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1068284242 9663676416 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 927346 (mod 8388608): B = 1068302674 (mod 9663676416), clock 30, endpoint 128485991 + 1162261467 z. -/
def route40 : Chain :=
  ⟨⟨1068302674, 9663676416⟩, 30, [], 30⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1068302674 9663676416 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 927678 (mod 8388608): B = 1068685138 (mod 9663676416), clock 30, endpoint 42843998 + 387420489 z. -/
def route41 : Chain :=
  ⟨⟨1068685138, 9663676416⟩, 30, [], 30⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1068685138 9663676416 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 928082 (mod 8388608): B = 1069150546 (mod 9663676416), clock 30, endpoint 385763897 + 3486784401 z. -/
def route42 : Chain :=
  ⟨⟨1069150546, 9663676416⟩, 30, [], 30⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1069150546 9663676416 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 928583 (mod 8388608): B = 1069727698 (mod 9663676416), clock 30, endpoint 385972148 + 3486784401 z. -/
def route43 : Chain :=
  ⟨⟨1069727698, 9663676416⟩, 30, [], 30⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1069727698 9663676416 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 928882 (mod 8388608): B = 1070072146 (mod 9663676416), clock 30, endpoint 14299868 + 129140163 z. -/
def route44 : Chain :=
  ⟨⟨1070072146, 9663676416⟩, 30, [], 30⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1070072146 9663676416 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 929034 (mod 8388608): B = 1070247250 (mod 9663676416), clock 30, endpoint 14302208 + 129140163 z. -/
def route45 : Chain :=
  ⟨⟨1070247250, 9663676416⟩, 30, [], 30⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1070247250 9663676416 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 929209 (mod 8388608): B = 1070448850 (mod 9663676416), clock 30, endpoint 4768301 + 43046721 z. -/
def route46 : Chain :=
  ⟨⟨1070448850, 9663676416⟩, 30, [], 30⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1070448850 9663676416 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 929571 (mod 8388608): B = 1070865874 (mod 9663676416), clock 30, endpoint 42931424 + 387420489 z. -/
def route47 : Chain :=
  ⟨⟨1070865874, 9663676416⟩, 30, [], 30⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1070865874 9663676416 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 930027 (mod 8388608): B = 1071391186 (mod 9663676416), clock 30, endpoint 42952484 + 387420489 z. -/
def route48 : Chain :=
  ⟨⟨1071391186, 9663676416⟩, 30, [], 30⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1071391186 9663676416 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 931129 (mod 8388608): B = 1072660690 (mod 9663676416), clock 30, endpoint 43003379 + 387420489 z. -/
def route49 : Chain :=
  ⟨⟨1072660690, 9663676416⟩, 30, [], 30⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1072660690 9663676416 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 931395 (mod 8388608): B = 1072967122 (mod 9663676416), clock 30, endpoint 43015664 + 387420489 z. -/
def route50 : Chain :=
  ⟨⟨1072967122, 9663676416⟩, 30, [], 30⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1072967122 9663676416 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 931593 (mod 8388608): B = 1073195218 (mod 9663676416), clock 30, endpoint 43024808 + 387420489 z. -/
def route51 : Chain :=
  ⟨⟨1073195218, 9663676416⟩, 30, [], 30⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1073195218 9663676416 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 931848 (mod 8388608): B = 1073488978 (mod 9663676416), clock 30, endpoint 129109754 + 1162261467 z. -/
def route52 : Chain :=
  ⟨⟨1073488978, 9663676416⟩, 30, [], 30⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1073488978 9663676416 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 932079 (mod 8388608): B = 1073755090 (mod 9663676416), clock 30, endpoint 43047254 + 387420489 z. -/
def route53 : Chain :=
  ⟨⟨1073755090, 9663676416⟩, 30, [], 30⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1073755090 9663676416 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 932195 (mod 8388608): B = 1073888722 (mod 9663676416), clock 30, endpoint 14350871 + 129140163 z. -/
def route54 : Chain :=
  ⟨⟨1073888722, 9663676416⟩, 30, [], 30⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1073888722 9663676416 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 932581 (mod 8388608): B = 1074333394 (mod 9663676416), clock 30, endpoint 43070438 + 387420489 z. -/
def route55 : Chain :=
  ⟨⟨1074333394, 9663676416⟩, 30, [], 30⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1074333394 9663676416 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 932609 (mod 8388608): B = 1074365650 (mod 9663676416), clock 30, endpoint 43071731 + 387420489 z. -/
def route56 : Chain :=
  ⟨⟨1074365650, 9663676416⟩, 30, [], 30⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1074365650 9663676416 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 932879 (mod 8388608): B = 1074676690 (mod 9663676416), clock 30, endpoint 14361401 + 129140163 z. -/
def route57 : Chain :=
  ⟨⟨1074676690, 9663676416⟩, 30, [], 30⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1074676690 9663676416 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 933326 (mod 8388608): B = 1075191634 (mod 9663676416), clock 30, endpoint 43104845 + 387420489 z. -/
def route58 : Chain :=
  ⟨⟨1075191634, 9663676416⟩, 30, [], 30⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1075191634 9663676416 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 933486 (mod 8388608): B = 1075375954 (mod 9663676416), clock 30, endpoint 388010108 + 3486784401 z. -/
def route59 : Chain :=
  ⟨⟨1075375954, 9663676416⟩, 30, [], 30⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1075375954 9663676416 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 933847 (mod 8388608): B = 1075791826 (mod 9663676416), clock 30, endpoint 129386720 + 1162261467 z. -/
def route60 : Chain :=
  ⟨⟨1075791826, 9663676416⟩, 30, [], 30⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1075791826 9663676416 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 933890 (mod 8388608): B = 1075841362 (mod 9663676416), clock 30, endpoint 129392678 + 1162261467 z. -/
def route61 : Chain :=
  ⟨⟨1075841362, 9663676416⟩, 30, [], 30⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1075841362 9663676416 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 934531 (mod 8388608): B = 1076579794 (mod 9663676416), clock 30, endpoint 129481490 + 1162261467 z. -/
def route62 : Chain :=
  ⟨⟨1076579794, 9663676416⟩, 30, [], 30⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1076579794 9663676416 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 934858 (mod 8388608): B = 1076956498 (mod 9663676416), clock 30, endpoint 1165741166 + 10460353203 z. -/
def route63 : Chain :=
  ⟨⟨1076956498, 9663676416⟩, 30, [], 30⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1076956498 9663676416 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 934917 (mod 8388608): B = 1077024466 (mod 9663676416), clock 30, endpoint 14392775 + 129140163 z. -/
def route64 : Chain :=
  ⟨⟨1077024466, 9663676416⟩, 30, [], 30⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1077024466 9663676416 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 935159 (mod 8388608): B = 1077303250 (mod 9663676416), clock 30, endpoint 14396501 + 129140163 z. -/
def route65 : Chain :=
  ⟨⟨1077303250, 9663676416⟩, 30, [], 30⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1077303250 9663676416 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 935359 (mod 8388608): B = 1077533650 (mod 9663676416), clock 30, endpoint 129596213 + 1162261467 z. -/
def route66 : Chain :=
  ⟨⟨1077533650, 9663676416⟩, 30, [], 30⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1077533650 9663676416 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 935378 (mod 8388608): B = 1077555538 (mod 9663676416), clock 30, endpoint 43199615 + 387420489 z. -/
def route67 : Chain :=
  ⟨⟨1077555538, 9663676416⟩, 30, [], 30⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1077555538 9663676416 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 935765 (mod 8388608): B = 1078001362 (mod 9663676416), clock 30, endpoint 43217489 + 387420489 z. -/
def route68 : Chain :=
  ⟨⟨1078001362, 9663676416⟩, 30, [], 30⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1078001362 9663676416 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 936047 (mod 8388608): B = 1078326226 (mod 9663676416), clock 30, endpoint 43230512 + 387420489 z. -/
def route69 : Chain :=
  ⟨⟨1078326226, 9663676416⟩, 30, [], 30⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1078326226 9663676416 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 937316 (mod 8388608): B = 1079788114 (mod 9663676416), clock 30, endpoint 43289120 + 387420489 z. -/
def route70 : Chain :=
  ⟨⟨1079788114, 9663676416⟩, 30, [], 30⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1079788114 9663676416 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 937463 (mod 8388608): B = 1079957458 (mod 9663676416), clock 30, endpoint 14431970 + 129140163 z. -/
def route71 : Chain :=
  ⟨⟨1079957458, 9663676416⟩, 30, [], 30⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1079957458 9663676416 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 938031 (mod 8388608): B = 1080611794 (mod 9663676416), clock 30, endpoint 389899271 + 3486784401 z. -/
def route72 : Chain :=
  ⟨⟨1080611794, 9663676416⟩, 30, [], 30⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1080611794 9663676416 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 938040 (mod 8388608): B = 1080622162 (mod 9663676416), clock 30, endpoint 129967670 + 1162261467 z. -/
def route73 : Chain :=
  ⟨⟨1080622162, 9663676416⟩, 30, [], 30⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1080622162 9663676416 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 938312 (mod 8388608): B = 1080935506 (mod 9663676416), clock 30, endpoint 43335119 + 387420489 z. -/
def route74 : Chain :=
  ⟨⟨1080935506, 9663676416⟩, 30, [], 30⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1080935506 9663676416 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 938413 (mod 8388608): B = 1081051858 (mod 9663676416), clock 30, endpoint 14446595 + 129140163 z. -/
def route75 : Chain :=
  ⟨⟨1081051858, 9663676416⟩, 30, [], 30⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1081051858 9663676416 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 938603 (mod 8388608): B = 1081270738 (mod 9663676416), clock 30, endpoint 14449520 + 129140163 z. -/
def route76 : Chain :=
  ⟨⟨1081270738, 9663676416⟩, 30, [], 30⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1081270738 9663676416 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 938842 (mod 8388608): B = 1081546066 (mod 9663676416), clock 30, endpoint 390236366 + 3486784401 z. -/
def route77 : Chain :=
  ⟨⟨1081546066, 9663676416⟩, 30, [], 30⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1081546066 9663676416 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 939064 (mod 8388608): B = 1081801810 (mod 9663676416), clock 30, endpoint 43369850 + 387420489 z. -/
def route78 : Chain :=
  ⟨⟨1081801810, 9663676416⟩, 30, [], 30⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1081801810 9663676416 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 939224 (mod 8388608): B = 1081986130 (mod 9663676416), clock 30, endpoint 43377239 + 387420489 z. -/
def route79 : Chain :=
  ⟨⟨1081986130, 9663676416⟩, 30, [], 30⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1081986130 9663676416 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 939256 (mod 8388608): B = 1082022994 (mod 9663676416), clock 30, endpoint 14459573 + 129140163 z. -/
def route80 : Chain :=
  ⟨⟨1082022994, 9663676416⟩, 30, [], 30⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1082022994 9663676416 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 939338 (mod 8388608): B = 1082117458 (mod 9663676416), clock 30, endpoint 43382504 + 387420489 z. -/
def route81 : Chain :=
  ⟨⟨1082117458, 9663676416⟩, 30, [], 30⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1082117458 9663676416 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 939412 (mod 8388608): B = 1082202706 (mod 9663676416), clock 30, endpoint 390473291 + 3486784401 z. -/
def route82 : Chain :=
  ⟨⟨1082202706, 9663676416⟩, 30, [], 30⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1082202706 9663676416 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 939730 (mod 8388608): B = 1082569042 (mod 9663676416), clock 30, endpoint 1171816409 + 10460353203 z. -/
def route83 : Chain :=
  ⟨⟨1082569042, 9663676416⟩, 30, [], 30⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1082569042 9663676416 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 939935 (mod 8388608): B = 1082805202 (mod 9663676416), clock 30, endpoint 130230227 + 1162261467 z. -/
def route84 : Chain :=
  ⟨⟨1082805202, 9663676416⟩, 30, [], 30⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1082805202 9663676416 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 939971 (mod 8388608): B = 1082846674 (mod 9663676416), clock 30, endpoint 14470580 + 129140163 z. -/
def route85 : Chain :=
  ⟨⟨1082846674, 9663676416⟩, 30, [], 30⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1082846674 9663676416 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 939983 (mod 8388608): B = 1082860498 (mod 9663676416), clock 30, endpoint 43412294 + 387420489 z. -/
def route86 : Chain :=
  ⟨⟨1082860498, 9663676416⟩, 30, [], 30⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1082860498 9663676416 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 940085 (mod 8388608): B = 1082978002 (mod 9663676416), clock 30, endpoint 14472335 + 129140163 z. -/
def route87 : Chain :=
  ⟨⟨1082978002, 9663676416⟩, 30, [], 30⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1082978002 9663676416 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 940311 (mod 8388608): B = 1083238354 (mod 9663676416), clock 30, endpoint 390846971 + 3486784401 z. -/
def route88 : Chain :=
  ⟨⟨1083238354, 9663676416⟩, 30, [], 30⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1083238354 9663676416 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 940391 (mod 8388608): B = 1083330514 (mod 9663676416), clock 30, endpoint 130293407 + 1162261467 z. -/
def route89 : Chain :=
  ⟨⟨1083330514, 9663676416⟩, 30, [], 30⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1083330514 9663676416 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 940463 (mod 8388608): B = 1083413458 (mod 9663676416), clock 30, endpoint 1172730440 + 10460353203 z. -/
def route90 : Chain :=
  ⟨⟨1083413458, 9663676416⟩, 30, [], 30⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1083413458 9663676416 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 940543 (mod 8388608): B = 1083505618 (mod 9663676416), clock 30, endpoint 130314467 + 1162261467 z. -/
def route91 : Chain :=
  ⟨⟨1083505618, 9663676416⟩, 30, [], 30⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1083505618 9663676416 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 940995 (mod 8388608): B = 1084026322 (mod 9663676416), clock 30, endpoint 391131281 + 3486784401 z. -/
def route92 : Chain :=
  ⟨⟨1084026322, 9663676416⟩, 30, [], 30⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1084026322 9663676416 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 941194 (mod 8388608): B = 1084255570 (mod 9663676416), clock 30, endpoint 14489408 + 129140163 z. -/
def route93 : Chain :=
  ⟨⟨1084255570, 9663676416⟩, 30, [], 30⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1084255570 9663676416 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 941534 (mod 8388608): B = 1084647250 (mod 9663676416), clock 30, endpoint 43483925 + 387420489 z. -/
def route94 : Chain :=
  ⟨⟨1084647250, 9663676416⟩, 30, [], 30⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1084647250 9663676416 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 941808 (mod 8388608): B = 1084962898 (mod 9663676416), clock 30, endpoint 43496579 + 387420489 z. -/
def route95 : Chain :=
  ⟨⟨1084962898, 9663676416⟩, 30, [], 30⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1084962898 9663676416 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 941864 (mod 8388608): B = 1085027410 (mod 9663676416), clock 30, endpoint 14499722 + 129140163 z. -/
def route96 : Chain :=
  ⟨⟨1085027410, 9663676416⟩, 30, [], 30⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1085027410 9663676416 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 941971 (mod 8388608): B = 1085150674 (mod 9663676416), clock 30, endpoint 130512323 + 1162261467 z. -/
def route97 : Chain :=
  ⟨⟨1085150674, 9663676416⟩, 30, [], 30⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1085150674 9663676416 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 942548 (mod 8388608): B = 1085815378 (mod 9663676416), clock 30, endpoint 14510252 + 129140163 z. -/
def route98 : Chain :=
  ⟨⟨1085815378, 9663676416⟩, 30, [], 30⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1085815378 9663676416 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 942661 (mod 8388608): B = 1085945554 (mod 9663676416), clock 30, endpoint 4837331 + 43046721 z. -/
def route99 : Chain :=
  ⟨⟨1085945554, 9663676416⟩, 30, [], 30⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1085945554 9663676416 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 943102 (mod 8388608): B = 1086453586 (mod 9663676416), clock 30, endpoint 130669022 + 1162261467 z. -/
def route100 : Chain :=
  ⟨⟨1086453586, 9663676416⟩, 30, [], 30⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1086453586 9663676416 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 943346 (mod 8388608): B = 1086734674 (mod 9663676416), clock 30, endpoint 14522537 + 129140163 z. -/
def route101 : Chain :=
  ⟨⟨1086734674, 9663676416⟩, 30, [], 30⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1086734674 9663676416 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 943368 (mod 8388608): B = 1086760018 (mod 9663676416), clock 30, endpoint 130705877 + 1162261467 z. -/
def route102 : Chain :=
  ⟨⟨1086760018, 9663676416⟩, 30, [], 30⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1086760018 9663676416 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 943492 (mod 8388608): B = 1086902866 (mod 9663676416), clock 30, endpoint 130723058 + 1162261467 z. -/
def route103 : Chain :=
  ⟨⟨1086902866, 9663676416⟩, 30, [], 30⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1086902866 9663676416 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 943667 (mod 8388608): B = 1087104466 (mod 9663676416), clock 30, endpoint 1176725738 + 10460353203 z. -/
def route104 : Chain :=
  ⟨⟨1087104466, 9663676416⟩, 30, [], 30⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1087104466 9663676416 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 943976 (mod 8388608): B = 1087460434 (mod 9663676416), clock 30, endpoint 130790117 + 1162261467 z. -/
def route105 : Chain :=
  ⟨⟨1087460434, 9663676416⟩, 30, [], 30⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1087460434 9663676416 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 944370 (mod 8388608): B = 1087914322 (mod 9663676416), clock 30, endpoint 392534120 + 3486784401 z. -/
def route106 : Chain :=
  ⟨⟨1087914322, 9663676416⟩, 30, [], 30⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1087914322 9663676416 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 944557 (mod 8388608): B = 1088129746 (mod 9663676416), clock 30, endpoint 43623542 + 387420489 z. -/
def route107 : Chain :=
  ⟨⟨1088129746, 9663676416⟩, 30, [], 30⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1088129746 9663676416 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 944840 (mod 8388608): B = 1088455762 (mod 9663676416), clock 30, endpoint 130909826 + 1162261467 z. -/
def route108 : Chain :=
  ⟨⟨1088455762, 9663676416⟩, 30, [], 30⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1088455762 9663676416 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 945041 (mod 8388608): B = 1088687314 (mod 9663676416), clock 30, endpoint 4849544 + 43046721 z. -/
def route109 : Chain :=
  ⟨⟨1088687314, 9663676416⟩, 30, [], 30⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1088687314 9663676416 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 946512 (mod 8388608): B = 1090381906 (mod 9663676416), clock 30, endpoint 131141486 + 1162261467 z. -/
def route110 : Chain :=
  ⟨⟨1090381906, 9663676416⟩, 30, [], 30⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1090381906 9663676416 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 946931 (mod 8388608): B = 1090864594 (mod 9663676416), clock 30, endpoint 43733180 + 387420489 z. -/
def route111 : Chain :=
  ⟨⟨1090864594, 9663676416⟩, 30, [], 30⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1090864594 9663676416 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 947315 (mod 8388608): B = 1091306962 (mod 9663676416), clock 30, endpoint 131252744 + 1162261467 z. -/
def route112 : Chain :=
  ⟨⟨1091306962, 9663676416⟩, 30, [], 30⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1091306962 9663676416 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 947714 (mod 8388608): B = 1091766610 (mod 9663676416), clock 30, endpoint 393924080 + 3486784401 z. -/
def route113 : Chain :=
  ⟨⟨1091766610, 9663676416⟩, 30, [], 30⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1091766610 9663676416 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 947794 (mod 8388608): B = 1091858770 (mod 9663676416), clock 30, endpoint 131319110 + 1162261467 z. -/
def route114 : Chain :=
  ⟨⟨1091858770, 9663676416⟩, 30, [], 30⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1091858770 9663676416 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 947797 (mod 8388608): B = 1091862226 (mod 9663676416), clock 30, endpoint 43773176 + 387420489 z. -/
def route115 : Chain :=
  ⟨⟨1091862226, 9663676416⟩, 30, [], 30⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1091862226 9663676416 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 947813 (mod 8388608): B = 1091880658 (mod 9663676416), clock 30, endpoint 393965228 + 3486784401 z. -/
def route116 : Chain :=
  ⟨⟨1091880658, 9663676416⟩, 30, [], 30⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1091880658 9663676416 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 948098 (mod 8388608): B = 1092208978 (mod 9663676416), clock 30, endpoint 131361230 + 1162261467 z. -/
def route117 : Chain :=
  ⟨⟨1092208978, 9663676416⟩, 30, [], 30⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1092208978 9663676416 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 948147 (mod 8388608): B = 1092265426 (mod 9663676416), clock 30, endpoint 43789340 + 387420489 z. -/
def route118 : Chain :=
  ⟨⟨1092265426, 9663676416⟩, 30, [], 30⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1092265426 9663676416 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 948174 (mod 8388608): B = 1092296530 (mod 9663676416), clock 30, endpoint 131371760 + 1162261467 z. -/
def route119 : Chain :=
  ⟨⟨1092296530, 9663676416⟩, 30, [], 30⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1092296530 9663676416 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 948334 (mod 8388608): B = 1092480850 (mod 9663676416), clock 30, endpoint 394181783 + 3486784401 z. -/
def route120 : Chain :=
  ⟨⟨1092480850, 9663676416⟩, 30, [], 30⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1092480850 9663676416 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 948375 (mod 8388608): B = 1092528082 (mod 9663676416), clock 30, endpoint 43799870 + 387420489 z. -/
def route121 : Chain :=
  ⟨⟨1092528082, 9663676416⟩, 30, [], 30⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1092528082 9663676416 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 948441 (mod 8388608): B = 1092604114 (mod 9663676416), clock 30, endpoint 43802918 + 387420489 z. -/
def route122 : Chain :=
  ⟨⟨1092604114, 9663676416⟩, 30, [], 30⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1092604114 9663676416 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 949266 (mod 8388608): B = 1093554514 (mod 9663676416), clock 30, endpoint 131523059 + 1162261467 z. -/
def route123 : Chain :=
  ⟨⟨1093554514, 9663676416⟩, 30, [], 30⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1093554514 9663676416 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 949287 (mod 8388608): B = 1093578706 (mod 9663676416), clock 30, endpoint 43841990 + 387420489 z. -/
def route124 : Chain :=
  ⟨⟨1093578706, 9663676416⟩, 30, [], 30⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1093578706 9663676416 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 949487 (mod 8388608): B = 1093809106 (mod 9663676416), clock 30, endpoint 4872359 + 43046721 z. -/
def route125 : Chain :=
  ⟨⟨1093809106, 9663676416⟩, 30, [], 30⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1093809106 9663676416 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 949951 (mod 8388608): B = 1094343634 (mod 9663676416), clock 30, endpoint 14624219 + 129140163 z. -/
def route126 : Chain :=
  ⟨⟨1094343634, 9663676416⟩, 30, [], 30⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1094343634 9663676416 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 950065 (mod 8388608): B = 1094474962 (mod 9663676416), clock 30, endpoint 14625974 + 129140163 z. -/
def route127 : Chain :=
  ⟨⟨1094474962, 9663676416⟩, 30, [], 30⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1094474962 9663676416 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 950507 (mod 8388608): B = 1094984146 (mod 9663676416), clock 30, endpoint 131695004 + 1162261467 z. -/
def route128 : Chain :=
  ⟨⟨1094984146, 9663676416⟩, 30, [], 30⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1094984146 9663676416 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 950899 (mod 8388608): B = 1095435730 (mod 9663676416), clock 30, endpoint 3557231498 + 31381059609 z. -/
def route129 : Chain :=
  ⟨⟨1095435730, 9663676416⟩, 30, [], 30⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1095435730 9663676416 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 951127 (mod 8388608): B = 1095698386 (mod 9663676416), clock 30, endpoint 3558084428 + 31381059609 z. -/
def route130 : Chain :=
  ⟨⟨1095698386, 9663676416⟩, 30, [], 30⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1095698386 9663676416 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 951647 (mod 8388608): B = 1096297426 (mod 9663676416), clock 30, endpoint 131852954 + 1162261467 z. -/
def route131 : Chain :=
  ⟨⟨1096297426, 9663676416⟩, 30, [], 30⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1096297426 9663676416 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 951875 (mod 8388608): B = 1096560082 (mod 9663676416), clock 30, endpoint 131884544 + 1162261467 z. -/
def route132 : Chain :=
  ⟨⟨1096560082, 9663676416⟩, 30, [], 30⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1096560082 9663676416 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 952343 (mod 8388608): B = 1097099218 (mod 9663676416), clock 30, endpoint 395848154 + 3486784401 z. -/
def route133 : Chain :=
  ⟨⟨1097099218, 9663676416⟩, 30, [], 30⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1097099218 9663676416 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 952597 (mod 8388608): B = 1097391826 (mod 9663676416), clock 30, endpoint 131984579 + 1162261467 z. -/
def route134 : Chain :=
  ⟨⟨1097391826, 9663676416⟩, 30, [], 30⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1097391826 9663676416 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 952965 (mod 8388608): B = 1097815762 (mod 9663676416), clock 30, endpoint 44011856 + 387420489 z. -/
def route135 : Chain :=
  ⟨⟨1097815762, 9663676416⟩, 30, [], 30⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1097815762 9663676416 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 953295 (mod 8388608): B = 1098195922 (mod 9663676416), clock 30, endpoint 14675699 + 129140163 z. -/
def route136 : Chain :=
  ⟨⟨1098195922, 9663676416⟩, 30, [], 30⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1098195922 9663676416 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 953300 (mod 8388608): B = 1098201682 (mod 9663676416), clock 30, endpoint 44027327 + 387420489 z. -/
def route137 : Chain :=
  ⟨⟨1098201682, 9663676416⟩, 30, [], 30⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1098201682 9663676416 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 954158 (mod 8388608): B = 1099190098 (mod 9663676416), clock 30, endpoint 396602570 + 3486784401 z. -/
def route138 : Chain :=
  ⟨⟨1099190098, 9663676416⟩, 30, [], 30⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1099190098 9663676416 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 954366 (mod 8388608): B = 1099429714 (mod 9663676416), clock 30, endpoint 132229676 + 1162261467 z. -/
def route139 : Chain :=
  ⟨⟨1099429714, 9663676416⟩, 30, [], 30⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1099429714 9663676416 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 954775 (mod 8388608): B = 1099900882 (mod 9663676416), clock 30, endpoint 396859034 + 3486784401 z. -/
def route140 : Chain :=
  ⟨⟨1099900882, 9663676416⟩, 30, [], 30⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1099900882 9663676416 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 954806 (mod 8388608): B = 1099936594 (mod 9663676416), clock 30, endpoint 132290639 + 1162261467 z. -/
def route141 : Chain :=
  ⟨⟨1099936594, 9663676416⟩, 30, [], 30⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1099936594 9663676416 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 954974 (mod 8388608): B = 1100130130 (mod 9663676416), clock 30, endpoint 132313916 + 1162261467 z. -/
def route142 : Chain :=
  ⟨⟨1100130130, 9663676416⟩, 30, [], 30⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1100130130 9663676416 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 955048 (mod 8388608): B = 1100215378 (mod 9663676416), clock 30, endpoint 44108057 + 387420489 z. -/
def route143 : Chain :=
  ⟨⟨1100215378, 9663676416⟩, 30, [], 30⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1100215378 9663676416 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 955208 (mod 8388608): B = 1100399698 (mod 9663676416), clock 30, endpoint 44115446 + 387420489 z. -/
def route144 : Chain :=
  ⟨⟨1100399698, 9663676416⟩, 30, [], 30⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1100399698 9663676416 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 955512 (mod 8388608): B = 1100749906 (mod 9663676416), clock 30, endpoint 44129486 + 387420489 z. -/
def route145 : Chain :=
  ⟨⟨1100749906, 9663676416⟩, 30, [], 30⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1100749906 9663676416 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 955565 (mod 8388608): B = 1100810962 (mod 9663676416), clock 30, endpoint 44131934 + 387420489 z. -/
def route146 : Chain :=
  ⟨⟨1100810962, 9663676416⟩, 30, [], 30⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1100810962 9663676416 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 955729 (mod 8388608): B = 1100999890 (mod 9663676416), clock 30, endpoint 132418523 + 1162261467 z. -/
def route147 : Chain :=
  ⟨⟨1100999890, 9663676416⟩, 30, [], 30⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1100999890 9663676416 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 955790 (mod 8388608): B = 1101070162 (mod 9663676416), clock 30, endpoint 1191842768 + 10460353203 z. -/
def route148 : Chain :=
  ⟨⟨1101070162, 9663676416⟩, 30, [], 30⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1101070162 9663676416 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 956145 (mod 8388608): B = 1101479122 (mod 9663676416), clock 30, endpoint 14719574 + 129140163 z. -/
def route149 : Chain :=
  ⟨⟨1101479122, 9663676416⟩, 30, [], 30⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1101479122 9663676416 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 956223 (mod 8388608): B = 1101568978 (mod 9663676416), clock 30, endpoint 132486968 + 1162261467 z. -/
def route150 : Chain :=
  ⟨⟨1101568978, 9663676416⟩, 30, [], 30⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1101568978 9663676416 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 956474 (mod 8388608): B = 1101858130 (mod 9663676416), clock 30, endpoint 132521744 + 1162261467 z. -/
def route151 : Chain :=
  ⟨⟨1101858130, 9663676416⟩, 30, [], 30⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1101858130 9663676416 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 956766 (mod 8388608): B = 1102194514 (mod 9663676416), clock 30, endpoint 44187401 + 387420489 z. -/
def route152 : Chain :=
  ⟨⟨1102194514, 9663676416⟩, 30, [], 30⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1102194514 9663676416 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 957620 (mod 8388608): B = 1103178322 (mod 9663676416), clock 30, endpoint 14742281 + 129140163 z. -/
def route153 : Chain :=
  ⟨⟨1103178322, 9663676416⟩, 30, [], 30⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1103178322 9663676416 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 957696 (mod 8388608): B = 1103265874 (mod 9663676416), clock 30, endpoint 14743451 + 129140163 z. -/
def route154 : Chain :=
  ⟨⟨1103265874, 9663676416⟩, 30, [], 30⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1103265874 9663676416 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 957734 (mod 8388608): B = 1103309650 (mod 9663676416), clock 30, endpoint 14744036 + 129140163 z. -/
def route155 : Chain :=
  ⟨⟨1103309650, 9663676416⟩, 30, [], 30⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1103309650 9663676416 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 958085 (mod 8388608): B = 1103714002 (mod 9663676416), clock 30, endpoint 132744953 + 1162261467 z. -/
def route156 : Chain :=
  ⟨⟨1103714002, 9663676416⟩, 30, [], 30⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1103714002 9663676416 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 958329 (mod 8388608): B = 1103995090 (mod 9663676416), clock 30, endpoint 14753198 + 129140163 z. -/
def route157 : Chain :=
  ⟨⟨1103995090, 9663676416⟩, 30, [], 30⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1103995090 9663676416 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 958366 (mod 8388608): B = 1104037714 (mod 9663676416), clock 30, endpoint 132783887 + 1162261467 z. -/
def route158 : Chain :=
  ⟨⟨1104037714, 9663676416⟩, 30, [], 30⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1104037714 9663676416 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 958646 (mod 8388608): B = 1104360274 (mod 9663676416), clock 30, endpoint 14758076 + 129140163 z. -/
def route159 : Chain :=
  ⟨⟨1104360274, 9663676416⟩, 30, [], 30⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1104360274 9663676416 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 958934 (mod 8388608): B = 1104692050 (mod 9663676416), clock 30, endpoint 132862583 + 1162261467 z. -/
def route160 : Chain :=
  ⟨⟨1104692050, 9663676416⟩, 30, [], 30⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1104692050 9663676416 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 959752 (mod 8388608): B = 1105634386 (mod 9663676416), clock 30, endpoint 398927756 + 3486784401 z. -/
def route161 : Chain :=
  ⟨⟨1105634386, 9663676416⟩, 30, [], 30⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1105634386 9663676416 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 959808 (mod 8388608): B = 1105698898 (mod 9663676416), clock 30, endpoint 132983678 + 1162261467 z. -/
def route162 : Chain :=
  ⟨⟨1105698898, 9663676416⟩, 30, [], 30⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1105698898 9663676416 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 959822 (mod 8388608): B = 1105715026 (mod 9663676416), clock 30, endpoint 398956853 + 3486784401 z. -/
def route163 : Chain :=
  ⟨⟨1105715026, 9663676416⟩, 30, [], 30⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1105715026 9663676416 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 960088 (mod 8388608): B = 1106021458 (mod 9663676416), clock 30, endpoint 399067418 + 3486784401 z. -/
def route164 : Chain :=
  ⟨⟨1106021458, 9663676416⟩, 30, [], 30⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1106021458 9663676416 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 960658 (mod 8388608): B = 1106678098 (mod 9663676416), clock 30, endpoint 399304343 + 3486784401 z. -/
def route165 : Chain :=
  ⟨⟨1106678098, 9663676416⟩, 30, [], 30⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1106678098 9663676416 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 960824 (mod 8388608): B = 1106869330 (mod 9663676416), clock 30, endpoint 44374817 + 387420489 z. -/
def route166 : Chain :=
  ⟨⟨1106869330, 9663676416⟩, 30, [], 30⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1106869330 9663676416 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 960888 (mod 8388608): B = 1106943058 (mod 9663676416), clock 30, endpoint 14792591 + 129140163 z. -/
def route167 : Chain :=
  ⟨⟨1106943058, 9663676416⟩, 30, [], 30⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1106943058 9663676416 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 961038 (mod 8388608): B = 1107115858 (mod 9663676416), clock 30, endpoint 399462293 + 3486784401 z. -/
def route168 : Chain :=
  ⟨⟨1107115858, 9663676416⟩, 30, [], 30⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1107115858 9663676416 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 961266 (mod 8388608): B = 1107378514 (mod 9663676416), clock 30, endpoint 399557063 + 3486784401 z. -/
def route169 : Chain :=
  ⟨⟨1107378514, 9663676416⟩, 30, [], 30⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1107378514 9663676416 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 961448 (mod 8388608): B = 1107588178 (mod 9663676416), clock 30, endpoint 44403635 + 387420489 z. -/
def route170 : Chain :=
  ⟨⟨1107588178, 9663676416⟩, 30, [], 30⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1107588178 9663676416 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 961528 (mod 8388608): B = 1107680338 (mod 9663676416), clock 30, endpoint 399665963 + 3486784401 z. -/
def route171 : Chain :=
  ⟨⟨1107680338, 9663676416⟩, 30, [], 30⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1107680338 9663676416 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 961703 (mod 8388608): B = 1107881938 (mod 9663676416), clock 30, endpoint 133246235 + 1162261467 z. -/
def route172 : Chain :=
  ⟨⟨1107881938, 9663676416⟩, 30, [], 30⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1107881938 9663676416 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 962763 (mod 8388608): B = 1109103058 (mod 9663676416), clock 30, endpoint 44464367 + 387420489 z. -/
def route173 : Chain :=
  ⟨⟨1109103058, 9663676416⟩, 30, [], 30⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1109103058 9663676416 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 962801 (mod 8388608): B = 1109146834 (mod 9663676416), clock 30, endpoint 44466122 + 387420489 z. -/
def route174 : Chain :=
  ⟨⟨1109146834, 9663676416⟩, 30, [], 30⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1109146834 9663676416 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 962983 (mod 8388608): B = 1109356498 (mod 9663676416), clock 30, endpoint 44474528 + 387420489 z. -/
def route175 : Chain :=
  ⟨⟨1109356498, 9663676416⟩, 30, [], 30⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1109356498 9663676416 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 963320 (mod 8388608): B = 1109744722 (mod 9663676416), clock 30, endpoint 400410821 + 3486784401 z. -/
def route176 : Chain :=
  ⟨⟨1109744722, 9663676416⟩, 30, [], 30⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1109744722 9663676416 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 963512 (mod 8388608): B = 1109965906 (mod 9663676416), clock 30, endpoint 133496876 + 1162261467 z. -/
def route177 : Chain :=
  ⟨⟨1109965906, 9663676416⟩, 30, [], 30⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1109965906 9663676416 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 963626 (mod 8388608): B = 1110097234 (mod 9663676416), clock 30, endpoint 133512671 + 1162261467 z. -/
def route178 : Chain :=
  ⟨⟨1110097234, 9663676416⟩, 30, [], 30⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1110097234 9663676416 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 963743 (mod 8388608): B = 1110232018 (mod 9663676416), clock 30, endpoint 44509628 + 387420489 z. -/
def route179 : Chain :=
  ⟨⟨1110232018, 9663676416⟩, 30, [], 30⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1110232018 9663676416 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 963825 (mod 8388608): B = 1110326482 (mod 9663676416), clock 30, endpoint 400620728 + 3486784401 z. -/
def route180 : Chain :=
  ⟨⟨1110326482, 9663676416⟩, 30, [], 30⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1110326482 9663676416 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 964055 (mod 8388608): B = 1110591442 (mod 9663676416), clock 30, endpoint 44524037 + 387420489 z. -/
def route181 : Chain :=
  ⟨⟨1110591442, 9663676416⟩, 30, [], 30⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1110591442 9663676416 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 964293 (mod 8388608): B = 1110865618 (mod 9663676416), clock 30, endpoint 4948337 + 43046721 z. -/
def route182 : Chain :=
  ⟨⟨1110865618, 9663676416⟩, 30, [], 30⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1110865618 9663676416 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 964425 (mod 8388608): B = 1111017682 (mod 9663676416), clock 30, endpoint 44541125 + 387420489 z. -/
def route183 : Chain :=
  ⟨⟨1111017682, 9663676416⟩, 30, [], 30⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1111017682 9663676416 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 964728 (mod 8388608): B = 1111366738 (mod 9663676416), clock 30, endpoint 133665356 + 1162261467 z. -/
def route184 : Chain :=
  ⟨⟨1111366738, 9663676416⟩, 30, [], 30⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1111366738 9663676416 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 964749 (mod 8388608): B = 1111390930 (mod 9663676416), clock 30, endpoint 4950677 + 43046721 z. -/
def route185 : Chain :=
  ⟨⟨1111390930, 9663676416⟩, 30, [], 30⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1111390930 9663676416 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 964762 (mod 8388608): B = 1111405906 (mod 9663676416), clock 30, endpoint 44556689 + 387420489 z. -/
def route186 : Chain :=
  ⟨⟨1111405906, 9663676416⟩, 30, [], 30⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1111405906 9663676416 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 965332 (mod 8388608): B = 1112062546 (mod 9663676416), clock 30, endpoint 44583014 + 387420489 z. -/
def route187 : Chain :=
  ⟨⟨1112062546, 9663676416⟩, 30, [], 30⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1112062546 9663676416 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 965351 (mod 8388608): B = 1112084434 (mod 9663676416), clock 30, endpoint 133751675 + 1162261467 z. -/
def route188 : Chain :=
  ⟨⟨1112084434, 9663676416⟩, 30, [], 30⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1112084434 9663676416 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 965793 (mod 8388608): B = 1112593618 (mod 9663676416), clock 30, endpoint 44604305 + 387420489 z. -/
def route189 : Chain :=
  ⟨⟨1112593618, 9663676416⟩, 30, [], 30⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1112593618 9663676416 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 965973 (mod 8388608): B = 1112800978 (mod 9663676416), clock 30, endpoint 14870873 + 129140163 z. -/
def route190 : Chain :=
  ⟨⟨1112800978, 9663676416⟩, 30, [], 30⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1112800978 9663676416 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 966459 (mod 8388608): B = 1113360850 (mod 9663676416), clock 30, endpoint 4959452 + 43046721 z. -/
def route191 : Chain :=
  ⟨⟨1113360850, 9663676416⟩, 30, [], 30⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1113360850 9663676416 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 966505 (mod 8388608): B = 1113413842 (mod 9663676416), clock 30, endpoint 14879063 + 129140163 z. -/
def route192 : Chain :=
  ⟨⟨1113413842, 9663676416⟩, 30, [], 30⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1113413842 9663676416 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 966742 (mod 8388608): B = 1113686866 (mod 9663676416), clock 30, endpoint 401833199 + 3486784401 z. -/
def route193 : Chain :=
  ⟨⟨1113686866, 9663676416⟩, 30, [], 30⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1113686866 9663676416 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 966814 (mod 8388608): B = 1113769810 (mod 9663676416), clock 30, endpoint 44651459 + 387420489 z. -/
def route194 : Chain :=
  ⟨⟨1113769810, 9663676416⟩, 30, [], 30⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1113769810 9663676416 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 968035 (mod 8388608): B = 1115176402 (mod 9663676416), clock 30, endpoint 44707850 + 387420489 z. -/
def route195 : Chain :=
  ⟨⟨1115176402, 9663676416⟩, 30, [], 30⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1115176402 9663676416 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 968068 (mod 8388608): B = 1115214418 (mod 9663676416), clock 30, endpoint 44709374 + 387420489 z. -/
def route196 : Chain :=
  ⟨⟨1115214418, 9663676416⟩, 30, [], 30⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1115214418 9663676416 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 968101 (mod 8388608): B = 1115252434 (mod 9663676416), clock 30, endpoint 14903633 + 129140163 z. -/
def route197 : Chain :=
  ⟨⟨1115252434, 9663676416⟩, 30, [], 30⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1115252434 9663676416 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 968390 (mod 8388608): B = 1115585362 (mod 9663676416), clock 30, endpoint 4969361 + 43046721 z. -/
def route198 : Chain :=
  ⟨⟨1115585362, 9663676416⟩, 30, [], 30⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1115585362 9663676416 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 968661 (mod 8388608): B = 1115897554 (mod 9663676416), clock 30, endpoint 44736761 + 387420489 z. -/
def route199 : Chain :=
  ⟨⟨1115897554, 9663676416⟩, 30, [], 30⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1115897554 9663676416 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 968853 (mod 8388608): B = 1116118738 (mod 9663676416), clock 30, endpoint 4971737 + 43046721 z. -/
def route200 : Chain :=
  ⟨⟨1116118738, 9663676416⟩, 30, [], 30⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1116118738 9663676416 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 968911 (mod 8388608): B = 1116185554 (mod 9663676416), clock 30, endpoint 44748308 + 387420489 z. -/
def route201 : Chain :=
  ⟨⟨1116185554, 9663676416⟩, 30, [], 30⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1116185554 9663676416 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 969695 (mod 8388608): B = 1117088722 (mod 9663676416), clock 30, endpoint 403060637 + 3486784401 z. -/
def route202 : Chain :=
  ⟨⟨1117088722, 9663676416⟩, 30, [], 30⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1117088722 9663676416 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 970356 (mod 8388608): B = 1117850194 (mod 9663676416), clock 30, endpoint 44815043 + 387420489 z. -/
def route203 : Chain :=
  ⟨⟨1117850194, 9663676416⟩, 30, [], 30⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1117850194 9663676416 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 970495 (mod 8388608): B = 1118010322 (mod 9663676416), clock 30, endpoint 14940488 + 129140163 z. -/
def route204 : Chain :=
  ⟨⟨1118010322, 9663676416⟩, 30, [], 30⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1118010322 9663676416 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 970508 (mod 8388608): B = 1118025298 (mod 9663676416), clock 30, endpoint 44822063 + 387420489 z. -/
def route205 : Chain :=
  ⟨⟨1118025298, 9663676416⟩, 30, [], 30⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1118025298 9663676416 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 970512 (mod 8388608): B = 1118029906 (mod 9663676416), clock 30, endpoint 134466743 + 1162261467 z. -/
def route206 : Chain :=
  ⟨⟨1118029906, 9663676416⟩, 30, [], 30⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1118029906 9663676416 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 970713 (mod 8388608): B = 1118261458 (mod 9663676416), clock 30, endpoint 44831531 + 387420489 z. -/
def route207 : Chain :=
  ⟨⟨1118261458, 9663676416⟩, 30, [], 30⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1118261458 9663676416 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 970804 (mod 8388608): B = 1118366290 (mod 9663676416), clock 30, endpoint 44835734 + 387420489 z. -/
def route208 : Chain :=
  ⟨⟨1118366290, 9663676416⟩, 30, [], 30⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1118366290 9663676416 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 970918 (mod 8388608): B = 1118497618 (mod 9663676416), clock 30, endpoint 44840999 + 387420489 z. -/
def route209 : Chain :=
  ⟨⟨1118497618, 9663676416⟩, 30, [], 30⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1118497618 9663676416 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 971138 (mod 8388608): B = 1118751058 (mod 9663676416), clock 30, endpoint 134553476 + 1162261467 z. -/
def route210 : Chain :=
  ⟨⟨1118751058, 9663676416⟩, 30, [], 30⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1118751058 9663676416 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 971272 (mod 8388608): B = 1118905426 (mod 9663676416), clock 30, endpoint 134572043 + 1162261467 z. -/
def route211 : Chain :=
  ⟨⟨1118905426, 9663676416⟩, 30, [], 30⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1118905426 9663676416 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 971291 (mod 8388608): B = 1118927314 (mod 9663676416), clock 30, endpoint 403724027 + 3486784401 z. -/
def route212 : Chain :=
  ⟨⟨1118927314, 9663676416⟩, 30, [], 30⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1118927314 9663676416 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 971827 (mod 8388608): B = 1119544786 (mod 9663676416), clock 30, endpoint 134648939 + 1162261467 z. -/
def route213 : Chain :=
  ⟨⟨1119544786, 9663676416⟩, 30, [], 30⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1119544786 9663676416 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 971830 (mod 8388608): B = 1119548242 (mod 9663676416), clock 30, endpoint 44883119 + 387420489 z. -/
def route214 : Chain :=
  ⟨⟨1119548242, 9663676416⟩, 30, [], 30⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1119548242 9663676416 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 971842 (mod 8388608): B = 1119562066 (mod 9663676416), clock 30, endpoint 134651018 + 1162261467 z. -/
def route215 : Chain :=
  ⟨⟨1119562066, 9663676416⟩, 30, [], 30⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1119562066 9663676416 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 972053 (mod 8388608): B = 1119805138 (mod 9663676416), clock 30, endpoint 14964473 + 129140163 z. -/
def route216 : Chain :=
  ⟨⟨1119805138, 9663676416⟩, 30, [], 30⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1119805138 9663676416 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 972152 (mod 8388608): B = 1119919186 (mod 9663676416), clock 30, endpoint 4988666 + 43046721 z. -/
def route217 : Chain :=
  ⟨⟨1119919186, 9663676416⟩, 30, [], 30⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1119919186 9663676416 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 972278 (mod 8388608): B = 1120064338 (mod 9663676416), clock 30, endpoint 134711426 + 1162261467 z. -/
def route218 : Chain :=
  ⟨⟨1120064338, 9663676416⟩, 30, [], 30⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1120064338 9663676416 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 972422 (mod 8388608): B = 1120230226 (mod 9663676416), clock 30, endpoint 4990052 + 43046721 z. -/
def route219 : Chain :=
  ⟨⟨1120230226, 9663676416⟩, 30, [], 30⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1120230226 9663676416 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 973438 (mod 8388608): B = 1121400658 (mod 9663676416), clock 30, endpoint 134872148 + 1162261467 z. -/
def route220 : Chain :=
  ⟨⟨1121400658, 9663676416⟩, 30, [], 30⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1121400658 9663676416 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 973662 (mod 8388608): B = 1121658706 (mod 9663676416), clock 30, endpoint 44967728 + 387420489 z. -/
def route221 : Chain :=
  ⟨⟨1121658706, 9663676416⟩, 30, [], 30⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1121658706 9663676416 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 973674 (mod 8388608): B = 1121672530 (mod 9663676416), clock 30, endpoint 134904845 + 1162261467 z. -/
def route222 : Chain :=
  ⟨⟨1121672530, 9663676416⟩, 30, [], 30⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1121672530 9663676416 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 973831 (mod 8388608): B = 1121853394 (mod 9663676416), clock 30, endpoint 134926598 + 1162261467 z. -/
def route223 : Chain :=
  ⟨⟨1121853394, 9663676416⟩, 30, [], 30⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1121853394 9663676416 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 974103 (mod 8388608): B = 1122166738 (mod 9663676416), clock 30, endpoint 44988095 + 387420489 z. -/
def route224 : Chain :=
  ⟨⟨1122166738, 9663676416⟩, 30, [], 30⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1122166738 9663676416 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 974728 (mod 8388608): B = 1122886738 (mod 9663676416), clock 30, endpoint 135050879 + 1162261467 z. -/
def route225 : Chain :=
  ⟨⟨1122886738, 9663676416⟩, 30, [], 30⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1122886738 9663676416 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 974768 (mod 8388608): B = 1122932818 (mod 9663676416), clock 30, endpoint 135056423 + 1162261467 z. -/
def route226 : Chain :=
  ⟨⟨1122932818, 9663676416⟩, 30, [], 30⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1122932818 9663676416 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 975054 (mod 8388608): B = 1123262290 (mod 9663676416), clock 30, endpoint 135096047 + 1162261467 z. -/
def route227 : Chain :=
  ⟨⟨1123262290, 9663676416⟩, 30, [], 30⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1123262290 9663676416 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 976478 (mod 8388608): B = 1124902738 (mod 9663676416), clock 30, endpoint 135293348 + 1162261467 z. -/
def route228 : Chain :=
  ⟨⟨1124902738, 9663676416⟩, 30, [], 30⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1124902738 9663676416 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 976606 (mod 8388608): B = 1125050194 (mod 9663676416), clock 30, endpoint 15034565 + 129140163 z. -/
def route229 : Chain :=
  ⟨⟨1125050194, 9663676416⟩, 30, [], 30⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1125050194 9663676416 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 977005 (mod 8388608): B = 1125509842 (mod 9663676416), clock 30, endpoint 45122123 + 387420489 z. -/
def route230 : Chain :=
  ⟨⟨1125509842, 9663676416⟩, 30, [], 30⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1125509842 9663676416 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 977062 (mod 8388608): B = 1125575506 (mod 9663676416), clock 30, endpoint 15041585 + 129140163 z. -/
def route231 : Chain :=
  ⟨⟨1125575506, 9663676416⟩, 30, [], 30⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1125575506 9663676416 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 977839 (mod 8388608): B = 1126470610 (mod 9663676416), clock 30, endpoint 1219337246 + 10460353203 z. -/
def route232 : Chain :=
  ⟨⟨1126470610, 9663676416⟩, 30, [], 30⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1126470610 9663676416 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 978012 (mod 8388608): B = 1126669906 (mod 9663676416), clock 30, endpoint 15056210 + 129140163 z. -/
def route233 : Chain :=
  ⟨⟨1126669906, 9663676416⟩, 30, [], 30⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1126669906 9663676416 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 978033 (mod 8388608): B = 1126694098 (mod 9663676416), clock 30, endpoint 406526384 + 3486784401 z. -/
def route234 : Chain :=
  ⟨⟨1126694098, 9663676416⟩, 30, [], 30⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1126694098 9663676416 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 978777 (mod 8388608): B = 1127551186 (mod 9663676416), clock 30, endpoint 45203960 + 387420489 z. -/
def route235 : Chain :=
  ⟨⟨1127551186, 9663676416⟩, 30, [], 30⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1127551186 9663676416 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 979038 (mod 8388608): B = 1127851858 (mod 9663676416), clock 30, endpoint 15072005 + 129140163 z. -/
def route236 : Chain :=
  ⟨⟨1127851858, 9663676416⟩, 30, [], 30⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1127851858 9663676416 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 979173 (mod 8388608): B = 1128007378 (mod 9663676416), clock 30, endpoint 407000234 + 3486784401 z. -/
def route237 : Chain :=
  ⟨⟨1128007378, 9663676416⟩, 30, [], 30⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1128007378 9663676416 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 979347 (mod 8388608): B = 1128207826 (mod 9663676416), clock 30, endpoint 45230285 + 387420489 z. -/
def route238 : Chain :=
  ⟨⟨1128207826, 9663676416⟩, 30, [], 30⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1128207826 9663676416 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 979380 (mod 8388608): B = 1128245842 (mod 9663676416), clock 30, endpoint 15077270 + 129140163 z. -/
def route239 : Chain :=
  ⟨⟨1128245842, 9663676416⟩, 30, [], 30⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1128245842 9663676416 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 979545 (mod 8388608): B = 1128435922 (mod 9663676416), clock 30, endpoint 45239429 + 387420489 z. -/
def route240 : Chain :=
  ⟨⟨1128435922, 9663676416⟩, 30, [], 30⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1128435922 9663676416 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 979572 (mod 8388608): B = 1128467026 (mod 9663676416), clock 30, endpoint 135722027 + 1162261467 z. -/
def route241 : Chain :=
  ⟨⟨1128467026, 9663676416⟩, 30, [], 30⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1128467026 9663676416 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 979783 (mod 8388608): B = 1128710098 (mod 9663676416), clock 30, endpoint 5027825 + 43046721 z. -/
def route242 : Chain :=
  ⟨⟨1128710098, 9663676416⟩, 30, [], 30⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1128710098 9663676416 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 979803 (mod 8388608): B = 1128733138 (mod 9663676416), clock 30, endpoint 45251345 + 387420489 z. -/
def route243 : Chain :=
  ⟨⟨1128733138, 9663676416⟩, 30, [], 30⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1128733138 9663676416 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 979967 (mod 8388608): B = 1128922066 (mod 9663676416), clock 30, endpoint 135776756 + 1162261467 z. -/
def route244 : Chain :=
  ⟨⟨1128922066, 9663676416⟩, 30, [], 30⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1128922066 9663676416 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 980115 (mod 8388608): B = 1129092562 (mod 9663676416), clock 30, endpoint 45265754 + 387420489 z. -/
def route245 : Chain :=
  ⟨⟨1129092562, 9663676416⟩, 30, [], 30⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1129092562 9663676416 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 980451 (mod 8388608): B = 1129479634 (mod 9663676416), clock 30, endpoint 5031254 + 43046721 z. -/
def route246 : Chain :=
  ⟨⟨1129479634, 9663676416⟩, 30, [], 30⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1129479634 9663676416 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 980603 (mod 8388608): B = 1129654738 (mod 9663676416), clock 30, endpoint 15096098 + 129140163 z. -/
def route247 : Chain :=
  ⟨⟨1129654738, 9663676416⟩, 30, [], 30⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1129654738 9663676416 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 980613 (mod 8388608): B = 1129666258 (mod 9663676416), clock 30, endpoint 135866261 + 1162261467 z. -/
def route248 : Chain :=
  ⟨⟨1129666258, 9663676416⟩, 30, [], 30⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1129666258 9663676416 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 980792 (mod 8388608): B = 1129872466 (mod 9663676416), clock 30, endpoint 407673182 + 3486784401 z. -/
def route249 : Chain :=
  ⟨⟨1129872466, 9663676416⟩, 30, [], 30⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1129872466 9663676416 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 981125 (mod 8388608): B = 1130256082 (mod 9663676416), clock 30, endpoint 135937199 + 1162261467 z. -/
def route250 : Chain :=
  ⟨⟨1130256082, 9663676416⟩, 30, [], 30⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1130256082 9663676416 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 981240 (mod 8388608): B = 1130388562 (mod 9663676416), clock 30, endpoint 45317711 + 387420489 z. -/
def route251 : Chain :=
  ⟨⟨1130388562, 9663676416⟩, 30, [], 30⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1130388562 9663676416 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 981386 (mod 8388608): B = 1130556754 (mod 9663676416), clock 30, endpoint 135973361 + 1162261467 z. -/
def route252 : Chain :=
  ⟨⟨1130556754, 9663676416⟩, 30, [], 30⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1130556754 9663676416 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 981506 (mod 8388608): B = 1130694994 (mod 9663676416), clock 30, endpoint 45329996 + 387420489 z. -/
def route253 : Chain :=
  ⟨⟨1130694994, 9663676416⟩, 30, [], 30⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1130694994 9663676416 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 981624 (mod 8388608): B = 1130830930 (mod 9663676416), clock 30, endpoint 136006337 + 1162261467 z. -/
def route254 : Chain :=
  ⟨⟨1130830930, 9663676416⟩, 30, [], 30⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1130830930 9663676416 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 981733 (mod 8388608): B = 1130956498 (mod 9663676416), clock 30, endpoint 136021439 + 1162261467 z. -/
def route255 : Chain :=
  ⟨⟨1130956498, 9663676416⟩, 30, [], 30⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1130956498 9663676416 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 981805 (mod 8388608): B = 1131039442 (mod 9663676416), clock 30, endpoint 15114602 + 129140163 z. -/
def route256 : Chain :=
  ⟨⟨1131039442, 9663676416⟩, 30, [], 30⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1131039442 9663676416 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 981815 (mod 8388608): B = 1131050962 (mod 9663676416), clock 30, endpoint 45344267 + 387420489 z. -/
def route257 : Chain :=
  ⟨⟨1131050962, 9663676416⟩, 30, [], 30⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1131050962 9663676416 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 982070 (mod 8388608): B = 1131344722 (mod 9663676416), clock 30, endpoint 136068131 + 1162261467 z. -/
def route258 : Chain :=
  ⟨⟨1131344722, 9663676416⟩, 30, [], 30⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1131344722 9663676416 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 982319 (mod 8388608): B = 1131631570 (mod 9663676416), clock 30, endpoint 45367544 + 387420489 z. -/
def route259 : Chain :=
  ⟨⟨1131631570, 9663676416⟩, 30, [], 30⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1131631570 9663676416 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 982418 (mod 8388608): B = 1131745618 (mod 9663676416), clock 30, endpoint 45372116 + 387420489 z. -/
def route260 : Chain :=
  ⟨⟨1131745618, 9663676416⟩, 30, [], 30⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1131745618 9663676416 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 982655 (mod 8388608): B = 1132018642 (mod 9663676416), clock 30, endpoint 15127688 + 129140163 z. -/
def route261 : Chain :=
  ⟨⟨1132018642, 9663676416⟩, 30, [], 30⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1132018642 9663676416 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 982855 (mod 8388608): B = 1132249042 (mod 9663676416), clock 30, endpoint 136176896 + 1162261467 z. -/
def route262 : Chain :=
  ⟨⟨1132249042, 9663676416⟩, 30, [], 30⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1132249042 9663676416 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 983167 (mod 8388608): B = 1132608466 (mod 9663676416), clock 30, endpoint 136220123 + 1162261467 z. -/
def route263 : Chain :=
  ⟨⟨1132608466, 9663676416⟩, 30, [], 30⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1132608466 9663676416 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 983347 (mod 8388608): B = 1132815826 (mod 9663676416), clock 30, endpoint 136245062 + 1162261467 z. -/
def route264 : Chain :=
  ⟨⟨1132815826, 9663676416⟩, 30, [], 30⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1132815826 9663676416 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 983703 (mod 8388608): B = 1133225938 (mod 9663676416), clock 30, endpoint 3679948442 + 31381059609 z. -/
def route265 : Chain :=
  ⟨⟨1133225938, 9663676416⟩, 30, [], 30⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1133225938 9663676416 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 983819 (mod 8388608): B = 1133359570 (mod 9663676416), clock 30, endpoint 15145607 + 129140163 z. -/
def route266 : Chain :=
  ⟨⟨1133359570, 9663676416⟩, 30, [], 30⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1133359570 9663676416 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 984955 (mod 8388608): B = 1134668242 (mod 9663676416), clock 30, endpoint 5054366 + 43046721 z. -/
def route267 : Chain :=
  ⟨⟨1134668242, 9663676416⟩, 30, [], 30⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1134668242 9663676416 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 985154 (mod 8388608): B = 1134897490 (mod 9663676416), clock 30, endpoint 45498476 + 387420489 z. -/
def route268 : Chain :=
  ⟨⟨1134897490, 9663676416⟩, 30, [], 30⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1134897490 9663676416 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 985476 (mod 8388608): B = 1135268434 (mod 9663676416), clock 30, endpoint 5057039 + 43046721 z. -/
def route269 : Chain :=
  ⟨⟨1135268434, 9663676416⟩, 30, [], 30⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1135268434 9663676416 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 986030 (mod 8388608): B = 1135906642 (mod 9663676416), clock 30, endpoint 136616798 + 1162261467 z. -/
def route270 : Chain :=
  ⟨⟨1135906642, 9663676416⟩, 30, [], 30⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1135906642 9663676416 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 986111 (mod 8388608): B = 1135999954 (mod 9663676416), clock 30, endpoint 45542675 + 387420489 z. -/
def route271 : Chain :=
  ⟨⟨1135999954, 9663676416⟩, 30, [], 30⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1135999954 9663676416 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 986118 (mod 8388608): B = 1136008018 (mod 9663676416), clock 30, endpoint 45542999 + 387420489 z. -/
def route272 : Chain :=
  ⟨⟨1136008018, 9663676416⟩, 30, [], 30⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1136008018 9663676416 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 986470 (mod 8388608): B = 1136413522 (mod 9663676416), clock 30, endpoint 136677761 + 1162261467 z. -/
def route273 : Chain :=
  ⟨⟨1136413522, 9663676416⟩, 30, [], 30⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1136413522 9663676416 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 986502 (mod 8388608): B = 1136450386 (mod 9663676416), clock 30, endpoint 5062304 + 43046721 z. -/
def route274 : Chain :=
  ⟨⟨1136450386, 9663676416⟩, 30, [], 30⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1136450386 9663676416 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 986610 (mod 8388608): B = 1136574802 (mod 9663676416), clock 30, endpoint 136697159 + 1162261467 z. -/
def route275 : Chain :=
  ⟨⟨1136574802, 9663676416⟩, 30, [], 30⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1136574802 9663676416 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 986750 (mod 8388608): B = 1136736082 (mod 9663676416), clock 30, endpoint 45572186 + 387420489 z. -/
def route276 : Chain :=
  ⟨⟨1136736082, 9663676416⟩, 30, [], 30⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1136736082 9663676416 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 986864 (mod 8388608): B = 1136867410 (mod 9663676416), clock 30, endpoint 45577451 + 387420489 z. -/
def route277 : Chain :=
  ⟨⟨1136867410, 9663676416⟩, 30, [], 30⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1136867410 9663676416 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 987062 (mod 8388608): B = 1137095506 (mod 9663676416), clock 30, endpoint 45586595 + 387420489 z. -/
def route278 : Chain :=
  ⟨⟨1137095506, 9663676416⟩, 30, [], 30⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1137095506 9663676416 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 987155 (mod 8388608): B = 1137202642 (mod 9663676416), clock 30, endpoint 1230954023 + 10460353203 z. -/
def route279 : Chain :=
  ⟨⟨1137202642, 9663676416⟩, 30, [], 30⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1137202642 9663676416 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 987415 (mod 8388608): B = 1137502162 (mod 9663676416), clock 30, endpoint 136808696 + 1162261467 z. -/
def route280 : Chain :=
  ⟨⟨1137502162, 9663676416⟩, 30, [], 30⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1137502162 9663676416 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 987479 (mod 8388608): B = 1137575890 (mod 9663676416), clock 30, endpoint 45605855 + 387420489 z. -/
def route281 : Chain :=
  ⟨⟨1137575890, 9663676416⟩, 30, [], 30⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1137575890 9663676416 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 987583 (mod 8388608): B = 1137695698 (mod 9663676416), clock 30, endpoint 136831970 + 1162261467 z. -/
def route282 : Chain :=
  ⟨⟨1137695698, 9663676416⟩, 30, [], 30⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1137695698 9663676416 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 987695 (mod 8388608): B = 1137824722 (mod 9663676416), clock 30, endpoint 15205277 + 129140163 z. -/
def route283 : Chain :=
  ⟨⟨1137824722, 9663676416⟩, 30, [], 30⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1137824722 9663676416 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 988420 (mod 8388608): B = 1138659922 (mod 9663676416), clock 30, endpoint 45649313 + 387420489 z. -/
def route284 : Chain :=
  ⟨⟨1138659922, 9663676416⟩, 30, [], 30⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1138659922 9663676416 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 989167 (mod 8388608): B = 1139520466 (mod 9663676416), clock 30, endpoint 15227939 + 129140163 z. -/
def route285 : Chain :=
  ⟨⟨1139520466, 9663676416⟩, 30, [], 30⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1139520466 9663676416 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 990033 (mod 8388608): B = 1140518098 (mod 9663676416), clock 30, endpoint 137171423 + 1162261467 z. -/
def route286 : Chain :=
  ⟨⟨1140518098, 9663676416⟩, 30, [], 30⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1140518098 9663676416 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 990196 (mod 8388608): B = 1140705874 (mod 9663676416), clock 30, endpoint 15243779 + 129140163 z. -/
def route287 : Chain :=
  ⟨⟨1140705874, 9663676416⟩, 30, [], 30⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1140705874 9663676416 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 990712 (mod 8388608): B = 1141300306 (mod 9663676416), clock 30, endpoint 137265500 + 1162261467 z. -/
def route288 : Chain :=
  ⟨⟨1141300306, 9663676416⟩, 30, [], 30⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1141300306 9663676416 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 991358 (mod 8388608): B = 1142044498 (mod 9663676416), clock 30, endpoint 137355005 + 1162261467 z. -/
def route289 : Chain :=
  ⟨⟨1142044498, 9663676416⟩, 30, [], 30⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1142044498 9663676416 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 991638 (mod 8388608): B = 1142367058 (mod 9663676416), clock 30, endpoint 412181399 + 3486784401 z. -/
def route290 : Chain :=
  ⟨⟨1142367058, 9663676416⟩, 30, [], 30⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1142367058 9663676416 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 991678 (mod 8388608): B = 1142413138 (mod 9663676416), clock 30, endpoint 15266594 + 129140163 z. -/
def route291 : Chain :=
  ⟨⟨1142413138, 9663676416⟩, 30, [], 30⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1142413138 9663676416 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 992309 (mod 8388608): B = 1143140050 (mod 9663676416), clock 30, endpoint 5092103 + 43046721 z. -/
def route292 : Chain :=
  ⟨⟨1143140050, 9663676416⟩, 30, [], 30⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1143140050 9663676416 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 992483 (mod 8388608): B = 1143340498 (mod 9663676416), clock 30, endpoint 15278987 + 129140163 z. -/
def route293 : Chain :=
  ⟨⟨1143340498, 9663676416⟩, 30, [], 30⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1143340498 9663676416 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 992678 (mod 8388608): B = 1143565138 (mod 9663676416), clock 30, endpoint 137537894 + 1162261467 z. -/
def route294 : Chain :=
  ⟨⟨1143565138, 9663676416⟩, 30, [], 30⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1143565138 9663676416 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 992698 (mod 8388608): B = 1143588178 (mod 9663676416), clock 30, endpoint 412621994 + 3486784401 z. -/
def route295 : Chain :=
  ⟨⟨1143588178, 9663676416⟩, 30, [], 30⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1143588178 9663676416 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 992882 (mod 8388608): B = 1143800146 (mod 9663676416), clock 30, endpoint 412698476 + 3486784401 z. -/
def route296 : Chain :=
  ⟨⟨1143800146, 9663676416⟩, 30, [], 30⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1143800146 9663676416 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 992891 (mod 8388608): B = 1143810514 (mod 9663676416), clock 30, endpoint 45855803 + 387420489 z. -/
def route297 : Chain :=
  ⟨⟨1143810514, 9663676416⟩, 30, [], 30⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1143810514 9663676416 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 993272 (mod 8388608): B = 1144249426 (mod 9663676416), clock 30, endpoint 412860584 + 3486784401 z. -/
def route298 : Chain :=
  ⟨⟨1144249426, 9663676416⟩, 30, [], 30⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1144249426 9663676416 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 994161 (mod 8388608): B = 1145273554 (mod 9663676416), clock 30, endpoint 45914456 + 387420489 z. -/
def route299 : Chain :=
  ⟨⟨1145273554, 9663676416⟩, 30, [], 30⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1145273554 9663676416 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 994457 (mod 8388608): B = 1145614546 (mod 9663676416), clock 30, endpoint 45928127 + 387420489 z. -/
def route300 : Chain :=
  ⟨⟨1145614546, 9663676416⟩, 30, [], 30⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1145614546 9663676416 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 994595 (mod 8388608): B = 1145773522 (mod 9663676416), clock 30, endpoint 137803499 + 1162261467 z. -/
def route301 : Chain :=
  ⟨⟨1145773522, 9663676416⟩, 30, [], 30⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1145773522 9663676416 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 994818 (mod 8388608): B = 1146030418 (mod 9663676416), clock 30, endpoint 137834399 + 1162261467 z. -/
def route302 : Chain :=
  ⟨⟨1146030418, 9663676416⟩, 30, [], 30⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1146030418 9663676416 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 994883 (mod 8388608): B = 1146105298 (mod 9663676416), clock 30, endpoint 45947801 + 387420489 z. -/
def route303 : Chain :=
  ⟨⟨1146105298, 9663676416⟩, 30, [], 30⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1146105298 9663676416 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 994963 (mod 8388608): B = 1146197458 (mod 9663676416), clock 30, endpoint 137854487 + 1162261467 z. -/
def route304 : Chain :=
  ⟨⟨1146197458, 9663676416⟩, 30, [], 30⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1146197458 9663676416 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 995138 (mod 8388608): B = 1146399058 (mod 9663676416), clock 30, endpoint 137878733 + 1162261467 z. -/
def route305 : Chain :=
  ⟨⟨1146399058, 9663676416⟩, 30, [], 30⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1146399058 9663676416 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 995263 (mod 8388608): B = 1146543058 (mod 9663676416), clock 30, endpoint 45965351 + 387420489 z. -/
def route306 : Chain :=
  ⟨⟨1146543058, 9663676416⟩, 30, [], 30⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1146543058 9663676416 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 995305 (mod 8388608): B = 1146591442 (mod 9663676416), clock 30, endpoint 137901872 + 1162261467 z. -/
def route307 : Chain :=
  ⟨⟨1146591442, 9663676416⟩, 30, [], 30⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1146591442 9663676416 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 995749 (mod 8388608): B = 1147102930 (mod 9663676416), clock 30, endpoint 45987797 + 387420489 z. -/
def route308 : Chain :=
  ⟨⟨1147102930, 9663676416⟩, 30, [], 30⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1147102930 9663676416 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 995875 (mod 8388608): B = 1147248082 (mod 9663676416), clock 30, endpoint 137980847 + 1162261467 z. -/
def route309 : Chain :=
  ⟨⟨1147248082, 9663676416⟩, 30, [], 30⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1147248082 9663676416 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 996103 (mod 8388608): B = 1147510738 (mod 9663676416), clock 30, endpoint 138012437 + 1162261467 z. -/
def route310 : Chain :=
  ⟨⟨1147510738, 9663676416⟩, 30, [], 30⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1147510738 9663676416 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 996206 (mod 8388608): B = 1147629394 (mod 9663676416), clock 30, endpoint 414080120 + 3486784401 z. -/
def route311 : Chain :=
  ⟨⟨1147629394, 9663676416⟩, 30, [], 30⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1147629394 9663676416 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 996215 (mod 8388608): B = 1147639762 (mod 9663676416), clock 30, endpoint 15336440 + 129140163 z. -/
def route312 : Chain :=
  ⟨⟨1147639762, 9663676416⟩, 30, [], 30⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1147639762 9663676416 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 996403 (mod 8388608): B = 1147856338 (mod 9663676416), clock 30, endpoint 46018001 + 387420489 z. -/
def route313 : Chain :=
  ⟨⟨1147856338, 9663676416⟩, 30, [], 30⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1147856338 9663676416 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 996479 (mod 8388608): B = 1147943890 (mod 9663676416), clock 30, endpoint 46021511 + 387420489 z. -/
def route314 : Chain :=
  ⟨⟨1147943890, 9663676416⟩, 30, [], 30⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1147943890 9663676416 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 996502 (mod 8388608): B = 1147970386 (mod 9663676416), clock 30, endpoint 46022573 + 387420489 z. -/
def route315 : Chain :=
  ⟨⟨1147970386, 9663676416⟩, 30, [], 30⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1147970386 9663676416 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 996549 (mod 8388608): B = 1148024530 (mod 9663676416), clock 30, endpoint 15341582 + 129140163 z. -/
def route316 : Chain :=
  ⟨⟨1148024530, 9663676416⟩, 30, [], 30⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1148024530 9663676416 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 996787 (mod 8388608): B = 1148298706 (mod 9663676416), clock 30, endpoint 138107207 + 1162261467 z. -/
def route317 : Chain :=
  ⟨⟨1148298706, 9663676416⟩, 30, [], 30⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1148298706 9663676416 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 997015 (mod 8388608): B = 1148561362 (mod 9663676416), clock 30, endpoint 138138797 + 1162261467 z. -/
def route318 : Chain :=
  ⟨⟨1148561362, 9663676416⟩, 30, [], 30⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1148561362 9663676416 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 997414 (mod 8388608): B = 1149021010 (mod 9663676416), clock 30, endpoint 46064693 + 387420489 z. -/
def route319 : Chain :=
  ⟨⟨1149021010, 9663676416⟩, 30, [], 30⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1149021010 9663676416 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 997933 (mod 8388608): B = 1149618898 (mod 9663676416), clock 30, endpoint 5120963 + 43046721 z. -/
def route320 : Chain :=
  ⟨⟨1149618898, 9663676416⟩, 30, [], 30⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1149618898 9663676416 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 998147 (mod 8388608): B = 1149865426 (mod 9663676416), clock 30, endpoint 138295637 + 1162261467 z. -/
def route321 : Chain :=
  ⟨⟨1149865426, 9663676416⟩, 30, [], 30⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1149865426 9663676416 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 998794 (mod 8388608): B = 1150610770 (mod 9663676416), clock 30, endpoint 1245467522 + 10460353203 z. -/
def route322 : Chain :=
  ⟨⟨1150610770, 9663676416⟩, 30, [], 30⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1150610770 9663676416 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 999007 (mod 8388608): B = 1150856146 (mod 9663676416), clock 30, endpoint 415244375 + 3486784401 z. -/
def route323 : Chain :=
  ⟨⟨1150856146, 9663676416⟩, 30, [], 30⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1150856146 9663676416 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 999253 (mod 8388608): B = 1151139538 (mod 9663676416), clock 30, endpoint 46149626 + 387420489 z. -/
def route324 : Chain :=
  ⟨⟨1151139538, 9663676416⟩, 30, [], 30⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1151139538 9663676416 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 999271 (mod 8388608): B = 1151160274 (mod 9663676416), clock 30, endpoint 15383486 + 129140163 z. -/
def route325 : Chain :=
  ⟨⟨1151160274, 9663676416⟩, 30, [], 30⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1151160274 9663676416 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 999467 (mod 8388608): B = 1151386066 (mod 9663676416), clock 30, endpoint 138478526 + 1162261467 z. -/
def route326 : Chain :=
  ⟨⟨1151386066, 9663676416⟩, 30, [], 30⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1151386066 9663676416 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 999731 (mod 8388608): B = 1151690194 (mod 9663676416), clock 30, endpoint 415545311 + 3486784401 z. -/
def route327 : Chain :=
  ⟨⟨1151690194, 9663676416⟩, 30, [], 30⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1151690194 9663676416 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 999955 (mod 8388608): B = 1151948242 (mod 9663676416), clock 30, endpoint 15394016 + 129140163 z. -/
def route328 : Chain :=
  ⟨⟨1151948242, 9663676416⟩, 30, [], 30⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1151948242 9663676416 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 1000054 (mod 8388608): B = 1152062290 (mod 9663676416), clock 30, endpoint 5131847 + 43046721 z. -/
def route329 : Chain :=
  ⟨⟨1152062290, 9663676416⟩, 30, [], 30⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1152062290 9663676416 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 1000062 (mod 8388608): B = 1152071506 (mod 9663676416), clock 30, endpoint 415682894 + 3486784401 z. -/
def route330 : Chain :=
  ⟨⟨1152071506, 9663676416⟩, 30, [], 30⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1152071506 9663676416 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 1000449 (mod 8388608): B = 1152517330 (mod 9663676416), clock 30, endpoint 15401621 + 129140163 z. -/
def route331 : Chain :=
  ⟨⟨1152517330, 9663676416⟩, 30, [], 30⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1152517330 9663676416 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 1000582 (mod 8388608): B = 1152670546 (mod 9663676416), clock 30, endpoint 46211006 + 387420489 z. -/
def route332 : Chain :=
  ⟨⟨1152670546, 9663676416⟩, 30, [], 30⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1152670546 9663676416 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 1001352 (mod 8388608): B = 1153557586 (mod 9663676416), clock 30, endpoint 138739697 + 1162261467 z. -/
def route333 : Chain :=
  ⟨⟨1153557586, 9663676416⟩, 30, [], 30⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1153557586 9663676416 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 1001701 (mod 8388608): B = 1153959634 (mod 9663676416), clock 30, endpoint 416364158 + 3486784401 z. -/
def route334 : Chain :=
  ⟨⟨1153959634, 9663676416⟩, 30, [], 30⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1153959634 9663676416 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 1001741 (mod 8388608): B = 1154005714 (mod 9663676416), clock 30, endpoint 15421511 + 129140163 z. -/
def route335 : Chain :=
  ⟨⟨1154005714, 9663676416⟩, 30, [], 30⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1154005714 9663676416 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 1001874 (mod 8388608): B = 1154158930 (mod 9663676416), clock 30, endpoint 1249308191 + 10460353203 z. -/
def route336 : Chain :=
  ⟨⟨1154158930, 9663676416⟩, 30, [], 30⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1154158930 9663676416 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 1002256 (mod 8388608): B = 1154598994 (mod 9663676416), clock 30, endpoint 416594846 + 3486784401 z. -/
def route337 : Chain :=
  ⟨⟨1154598994, 9663676416⟩, 30, [], 30⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1154598994 9663676416 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 1002442 (mod 8388608): B = 1154813266 (mod 9663676416), clock 30, endpoint 138890720 + 1162261467 z. -/
def route338 : Chain :=
  ⟨⟨1154813266, 9663676416⟩, 30, [], 30⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1154813266 9663676416 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 1002544 (mod 8388608): B = 1154930770 (mod 9663676416), clock 30, endpoint 46301618 + 387420489 z. -/
def route339 : Chain :=
  ⟨⟨1154930770, 9663676416⟩, 30, [], 30⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1154930770 9663676416 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 1002767 (mod 8388608): B = 1155187666 (mod 9663676416), clock 30, endpoint 15437306 + 129140163 z. -/
def route340 : Chain :=
  ⟨⟨1155187666, 9663676416⟩, 30, [], 30⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1155187666 9663676416 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 1002894 (mod 8388608): B = 1155333970 (mod 9663676416), clock 30, endpoint 46317782 + 387420489 z. -/
def route341 : Chain :=
  ⟨⟨1155333970, 9663676416⟩, 30, [], 30⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1155333970 9663676416 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 1003311 (mod 8388608): B = 1155814354 (mod 9663676416), clock 30, endpoint 46337042 + 387420489 z. -/
def route342 : Chain :=
  ⟨⟨1155814354, 9663676416⟩, 30, [], 30⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1155814354 9663676416 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 1003506 (mod 8388608): B = 1156038994 (mod 9663676416), clock 30, endpoint 139038140 + 1162261467 z. -/
def route343 : Chain :=
  ⟨⟨1156038994, 9663676416⟩, 30, [], 30⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1156038994 9663676416 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 1003620 (mod 8388608): B = 1156170322 (mod 9663676416), clock 30, endpoint 139053935 + 1162261467 z. -/
def route344 : Chain :=
  ⟨⟨1156170322, 9663676416⟩, 30, [], 30⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1156170322 9663676416 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 1003950 (mod 8388608): B = 1156550482 (mod 9663676416), clock 30, endpoint 46366553 + 387420489 z. -/
def route345 : Chain :=
  ⟨⟨1156550482, 9663676416⟩, 30, [], 30⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1156550482 9663676416 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 1003958 (mod 8388608): B = 1156559698 (mod 9663676416), clock 30, endpoint 46366922 + 387420489 z. -/
def route346 : Chain :=
  ⟨⟨1156559698, 9663676416⟩, 30, [], 30⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1156559698 9663676416 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 1004711 (mod 8388608): B = 1157427154 (mod 9663676416), clock 30, endpoint 417615284 + 3486784401 z. -/
def route347 : Chain :=
  ⟨⟨1157427154, 9663676416⟩, 30, [], 30⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1157427154 9663676416 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 1004863 (mod 8388608): B = 1157602258 (mod 9663676416), clock 30, endpoint 417678464 + 3486784401 z. -/
def route348 : Chain :=
  ⟨⟨1157602258, 9663676416⟩, 30, [], 30⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1157602258 9663676416 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 1004931 (mod 8388608): B = 1157680594 (mod 9663676416), clock 30, endpoint 46411859 + 387420489 z. -/
def route349 : Chain :=
  ⟨⟨1157680594, 9663676416⟩, 30, [], 30⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1157680594 9663676416 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 1005662 (mod 8388608): B = 1158522706 (mod 9663676416), clock 30, endpoint 15481874 + 129140163 z. -/
def route350 : Chain :=
  ⟨⟨1158522706, 9663676416⟩, 30, [], 30⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1158522706 9663676416 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 1005862 (mod 8388608): B = 1158753106 (mod 9663676416), clock 30, endpoint 139364570 + 1162261467 z. -/
def route351 : Chain :=
  ⟨⟨1158753106, 9663676416⟩, 30, [], 30⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1158753106 9663676416 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 1006028 (mod 8388608): B = 1158944338 (mod 9663676416), clock 30, endpoint 15487508 + 129140163 z. -/
def route352 : Chain :=
  ⟨⟨1158944338, 9663676416⟩, 30, [], 30⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1158944338 9663676416 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 1006387 (mod 8388608): B = 1159357906 (mod 9663676416), clock 30, endpoint 1254935774 + 10460353203 z. -/
def route353 : Chain :=
  ⟨⟨1159357906, 9663676416⟩, 30, [], 30⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1159357906 9663676416 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 1006402 (mod 8388608): B = 1159375186 (mod 9663676416), clock 30, endpoint 139439387 + 1162261467 z. -/
def route354 : Chain :=
  ⟨⟨1159375186, 9663676416⟩, 30, [], 30⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1159375186 9663676416 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 1007344 (mod 8388608): B = 1160460370 (mod 9663676416), clock 30, endpoint 139569905 + 1162261467 z. -/
def route355 : Chain :=
  ⟨⟨1160460370, 9663676416⟩, 30, [], 30⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1160460370 9663676416 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 1007966 (mod 8388608): B = 1161176914 (mod 9663676416), clock 30, endpoint 15517343 + 129140163 z. -/
def route356 : Chain :=
  ⟨⟨1161176914, 9663676416⟩, 30, [], 30⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1161176914 9663676416 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 1007978 (mod 8388608): B = 1161190738 (mod 9663676416), clock 30, endpoint 139657745 + 1162261467 z. -/
def route357 : Chain :=
  ⟨⟨1161190738, 9663676416⟩, 30, [], 30⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1161190738 9663676416 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 1009028 (mod 8388608): B = 1162400338 (mod 9663676416), clock 30, endpoint 419409677 + 3486784401 z. -/
def route358 : Chain :=
  ⟨⟨1162400338, 9663676416⟩, 30, [], 30⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1162400338 9663676416 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 1009985 (mod 8388608): B = 1163502802 (mod 9663676416), clock 30, endpoint 46645274 + 387420489 z. -/
def route359 : Chain :=
  ⟨⟨1163502802, 9663676416⟩, 30, [], 30⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1163502802 9663676416 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 1010093 (mod 8388608): B = 1163627218 (mod 9663676416), clock 30, endpoint 5183363 + 43046721 z. -/
def route360 : Chain :=
  ⟨⟨1163627218, 9663676416⟩, 30, [], 30⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1163627218 9663676416 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 1010161 (mod 8388608): B = 1163705554 (mod 9663676416), clock 30, endpoint 139960205 + 1162261467 z. -/
def route361 : Chain :=
  ⟨⟨1163705554, 9663676416⟩, 30, [], 30⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1163705554 9663676416 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 1010291 (mod 8388608): B = 1163855314 (mod 9663676416), clock 30, endpoint 139978217 + 1162261467 z. -/
def route362 : Chain :=
  ⟨⟨1163855314, 9663676416⟩, 30, [], 30⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1163855314 9663676416 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 1010327 (mod 8388608): B = 1163896786 (mod 9663676416), clock 30, endpoint 46661069 + 387420489 z. -/
def route363 : Chain :=
  ⟨⟨1163896786, 9663676416⟩, 30, [], 30⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1163896786 9663676416 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 1010441 (mod 8388608): B = 1164028114 (mod 9663676416), clock 30, endpoint 46666334 + 387420489 z. -/
def route364 : Chain :=
  ⟨⟨1164028114, 9663676416⟩, 30, [], 30⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1164028114 9663676416 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 1010930 (mod 8388608): B = 1164591442 (mod 9663676416), clock 30, endpoint 15562973 + 129140163 z. -/
def route365 : Chain :=
  ⟨⟨1164591442, 9663676416⟩, 30, [], 30⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1164591442 9663676416 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 1011239 (mod 8388608): B = 1164947410 (mod 9663676416), clock 30, endpoint 46703189 + 387420489 z. -/
def route366 : Chain :=
  ⟨⟨1164947410, 9663676416⟩, 30, [], 30⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1164947410 9663676416 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 1011397 (mod 8388608): B = 1165129426 (mod 9663676416), clock 30, endpoint 15570164 + 129140163 z. -/
def route367 : Chain :=
  ⟨⟨1165129426, 9663676416⟩, 30, [], 30⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1165129426 9663676416 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 1011551 (mod 8388608): B = 1165306834 (mod 9663676416), clock 30, endpoint 46717598 + 387420489 z. -/
def route368 : Chain :=
  ⟨⟨1165306834, 9663676416⟩, 30, [], 30⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1165306834 9663676416 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 1011817 (mod 8388608): B = 1165613266 (mod 9663676416), clock 30, endpoint 46729883 + 387420489 z. -/
def route369 : Chain :=
  ⟨⟨1165613266, 9663676416⟩, 30, [], 30⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1165613266 9663676416 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 1011923 (mod 8388608): B = 1165735378 (mod 9663676416), clock 30, endpoint 46734779 + 387420489 z. -/
def route370 : Chain :=
  ⟨⟨1165735378, 9663676416⟩, 30, [], 30⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1165735378 9663676416 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 1011925 (mod 8388608): B = 1165737682 (mod 9663676416), clock 30, endpoint 15578291 + 129140163 z. -/
def route371 : Chain :=
  ⟨⟨1165737682, 9663676416⟩, 30, [], 30⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1165737682 9663676416 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 1011989 (mod 8388608): B = 1165811410 (mod 9663676416), clock 30, endpoint 46737830 + 387420489 z. -/
def route372 : Chain :=
  ⟨⟨1165811410, 9663676416⟩, 30, [], 30⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1165811410 9663676416 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 1012377 (mod 8388608): B = 1166258386 (mod 9663676416), clock 30, endpoint 46755746 + 387420489 z. -/
def route373 : Chain :=
  ⟨⟨1166258386, 9663676416⟩, 30, [], 30⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1166258386 9663676416 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 1012946 (mod 8388608): B = 1166913874 (mod 9663676416), clock 30, endpoint 140346074 + 1162261467 z. -/
def route374 : Chain :=
  ⟨⟨1166913874, 9663676416⟩, 30, [], 30⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1166913874 9663676416 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 1012949 (mod 8388608): B = 1166917330 (mod 9663676416), clock 30, endpoint 46782164 + 387420489 z. -/
def route375 : Chain :=
  ⟨⟨1166917330, 9663676416⟩, 30, [], 30⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1166917330 9663676416 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 1013071 (mod 8388608): B = 1167057874 (mod 9663676416), clock 30, endpoint 46787798 + 387420489 z. -/
def route376 : Chain :=
  ⟨⟨1167057874, 9663676416⟩, 30, [], 30⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1167057874 9663676416 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 1013115 (mod 8388608): B = 1167108562 (mod 9663676416), clock 30, endpoint 46789832 + 387420489 z. -/
def route377 : Chain :=
  ⟨⟨1167108562, 9663676416⟩, 30, [], 30⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1167108562 9663676416 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 1014424 (mod 8388608): B = 1168616530 (mod 9663676416), clock 30, endpoint 46850285 + 387420489 z. -/
def route378 : Chain :=
  ⟨⟨1168616530, 9663676416⟩, 30, [], 30⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1168616530 9663676416 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 1014867 (mod 8388608): B = 1169126866 (mod 9663676416), clock 30, endpoint 5207861 + 43046721 z. -/
def route379 : Chain :=
  ⟨⟨1169126866, 9663676416⟩, 30, [], 30⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1169126866 9663676416 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 1015167 (mod 8388608): B = 1169472466 (mod 9663676416), clock 30, endpoint 46884602 + 387420489 z. -/
def route380 : Chain :=
  ⟨⟨1169472466, 9663676416⟩, 30, [], 30⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1169472466 9663676416 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 1015597 (mod 8388608): B = 1169967826 (mod 9663676416), clock 30, endpoint 15634820 + 129140163 z. -/
def route381 : Chain :=
  ⟨⟨1169967826, 9663676416⟩, 30, [], 30⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1169967826 9663676416 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 1015678 (mod 8388608): B = 1170061138 (mod 9663676416), clock 30, endpoint 46908200 + 387420489 z. -/
def route382 : Chain :=
  ⟨⟨1170061138, 9663676416⟩, 30, [], 30⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1170061138 9663676416 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 1016127 (mod 8388608): B = 1170578386 (mod 9663676416), clock 30, endpoint 422360426 + 3486784401 z. -/
def route383 : Chain :=
  ⟨⟨1170578386, 9663676416⟩, 30, [], 30⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1170578386 9663676416 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 1016222 (mod 8388608): B = 1170687826 (mod 9663676416), clock 30, endpoint 1267199741 + 10460353203 z. -/
def route384 : Chain :=
  ⟨⟨1170687826, 9663676416⟩, 30, [], 30⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1170687826 9663676416 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 1016229 (mod 8388608): B = 1170695890 (mod 9663676416), clock 30, endpoint 140800943 + 1162261467 z. -/
def route385 : Chain :=
  ⟨⟨1170695890, 9663676416⟩, 30, [], 30⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1170695890 9663676416 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 1016583 (mod 8388608): B = 1171103698 (mod 9663676416), clock 30, endpoint 422549966 + 3486784401 z. -/
def route386 : Chain :=
  ⟨⟨1171103698, 9663676416⟩, 30, [], 30⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1171103698 9663676416 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 1016623 (mod 8388608): B = 1171149778 (mod 9663676416), clock 30, endpoint 15650615 + 129140163 z. -/
def route387 : Chain :=
  ⟨⟨1171149778, 9663676416⟩, 30, [], 30⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1171149778 9663676416 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 1016742 (mod 8388608): B = 1171286866 (mod 9663676416), clock 30, endpoint 46957340 + 387420489 z. -/
def route388 : Chain :=
  ⟨⟨1171286866, 9663676416⟩, 30, [], 30⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1171286866 9663676416 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 1016749 (mod 8388608): B = 1171294930 (mod 9663676416), clock 30, endpoint 46957664 + 387420489 z. -/
def route389 : Chain :=
  ⟨⟨1171294930, 9663676416⟩, 30, [], 30⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1171294930 9663676416 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 1016932 (mod 8388608): B = 1171505746 (mod 9663676416), clock 30, endpoint 46966115 + 387420489 z. -/
def route390 : Chain :=
  ⟨⟨1171505746, 9663676416⟩, 30, [], 30⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1171505746 9663676416 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 1017024 (mod 8388608): B = 1171611730 (mod 9663676416), clock 30, endpoint 422733269 + 3486784401 z. -/
def route391 : Chain :=
  ⟨⟨1171611730, 9663676416⟩, 30, [], 30⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1171611730 9663676416 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 1017191 (mod 8388608): B = 1171804114 (mod 9663676416), clock 30, endpoint 422802686 + 3486784401 z. -/
def route392 : Chain :=
  ⟨⟨1171804114, 9663676416⟩, 30, [], 30⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1171804114 9663676416 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 1017775 (mod 8388608): B = 1172476882 (mod 9663676416), clock 30, endpoint 47005049 + 387420489 z. -/
def route393 : Chain :=
  ⟨⟨1172476882, 9663676416⟩, 30, [], 30⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1172476882 9663676416 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 1017989 (mod 8388608): B = 1172723410 (mod 9663676416), clock 30, endpoint 423134381 + 3486784401 z. -/
def route394 : Chain :=
  ⟨⟨1172723410, 9663676416⟩, 30, [], 30⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1172723410 9663676416 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 1017991 (mod 8388608): B = 1172725714 (mod 9663676416), clock 30, endpoint 15671675 + 129140163 z. -/
def route395 : Chain :=
  ⟨⟨1172725714, 9663676416⟩, 30, [], 30⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1172725714 9663676416 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 1018088 (mod 8388608): B = 1172837458 (mod 9663676416), clock 30, endpoint 423175529 + 3486784401 z. -/
def route396 : Chain :=
  ⟨⟨1172837458, 9663676416⟩, 30, [], 30⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1172837458 9663676416 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 1018194 (mod 8388608): B = 1172959570 (mod 9663676416), clock 30, endpoint 47024399 + 387420489 z. -/
def route397 : Chain :=
  ⟨⟨1172959570, 9663676416⟩, 30, [], 30⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1172959570 9663676416 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 1018437 (mod 8388608): B = 1173239506 (mod 9663676416), clock 30, endpoint 15678542 + 129140163 z. -/
def route398 : Chain :=
  ⟨⟨1173239506, 9663676416⟩, 30, [], 30⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1173239506 9663676416 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 1018680 (mod 8388608): B = 1173519442 (mod 9663676416), clock 30, endpoint 47046845 + 387420489 z. -/
def route399 : Chain :=
  ⟨⟨1173519442, 9663676416⟩, 30, [], 30⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1173519442 9663676416 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 1018726 (mod 8388608): B = 1173572434 (mod 9663676416), clock 30, endpoint 47048969 + 387420489 z. -/
def route400 : Chain :=
  ⟨⟨1173572434, 9663676416⟩, 30, [], 30⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1173572434 9663676416 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 1018840 (mod 8388608): B = 1173703762 (mod 9663676416), clock 30, endpoint 47054234 + 387420489 z. -/
def route401 : Chain :=
  ⟨⟨1173703762, 9663676416⟩, 30, [], 30⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1173703762 9663676416 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 1019022 (mod 8388608): B = 1173913426 (mod 9663676416), clock 30, endpoint 47062640 + 387420489 z. -/
def route402 : Chain :=
  ⟨⟨1173913426, 9663676416⟩, 30, [], 30⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1173913426 9663676416 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 1019107 (mod 8388608): B = 1174011346 (mod 9663676416), clock 30, endpoint 15688856 + 129140163 z. -/
def route403 : Chain :=
  ⟨⟨1174011346, 9663676416⟩, 30, [], 30⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1174011346 9663676416 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 1019131 (mod 8388608): B = 1174038994 (mod 9663676416), clock 30, endpoint 15689225 + 129140163 z. -/
def route404 : Chain :=
  ⟨⟨1174038994, 9663676416⟩, 30, [], 30⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1174038994 9663676416 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 1019182 (mod 8388608): B = 1174097746 (mod 9663676416), clock 30, endpoint 47070029 + 387420489 z. -/
def route405 : Chain :=
  ⟨⟨1174097746, 9663676416⟩, 30, [], 30⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1174097746 9663676416 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 1019338 (mod 8388608): B = 1174277458 (mod 9663676416), clock 30, endpoint 141231701 + 1162261467 z. -/
def route406 : Chain :=
  ⟨⟨1174277458, 9663676416⟩, 30, [], 30⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1174277458 9663676416 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 1019828 (mod 8388608): B = 1174841938 (mod 9663676416), clock 30, endpoint 47099864 + 387420489 z. -/
def route407 : Chain :=
  ⟨⟨1174841938, 9663676416⟩, 30, [], 30⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1174841938 9663676416 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 1020159 (mod 8388608): B = 1175223250 (mod 9663676416), clock 30, endpoint 141345452 + 1162261467 z. -/
def route408 : Chain :=
  ⟨⟨1175223250, 9663676416⟩, 30, [], 30⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1175223250 9663676416 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 1020499 (mod 8388608): B = 1175614930 (mod 9663676416), clock 30, endpoint 15710285 + 129140163 z. -/
def route409 : Chain :=
  ⟨⟨1175614930, 9663676416⟩, 30, [], 30⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1175614930 9663676416 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 1020664 (mod 8388608): B = 1175805010 (mod 9663676416), clock 30, endpoint 47138474 + 387420489 z. -/
def route410 : Chain :=
  ⟨⟨1175805010, 9663676416⟩, 30, [], 30⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1175805010 9663676416 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 1021555 (mod 8388608): B = 1176831442 (mod 9663676416), clock 30, endpoint 141538871 + 1162261467 z. -/
def route411 : Chain :=
  ⟨⟨1176831442, 9663676416⟩, 30, [], 30⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1176831442 9663676416 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 1021599 (mod 8388608): B = 1176882130 (mod 9663676416), clock 30, endpoint 47181656 + 387420489 z. -/
def route412 : Chain :=
  ⟨⟨1176882130, 9663676416⟩, 30, [], 30⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1176882130 9663676416 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 1021968 (mod 8388608): B = 1177307218 (mod 9663676416), clock 30, endpoint 141596093 + 1162261467 z. -/
def route413 : Chain :=
  ⟨⟨1177307218, 9663676416⟩, 30, [], 30⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1177307218 9663676416 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 1021974 (mod 8388608): B = 1177314130 (mod 9663676416), clock 30, endpoint 15732992 + 129140163 z. -/
def route414 : Chain :=
  ⟨⟨1177314130, 9663676416⟩, 30, [], 30⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1177314130 9663676416 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 1022533 (mod 8388608): B = 1177958098 (mod 9663676416), clock 30, endpoint 5247200 + 43046721 z. -/
def route415 : Chain :=
  ⟨⟨1177958098, 9663676416⟩, 30, [], 30⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1177958098 9663676416 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 1022680 (mod 8388608): B = 1178127442 (mod 9663676416), clock 30, endpoint 141694742 + 1162261467 z. -/
def route416 : Chain :=
  ⟨⟨1178127442, 9663676416⟩, 30, [], 30⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1178127442 9663676416 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 1022734 (mod 8388608): B = 1178189650 (mod 9663676416), clock 30, endpoint 15744692 + 129140163 z. -/
def route417 : Chain :=
  ⟨⟨1178189650, 9663676416⟩, 30, [], 30⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1178189650 9663676416 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 1022794 (mod 8388608): B = 1178258770 (mod 9663676416), clock 30, endpoint 141710537 + 1162261467 z. -/
def route418 : Chain :=
  ⟨⟨1178258770, 9663676416⟩, 30, [], 30⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1178258770 9663676416 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 1023986 (mod 8388608): B = 1179631954 (mod 9663676416), clock 30, endpoint 425627075 + 3486784401 z. -/
def route419 : Chain :=
  ⟨⟨1179631954, 9663676416⟩, 30, [], 30⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1179631954 9663676416 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 1024543 (mod 8388608): B = 1180273618 (mod 9663676416), clock 30, endpoint 5257514 + 43046721 z. -/
def route420 : Chain :=
  ⟨⟨1180273618, 9663676416⟩, 30, [], 30⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1180273618 9663676416 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 1025095 (mod 8388608): B = 1180909522 (mod 9663676416), clock 30, endpoint 47343116 + 387420489 z. -/
def route421 : Chain :=
  ⟨⟨1180909522, 9663676416⟩, 30, [], 30⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1180909522 9663676416 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 1025278 (mod 8388608): B = 1181120338 (mod 9663676416), clock 30, endpoint 426164105 + 3486784401 z. -/
def route422 : Chain :=
  ⟨⟨1181120338, 9663676416⟩, 30, [], 30⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1181120338 9663676416 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 1025787 (mod 8388608): B = 1181706706 (mod 9663676416), clock 30, endpoint 1754633 + 14348907 z. -/
def route423 : Chain :=
  ⟨⟨1181706706, 9663676416⟩, 30, [], 30⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1181706706 9663676416 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 1026094 (mod 8388608): B = 1182060370 (mod 9663676416), clock 30, endpoint 426503279 + 3486784401 z. -/
def route424 : Chain :=
  ⟨⟨1182060370, 9663676416⟩, 30, [], 30⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1182060370 9663676416 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 1026398 (mod 8388608): B = 1182410578 (mod 9663676416), clock 30, endpoint 426629639 + 3486784401 z. -/
def route425 : Chain :=
  ⟨⟨1182410578, 9663676416⟩, 30, [], 30⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1182410578 9663676416 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 1026399 (mod 8388608): B = 1182411730 (mod 9663676416), clock 30, endpoint 142210019 + 1162261467 z. -/
def route426 : Chain :=
  ⟨⟨1182411730, 9663676416⟩, 30, [], 30⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1182411730 9663676416 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 1026895 (mod 8388608): B = 1182983122 (mod 9663676416), clock 30, endpoint 47426249 + 387420489 z. -/
def route427 : Chain :=
  ⟨⟨1182983122, 9663676416⟩, 30, [], 30⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1182983122 9663676416 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 1026981 (mod 8388608): B = 1183082194 (mod 9663676416), clock 30, endpoint 142290656 + 1162261467 z. -/
def route428 : Chain :=
  ⟨⟨1183082194, 9663676416⟩, 30, [], 30⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1183082194 9663676416 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 1027071 (mod 8388608): B = 1183185874 (mod 9663676416), clock 30, endpoint 47434376 + 387420489 z. -/
def route429 : Chain :=
  ⟨⟨1183185874, 9663676416⟩, 30, [], 30⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1183185874 9663676416 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 1027220 (mod 8388608): B = 1183357522 (mod 9663676416), clock 30, endpoint 142323770 + 1162261467 z. -/
def route430 : Chain :=
  ⟨⟨1183357522, 9663676416⟩, 30, [], 30⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1183357522 9663676416 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 1027230 (mod 8388608): B = 1183369042 (mod 9663676416), clock 30, endpoint 47441720 + 387420489 z. -/
def route431 : Chain :=
  ⟨⟨1183369042, 9663676416⟩, 30, [], 30⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1183369042 9663676416 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 1027486 (mod 8388608): B = 1183663954 (mod 9663676416), clock 30, endpoint 142360625 + 1162261467 z. -/
def route432 : Chain :=
  ⟨⟨1183663954, 9663676416⟩, 30, [], 30⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1183663954 9663676416 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 1027514 (mod 8388608): B = 1183696210 (mod 9663676416), clock 30, endpoint 142364504 + 1162261467 z. -/
def route433 : Chain :=
  ⟨⟨1183696210, 9663676416⟩, 30, [], 30⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1183696210 9663676416 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 1027527 (mod 8388608): B = 1183711186 (mod 9663676416), clock 30, endpoint 47455436 + 387420489 z. -/
def route434 : Chain :=
  ⟨⟨1183711186, 9663676416⟩, 30, [], 30⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1183711186 9663676416 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 1027539 (mod 8388608): B = 1183725010 (mod 9663676416), clock 30, endpoint 142367969 + 1162261467 z. -/
def route435 : Chain :=
  ⟨⟨1183725010, 9663676416⟩, 30, [], 30⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1183725010 9663676416 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 1027714 (mod 8388608): B = 1183926610 (mod 9663676416), clock 30, endpoint 142392215 + 1162261467 z. -/
def route436 : Chain :=
  ⟨⟨1183926610, 9663676416⟩, 30, [], 30⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1183926610 9663676416 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 1027892 (mod 8388608): B = 1184131666 (mod 9663676416), clock 30, endpoint 15824099 + 129140163 z. -/
def route437 : Chain :=
  ⟨⟨1184131666, 9663676416⟩, 30, [], 30⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1184131666 9663676416 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 1027942 (mod 8388608): B = 1184189266 (mod 9663676416), clock 30, endpoint 142423805 + 1162261467 z. -/
def route438 : Chain :=
  ⟨⟨1184189266, 9663676416⟩, 30, [], 30⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1184189266 9663676416 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 1028056 (mod 8388608): B = 1184320594 (mod 9663676416), clock 30, endpoint 142439600 + 1162261467 z. -/
def route439 : Chain :=
  ⟨⟨1184320594, 9663676416⟩, 30, [], 30⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1184320594 9663676416 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 1028223 (mod 8388608): B = 1184512978 (mod 9663676416), clock 30, endpoint 142462739 + 1162261467 z. -/
def route440 : Chain :=
  ⟨⟨1184512978, 9663676416⟩, 30, [], 30⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1184512978 9663676416 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 1028347 (mod 8388608): B = 1184655826 (mod 9663676416), clock 30, endpoint 5277035 + 43046721 z. -/
def route441 : Chain :=
  ⟨⟨1184655826, 9663676416⟩, 30, [], 30⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1184655826 9663676416 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 1028472 (mod 8388608): B = 1184799826 (mod 9663676416), clock 30, endpoint 15833027 + 129140163 z. -/
def route442 : Chain :=
  ⟨⟨1184799826, 9663676416⟩, 30, [], 30⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1184799826 9663676416 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 1028565 (mod 8388608): B = 1184906962 (mod 9663676416), clock 30, endpoint 142510124 + 1162261467 z. -/
def route443 : Chain :=
  ⟨⟨1184906962, 9663676416⟩, 30, [], 30⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1184906962 9663676416 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 1028947 (mod 8388608): B = 1185347026 (mod 9663676416), clock 30, endpoint 47521019 + 387420489 z. -/
def route444 : Chain :=
  ⟨⟨1185347026, 9663676416⟩, 30, [], 30⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1185347026 9663676416 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 1029093 (mod 8388608): B = 1185515218 (mod 9663676416), clock 30, endpoint 47527760 + 387420489 z. -/
def route445 : Chain :=
  ⟨⟨1185515218, 9663676416⟩, 30, [], 30⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1185515218 9663676416 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 1029103 (mod 8388608): B = 1185526738 (mod 9663676416), clock 30, endpoint 5280914 + 43046721 z. -/
def route446 : Chain :=
  ⟨⟨1185526738, 9663676416⟩, 30, [], 30⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1185526738 9663676416 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 1029224 (mod 8388608): B = 1185666130 (mod 9663676416), clock 30, endpoint 142601429 + 1162261467 z. -/
def route447 : Chain :=
  ⟨⟨1185666130, 9663676416⟩, 30, [], 30⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1185666130 9663676416 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 1029304 (mod 8388608): B = 1185758290 (mod 9663676416), clock 30, endpoint 427837538 + 3486784401 z. -/
def route448 : Chain :=
  ⟨⟨1185758290, 9663676416⟩, 30, [], 30⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1185758290 9663676416 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 1029397 (mod 8388608): B = 1185865426 (mod 9663676416), clock 30, endpoint 47541800 + 387420489 z. -/
def route449 : Chain :=
  ⟨⟨1185865426, 9663676416⟩, 30, [], 30⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1185865426 9663676416 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 1029507 (mod 8388608): B = 1185992146 (mod 9663676416), clock 30, endpoint 142640639 + 1162261467 z. -/
def route450 : Chain :=
  ⟨⟨1185992146, 9663676416⟩, 30, [], 30⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1185992146 9663676416 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 1030403 (mod 8388608): B = 1187024338 (mod 9663676416), clock 30, endpoint 15862754 + 129140163 z. -/
def route451 : Chain :=
  ⟨⟨1187024338, 9663676416⟩, 30, [], 30⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1187024338 9663676416 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 1030807 (mod 8388608): B = 1187489746 (mod 9663676416), clock 30, endpoint 142820759 + 1162261467 z. -/
def route452 : Chain :=
  ⟨⟨1187489746, 9663676416⟩, 30, [], 30⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1187489746 9663676416 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 1030935 (mod 8388608): B = 1187637202 (mod 9663676416), clock 30, endpoint 15870944 + 129140163 z. -/
def route453 : Chain :=
  ⟨⟨1187637202, 9663676416⟩, 30, [], 30⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1187637202 9663676416 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 1031370 (mod 8388608): B = 1188138322 (mod 9663676416), clock 30, endpoint 1286088860 + 10460353203 z. -/
def route454 : Chain :=
  ⟨⟨1188138322, 9663676416⟩, 30, [], 30⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1188138322 9663676416 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 1032080 (mod 8388608): B = 1188956242 (mod 9663676416), clock 30, endpoint 47665712 + 387420489 z. -/
def route455 : Chain :=
  ⟨⟨1188956242, 9663676416⟩, 30, [], 30⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1188956242 9663676416 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 1032389 (mod 8388608): B = 1189312210 (mod 9663676416), clock 30, endpoint 47679983 + 387420489 z. -/
def route456 : Chain :=
  ⟨⟨1189312210, 9663676416⟩, 30, [], 30⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1189312210 9663676416 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 1032455 (mod 8388608): B = 1189388242 (mod 9663676416), clock 30, endpoint 15894344 + 129140163 z. -/
def route457 : Chain :=
  ⟨⟨1189388242, 9663676416⟩, 30, [], 30⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1189388242 9663676416 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 1033023 (mod 8388608): B = 1190042578 (mod 9663676416), clock 30, endpoint 429383369 + 3486784401 z. -/
def route458 : Chain :=
  ⟨⟨1190042578, 9663676416⟩, 30, [], 30⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1190042578 9663676416 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 1033106 (mod 8388608): B = 1190138194 (mod 9663676416), clock 30, endpoint 47713097 + 387420489 z. -/
def route459 : Chain :=
  ⟨⟨1190138194, 9663676416⟩, 30, [], 30⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1190138194 9663676416 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 1033198 (mod 8388608): B = 1190244178 (mod 9663676416), clock 30, endpoint 429456107 + 3486784401 z. -/
def route460 : Chain :=
  ⟨⟨1190244178, 9663676416⟩, 30, [], 30⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1190244178 9663676416 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 1033493 (mod 8388608): B = 1190584018 (mod 9663676416), clock 30, endpoint 47730971 + 387420489 z. -/
def route461 : Chain :=
  ⟨⟨1190584018, 9663676416⟩, 30, [], 30⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1190584018 9663676416 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 1033607 (mod 8388608): B = 1190715346 (mod 9663676416), clock 30, endpoint 47736236 + 387420489 z. -/
def route462 : Chain :=
  ⟨⟨1190715346, 9663676416⟩, 30, [], 30⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1190715346 9663676416 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 1033844 (mod 8388608): B = 1190988370 (mod 9663676416), clock 30, endpoint 429724622 + 3486784401 z. -/
def route463 : Chain :=
  ⟨⟨1190988370, 9663676416⟩, 30, [], 30⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1190988370 9663676416 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 1034255 (mod 8388608): B = 1191461842 (mod 9663676416), clock 30, endpoint 15922055 + 129140163 z. -/
def route464 : Chain :=
  ⟨⟨1191461842, 9663676416⟩, 30, [], 30⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1191461842 9663676416 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 1034808 (mod 8388608): B = 1192098898 (mod 9663676416), clock 30, endpoint 143375105 + 1162261467 z. -/
def route465 : Chain :=
  ⟨⟨1192098898, 9663676416⟩, 30, [], 30⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1192098898 9663676416 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 1035502 (mod 8388608): B = 1192898386 (mod 9663676416), clock 30, endpoint 15941252 + 129140163 z. -/
def route466 : Chain :=
  ⟨⟨1192898386, 9663676416⟩, 30, [], 30⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1192898386 9663676416 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 1035512 (mod 8388608): B = 1192909906 (mod 9663676416), clock 30, endpoint 143472647 + 1162261467 z. -/
def route467 : Chain :=
  ⟨⟨1192909906, 9663676416⟩, 30, [], 30⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1192909906 9663676416 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 1035606 (mod 8388608): B = 1193018194 (mod 9663676416), clock 30, endpoint 143485670 + 1162261467 z. -/
def route468 : Chain :=
  ⟨⟨1193018194, 9663676416⟩, 30, [], 30⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1193018194 9663676416 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 1035687 (mod 8388608): B = 1193111506 (mod 9663676416), clock 30, endpoint 143496893 + 1162261467 z. -/
def route469 : Chain :=
  ⟨⟨1193111506, 9663676416⟩, 30, [], 30⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1193111506 9663676416 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 1036283 (mod 8388608): B = 1193798098 (mod 9663676416), clock 30, endpoint 47859824 + 387420489 z. -/
def route470 : Chain :=
  ⟨⟨1193798098, 9663676416⟩, 30, [], 30⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1193798098 9663676416 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 1036382 (mod 8388608): B = 1193912146 (mod 9663676416), clock 30, endpoint 47864396 + 387420489 z. -/
def route471 : Chain :=
  ⟨⟨1193912146, 9663676416⟩, 30, [], 30⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1193912146 9663676416 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 1036758 (mod 8388608): B = 1194345298 (mod 9663676416), clock 30, endpoint 143645282 + 1162261467 z. -/
def route472 : Chain :=
  ⟨⟨1194345298, 9663676416⟩, 30, [], 30⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1194345298 9663676416 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 1036997 (mod 8388608): B = 1194620626 (mod 9663676416), clock 30, endpoint 5321423 + 43046721 z. -/
def route473 : Chain :=
  ⟨⟨1194620626, 9663676416⟩, 30, [], 30⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1194620626 9663676416 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 1037207 (mod 8388608): B = 1194862546 (mod 9663676416), clock 30, endpoint 143707493 + 1162261467 z. -/
def route474 : Chain :=
  ⟨⟨1194862546, 9663676416⟩, 30, [], 30⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1194862546 9663676416 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 1037236 (mod 8388608): B = 1194895954 (mod 9663676416), clock 30, endpoint 15967946 + 129140163 z. -/
def route475 : Chain :=
  ⟨⟨1194895954, 9663676416⟩, 30, [], 30⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1194895954 9663676416 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 1037743 (mod 8388608): B = 1195480018 (mod 9663676416), clock 30, endpoint 431345270 + 3486784401 z. -/
def route476 : Chain :=
  ⟨⟨1195480018, 9663676416⟩, 30, [], 30⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1195480018 9663676416 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 1038262 (mod 8388608): B = 1196077906 (mod 9663676416), clock 30, endpoint 15983741 + 129140163 z. -/
def route477 : Chain :=
  ⟨⟨1196077906, 9663676416⟩, 30, [], 30⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1196077906 9663676416 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 1038338 (mod 8388608): B = 1196165458 (mod 9663676416), clock 30, endpoint 15984911 + 129140163 z. -/
def route478 : Chain :=
  ⟨⟨1196165458, 9663676416⟩, 30, [], 30⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1196165458 9663676416 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 1038343 (mod 8388608): B = 1196171218 (mod 9663676416), clock 30, endpoint 47954963 + 387420489 z. -/
def route479 : Chain :=
  ⟨⟨1196171218, 9663676416⟩, 30, [], 30⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1196171218 9663676416 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 1038360 (mod 8388608): B = 1196190802 (mod 9663676416), clock 30, endpoint 143867243 + 1162261467 z. -/
def route480 : Chain :=
  ⟨⟨1196190802, 9663676416⟩, 30, [], 30⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1196190802 9663676416 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 1038740 (mod 8388608): B = 1196628562 (mod 9663676416), clock 30, endpoint 143919893 + 1162261467 z. -/
def route481 : Chain :=
  ⟨⟨1196628562, 9663676416⟩, 30, [], 30⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1196628562 9663676416 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 1038894 (mod 8388608): B = 1196805970 (mod 9663676416), clock 30, endpoint 143941232 + 1162261467 z. -/
def route482 : Chain :=
  ⟨⟨1196805970, 9663676416⟩, 30, [], 30⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1196805970 9663676416 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 1039006 (mod 8388608): B = 1196934994 (mod 9663676416), clock 30, endpoint 143956748 + 1162261467 z. -/
def route483 : Chain :=
  ⟨⟨1196934994, 9663676416⟩, 30, [], 30⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1196934994 9663676416 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 1039064 (mod 8388608): B = 1197001810 (mod 9663676416), clock 30, endpoint 431894351 + 3486784401 z. -/
def route484 : Chain :=
  ⟨⟨1197001810, 9663676416⟩, 30, [], 30⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1197001810 9663676416 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 1039158 (mod 8388608): B = 1197110098 (mod 9663676416), clock 30, endpoint 143977808 + 1162261467 z. -/
def route485 : Chain :=
  ⟨⟨1197110098, 9663676416⟩, 30, [], 30⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1197110098 9663676416 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 1039704 (mod 8388608): B = 1197739090 (mod 9663676416), clock 30, endpoint 432160373 + 3486784401 z. -/
def route486 : Chain :=
  ⟨⟨1197739090, 9663676416⟩, 30, [], 30⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1197739090 9663676416 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 1039770 (mod 8388608): B = 1197815122 (mod 9663676416), clock 30, endpoint 432187805 + 3486784401 z. -/
def route487 : Chain :=
  ⟨⟨1197815122, 9663676416⟩, 30, [], 30⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1197815122 9663676416 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 1039818 (mod 8388608): B = 1197870418 (mod 9663676416), clock 30, endpoint 432207758 + 3486784401 z. -/
def route488 : Chain :=
  ⟨⟨1197870418, 9663676416⟩, 30, [], 30⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1197870418 9663676416 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 1039939 (mod 8388608): B = 1198009810 (mod 9663676416), clock 30, endpoint 48028673 + 387420489 z. -/
def route489 : Chain :=
  ⟨⟨1198009810, 9663676416⟩, 30, [], 30⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1198009810 9663676416 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 1040264 (mod 8388608): B = 1198384210 (mod 9663676416), clock 30, endpoint 432393140 + 3486784401 z. -/
def route490 : Chain :=
  ⟨⟨1198384210, 9663676416⟩, 30, [], 30⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1198384210 9663676416 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 1041110 (mod 8388608): B = 1199358802 (mod 9663676416), clock 30, endpoint 432744788 + 3486784401 z. -/
def route491 : Chain :=
  ⟨⟨1199358802, 9663676416⟩, 30, [], 30⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1199358802 9663676416 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 1041687 (mod 8388608): B = 1200023506 (mod 9663676416), clock 30, endpoint 48109403 + 387420489 z. -/
def route492 : Chain :=
  ⟨⟨1200023506, 9663676416⟩, 30, [], 30⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1200023506 9663676416 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 1041923 (mod 8388608): B = 1200295378 (mod 9663676416), clock 30, endpoint 48120302 + 387420489 z. -/
def route493 : Chain :=
  ⟨⟨1200295378, 9663676416⟩, 30, [], 30⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1200295378 9663676416 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 1042091 (mod 8388608): B = 1200488914 (mod 9663676416), clock 30, endpoint 144384182 + 1162261467 z. -/
def route494 : Chain :=
  ⟨⟨1200488914, 9663676416⟩, 30, [], 30⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1200488914 9663676416 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 1042281 (mod 8388608): B = 1200707794 (mod 9663676416), clock 30, endpoint 144410507 + 1162261467 z. -/
def route495 : Chain :=
  ⟨⟨1200707794, 9663676416⟩, 30, [], 30⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1200707794 9663676416 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 1042675 (mod 8388608): B = 1201161682 (mod 9663676416), clock 30, endpoint 48155033 + 387420489 z. -/
def route496 : Chain :=
  ⟨⟨1201161682, 9663676416⟩, 30, [], 30⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1201161682 9663676416 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 1042759 (mod 8388608): B = 1201258450 (mod 9663676416), clock 30, endpoint 48158912 + 387420489 z. -/
def route497 : Chain :=
  ⟨⟨1201258450, 9663676416⟩, 30, [], 30⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1201258450 9663676416 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 1042801 (mod 8388608): B = 1201306834 (mod 9663676416), clock 30, endpoint 144482555 + 1162261467 z. -/
def route498 : Chain :=
  ⟨⟨1201306834, 9663676416⟩, 30, [], 30⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1201306834 9663676416 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 1042862 (mod 8388608): B = 1201377106 (mod 9663676416), clock 30, endpoint 144491006 + 1162261467 z. -/
def route499 : Chain :=
  ⟨⟨1201377106, 9663676416⟩, 30, [], 30⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1201377106 9663676416 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 1042953 (mod 8388608): B = 1201481938 (mod 9663676416), clock 30, endpoint 144503615 + 1162261467 z. -/
def route500 : Chain :=
  ⟨⟨1201481938, 9663676416⟩, 30, [], 30⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1201481938 9663676416 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 1043219 (mod 8388608): B = 1201788370 (mod 9663676416), clock 30, endpoint 1300864232 + 10460353203 z. -/
def route501 : Chain :=
  ⟨⟨1201788370, 9663676416⟩, 30, [], 30⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1201788370 9663676416 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 1043433 (mod 8388608): B = 1202034898 (mod 9663676416), clock 30, endpoint 48190040 + 387420489 z. -/
def route502 : Chain :=
  ⟨⟨1202034898, 9663676416⟩, 30, [], 30⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1202034898 9663676416 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 1043508 (mod 8388608): B = 1202121298 (mod 9663676416), clock 30, endpoint 144580511 + 1162261467 z. -/
def route503 : Chain :=
  ⟨⟨1202121298, 9663676416⟩, 30, [], 30⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1202121298 9663676416 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 1043803 (mod 8388608): B = 1202461138 (mod 9663676416), clock 30, endpoint 144621389 + 1162261467 z. -/
def route504 : Chain :=
  ⟨⟨1202461138, 9663676416⟩, 30, [], 30⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1202461138 9663676416 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 1043858 (mod 8388608): B = 1202524498 (mod 9663676416), clock 30, endpoint 433887011 + 3486784401 z. -/
def route505 : Chain :=
  ⟨⟨1202524498, 9663676416⟩, 30, [], 30⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1202524498 9663676416 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 1044431 (mod 8388608): B = 1203184594 (mod 9663676416), clock 30, endpoint 48236132 + 387420489 z. -/
def route506 : Chain :=
  ⟨⟨1203184594, 9663676416⟩, 30, [], 30⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1203184594 9663676416 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 1044583 (mod 8388608): B = 1203359698 (mod 9663676416), clock 30, endpoint 48243152 + 387420489 z. -/
def route507 : Chain :=
  ⟨⟨1203359698, 9663676416⟩, 30, [], 30⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1203359698 9663676416 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 1044682 (mod 8388608): B = 1203473746 (mod 9663676416), clock 30, endpoint 48247724 + 387420489 z. -/
def route508 : Chain :=
  ⟨⟨1203473746, 9663676416⟩, 30, [], 30⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1203473746 9663676416 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 1044735 (mod 8388608): B = 1203534802 (mod 9663676416), clock 30, endpoint 48250172 + 387420489 z. -/
def route509 : Chain :=
  ⟨⟨1203534802, 9663676416⟩, 30, [], 30⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1203534802 9663676416 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 1044805 (mod 8388608): B = 1203615442 (mod 9663676416), clock 30, endpoint 5361491 + 43046721 z. -/
def route510 : Chain :=
  ⟨⟨1203615442, 9663676416⟩, 30, [], 30⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1203615442 9663676416 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 1044942 (mod 8388608): B = 1203773266 (mod 9663676416), clock 30, endpoint 144779195 + 1162261467 z. -/
def route511 : Chain :=
  ⟨⟨1203773266, 9663676416⟩, 30, [], 30⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1203773266 9663676416 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 1045209 (mod 8388608): B = 1204080850 (mod 9663676416), clock 30, endpoint 16090688 + 129140163 z. -/
def route512 : Chain :=
  ⟨⟨1204080850, 9663676416⟩, 30, [], 30⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1204080850 9663676416 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 1045525 (mod 8388608): B = 1204444882 (mod 9663676416), clock 30, endpoint 48286658 + 387420489 z. -/
def route513 : Chain :=
  ⟨⟨1204444882, 9663676416⟩, 30, [], 30⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1204444882 9663676416 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 1045978 (mod 8388608): B = 1204966738 (mod 9663676416), clock 30, endpoint 434768204 + 3486784401 z. -/
def route514 : Chain :=
  ⟨⟨1204966738, 9663676416⟩, 30, [], 30⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1204966738 9663676416 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 1046169 (mod 8388608): B = 1205186770 (mod 9663676416), clock 30, endpoint 48316400 + 387420489 z. -/
def route515 : Chain :=
  ⟨⟨1205186770, 9663676416⟩, 30, [], 30⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1205186770 9663676416 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 1046767 (mod 8388608): B = 1205875666 (mod 9663676416), clock 30, endpoint 16114673 + 129140163 z. -/
def route516 : Chain :=
  ⟨⟨1205875666, 9663676416⟩, 30, [], 30⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1205875666 9663676416 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 1046831 (mod 8388608): B = 1205949394 (mod 9663676416), clock 30, endpoint 48346976 + 387420489 z. -/
def route517 : Chain :=
  ⟨⟨1205949394, 9663676416⟩, 30, [], 30⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1205949394 9663676416 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 1047023 (mod 8388608): B = 1206170578 (mod 9663676416), clock 30, endpoint 16118615 + 129140163 z. -/
def route518 : Chain :=
  ⟨⟨1206170578, 9663676416⟩, 30, [], 30⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1206170578 9663676416 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 1047215 (mod 8388608): B = 1206391762 (mod 9663676416), clock 30, endpoint 5373857 + 43046721 z. -/
def route519 : Chain :=
  ⟨⟨1206391762, 9663676416⟩, 30, [], 30⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1206391762 9663676416 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 1047693 (mod 8388608): B = 1206942418 (mod 9663676416), clock 30, endpoint 16128929 + 129140163 z. -/
def route520 : Chain :=
  ⟨⟨1206942418, 9663676416⟩, 30, [], 30⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1206942418 9663676416 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 1047735 (mod 8388608): B = 1206990802 (mod 9663676416), clock 30, endpoint 1306495541 + 10460353203 z. -/
def route521 : Chain :=
  ⟨⟨1206990802, 9663676416⟩, 30, [], 30⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1206990802 9663676416 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 1048011 (mod 8388608): B = 1207308754 (mod 9663676416), clock 30, endpoint 48401471 + 387420489 z. -/
def route522 : Chain :=
  ⟨⟨1207308754, 9663676416⟩, 30, [], 30⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1207308754 9663676416 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 1048819 (mod 8388608): B = 1208239570 (mod 9663676416), clock 30, endpoint 16146263 + 129140163 z. -/
def route523 : Chain :=
  ⟨⟨1208239570, 9663676416⟩, 30, [], 30⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1208239570 9663676416 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 1048919 (mod 8388608): B = 1208354770 (mod 9663676416), clock 30, endpoint 145330220 + 1162261467 z. -/
def route524 : Chain :=
  ⟨⟨1208354770, 9663676416⟩, 30, [], 30⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1208354770 9663676416 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 1049037 (mod 8388608): B = 1208490706 (mod 9663676416), clock 30, endpoint 48448856 + 387420489 z. -/
def route525 : Chain :=
  ⟨⟨1208490706, 9663676416⟩, 30, [], 30⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1208490706 9663676416 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 1049090 (mod 8388608): B = 1208551762 (mod 9663676416), clock 30, endpoint 48451304 + 387420489 z. -/
def route526 : Chain :=
  ⟨⟨1208551762, 9663676416⟩, 30, [], 30⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1208551762 9663676416 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 1049152 (mod 8388608): B = 1208623186 (mod 9663676416), clock 30, endpoint 145362500 + 1162261467 z. -/
def route527 : Chain :=
  ⟨⟨1208623186, 9663676416⟩, 30, [], 30⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1208623186 9663676416 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 1049381 (mod 8388608): B = 1208886994 (mod 9663676416), clock 30, endpoint 5384972 + 43046721 z. -/
def route528 : Chain :=
  ⟨⟨1208886994, 9663676416⟩, 30, [], 30⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1208886994 9663676416 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 1049394 (mod 8388608): B = 1208901970 (mod 9663676416), clock 30, endpoint 48465344 + 387420489 z. -/
def route529 : Chain :=
  ⟨⟨1208901970, 9663676416⟩, 30, [], 30⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1208901970 9663676416 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 1049432 (mod 8388608): B = 1208945746 (mod 9663676416), clock 30, endpoint 48467099 + 387420489 z. -/
def route530 : Chain :=
  ⟨⟨1208945746, 9663676416⟩, 30, [], 30⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1208945746 9663676416 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 1049586 (mod 8388608): B = 1209123154 (mod 9663676416), clock 30, endpoint 145422632 + 1162261467 z. -/
def route531 : Chain :=
  ⟨⟨1209123154, 9663676416⟩, 30, [], 30⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1209123154 9663676416 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 1049695 (mod 8388608): B = 1209248722 (mod 9663676416), clock 30, endpoint 145437734 + 1162261467 z. -/
def route532 : Chain :=
  ⟨⟨1209248722, 9663676416⟩, 30, [], 30⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1209248722 9663676416 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 1049827 (mod 8388608): B = 1209400786 (mod 9663676416), clock 30, endpoint 48485342 + 387420489 z. -/
def route533 : Chain :=
  ⟨⟨1209400786, 9663676416⟩, 30, [], 30⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1209400786 9663676416 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 1050207 (mod 8388608): B = 1209838546 (mod 9663676416), clock 30, endpoint 436526018 + 3486784401 z. -/
def route534 : Chain :=
  ⟨⟨1209838546, 9663676416⟩, 30, [], 30⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1209838546 9663676416 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 1050578 (mod 8388608): B = 1210265938 (mod 9663676416), clock 30, endpoint 436680227 + 3486784401 z. -/
def route535 : Chain :=
  ⟨⟨1210265938, 9663676416⟩, 30, [], 30⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1210265938 9663676416 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 1050754 (mod 8388608): B = 1210468690 (mod 9663676416), clock 30, endpoint 145584461 + 1162261467 z. -/
def route536 : Chain :=
  ⟨⟨1210468690, 9663676416⟩, 30, [], 30⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1210468690 9663676416 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 1051443 (mod 8388608): B = 1211262418 (mod 9663676416), clock 30, endpoint 145679924 + 1162261467 z. -/
def route537 : Chain :=
  ⟨⟨1211262418, 9663676416⟩, 30, [], 30⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1211262418 9663676416 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 1051654 (mod 8388608): B = 1211505490 (mod 9663676416), clock 30, endpoint 5396636 + 43046721 z. -/
def route538 : Chain :=
  ⟨⟨1211505490, 9663676416⟩, 30, [], 30⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1211505490 9663676416 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 1053871 (mod 8388608): B = 1214059474 (mod 9663676416), clock 30, endpoint 438048992 + 3486784401 z. -/
def route539 : Chain :=
  ⟨⟨1214059474, 9663676416⟩, 30, [], 30⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1214059474 9663676416 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 1053898 (mod 8388608): B = 1214090578 (mod 9663676416), clock 30, endpoint 146020070 + 1162261467 z. -/
def route540 : Chain :=
  ⟨⟨1214090578, 9663676416⟩, 30, [], 30⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1214090578 9663676416 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 1054344 (mod 8388608): B = 1214604370 (mod 9663676416), clock 30, endpoint 146081864 + 1162261467 z. -/
def route541 : Chain :=
  ⟨⟨1214604370, 9663676416⟩, 30, [], 30⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1214604370 9663676416 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 1054610 (mod 8388608): B = 1214910802 (mod 9663676416), clock 30, endpoint 146118719 + 1162261467 z. -/
def route542 : Chain :=
  ⟨⟨1214910802, 9663676416⟩, 30, [], 30⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1214910802 9663676416 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 1054670 (mod 8388608): B = 1214979922 (mod 9663676416), clock 30, endpoint 146127032 + 1162261467 z. -/
def route543 : Chain :=
  ⟨⟨1214979922, 9663676416⟩, 30, [], 30⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1214979922 9663676416 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 1055390 (mod 8388608): B = 1215809362 (mod 9663676416), clock 30, endpoint 438680369 + 3486784401 z. -/
def route544 : Chain :=
  ⟨⟨1215809362, 9663676416⟩, 30, [], 30⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1215809362 9663676416 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 1055979 (mod 8388608): B = 1216487890 (mod 9663676416), clock 30, endpoint 5418830 + 43046721 z. -/
def route545 : Chain :=
  ⟨⟨1216487890, 9663676416⟩, 30, [], 30⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1216487890 9663676416 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 1056222 (mod 8388608): B = 1216767826 (mod 9663676416), clock 30, endpoint 16260230 + 129140163 z. -/
def route546 : Chain :=
  ⟨⟨1216767826, 9663676416⟩, 30, [], 30⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1216767826 9663676416 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 1056248 (mod 8388608): B = 1216797778 (mod 9663676416), clock 30, endpoint 439037003 + 3486784401 z. -/
def route547 : Chain :=
  ⟨⟨1216797778, 9663676416⟩, 30, [], 30⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1216797778 9663676416 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 1056374 (mod 8388608): B = 1216942930 (mod 9663676416), clock 30, endpoint 16262570 + 129140163 z. -/
def route548 : Chain :=
  ⟨⟨1216942930, 9663676416⟩, 30, [], 30⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1216942930 9663676416 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 1056716 (mod 8388608): B = 1217336914 (mod 9663676416), clock 30, endpoint 16267835 + 129140163 z. -/
def route549 : Chain :=
  ⟨⟨1217336914, 9663676416⟩, 30, [], 30⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1217336914 9663676416 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 1056837 (mod 8388608): B = 1217476306 (mod 9663676416), clock 30, endpoint 16269698 + 129140163 z. -/
def route550 : Chain :=
  ⟨⟨1217476306, 9663676416⟩, 30, [], 30⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1217476306 9663676416 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 1056891 (mod 8388608): B = 1217538514 (mod 9663676416), clock 30, endpoint 5423510 + 43046721 z. -/
def route551 : Chain :=
  ⟨⟨1217538514, 9663676416⟩, 30, [], 30⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1217538514 9663676416 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 1056894 (mod 8388608): B = 1217541970 (mod 9663676416), clock 30, endpoint 439305518 + 3486784401 z. -/
def route552 : Chain :=
  ⟨⟨1217541970, 9663676416⟩, 30, [], 30⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1217541970 9663676416 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 1056906 (mod 8388608): B = 1217555794 (mod 9663676416), clock 30, endpoint 16270760 + 129140163 z. -/
def route553 : Chain :=
  ⟨⟨1217555794, 9663676416⟩, 30, [], 30⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1217555794 9663676416 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 1057519 (mod 8388608): B = 1218261970 (mod 9663676416), clock 30, endpoint 48840590 + 387420489 z. -/
def route554 : Chain :=
  ⟨⟨1218261970, 9663676416⟩, 30, [], 30⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1218261970 9663676416 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 1057649 (mod 8388608): B = 1218411730 (mod 9663676416), clock 30, endpoint 439619339 + 3486784401 z. -/
def route555 : Chain :=
  ⟨⟨1218411730, 9663676416⟩, 30, [], 30⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1218411730 9663676416 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 1057937 (mod 8388608): B = 1218743506 (mod 9663676416), clock 30, endpoint 48859895 + 387420489 z. -/
def route556 : Chain :=
  ⟨⟨1218743506, 9663676416⟩, 30, [], 30⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1218743506 9663676416 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 1058399 (mod 8388608): B = 1219275730 (mod 9663676416), clock 30, endpoint 439931081 + 3486784401 z. -/
def route557 : Chain :=
  ⟨⟨1219275730, 9663676416⟩, 30, [], 30⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1219275730 9663676416 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 1058469 (mod 8388608): B = 1219356370 (mod 9663676416), clock 30, endpoint 48884465 + 387420489 z. -/
def route558 : Chain :=
  ⟨⟨1219356370, 9663676416⟩, 30, [], 30⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1219356370 9663676416 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 1058811 (mod 8388608): B = 1219750354 (mod 9663676416), clock 30, endpoint 48900260 + 387420489 z. -/
def route559 : Chain :=
  ⟨⟨1219750354, 9663676416⟩, 30, [], 30⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1219750354 9663676416 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 1058949 (mod 8388608): B = 1219909330 (mod 9663676416), clock 30, endpoint 146719898 + 1162261467 z. -/
def route560 : Chain :=
  ⟨⟨1219909330, 9663676416⟩, 30, [], 30⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1219909330 9663676416 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 1059074 (mod 8388608): B = 1220053330 (mod 9663676416), clock 30, endpoint 146737217 + 1162261467 z. -/
def route561 : Chain :=
  ⟨⟨1220053330, 9663676416⟩, 30, [], 30⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1220053330 9663676416 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 1059378 (mod 8388608): B = 1220403538 (mod 9663676416), clock 30, endpoint 146779337 + 1162261467 z. -/
def route562 : Chain :=
  ⟨⟨1220403538, 9663676416⟩, 30, [], 30⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1220403538 9663676416 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 1059758 (mod 8388608): B = 1220841298 (mod 9663676416), clock 30, endpoint 146831987 + 1162261467 z. -/
def route563 : Chain :=
  ⟨⟨1220841298, 9663676416⟩, 30, [], 30⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1220841298 9663676416 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 1059763 (mod 8388608): B = 1220847058 (mod 9663676416), clock 30, endpoint 16314743 + 129140163 z. -/
def route564 : Chain :=
  ⟨⟨1220847058, 9663676416⟩, 30, [], 30⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1220847058 9663676416 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 1059796 (mod 8388608): B = 1220885074 (mod 9663676416), clock 30, endpoint 146837252 + 1162261467 z. -/
def route565 : Chain :=
  ⟨⟨1220885074, 9663676416⟩, 30, [], 30⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1220885074 9663676416 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 1060229 (mod 8388608): B = 1221383890 (mod 9663676416), clock 30, endpoint 146897246 + 1162261467 z. -/
def route566 : Chain :=
  ⟨⟨1221383890, 9663676416⟩, 30, [], 30⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1221383890 9663676416 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 1060343 (mod 8388608): B = 1221515218 (mod 9663676416), clock 30, endpoint 146913041 + 1162261467 z. -/
def route567 : Chain :=
  ⟨⟨1221515218, 9663676416⟩, 30, [], 30⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1221515218 9663676416 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 1060457 (mod 8388608): B = 1221646546 (mod 9663676416), clock 30, endpoint 146928836 + 1162261467 z. -/
def route568 : Chain :=
  ⟨⟨1221646546, 9663676416⟩, 30, [], 30⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1221646546 9663676416 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 1060592 (mod 8388608): B = 1221802066 (mod 9663676416), clock 30, endpoint 16327505 + 129140163 z. -/
def route569 : Chain :=
  ⟨⟨1221802066, 9663676416⟩, 30, [], 30⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1221802066 9663676416 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 1061719 (mod 8388608): B = 1223100370 (mod 9663676416), clock 30, endpoint 147103688 + 1162261467 z. -/
def route570 : Chain :=
  ⟨⟨1223100370, 9663676416⟩, 30, [], 30⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1223100370 9663676416 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 1062015 (mod 8388608): B = 1223441362 (mod 9663676416), clock 30, endpoint 147144701 + 1162261467 z. -/
def route571 : Chain :=
  ⟨⟨1223441362, 9663676416⟩, 30, [], 30⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1223441362 9663676416 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 1062485 (mod 8388608): B = 1223982802 (mod 9663676416), clock 30, endpoint 16356647 + 129140163 z. -/
def route572 : Chain :=
  ⟨⟨1223982802, 9663676416⟩, 30, [], 30⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1223982802 9663676416 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 1062827 (mod 8388608): B = 1224376786 (mod 9663676416), clock 30, endpoint 16361912 + 129140163 z. -/
def route573 : Chain :=
  ⟨⟨1224376786, 9663676416⟩, 30, [], 30⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1224376786 9663676416 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 1063262 (mod 8388608): B = 1224877906 (mod 9663676416), clock 30, endpoint 1325857268 + 10460353203 z. -/
def route574 : Chain :=
  ⟨⟨1224877906, 9663676416⟩, 30, [], 30⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1224877906 9663676416 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 1063525 (mod 8388608): B = 1225180882 (mod 9663676416), clock 30, endpoint 16372658 + 129140163 z. -/
def route575 : Chain :=
  ⟨⟨1225180882, 9663676416⟩, 30, [], 30⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1225180882 9663676416 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 1063571 (mod 8388608): B = 1225233874 (mod 9663676416), clock 30, endpoint 147360287 + 1162261467 z. -/
def route576 : Chain :=
  ⟨⟨1225233874, 9663676416⟩, 30, [], 30⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1225233874 9663676416 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 1064751 (mod 8388608): B = 1226593234 (mod 9663676416), clock 30, endpoint 147523781 + 1162261467 z. -/
def route577 : Chain :=
  ⟨⟨1226593234, 9663676416⟩, 30, [], 30⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1226593234 9663676416 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 1064803 (mod 8388608): B = 1226653138 (mod 9663676416), clock 30, endpoint 16392332 + 129140163 z. -/
def route578 : Chain :=
  ⟨⟨1226653138, 9663676416⟩, 30, [], 30⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1226653138 9663676416 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 1064808 (mod 8388608): B = 1226658898 (mod 9663676416), clock 30, endpoint 49177226 + 387420489 z. -/
def route579 : Chain :=
  ⟨⟨1226658898, 9663676416⟩, 30, [], 30⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1226658898 9663676416 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 1064884 (mod 8388608): B = 1226746450 (mod 9663676416), clock 30, endpoint 49180736 + 387420489 z. -/
def route580 : Chain :=
  ⟨⟨1226746450, 9663676416⟩, 30, [], 30⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1226746450 9663676416 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 1065373 (mod 8388608): B = 1227309778 (mod 9663676416), clock 30, endpoint 16401107 + 129140163 z. -/
def route581 : Chain :=
  ⟨⟨1227309778, 9663676416⟩, 30, [], 30⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1227309778 9663676416 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 1065418 (mod 8388608): B = 1227361618 (mod 9663676416), clock 30, endpoint 147616193 + 1162261467 z. -/
def route582 : Chain :=
  ⟨⟨1227361618, 9663676416⟩, 30, [], 30⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1227361618 9663676416 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 1065713 (mod 8388608): B = 1227701458 (mod 9663676416), clock 30, endpoint 442971200 + 3486784401 z. -/
def route583 : Chain :=
  ⟨⟨1227701458, 9663676416⟩, 30, [], 30⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1227701458 9663676416 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 1065744 (mod 8388608): B = 1227737170 (mod 9663676416), clock 30, endpoint 147661361 + 1162261467 z. -/
def route584 : Chain :=
  ⟨⟨1227737170, 9663676416⟩, 30, [], 30⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1227737170 9663676416 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 1066019 (mod 8388608): B = 1228053970 (mod 9663676416), clock 30, endpoint 16411052 + 129140163 z. -/
def route585 : Chain :=
  ⟨⟨1228053970, 9663676416⟩, 30, [], 30⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1228053970 9663676416 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 1066118 (mod 8388608): B = 1228168018 (mod 9663676416), clock 30, endpoint 5470859 + 43046721 z. -/
def route586 : Chain :=
  ⟨⟨1228168018, 9663676416⟩, 30, [], 30⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1228168018 9663676416 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 1066222 (mod 8388608): B = 1228287826 (mod 9663676416), clock 30, endpoint 49242530 + 387420489 z. -/
def route587 : Chain :=
  ⟨⟨1228287826, 9663676416⟩, 30, [], 30⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1228287826 9663676416 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 1066640 (mod 8388608): B = 1228769362 (mod 9663676416), clock 30, endpoint 49261835 + 387420489 z. -/
def route588 : Chain :=
  ⟨⟨1228769362, 9663676416⟩, 30, [], 30⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1228769362 9663676416 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 1066969 (mod 8388608): B = 1229148370 (mod 9663676416), clock 30, endpoint 16425677 + 129140163 z. -/
def route589 : Chain :=
  ⟨⟨1229148370, 9663676416⟩, 30, [], 30⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1229148370 9663676416 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 1067062 (mod 8388608): B = 1229255506 (mod 9663676416), clock 30, endpoint 147843974 + 1162261467 z. -/
def route590 : Chain :=
  ⟨⟨1229255506, 9663676416⟩, 30, [], 30⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1229255506 9663676416 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 1067653 (mod 8388608): B = 1229936338 (mod 9663676416), clock 30, endpoint 16436207 + 129140163 z. -/
def route591 : Chain :=
  ⟨⟨1229936338, 9663676416⟩, 30, [], 30⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1229936338 9663676416 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 1067974 (mod 8388608): B = 1230306130 (mod 9663676416), clock 30, endpoint 147970334 + 1162261467 z. -/
def route592 : Chain :=
  ⟨⟨1230306130, 9663676416⟩, 30, [], 30⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1230306130 9663676416 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 1068190 (mod 8388608): B = 1230554962 (mod 9663676416), clock 30, endpoint 49333421 + 387420489 z. -/
def route593 : Chain :=
  ⟨⟨1230554962, 9663676416⟩, 30, [], 30⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1230554962 9663676416 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 1068677 (mod 8388608): B = 1231115986 (mod 9663676416), clock 30, endpoint 444203210 + 3486784401 z. -/
def route594 : Chain :=
  ⟨⟨1231115986, 9663676416⟩, 30, [], 30⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1231115986 9663676416 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 1068679 (mod 8388608): B = 1231118290 (mod 9663676416), clock 30, endpoint 16452002 + 129140163 z. -/
def route595 : Chain :=
  ⟨⟨1231118290, 9663676416⟩, 30, [], 30⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1231118290 9663676416 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 1068793 (mod 8388608): B = 1231249618 (mod 9663676416), clock 30, endpoint 16453757 + 129140163 z. -/
def route596 : Chain :=
  ⟨⟨1231249618, 9663676416⟩, 30, [], 30⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1231249618 9663676416 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 1068980 (mod 8388608): B = 1231465042 (mod 9663676416), clock 30, endpoint 148109717 + 1162261467 z. -/
def route597 : Chain :=
  ⟨⟨1231465042, 9663676416⟩, 30, [], 30⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1231465042 9663676416 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 1069076 (mod 8388608): B = 1231575634 (mod 9663676416), clock 30, endpoint 148123019 + 1162261467 z. -/
def route598 : Chain :=
  ⟨⟨1231575634, 9663676416⟩, 30, [], 30⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1231575634 9663676416 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 1069848 (mod 8388608): B = 1232464978 (mod 9663676416), clock 30, endpoint 444689939 + 3486784401 z. -/
def route599 : Chain :=
  ⟨⟨1232464978, 9663676416⟩, 30, [], 30⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1232464978 9663676416 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 1069926 (mod 8388608): B = 1232554834 (mod 9663676416), clock 30, endpoint 16471199 + 129140163 z. -/
def route600 : Chain :=
  ⟨⟨1232554834, 9663676416⟩, 30, [], 30⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1232554834 9663676416 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 1070708 (mod 8388608): B = 1233455698 (mod 9663676416), clock 30, endpoint 148349135 + 1162261467 z. -/
def route601 : Chain :=
  ⟨⟨1233455698, 9663676416⟩, 30, [], 30⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1233455698 9663676416 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 1070936 (mod 8388608): B = 1233718354 (mod 9663676416), clock 30, endpoint 148380725 + 1162261467 z. -/
def route602 : Chain :=
  ⟨⟨1233718354, 9663676416⟩, 30, [], 30⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1233718354 9663676416 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 1070994 (mod 8388608): B = 1233785170 (mod 9663676416), clock 30, endpoint 445166282 + 3486784401 z. -/
def route603 : Chain :=
  ⟨⟨1233785170, 9663676416⟩, 30, [], 30⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1233785170 9663676416 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 1071026 (mod 8388608): B = 1233822034 (mod 9663676416), clock 30, endpoint 445179584 + 3486784401 z. -/
def route604 : Chain :=
  ⟨⟨1233822034, 9663676416⟩, 30, [], 30⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1233822034 9663676416 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 1071235 (mod 8388608): B = 1234062802 (mod 9663676416), clock 30, endpoint 1335799370 + 10460353203 z. -/
def route605 : Chain :=
  ⟨⟨1234062802, 9663676416⟩, 30, [], 30⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1234062802 9663676416 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 1071740 (mod 8388608): B = 1234644562 (mod 9663676416), clock 30, endpoint 49497374 + 387420489 z. -/
def route606 : Chain :=
  ⟨⟨1234644562, 9663676416⟩, 30, [], 30⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1234644562 9663676416 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 1071800 (mod 8388608): B = 1234713682 (mod 9663676416), clock 30, endpoint 148500434 + 1162261467 z. -/
def route607 : Chain :=
  ⟨⟨1234713682, 9663676416⟩, 30, [], 30⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1234713682 9663676416 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 1071811 (mod 8388608): B = 1234726354 (mod 9663676416), clock 30, endpoint 5500073 + 43046721 z. -/
def route608 : Chain :=
  ⟨⟨1234726354, 9663676416⟩, 30, [], 30⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1234726354 9663676416 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 1071864 (mod 8388608): B = 1234787410 (mod 9663676416), clock 30, endpoint 16501034 + 129140163 z. -/
def route609 : Chain :=
  ⟨⟨1234787410, 9663676416⟩, 30, [], 30⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1234787410 9663676416 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 1072147 (mod 8388608): B = 1235113426 (mod 9663676416), clock 30, endpoint 1336936610 + 10460353203 z. -/
def route610 : Chain :=
  ⟨⟨1235113426, 9663676416⟩, 30, [], 30⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1235113426 9663676416 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 1073591 (mod 8388608): B = 1236776914 (mod 9663676416), clock 30, endpoint 148748582 + 1162261467 z. -/
def route611 : Chain :=
  ⟨⟨1236776914, 9663676416⟩, 30, [], 30⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1236776914 9663676416 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 1074225 (mod 8388608): B = 1237507282 (mod 9663676416), clock 30, endpoint 49612142 + 387420489 z. -/
def route612 : Chain :=
  ⟨⟨1237507282, 9663676416⟩, 30, [], 30⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1237507282 9663676416 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 1074339 (mod 8388608): B = 1237638610 (mod 9663676416), clock 30, endpoint 49617407 + 387420489 z. -/
def route613 : Chain :=
  ⟨⟨1237638610, 9663676416⟩, 30, [], 30⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1237638610 9663676416 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 1074726 (mod 8388608): B = 1238084434 (mod 9663676416), clock 30, endpoint 49635281 + 387420489 z. -/
def route614 : Chain :=
  ⟨⟨1238084434, 9663676416⟩, 30, [], 30⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1238084434 9663676416 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 1074942 (mod 8388608): B = 1238333266 (mod 9663676416), clock 30, endpoint 16548419 + 129140163 z. -/
def route615 : Chain :=
  ⟨⟨1238333266, 9663676416⟩, 30, [], 30⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1238333266 9663676416 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 1075263 (mod 8388608): B = 1238703058 (mod 9663676416), clock 30, endpoint 148980242 + 1162261467 z. -/
def route616 : Chain :=
  ⟨⟨1238703058, 9663676416⟩, 30, [], 30⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1238703058 9663676416 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 1075400 (mod 8388608): B = 1238860882 (mod 9663676416), clock 30, endpoint 148999223 + 1162261467 z. -/
def route617 : Chain :=
  ⟨⟨1238860882, 9663676416⟩, 30, [], 30⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1238860882 9663676416 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 1075608 (mod 8388608): B = 1239100498 (mod 9663676416), clock 30, endpoint 1341252371 + 10460353203 z. -/
def route618 : Chain :=
  ⟨⟨1239100498, 9663676416⟩, 30, [], 30⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1239100498 9663676416 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 1076030 (mod 8388608): B = 1239586642 (mod 9663676416), clock 30, endpoint 149086514 + 1162261467 z. -/
def route619 : Chain :=
  ⟨⟨1239586642, 9663676416⟩, 30, [], 30⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1239586642 9663676416 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 1076094 (mod 8388608): B = 1239660370 (mod 9663676416), clock 30, endpoint 49698461 + 387420489 z. -/
def route620 : Chain :=
  ⟨⟨1239660370, 9663676416⟩, 30, [], 30⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1239660370 9663676416 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 1076274 (mod 8388608): B = 1239867730 (mod 9663676416), clock 30, endpoint 149120318 + 1162261467 z. -/
def route621 : Chain :=
  ⟨⟨1239867730, 9663676416⟩, 30, [], 30⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1239867730 9663676416 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 1076631 (mod 8388608): B = 1240278994 (mod 9663676416), clock 30, endpoint 149169782 + 1162261467 z. -/
def route622 : Chain :=
  ⟨⟨1240278994, 9663676416⟩, 30, [], 30⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1240278994 9663676416 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 1076731 (mod 8388608): B = 1240394194 (mod 9663676416), clock 30, endpoint 49727879 + 387420489 z. -/
def route623 : Chain :=
  ⟨⟨1240394194, 9663676416⟩, 30, [], 30⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1240394194 9663676416 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 1076840 (mod 8388608): B = 1240519762 (mod 9663676416), clock 30, endpoint 49732913 + 387420489 z. -/
def route624 : Chain :=
  ⟨⟨1240519762, 9663676416⟩, 30, [], 30⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1240519762 9663676416 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 1076963 (mod 8388608): B = 1240661458 (mod 9663676416), clock 30, endpoint 16579532 + 129140163 z. -/
def route625 : Chain :=
  ⟨⟨1240661458, 9663676416⟩, 30, [], 30⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1240661458 9663676416 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 1077525 (mod 8388608): B = 1241308882 (mod 9663676416), clock 30, endpoint 5529395 + 43046721 z. -/
def route626 : Chain :=
  ⟨⟨1241308882, 9663676416⟩, 30, [], 30⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1241308882 9663676416 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 1077615 (mod 8388608): B = 1241412562 (mod 9663676416), clock 30, endpoint 49768706 + 387420489 z. -/
def route627 : Chain :=
  ⟨⟨1241412562, 9663676416⟩, 30, [], 30⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1241412562 9663676416 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 1077619 (mod 8388608): B = 1241417170 (mod 9663676416), clock 30, endpoint 149306672 + 1162261467 z. -/
def route628 : Chain :=
  ⟨⟨1241417170, 9663676416⟩, 30, [], 30⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1241417170 9663676416 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 1077661 (mod 8388608): B = 1241465554 (mod 9663676416), clock 30, endpoint 16590278 + 129140163 z. -/
def route629 : Chain :=
  ⟨⟨1241465554, 9663676416⟩, 30, [], 30⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1241465554 9663676416 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 1078431 (mod 8388608): B = 1242352594 (mod 9663676416), clock 30, endpoint 16602131 + 129140163 z. -/
def route630 : Chain :=
  ⟨⟨1242352594, 9663676416⟩, 30, [], 30⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1242352594 9663676416 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 1078583 (mod 8388608): B = 1242527698 (mod 9663676416), clock 30, endpoint 16604471 + 129140163 z. -/
def route631 : Chain :=
  ⟨⟨1242527698, 9663676416⟩, 30, [], 30⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1242527698 9663676416 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 1078695 (mod 8388608): B = 1242656722 (mod 9663676416), clock 30, endpoint 4035305324 + 31381059609 z. -/
def route632 : Chain :=
  ⟨⟨1242656722, 9663676416⟩, 30, [], 30⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1242656722 9663676416 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 1079347 (mod 8388608): B = 1243407826 (mod 9663676416), clock 30, endpoint 448638266 + 3486784401 z. -/
def route633 : Chain :=
  ⟨⟨1243407826, 9663676416⟩, 30, [], 30⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1243407826 9663676416 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 1079550 (mod 8388608): B = 1243641682 (mod 9663676416), clock 30, endpoint 1346167937 + 10460353203 z. -/
def route634 : Chain :=
  ⟨⟨1243641682, 9663676416⟩, 30, [], 30⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1243641682 9663676416 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 1079685 (mod 8388608): B = 1243797202 (mod 9663676416), clock 30, endpoint 16621436 + 129140163 z. -/
def route635 : Chain :=
  ⟨⟨1243797202, 9663676416⟩, 30, [], 30⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1243797202 9663676416 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 1079699 (mod 8388608): B = 1243813330 (mod 9663676416), clock 30, endpoint 16621652 + 129140163 z. -/
def route636 : Chain :=
  ⟨⟨1243813330, 9663676416⟩, 30, [], 30⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1243813330 9663676416 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 1080065 (mod 8388608): B = 1244234962 (mod 9663676416), clock 30, endpoint 16627286 + 129140163 z. -/
def route637 : Chain :=
  ⟨⟨1244234962, 9663676416⟩, 30, [], 30⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1244234962 9663676416 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 1080325 (mod 8388608): B = 1244534482 (mod 9663676416), clock 30, endpoint 149681594 + 1162261467 z. -/
def route638 : Chain :=
  ⟨⟨1244534482, 9663676416⟩, 30, [], 30⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1244534482 9663676416 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 1080640 (mod 8388608): B = 1244897362 (mod 9663676416), clock 30, endpoint 49908413 + 387420489 z. -/
def route639 : Chain :=
  ⟨⟨1244897362, 9663676416⟩, 30, [], 30⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1244897362 9663676416 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 1080703 (mod 8388608): B = 1244969938 (mod 9663676416), clock 30, endpoint 5545703 + 43046721 z. -/
def route640 : Chain :=
  ⟨⟨1244969938, 9663676416⟩, 30, [], 30⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1244969938 9663676416 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 1080913 (mod 8388608): B = 1245211858 (mod 9663676416), clock 30, endpoint 149763062 + 1162261467 z. -/
def route641 : Chain :=
  ⟨⟨1245211858, 9663676416⟩, 30, [], 30⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1245211858 9663676416 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 1080968 (mod 8388608): B = 1245275218 (mod 9663676416), clock 30, endpoint 149770682 + 1162261467 z. -/
def route642 : Chain :=
  ⟨⟨1245275218, 9663676416⟩, 30, [], 30⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1245275218 9663676416 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 1081203 (mod 8388608): B = 1245545938 (mod 9663676416), clock 30, endpoint 449409728 + 3486784401 z. -/
def route643 : Chain :=
  ⟨⟨1245545938, 9663676416⟩, 30, [], 30⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1245545938 9663676416 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 1081226 (mod 8388608): B = 1245572434 (mod 9663676416), clock 30, endpoint 449419286 + 3486784401 z. -/
def route644 : Chain :=
  ⟨⟨1245572434, 9663676416⟩, 30, [], 30⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1245572434 9663676416 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 1081415 (mod 8388608): B = 1245790162 (mod 9663676416), clock 30, endpoint 5549357 + 43046721 z. -/
def route645 : Chain :=
  ⟨⟨1245790162, 9663676416⟩, 30, [], 30⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1245790162 9663676416 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 1081982 (mod 8388608): B = 1246443346 (mod 9663676416), clock 30, endpoint 149911175 + 1162261467 z. -/
def route646 : Chain :=
  ⟨⟨1246443346, 9663676416⟩, 30, [], 30⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1246443346 9663676416 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 1082008 (mod 8388608): B = 1246473298 (mod 9663676416), clock 30, endpoint 49971593 + 387420489 z. -/
def route647 : Chain :=
  ⟨⟨1246473298, 9663676416⟩, 30, [], 30⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1246473298 9663676416 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 1082117 (mod 8388608): B = 1246598866 (mod 9663676416), clock 30, endpoint 16658876 + 129140163 z. -/
def route648 : Chain :=
  ⟨⟨1246598866, 9663676416⟩, 30, [], 30⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1246598866 9663676416 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 1082324 (mod 8388608): B = 1246837330 (mod 9663676416), clock 30, endpoint 149958560 + 1162261467 z. -/
def route649 : Chain :=
  ⟨⟨1246837330, 9663676416⟩, 30, [], 30⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1246837330 9663676416 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 1082488 (mod 8388608): B = 1247026258 (mod 9663676416), clock 30, endpoint 149981282 + 1162261467 z. -/
def route650 : Chain :=
  ⟨⟨1247026258, 9663676416⟩, 30, [], 30⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1247026258 9663676416 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 1082687 (mod 8388608): B = 1247255506 (mod 9663676416), clock 30, endpoint 16667651 + 129140163 z. -/
def route651 : Chain :=
  ⟨⟨1247255506, 9663676416⟩, 30, [], 30⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1247255506 9663676416 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 1082890 (mod 8388608): B = 1247489362 (mod 9663676416), clock 30, endpoint 50012327 + 387420489 z. -/
def route652 : Chain :=
  ⟨⟨1247489362, 9663676416⟩, 30, [], 30⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1247489362 9663676416 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 1082894 (mod 8388608): B = 1247493970 (mod 9663676416), clock 30, endpoint 150037535 + 1162261467 z. -/
def route653 : Chain :=
  ⟨⟨1247493970, 9663676416⟩, 30, [], 30⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1247493970 9663676416 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 1083350 (mod 8388608): B = 1248019282 (mod 9663676416), clock 30, endpoint 150100715 + 1162261467 z. -/
def route654 : Chain :=
  ⟨⟨1248019282, 9663676416⟩, 30, [], 30⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1248019282 9663676416 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 1083650 (mod 8388608): B = 1248364882 (mod 9663676416), clock 30, endpoint 50047427 + 387420489 z. -/
def route655 : Chain :=
  ⟨⟨1248364882, 9663676416⟩, 30, [], 30⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1248364882 9663676416 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 1083928 (mod 8388608): B = 1248685138 (mod 9663676416), clock 30, endpoint 150180797 + 1162261467 z. -/
def route656 : Chain :=
  ⟨⟨1248685138, 9663676416⟩, 30, [], 30⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1248685138 9663676416 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 1083999 (mod 8388608): B = 1248766930 (mod 9663676416), clock 30, endpoint 1351715708 + 10460353203 z. -/
def route657 : Chain :=
  ⟨⟨1248766930, 9663676416⟩, 30, [], 30⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1248766930 9663676416 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 1084486 (mod 8388608): B = 1249327954 (mod 9663676416), clock 30, endpoint 50086037 + 387420489 z. -/
def route658 : Chain :=
  ⟨⟨1249327954, 9663676416⟩, 30, [], 30⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1249327954 9663676416 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 1085007 (mod 8388608): B = 1249928146 (mod 9663676416), clock 30, endpoint 150330296 + 1162261467 z. -/
def route659 : Chain :=
  ⟨⟨1249928146, 9663676416⟩, 30, [], 30⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1249928146 9663676416 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 1085816 (mod 8388608): B = 1250860114 (mod 9663676416), clock 30, endpoint 50147462 + 387420489 z. -/
def route660 : Chain :=
  ⟨⟨1250860114, 9663676416⟩, 30, [], 30⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1250860114 9663676416 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 1086254 (mod 8388608): B = 1251364690 (mod 9663676416), clock 30, endpoint 451509209 + 3486784401 z. -/
def route661 : Chain :=
  ⟨⟨1251364690, 9663676416⟩, 30, [], 30⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1251364690 9663676416 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 1086350 (mod 8388608): B = 1251475282 (mod 9663676416), clock 30, endpoint 150516371 + 1162261467 z. -/
def route662 : Chain :=
  ⟨⟨1251475282, 9663676416⟩, 30, [], 30⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1251475282 9663676416 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 1086518 (mod 8388608): B = 1251668818 (mod 9663676416), clock 30, endpoint 16726628 + 129140163 z. -/
def route663 : Chain :=
  ⟨⟨1251668818, 9663676416⟩, 30, [], 30⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1251668818 9663676416 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 1086676 (mod 8388608): B = 1251850834 (mod 9663676416), clock 30, endpoint 150561539 + 1162261467 z. -/
def route664 : Chain :=
  ⟨⟨1251850834, 9663676416⟩, 30, [], 30⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1251850834 9663676416 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 1087138 (mod 8388608): B = 1252383058 (mod 9663676416), clock 30, endpoint 50208518 + 387420489 z. -/
def route665 : Chain :=
  ⟨⟨1252383058, 9663676416⟩, 30, [], 30⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1252383058 9663676416 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 1087529 (mod 8388608): B = 1252833490 (mod 9663676416), clock 30, endpoint 5580731 + 43046721 z. -/
def route666 : Chain :=
  ⟨⟨1252833490, 9663676416⟩, 30, [], 30⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1252833490 9663676416 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 1088304 (mod 8388608): B = 1253726290 (mod 9663676416), clock 30, endpoint 16754123 + 129140163 z. -/
def route667 : Chain :=
  ⟨⟨1253726290, 9663676416⟩, 30, [], 30⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1253726290 9663676416 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 1088544 (mod 8388608): B = 1254002770 (mod 9663676416), clock 30, endpoint 150820355 + 1162261467 z. -/
def route668 : Chain :=
  ⟨⟨1254002770, 9663676416⟩, 30, [], 30⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1254002770 9663676416 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 1088606 (mod 8388608): B = 1254074194 (mod 9663676416), clock 30, endpoint 452486837 + 3486784401 z. -/
def route669 : Chain :=
  ⟨⟨1254074194, 9663676416⟩, 30, [], 30⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1254074194 9663676416 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 1088613 (mod 8388608): B = 1254082258 (mod 9663676416), clock 30, endpoint 50276639 + 387420489 z. -/
def route670 : Chain :=
  ⟨⟨1254082258, 9663676416⟩, 30, [], 30⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1254082258 9663676416 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 1088848 (mod 8388608): B = 1254352978 (mod 9663676416), clock 30, endpoint 50287493 + 387420489 z. -/
def route671 : Chain :=
  ⟨⟨1254352978, 9663676416⟩, 30, [], 30⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1254352978 9663676416 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 1089183 (mod 8388608): B = 1254738898 (mod 9663676416), clock 30, endpoint 50302964 + 387420489 z. -/
def route672 : Chain :=
  ⟨⟨1254738898, 9663676416⟩, 30, [], 30⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1254738898 9663676416 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 1089259 (mod 8388608): B = 1254826450 (mod 9663676416), clock 30, endpoint 50306474 + 387420489 z. -/
def route673 : Chain :=
  ⟨⟨1254826450, 9663676416⟩, 30, [], 30⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1254826450 9663676416 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 1089487 (mod 8388608): B = 1255089106 (mod 9663676416), clock 30, endpoint 50317004 + 387420489 z. -/
def route674 : Chain :=
  ⟨⟨1255089106, 9663676416⟩, 30, [], 30⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1255089106 9663676416 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 1089862 (mod 8388608): B = 1255521106 (mod 9663676416), clock 30, endpoint 16778108 + 129140163 z. -/
def route675 : Chain :=
  ⟨⟨1255521106, 9663676416⟩, 30, [], 30⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1255521106 9663676416 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 1090483 (mod 8388608): B = 1256236498 (mod 9663676416), clock 30, endpoint 50363003 + 387420489 z. -/
def route676 : Chain :=
  ⟨⟨1256236498, 9663676416⟩, 30, [], 30⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1256236498 9663676416 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 1090551 (mod 8388608): B = 1256314834 (mod 9663676416), clock 30, endpoint 50366144 + 387420489 z. -/
def route677 : Chain :=
  ⟨⟨1256314834, 9663676416⟩, 30, [], 30⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1256314834 9663676416 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 1090776 (mod 8388608): B = 1256574034 (mod 9663676416), clock 30, endpoint 151129604 + 1162261467 z. -/
def route678 : Chain :=
  ⟨⟨1256574034, 9663676416⟩, 30, [], 30⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1256574034 9663676416 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 1090855 (mod 8388608): B = 1256665042 (mod 9663676416), clock 30, endpoint 50380184 + 387420489 z. -/
def route679 : Chain :=
  ⟨⟨1256665042, 9663676416⟩, 30, [], 30⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1256665042 9663676416 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 1091427 (mod 8388608): B = 1257323986 (mod 9663676416), clock 30, endpoint 16802201 + 129140163 z. -/
def route680 : Chain :=
  ⟨⟨1257323986, 9663676416⟩, 30, [], 30⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1257323986 9663676416 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 1091433 (mod 8388608): B = 1257330898 (mod 9663676416), clock 30, endpoint 50406878 + 387420489 z. -/
def route681 : Chain :=
  ⟨⟨1257330898, 9663676416⟩, 30, [], 30⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1257330898 9663676416 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 1091539 (mod 8388608): B = 1257453010 (mod 9663676416), clock 30, endpoint 50411774 + 387420489 z. -/
def route682 : Chain :=
  ⟨⟨1257453010, 9663676416⟩, 30, [], 30⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1257453010 9663676416 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 1091688 (mod 8388608): B = 1257624658 (mod 9663676416), clock 30, endpoint 151255964 + 1162261467 z. -/
def route683 : Chain :=
  ⟨⟨1257624658, 9663676416⟩, 30, [], 30⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1257624658 9663676416 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 1091726 (mod 8388608): B = 1257668434 (mod 9663676416), clock 30, endpoint 151261229 + 1162261467 z. -/
def route684 : Chain :=
  ⟨⟨1257668434, 9663676416⟩, 30, [], 30⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1257668434 9663676416 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 1091882 (mod 8388608): B = 1257848146 (mod 9663676416), clock 30, endpoint 453848528 + 3486784401 z. -/
def route685 : Chain :=
  ⟨⟨1257848146, 9663676416⟩, 30, [], 30⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1257848146 9663676416 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 1092231 (mod 8388608): B = 1258250194 (mod 9663676416), clock 30, endpoint 50443733 + 387420489 z. -/
def route686 : Chain :=
  ⟨⟨1258250194, 9663676416⟩, 30, [], 30⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1258250194 9663676416 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 1092431 (mod 8388608): B = 1258480594 (mod 9663676416), clock 30, endpoint 5605886 + 43046721 z. -/
def route687 : Chain :=
  ⟨⟨1258480594, 9663676416⟩, 30, [], 30⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1258480594 9663676416 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 1092558 (mod 8388608): B = 1258626898 (mod 9663676416), clock 30, endpoint 50458835 + 387420489 z. -/
def route688 : Chain :=
  ⟨⟨1258626898, 9663676416⟩, 30, [], 30⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1258626898 9663676416 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 1092638 (mod 8388608): B = 1258719058 (mod 9663676416), clock 30, endpoint 151387589 + 1162261467 z. -/
def route689 : Chain :=
  ⟨⟨1258719058, 9663676416⟩, 30, [], 30⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1258719058 9663676416 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 1092672 (mod 8388608): B = 1258758226 (mod 9663676416), clock 30, endpoint 50464100 + 387420489 z. -/
def route690 : Chain :=
  ⟨⟨1258758226, 9663676416⟩, 30, [], 30⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1258758226 9663676416 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 1093021 (mod 8388608): B = 1259160274 (mod 9663676416), clock 30, endpoint 50480219 + 387420489 z. -/
def route691 : Chain :=
  ⟨⟨1259160274, 9663676416⟩, 30, [], 30⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1259160274 9663676416 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 1093481 (mod 8388608): B = 1259690194 (mod 9663676416), clock 30, endpoint 151504388 + 1162261467 z. -/
def route692 : Chain :=
  ⟨⟨1259690194, 9663676416⟩, 30, [], 30⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1259690194 9663676416 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 1093583 (mod 8388608): B = 1259807698 (mod 9663676416), clock 30, endpoint 151518521 + 1162261467 z. -/
def route693 : Chain :=
  ⟨⟨1259807698, 9663676416⟩, 30, [], 30⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1259807698 9663676416 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 1093665 (mod 8388608): B = 1259902162 (mod 9663676416), clock 30, endpoint 50509961 + 387420489 z. -/
def route694 : Chain :=
  ⟨⟨1259902162, 9663676416⟩, 30, [], 30⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1259902162 9663676416 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 1093702 (mod 8388608): B = 1259944786 (mod 9663676416), clock 30, endpoint 151535009 + 1162261467 z. -/
def route695 : Chain :=
  ⟨⟨1259944786, 9663676416⟩, 30, [], 30⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1259944786 9663676416 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 1093763 (mod 8388608): B = 1260015058 (mod 9663676416), clock 30, endpoint 151543460 + 1162261467 z. -/
def route696 : Chain :=
  ⟨⟨1260015058, 9663676416⟩, 30, [], 30⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1260015058 9663676416 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 1094483 (mod 8388608): B = 1260844498 (mod 9663676416), clock 30, endpoint 5616416 + 43046721 z. -/
def route697 : Chain :=
  ⟨⟨1260844498, 9663676416⟩, 30, [], 30⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1260844498 9663676416 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 1094491 (mod 8388608): B = 1260853714 (mod 9663676416), clock 30, endpoint 16849370 + 129140163 z. -/
def route698 : Chain :=
  ⟨⟨1260853714, 9663676416⟩, 30, [], 30⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1260853714 9663676416 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 1095099 (mod 8388608): B = 1261554130 (mod 9663676416), clock 30, endpoint 16858730 + 129140163 z. -/
def route699 : Chain :=
  ⟨⟨1261554130, 9663676416⟩, 30, [], 30⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1261554130 9663676416 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 1095591 (mod 8388608): B = 1262120914 (mod 9663676416), clock 30, endpoint 455390201 + 3486784401 z. -/
def route700 : Chain :=
  ⟨⟨1262120914, 9663676416⟩, 30, [], 30⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1262120914 9663676416 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 1095783 (mod 8388608): B = 1262342098 (mod 9663676416), clock 30, endpoint 16869260 + 129140163 z. -/
def route701 : Chain :=
  ⟨⟨1262342098, 9663676416⟩, 30, [], 30⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1262342098 9663676416 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 1096467 (mod 8388608): B = 1263130066 (mod 9663676416), clock 30, endpoint 16879790 + 129140163 z. -/
def route702 : Chain :=
  ⟨⟨1263130066, 9663676416⟩, 30, [], 30⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1263130066 9663676416 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 1096533 (mod 8388608): B = 1263206098 (mod 9663676416), clock 30, endpoint 50642417 + 387420489 z. -/
def route703 : Chain :=
  ⟨⟨1263206098, 9663676416⟩, 30, [], 30⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1263206098 9663676416 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 1096809 (mod 8388608): B = 1263524050 (mod 9663676416), clock 30, endpoint 16885055 + 129140163 z. -/
def route704 : Chain :=
  ⟨⟨1263524050, 9663676416⟩, 30, [], 30⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1263524050 9663676416 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 1097118 (mod 8388608): B = 1263880018 (mod 9663676416), clock 30, endpoint 50669435 + 387420489 z. -/
def route705 : Chain :=
  ⟨⟨1263880018, 9663676416⟩, 30, [], 30⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1263880018 9663676416 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 1097605 (mod 8388608): B = 1264441042 (mod 9663676416), clock 30, endpoint 4106046026 + 31381059609 z. -/
def route706 : Chain :=
  ⟨⟨1264441042, 9663676416⟩, 30, [], 30⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1264441042 9663676416 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 1097918 (mod 8388608): B = 1264801618 (mod 9663676416), clock 30, endpoint 16902128 + 129140163 z. -/
def route707 : Chain :=
  ⟨⟨1264801618, 9663676416⟩, 30, [], 30⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1264801618 9663676416 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 1098131 (mod 8388608): B = 1265046994 (mod 9663676416), clock 30, endpoint 5635136 + 43046721 z. -/
def route708 : Chain :=
  ⟨⟨1265046994, 9663676416⟩, 30, [], 30⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1265046994 9663676416 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 1098232 (mod 8388608): B = 1265163346 (mod 9663676416), clock 30, endpoint 152162651 + 1162261467 z. -/
def route709 : Chain :=
  ⟨⟨1265163346, 9663676416⟩, 30, [], 30⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1265163346 9663676416 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 1098478 (mod 8388608): B = 1265446738 (mod 9663676416), clock 30, endpoint 152196734 + 1162261467 z. -/
def route710 : Chain :=
  ⟨⟨1265446738, 9663676416⟩, 30, [], 30⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1265446738 9663676416 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 1098488 (mod 8388608): B = 1265458258 (mod 9663676416), clock 30, endpoint 152198120 + 1162261467 z. -/
def route711 : Chain :=
  ⟨⟨1265458258, 9663676416⟩, 30, [], 30⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1265458258 9663676416 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 1098612 (mod 8388608): B = 1265601106 (mod 9663676416), clock 30, endpoint 152215301 + 1162261467 z. -/
def route712 : Chain :=
  ⟨⟨1265601106, 9663676416⟩, 30, [], 30⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1265601106 9663676416 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 1098615 (mod 8388608): B = 1265604562 (mod 9663676416), clock 30, endpoint 5637620 + 43046721 z. -/
def route713 : Chain :=
  ⟨⟨1265604562, 9663676416⟩, 30, [], 30⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1265604562 9663676416 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 1098706 (mod 8388608): B = 1265709394 (mod 9663676416), clock 30, endpoint 152228324 + 1162261467 z. -/
def route714 : Chain :=
  ⟨⟨1265709394, 9663676416⟩, 30, [], 30⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1265709394 9663676416 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 1098798 (mod 8388608): B = 1265815378 (mod 9663676416), clock 30, endpoint 50747024 + 387420489 z. -/
def route715 : Chain :=
  ⟨⟨1265815378, 9663676416⟩, 30, [], 30⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1265815378 9663676416 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 1098918 (mod 8388608): B = 1265953618 (mod 9663676416), clock 30, endpoint 152257697 + 1162261467 z. -/
def route716 : Chain :=
  ⟨⟨1265953618, 9663676416⟩, 30, [], 30⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1265953618 9663676416 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 1099064 (mod 8388608): B = 1266121810 (mod 9663676416), clock 30, endpoint 50759309 + 387420489 z. -/
def route717 : Chain :=
  ⟨⟨1266121810, 9663676416⟩, 30, [], 30⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1266121810 9663676416 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 1099390 (mod 8388608): B = 1266497362 (mod 9663676416), clock 30, endpoint 152323094 + 1162261467 z. -/
def route718 : Chain :=
  ⟨⟨1266497362, 9663676416⟩, 30, [], 30⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1266497362 9663676416 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 1099421 (mod 8388608): B = 1266533074 (mod 9663676416), clock 30, endpoint 50775797 + 387420489 z. -/
def route719 : Chain :=
  ⟨⟨1266533074, 9663676416⟩, 30, [], 30⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1266533074 9663676416 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 1100318 (mod 8388608): B = 1267566418 (mod 9663676416), clock 30, endpoint 50817224 + 387420489 z. -/
def route720 : Chain :=
  ⟨⟨1267566418, 9663676416⟩, 30, [], 30⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1267566418 9663676416 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 1101063 (mod 8388608): B = 1268424658 (mod 9663676416), clock 30, endpoint 50851631 + 387420489 z. -/
def route721 : Chain :=
  ⟨⟨1268424658, 9663676416⟩, 30, [], 30⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1268424658 9663676416 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 1101766 (mod 8388608): B = 1269234514 (mod 9663676416), clock 30, endpoint 152652296 + 1162261467 z. -/
def route722 : Chain :=
  ⟨⟨1269234514, 9663676416⟩, 30, [], 30⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1269234514 9663676416 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 1101816 (mod 8388608): B = 1269292114 (mod 9663676416), clock 30, endpoint 4121798987 + 31381059609 z. -/
def route723 : Chain :=
  ⟨⟨1269292114, 9663676416⟩, 30, [], 30⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1269292114 9663676416 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 1101903 (mod 8388608): B = 1269392338 (mod 9663676416), clock 30, endpoint 152671277 + 1162261467 z. -/
def route724 : Chain :=
  ⟨⟨1269392338, 9663676416⟩, 30, [], 30⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1269392338 9663676416 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 1102078 (mod 8388608): B = 1269593938 (mod 9663676416), clock 30, endpoint 152695523 + 1162261467 z. -/
def route725 : Chain :=
  ⟨⟨1269593938, 9663676416⟩, 30, [], 30⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1269593938 9663676416 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 1102296 (mod 8388608): B = 1269845074 (mod 9663676416), clock 30, endpoint 152725727 + 1162261467 z. -/
def route726 : Chain :=
  ⟨⟨1269845074, 9663676416⟩, 30, [], 30⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1269845074 9663676416 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 1102600 (mod 8388608): B = 1270195282 (mod 9663676416), clock 30, endpoint 152767847 + 1162261467 z. -/
def route727 : Chain :=
  ⟨⟨1270195282, 9663676416⟩, 30, [], 30⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1270195282 9663676416 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 1102888 (mod 8388608): B = 1270527058 (mod 9663676416), clock 30, endpoint 152807750 + 1162261467 z. -/
def route728 : Chain :=
  ⟨⟨1270527058, 9663676416⟩, 30, [], 30⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1270527058 9663676416 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 1103279 (mod 8388608): B = 1270977490 (mod 9663676416), clock 30, endpoint 1375757318 + 10460353203 z. -/
def route729 : Chain :=
  ⟨⟨1270977490, 9663676416⟩, 30, [], 30⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1270977490 9663676416 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 1104293 (mod 8388608): B = 1272145618 (mod 9663676416), clock 30, endpoint 51000806 + 387420489 z. -/
def route730 : Chain :=
  ⟨⟨1272145618, 9663676416⟩, 30, [], 30⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1272145618 9663676416 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 1104438 (mod 8388608): B = 1272312658 (mod 9663676416), clock 30, endpoint 459067520 + 3486784401 z. -/
def route731 : Chain :=
  ⟨⟨1272312658, 9663676416⟩, 30, [], 30⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1272312658 9663676416 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 1105050 (mod 8388608): B = 1273017682 (mod 9663676416), clock 30, endpoint 153107300 + 1162261467 z. -/
def route732 : Chain :=
  ⟨⟨1273017682, 9663676416⟩, 30, [], 30⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1273017682 9663676416 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 1105319 (mod 8388608): B = 1273327570 (mod 9663676416), clock 30, endpoint 51048191 + 387420489 z. -/
def route733 : Chain :=
  ⟨⟨1273327570, 9663676416⟩, 30, [], 30⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1273327570 9663676416 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 1106179 (mod 8388608): B = 1274318290 (mod 9663676416), clock 30, endpoint 153263726 + 1162261467 z. -/
def route734 : Chain :=
  ⟨⟨1274318290, 9663676416⟩, 30, [], 30⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1274318290 9663676416 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 1106687 (mod 8388608): B = 1274903506 (mod 9663676416), clock 30, endpoint 51111371 + 387420489 z. -/
def route735 : Chain :=
  ⟨⟨1274903506, 9663676416⟩, 30, [], 30⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1274903506 9663676416 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 1107026 (mod 8388608): B = 1275294034 (mod 9663676416), clock 30, endpoint 153381080 + 1162261467 z. -/
def route736 : Chain :=
  ⟨⟨1275294034, 9663676416⟩, 30, [], 30⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1275294034 9663676416 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 1107102 (mod 8388608): B = 1275381586 (mod 9663676416), clock 30, endpoint 153391610 + 1162261467 z. -/
def route737 : Chain :=
  ⟨⟨1275381586, 9663676416⟩, 30, [], 30⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1275381586 9663676416 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 1107265 (mod 8388608): B = 1275569362 (mod 9663676416), clock 30, endpoint 51138065 + 387420489 z. -/
def route738 : Chain :=
  ⟨⟨1275569362, 9663676416⟩, 30, [], 30⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1275569362 9663676416 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 1107714 (mod 8388608): B = 1276086610 (mod 9663676416), clock 30, endpoint 460429211 + 3486784401 z. -/
def route739 : Chain :=
  ⟨⟨1276086610, 9663676416⟩, 30, [], 30⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1276086610 9663676416 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 1107941 (mod 8388608): B = 1276348114 (mod 9663676416), clock 30, endpoint 51169286 + 387420489 z. -/
def route740 : Chain :=
  ⟨⟨1276348114, 9663676416⟩, 30, [], 30⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1276348114 9663676416 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 1108200 (mod 8388608): B = 1276646482 (mod 9663676416), clock 30, endpoint 51181247 + 387420489 z. -/
def route741 : Chain :=
  ⟨⟨1276646482, 9663676416⟩, 30, [], 30⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1276646482 9663676416 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 1108281 (mod 8388608): B = 1276739794 (mod 9663676416), clock 30, endpoint 51184988 + 387420489 z. -/
def route742 : Chain :=
  ⟨⟨1276739794, 9663676416⟩, 30, [], 30⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1276739794 9663676416 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 1108466 (mod 8388608): B = 1276952914 (mod 9663676416), clock 30, endpoint 51193532 + 387420489 z. -/
def route743 : Chain :=
  ⟨⟨1276952914, 9663676416⟩, 30, [], 30⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1276952914 9663676416 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 1108574 (mod 8388608): B = 1277077330 (mod 9663676416), clock 30, endpoint 153595559 + 1162261467 z. -/
def route744 : Chain :=
  ⟨⟨1277077330, 9663676416⟩, 30, [], 30⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1277077330 9663676416 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 1111347 (mod 8388608): B = 1280271826 (mod 9663676416), clock 30, endpoint 461939294 + 3486784401 z. -/
def route745 : Chain :=
  ⟨⟨1280271826, 9663676416⟩, 30, [], 30⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1280271826 9663676416 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 1112047 (mod 8388608): B = 1281078226 (mod 9663676416), clock 30, endpoint 17119640 + 129140163 z. -/
def route746 : Chain :=
  ⟨⟨1281078226, 9663676416⟩, 30, [], 30⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1281078226 9663676416 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 1112299 (mod 8388608): B = 1281368530 (mod 9663676416), clock 30, endpoint 17123519 + 129140163 z. -/
def route747 : Chain :=
  ⟨⟨1281368530, 9663676416⟩, 30, [], 30⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1281368530 9663676416 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 1112367 (mod 8388608): B = 1281446866 (mod 9663676416), clock 30, endpoint 5708189 + 43046721 z. -/
def route748 : Chain :=
  ⟨⟨1281446866, 9663676416⟩, 30, [], 30⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1281446866 9663676416 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 1112831 (mod 8388608): B = 1281981394 (mod 9663676416), clock 30, endpoint 17131709 + 129140163 z. -/
def route749 : Chain :=
  ⟨⟨1281981394, 9663676416⟩, 30, [], 30⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1281981394 9663676416 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 1112871 (mod 8388608): B = 1282027474 (mod 9663676416), clock 30, endpoint 1387718264 + 10460353203 z. -/
def route750 : Chain :=
  ⟨⟨1282027474, 9663676416⟩, 30, [], 30⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1282027474 9663676416 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 1113406 (mod 8388608): B = 1282643794 (mod 9663676416), clock 30, endpoint 51421682 + 387420489 z. -/
def route751 : Chain :=
  ⟨⟨1282643794, 9663676416⟩, 30, [], 30⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1282643794 9663676416 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 1113634 (mod 8388608): B = 1282906450 (mod 9663676416), clock 30, endpoint 51432212 + 387420489 z. -/
def route752 : Chain :=
  ⟨⟨1282906450, 9663676416⟩, 30, [], 30⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1282906450 9663676416 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 1113646 (mod 8388608): B = 1282920274 (mod 9663676416), clock 30, endpoint 154298297 + 1162261467 z. -/
def route753 : Chain :=
  ⟨⟨1282920274, 9663676416⟩, 30, [], 30⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1282920274 9663676416 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 1113679 (mod 8388608): B = 1282958290 (mod 9663676416), clock 30, endpoint 51434291 + 387420489 z. -/
def route754 : Chain :=
  ⟨⟨1282958290, 9663676416⟩, 30, [], 30⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1282958290 9663676416 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 1113988 (mod 8388608): B = 1283314258 (mod 9663676416), clock 30, endpoint 154345682 + 1162261467 z. -/
def route755 : Chain :=
  ⟨⟨1283314258, 9663676416⟩, 30, [], 30⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1283314258 9663676416 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 1114181 (mod 8388608): B = 1283536594 (mod 9663676416), clock 30, endpoint 51457475 + 387420489 z. -/
def route756 : Chain :=
  ⟨⟨1283536594, 9663676416⟩, 30, [], 30⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1283536594 9663676416 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 1114216 (mod 8388608): B = 1283576914 (mod 9663676416), clock 30, endpoint 154377272 + 1162261467 z. -/
def route757 : Chain :=
  ⟨⟨1283576914, 9663676416⟩, 30, [], 30⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1283576914 9663676416 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 1114402 (mod 8388608): B = 1283791186 (mod 9663676416), clock 30, endpoint 51467681 + 387420489 z. -/
def route758 : Chain :=
  ⟨⟨1283791186, 9663676416⟩, 30, [], 30⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1283791186 9663676416 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 1114558 (mod 8388608): B = 1283970898 (mod 9663676416), clock 30, endpoint 154424657 + 1162261467 z. -/
def route759 : Chain :=
  ⟨⟨1283970898, 9663676416⟩, 30, [], 30⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1283970898 9663676416 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 1114766 (mod 8388608): B = 1284210514 (mod 9663676416), clock 30, endpoint 154453475 + 1162261467 z. -/
def route760 : Chain :=
  ⟨⟨1284210514, 9663676416⟩, 30, [], 30⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1284210514 9663676416 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 1114797 (mod 8388608): B = 1284246226 (mod 9663676416), clock 30, endpoint 17161976 + 129140163 z. -/
def route761 : Chain :=
  ⟨⟨1284246226, 9663676416⟩, 30, [], 30⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1284246226 9663676416 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 1115491 (mod 8388608): B = 1285045714 (mod 9663676416), clock 30, endpoint 17172659 + 129140163 z. -/
def route762 : Chain :=
  ⟨⟨1285045714, 9663676416⟩, 30, [], 30⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1285045714 9663676416 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 1116184 (mod 8388608): B = 1285844050 (mod 9663676416), clock 30, endpoint 154649942 + 1162261467 z. -/
def route763 : Chain :=
  ⟨⟨1285844050, 9663676416⟩, 30, [], 30⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1285844050 9663676416 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 1116517 (mod 8388608): B = 1286227666 (mod 9663676416), clock 30, endpoint 17188454 + 129140163 z. -/
def route764 : Chain :=
  ⟨⟨1286227666, 9663676416⟩, 30, [], 30⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1286227666 9663676416 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 1116595 (mod 8388608): B = 1286317522 (mod 9663676416), clock 30, endpoint 154706888 + 1162261467 z. -/
def route765 : Chain :=
  ⟨⟨1286317522, 9663676416⟩, 30, [], 30⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1286317522 9663676416 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 1117042 (mod 8388608): B = 1286832466 (mod 9663676416), clock 30, endpoint 17196536 + 129140163 z. -/
def route766 : Chain :=
  ⟨⟨1286832466, 9663676416⟩, 30, [], 30⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1286832466 9663676416 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 1117994 (mod 8388608): B = 1287929170 (mod 9663676416), clock 30, endpoint 464702165 + 3486784401 z. -/
def route767 : Chain :=
  ⟨⟨1287929170, 9663676416⟩, 30, [], 30⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1287929170 9663676416 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 1118090 (mod 8388608): B = 1288039762 (mod 9663676416), clock 30, endpoint 154914023 + 1162261467 z. -/
def route768 : Chain :=
  ⟨⟨1288039762, 9663676416⟩, 30, [], 30⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1288039762 9663676416 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 1118181 (mod 8388608): B = 1288144594 (mod 9663676416), clock 30, endpoint 154926632 + 1162261467 z. -/
def route769 : Chain :=
  ⟨⟨1288144594, 9663676416⟩, 30, [], 30⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1288144594 9663676416 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 1118318 (mod 8388608): B = 1288302418 (mod 9663676416), clock 30, endpoint 154945613 + 1162261467 z. -/
def route770 : Chain :=
  ⟨⟨1288302418, 9663676416⟩, 30, [], 30⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1288302418 9663676416 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 1118546 (mod 8388608): B = 1288565074 (mod 9663676416), clock 30, endpoint 154977203 + 1162261467 z. -/
def route771 : Chain :=
  ⟨⟨1288565074, 9663676416⟩, 30, [], 30⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1288565074 9663676416 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 1118676 (mod 8388608): B = 1288714834 (mod 9663676416), clock 30, endpoint 17221691 + 129140163 z. -/
def route772 : Chain :=
  ⟨⟨1288714834, 9663676416⟩, 30, [], 30⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1288714834 9663676416 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 1118790 (mod 8388608): B = 1288846162 (mod 9663676416), clock 30, endpoint 17223446 + 129140163 z. -/
def route773 : Chain :=
  ⟨⟨1288846162, 9663676416⟩, 30, [], 30⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1288846162 9663676416 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 1119486 (mod 8388608): B = 1289647954 (mod 9663676416), clock 30, endpoint 51702482 + 387420489 z. -/
def route774 : Chain :=
  ⟨⟨1289647954, 9663676416⟩, 30, [], 30⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1289647954 9663676416 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 1119814 (mod 8388608): B = 1290025810 (mod 9663676416), clock 30, endpoint 4189127969 + 31381059609 z. -/
def route775 : Chain :=
  ⟨⟨1290025810, 9663676416⟩, 30, [], 30⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1290025810 9663676416 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 1119880 (mod 8388608): B = 1290101842 (mod 9663676416), clock 30, endpoint 465486095 + 3486784401 z. -/
def route776 : Chain :=
  ⟨⟨1290101842, 9663676416⟩, 30, [], 30⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1290101842 9663676416 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 1121771 (mod 8388608): B = 1292280274 (mod 9663676416), clock 30, endpoint 155424035 + 1162261467 z. -/
def route777 : Chain :=
  ⟨⟨1292280274, 9663676416⟩, 30, [], 30⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1292280274 9663676416 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 1122407 (mod 8388608): B = 1293012946 (mod 9663676416), clock 30, endpoint 155512154 + 1162261467 z. -/
def route778 : Chain :=
  ⟨⟨1293012946, 9663676416⟩, 30, [], 30⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1293012946 9663676416 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 1122519 (mod 8388608): B = 1293141970 (mod 9663676416), clock 30, endpoint 51842558 + 387420489 z. -/
def route779 : Chain :=
  ⟨⟨1293141970, 9663676416⟩, 30, [], 30⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1293141970 9663676416 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 1122641 (mod 8388608): B = 1293282514 (mod 9663676416), clock 30, endpoint 51848192 + 387420489 z. -/
def route780 : Chain :=
  ⟨⟨1293282514, 9663676416⟩, 30, [], 30⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1293282514 9663676416 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 1122744 (mod 8388608): B = 1293401170 (mod 9663676416), clock 30, endpoint 155558846 + 1162261467 z. -/
def route781 : Chain :=
  ⟨⟨1293401170, 9663676416⟩, 30, [], 30⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1293401170 9663676416 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 1122858 (mod 8388608): B = 1293532498 (mod 9663676416), clock 30, endpoint 155574641 + 1162261467 z. -/
def route782 : Chain :=
  ⟨⟨1293532498, 9663676416⟩, 30, [], 30⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1293532498 9663676416 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 1122863 (mod 8388608): B = 1293538258 (mod 9663676416), clock 30, endpoint 17286149 + 129140163 z. -/
def route783 : Chain :=
  ⟨⟨1293538258, 9663676416⟩, 30, [], 30⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1293538258 9663676416 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 1123238 (mod 8388608): B = 1293970258 (mod 9663676416), clock 30, endpoint 155627291 + 1162261467 z. -/
def route784 : Chain :=
  ⟨⟨1293970258, 9663676416⟩, 30, [], 30⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1293970258 9663676416 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 1123287 (mod 8388608): B = 1294026706 (mod 9663676416), clock 30, endpoint 51878027 + 387420489 z. -/
def route785 : Chain :=
  ⟨⟨1294026706, 9663676416⟩, 30, [], 30⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1294026706 9663676416 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 1123363 (mod 8388608): B = 1294114258 (mod 9663676416), clock 30, endpoint 51881537 + 387420489 z. -/
def route786 : Chain :=
  ⟨⟨1294114258, 9663676416⟩, 30, [], 30⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1294114258 9663676416 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 1123443 (mod 8388608): B = 1294206418 (mod 9663676416), clock 30, endpoint 155655695 + 1162261467 z. -/
def route787 : Chain :=
  ⟨⟨1294206418, 9663676416⟩, 30, [], 30⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1294206418 9663676416 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 1123526 (mod 8388608): B = 1294302034 (mod 9663676416), clock 30, endpoint 155667197 + 1162261467 z. -/
def route788 : Chain :=
  ⟨⟨1294302034, 9663676416⟩, 30, [], 30⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1294302034 9663676416 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 1123557 (mod 8388608): B = 1294337746 (mod 9663676416), clock 30, endpoint 155671490 + 1162261467 z. -/
def route789 : Chain :=
  ⟨⟨1294337746, 9663676416⟩, 30, [], 30⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1294337746 9663676416 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 1123576 (mod 8388608): B = 1294359634 (mod 9663676416), clock 30, endpoint 467022368 + 3486784401 z. -/
def route790 : Chain :=
  ⟨⟨1294359634, 9663676416⟩, 30, [], 30⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1294359634 9663676416 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 1123667 (mod 8388608): B = 1294464466 (mod 9663676416), clock 30, endpoint 51895577 + 387420489 z. -/
def route791 : Chain :=
  ⟨⟨1294464466, 9663676416⟩, 30, [], 30⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1294464466 9663676416 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 1123671 (mod 8388608): B = 1294469074 (mod 9663676416), clock 30, endpoint 155687285 + 1162261467 z. -/
def route792 : Chain :=
  ⟨⟨1294469074, 9663676416⟩, 30, [], 30⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1294469074 9663676416 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 1123975 (mod 8388608): B = 1294819282 (mod 9663676416), clock 30, endpoint 155729405 + 1162261467 z. -/
def route793 : Chain :=
  ⟨⟨1294819282, 9663676416⟩, 30, [], 30⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1294819282 9663676416 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 1124115 (mod 8388608): B = 1294980562 (mod 9663676416), clock 30, endpoint 51916268 + 387420489 z. -/
def route794 : Chain :=
  ⟨⟨1294980562, 9663676416⟩, 30, [], 30⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1294980562 9663676416 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 1124161 (mod 8388608): B = 1295033554 (mod 9663676416), clock 30, endpoint 51918392 + 387420489 z. -/
def route795 : Chain :=
  ⟨⟨1295033554, 9663676416⟩, 30, [], 30⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1295033554 9663676416 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 1124298 (mod 8388608): B = 1295191378 (mod 9663676416), clock 30, endpoint 51924719 + 387420489 z. -/
def route796 : Chain :=
  ⟨⟨1295191378, 9663676416⟩, 30, [], 30⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1295191378 9663676416 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 1125143 (mod 8388608): B = 1296164818 (mod 9663676416), clock 30, endpoint 17321249 + 129140163 z. -/
def route797 : Chain :=
  ⟨⟨1296164818, 9663676416⟩, 30, [], 30⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1296164818 9663676416 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 1125594 (mod 8388608): B = 1296684370 (mod 9663676416), clock 30, endpoint 467861159 + 3486784401 z. -/
def route798 : Chain :=
  ⟨⟨1296684370, 9663676416⟩, 30, [], 30⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1296684370 9663676416 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 1125927 (mod 8388608): B = 1297067986 (mod 9663676416), clock 30, endpoint 17333318 + 129140163 z. -/
def route799 : Chain :=
  ⟨⟨1297067986, 9663676416⟩, 30, [], 30⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1297067986 9663676416 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 1126535 (mod 8388608): B = 1297768402 (mod 9663676416), clock 30, endpoint 17342678 + 129140163 z. -/
def route800 : Chain :=
  ⟨⟨1297768402, 9663676416⟩, 30, [], 30⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1297768402 9663676416 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 1127255 (mod 8388608): B = 1298597842 (mod 9663676416), clock 30, endpoint 468551567 + 3486784401 z. -/
def route801 : Chain :=
  ⟨⟨1298597842, 9663676416⟩, 30, [], 30⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1298597842 9663676416 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 1127459 (mod 8388608): B = 1298832850 (mod 9663676416), clock 30, endpoint 52070708 + 387420489 z. -/
def route802 : Chain :=
  ⟨⟨1298832850, 9663676416⟩, 30, [], 30⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1298832850 9663676416 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 1128756 (mod 8388608): B = 1300326994 (mod 9663676416), clock 30, endpoint 1407526409 + 10460353203 z. -/
def route803 : Chain :=
  ⟨⟨1300326994, 9663676416⟩, 30, [], 30⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1300326994 9663676416 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 1128769 (mod 8388608): B = 1300341970 (mod 9663676416), clock 30, endpoint 5792357 + 43046721 z. -/
def route804 : Chain :=
  ⟨⟨1300341970, 9663676416⟩, 30, [], 30⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1300341970 9663676416 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 1128920 (mod 8388608): B = 1300515922 (mod 9663676416), clock 30, endpoint 156414545 + 1162261467 z. -/
def route805 : Chain :=
  ⟨⟨1300515922, 9663676416⟩, 30, [], 30⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1300515922 9663676416 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 1129311 (mod 8388608): B = 1300966354 (mod 9663676416), clock 30, endpoint 156468719 + 1162261467 z. -/
def route806 : Chain :=
  ⟨⟨1300966354, 9663676416⟩, 30, [], 30⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1300966354 9663676416 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 1129430 (mod 8388608): B = 1301103442 (mod 9663676416), clock 30, endpoint 156485207 + 1162261467 z. -/
def route807 : Chain :=
  ⟨⟨1301103442, 9663676416⟩, 30, [], 30⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1301103442 9663676416 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 1129588 (mod 8388608): B = 1301285458 (mod 9663676416), clock 30, endpoint 52169033 + 387420489 z. -/
def route808 : Chain :=
  ⟨⟨1301285458, 9663676416⟩, 30, [], 30⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1301285458 9663676416 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 1129808 (mod 8388608): B = 1301538898 (mod 9663676416), clock 30, endpoint 52179194 + 387420489 z. -/
def route809 : Chain :=
  ⟨⟨1301538898, 9663676416⟩, 30, [], 30⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1301538898 9663676416 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 1130402 (mod 8388608): B = 1302223186 (mod 9663676416), clock 30, endpoint 156619880 + 1162261467 z. -/
def route810 : Chain :=
  ⟨⟨1302223186, 9663676416⟩, 30, [], 30⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1302223186 9663676416 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 1130728 (mod 8388608): B = 1302598738 (mod 9663676416), clock 30, endpoint 52221683 + 387420489 z. -/
def route811 : Chain :=
  ⟨⟨1302598738, 9663676416⟩, 30, [], 30⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1302598738 9663676416 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 1130880 (mod 8388608): B = 1302773842 (mod 9663676416), clock 30, endpoint 52228703 + 387420489 z. -/
def route812 : Chain :=
  ⟨⟨1302773842, 9663676416⟩, 30, [], 30⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1302773842 9663676416 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 1130884 (mod 8388608): B = 1302778450 (mod 9663676416), clock 30, endpoint 156686663 + 1162261467 z. -/
def route813 : Chain :=
  ⟨⟨1302778450, 9663676416⟩, 30, [], 30⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1302778450 9663676416 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 1130968 (mod 8388608): B = 1302875218 (mod 9663676416), clock 30, endpoint 1410284702 + 10460353203 z. -/
def route814 : Chain :=
  ⟨⟨1302875218, 9663676416⟩, 30, [], 30⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1302875218 9663676416 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 1131059 (mod 8388608): B = 1302980050 (mod 9663676416), clock 30, endpoint 156710909 + 1162261467 z. -/
def route815 : Chain :=
  ⟨⟨1302980050, 9663676416⟩, 30, [], 30⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1302980050 9663676416 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 1131302 (mod 8388608): B = 1303259986 (mod 9663676416), clock 30, endpoint 156744578 + 1162261467 z. -/
def route816 : Chain :=
  ⟨⟨1303259986, 9663676416⟩, 30, [], 30⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1303259986 9663676416 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 1131589 (mod 8388608): B = 1303590610 (mod 9663676416), clock 30, endpoint 5806829 + 43046721 z. -/
def route817 : Chain :=
  ⟨⟨1303590610, 9663676416⟩, 30, [], 30⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1303590610 9663676416 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 1131640 (mod 8388608): B = 1303649362 (mod 9663676416), clock 30, endpoint 52263803 + 387420489 z. -/
def route818 : Chain :=
  ⟨⟨1303649362, 9663676416⟩, 30, [], 30⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1303649362 9663676416 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 1131667 (mod 8388608): B = 1303680466 (mod 9663676416), clock 30, endpoint 156795149 + 1162261467 z. -/
def route819 : Chain :=
  ⟨⟨1303680466, 9663676416⟩, 30, [], 30⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1303680466 9663676416 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 1132286 (mod 8388608): B = 1304393554 (mod 9663676416), clock 30, endpoint 52293638 + 387420489 z. -/
def route820 : Chain :=
  ⟨⟨1304393554, 9663676416⟩, 30, [], 30⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1304393554 9663676416 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 1133938 (mod 8388608): B = 1306296658 (mod 9663676416), clock 30, endpoint 17456645 + 129140163 z. -/
def route821 : Chain :=
  ⟨⟨1306296658, 9663676416⟩, 30, [], 30⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1306296658 9663676416 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 1134149 (mod 8388608): B = 1306539730 (mod 9663676416), clock 30, endpoint 17459894 + 129140163 z. -/
def route822 : Chain :=
  ⟨⟨1306539730, 9663676416⟩, 30, [], 30⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1306539730 9663676416 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 1134226 (mod 8388608): B = 1306628434 (mod 9663676416), clock 30, endpoint 157149704 + 1162261467 z. -/
def route823 : Chain :=
  ⟨⟨1306628434, 9663676416⟩, 30, [], 30⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1306628434 9663676416 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 1134598 (mod 8388608): B = 1307056978 (mod 9663676416), clock 30, endpoint 17466806 + 129140163 z. -/
def route824 : Chain :=
  ⟨⟨1307056978, 9663676416⟩, 30, [], 30⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1307056978 9663676416 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 1134930 (mod 8388608): B = 1307439442 (mod 9663676416), clock 30, endpoint 471741734 + 3486784401 z. -/
def route825 : Chain :=
  ⟨⟨1307439442, 9663676416⟩, 30, [], 30⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1307439442 9663676416 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 1135475 (mod 8388608): B = 1308067282 (mod 9663676416), clock 30, endpoint 1415904806 + 10460353203 z. -/
def route826 : Chain :=
  ⟨⟨1308067282, 9663676416⟩, 30, [], 30⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1308067282 9663676416 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 1135589 (mod 8388608): B = 1308198610 (mod 9663676416), clock 30, endpoint 1416046961 + 10460353203 z. -/
def route827 : Chain :=
  ⟨⟨1308198610, 9663676416⟩, 30, [], 30⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1308198610 9663676416 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 1135823 (mod 8388608): B = 1308468178 (mod 9663676416), clock 30, endpoint 5828555 + 43046721 z. -/
def route828 : Chain :=
  ⟨⟨1308468178, 9663676416⟩, 30, [], 30⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1308468178 9663676416 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 1135876 (mod 8388608): B = 1308529234 (mod 9663676416), clock 30, endpoint 17486480 + 129140163 z. -/
def route829 : Chain :=
  ⟨⟨1308529234, 9663676416⟩, 30, [], 30⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1308529234 9663676416 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 1136054 (mod 8388608): B = 1308734290 (mod 9663676416), clock 30, endpoint 472208933 + 3486784401 z. -/
def route830 : Chain :=
  ⟨⟨1308734290, 9663676416⟩, 30, [], 30⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1308734290 9663676416 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 1136693 (mod 8388608): B = 1309470418 (mod 9663676416), clock 30, endpoint 52497173 + 387420489 z. -/
def route831 : Chain :=
  ⟨⟨1309470418, 9663676416⟩, 30, [], 30⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1309470418 9663676416 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 1136902 (mod 8388608): B = 1309711186 (mod 9663676416), clock 30, endpoint 17502275 + 129140163 z. -/
def route832 : Chain :=
  ⟨⟨1309711186, 9663676416⟩, 30, [], 30⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1309711186 9663676416 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 1137028 (mod 8388608): B = 1309856338 (mod 9663676416), clock 30, endpoint 52512644 + 387420489 z. -/
def route833 : Chain :=
  ⟨⟨1309856338, 9663676416⟩, 30, [], 30⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1309856338 9663676416 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 1137667 (mod 8388608): B = 1310592466 (mod 9663676416), clock 30, endpoint 52542155 + 387420489 z. -/
def route834 : Chain :=
  ⟨⟨1310592466, 9663676416⟩, 30, [], 30⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1310592466 9663676416 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 1137729 (mod 8388608): B = 1310663890 (mod 9663676416), clock 30, endpoint 157635053 + 1162261467 z. -/
def route835 : Chain :=
  ⟨⟨1310663890, 9663676416⟩, 30, [], 30⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1310663890 9663676416 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 1137990 (mod 8388608): B = 1310964562 (mod 9663676416), clock 30, endpoint 157671218 + 1162261467 z. -/
def route836 : Chain :=
  ⟨⟨1310964562, 9663676416⟩, 30, [], 30⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1310964562 9663676416 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 1138025 (mod 8388608): B = 1311004882 (mod 9663676416), clock 30, endpoint 473028194 + 3486784401 z. -/
def route837 : Chain :=
  ⟨⟨1311004882, 9663676416⟩, 30, [], 30⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1311004882 9663676416 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 1138921 (mod 8388608): B = 1312037074 (mod 9663676416), clock 30, endpoint 52600070 + 387420489 z. -/
def route838 : Chain :=
  ⟨⟨1312037074, 9663676416⟩, 30, [], 30⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1312037074 9663676416 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 1138923 (mod 8388608): B = 1312039378 (mod 9663676416), clock 30, endpoint 17533388 + 129140163 z. -/
def route839 : Chain :=
  ⟨⟨1312039378, 9663676416⟩, 30, [], 30⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1312039378 9663676416 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 1138929 (mod 8388608): B = 1312046290 (mod 9663676416), clock 30, endpoint 52600439 + 387420489 z. -/
def route840 : Chain :=
  ⟨⟨1312046290, 9663676416⟩, 30, [], 30⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1312046290 9663676416 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 1139149 (mod 8388608): B = 1312299730 (mod 9663676416), clock 30, endpoint 52610600 + 387420489 z. -/
def route841 : Chain :=
  ⟨⟨1312299730, 9663676416⟩, 30, [], 30⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1312299730 9663676416 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 1139313 (mod 8388608): B = 1312488658 (mod 9663676416), clock 30, endpoint 473563559 + 3486784401 z. -/
def route842 : Chain :=
  ⟨⟨1312488658, 9663676416⟩, 30, [], 30⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1312488658 9663676416 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 1139347 (mod 8388608): B = 1312527826 (mod 9663676416), clock 30, endpoint 52619744 + 387420489 z. -/
def route843 : Chain :=
  ⟨⟨1312527826, 9663676416⟩, 30, [], 30⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1312527826 9663676416 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 1139499 (mod 8388608): B = 1312702930 (mod 9663676416), clock 30, endpoint 52626764 + 387420489 z. -/
def route844 : Chain :=
  ⟨⟨1312702930, 9663676416⟩, 30, [], 30⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1312702930 9663676416 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 1140031 (mod 8388608): B = 1313315794 (mod 9663676416), clock 30, endpoint 52651334 + 387420489 z. -/
def route845 : Chain :=
  ⟨⟨1313315794, 9663676416⟩, 30, [], 30⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1313315794 9663676416 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 1140062 (mod 8388608): B = 1313351506 (mod 9663676416), clock 30, endpoint 473874887 + 3486784401 z. -/
def route846 : Chain :=
  ⟨⟨1313351506, 9663676416⟩, 30, [], 30⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1313351506 9663676416 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 1140631 (mod 8388608): B = 1314006994 (mod 9663676416), clock 30, endpoint 52679045 + 387420489 z. -/
def route847 : Chain :=
  ⟨⟨1314006994, 9663676416⟩, 30, [], 30⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1314006994 9663676416 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 1140852 (mod 8388608): B = 1314261586 (mod 9663676416), clock 30, endpoint 52689251 + 387420489 z. -/
def route848 : Chain :=
  ⟨⟨1314261586, 9663676416⟩, 30, [], 30⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1314261586 9663676416 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 1140859 (mod 8388608): B = 1314269650 (mod 9663676416), clock 30, endpoint 52689575 + 387420489 z. -/
def route849 : Chain :=
  ⟨⟨1314269650, 9663676416⟩, 30, [], 30⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1314269650 9663676416 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 1140975 (mod 8388608): B = 1314403282 (mod 9663676416), clock 30, endpoint 17564978 + 129140163 z. -/
def route850 : Chain :=
  ⟨⟨1314403282, 9663676416⟩, 30, [], 30⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1314403282 9663676416 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 1141759 (mod 8388608): B = 1315306450 (mod 9663676416), clock 30, endpoint 17577047 + 129140163 z. -/
def route851 : Chain :=
  ⟨⟨1315306450, 9663676416⟩, 30, [], 30⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1315306450 9663676416 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 1142549 (mod 8388608): B = 1316216530 (mod 9663676416), clock 30, endpoint 5863070 + 43046721 z. -/
def route852 : Chain :=
  ⟨⟨1316216530, 9663676416⟩, 30, [], 30⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1316216530 9663676416 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 1142579 (mod 8388608): B = 1316251090 (mod 9663676416), clock 30, endpoint 158307032 + 1162261467 z. -/
def route853 : Chain :=
  ⟨⟨1316251090, 9663676416⟩, 30, [], 30⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1316251090 9663676416 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 1143657 (mod 8388608): B = 1317492946 (mod 9663676416), clock 30, endpoint 475369175 + 3486784401 z. -/
def route854 : Chain :=
  ⟨⟨1317492946, 9663676416⟩, 30, [], 30⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1317492946 9663676416 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 1143911 (mod 8388608): B = 1317785554 (mod 9663676416), clock 30, endpoint 158491586 + 1162261467 z. -/
def route855 : Chain :=
  ⟨⟨1317785554, 9663676416⟩, 30, [], 30⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1317785554 9663676416 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 1144191 (mod 8388608): B = 1318108114 (mod 9663676416), clock 30, endpoint 17614487 + 129140163 z. -/
def route856 : Chain :=
  ⟨⟨1318108114, 9663676416⟩, 30, [], 30⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1318108114 9663676416 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 1144196 (mod 8388608): B = 1318113874 (mod 9663676416), clock 30, endpoint 52843691 + 387420489 z. -/
def route857 : Chain :=
  ⟨⟨1318113874, 9663676416⟩, 30, [], 30⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1318113874 9663676416 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 1144647 (mod 8388608): B = 1318633426 (mod 9663676416), clock 30, endpoint 17621507 + 129140163 z. -/
def route858 : Chain :=
  ⟨⟨1318633426, 9663676416⟩, 30, [], 30⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1318633426 9663676416 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 1144882 (mod 8388608): B = 1318904146 (mod 9663676416), clock 30, endpoint 158626118 + 1162261467 z. -/
def route859 : Chain :=
  ⟨⟨1318904146, 9663676416⟩, 30, [], 30⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1318904146 9663676416 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 1144901 (mod 8388608): B = 1318926034 (mod 9663676416), clock 30, endpoint 52876253 + 387420489 z. -/
def route860 : Chain :=
  ⟨⟨1318926034, 9663676416⟩, 30, [], 30⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1318926034 9663676416 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 1145070 (mod 8388608): B = 1319120722 (mod 9663676416), clock 30, endpoint 52884056 + 387420489 z. -/
def route861 : Chain :=
  ⟨⟨1319120722, 9663676416⟩, 30, [], 30⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1319120722 9663676416 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 1145130 (mod 8388608): B = 1319189842 (mod 9663676416), clock 30, endpoint 475981436 + 3486784401 z. -/
def route862 : Chain :=
  ⟨⟨1319189842, 9663676416⟩, 30, [], 30⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1319189842 9663676416 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 1145262 (mod 8388608): B = 1319341906 (mod 9663676416), clock 30, endpoint 158678768 + 1162261467 z. -/
def route863 : Chain :=
  ⟨⟨1319341906, 9663676416⟩, 30, [], 30⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1319341906 9663676416 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 1145300 (mod 8388608): B = 1319385682 (mod 9663676416), clock 30, endpoint 17631560 + 129140163 z. -/
def route864 : Chain :=
  ⟨⟨1319385682, 9663676416⟩, 30, [], 30⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1319385682 9663676416 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 1145763 (mod 8388608): B = 1319919058 (mod 9663676416), clock 30, endpoint 17638688 + 129140163 z. -/
def route865 : Chain :=
  ⟨⟨1319919058, 9663676416⟩, 30, [], 30⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1319919058 9663676416 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 1145906 (mod 8388608): B = 1320083794 (mod 9663676416), clock 30, endpoint 52922666 + 387420489 z. -/
def route866 : Chain :=
  ⟨⟨1320083794, 9663676416⟩, 30, [], 30⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1320083794 9663676416 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 1146066 (mod 8388608): B = 1320268114 (mod 9663676416), clock 30, endpoint 52930055 + 387420489 z. -/
def route867 : Chain :=
  ⟨⟨1320268114, 9663676416⟩, 30, [], 30⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1320268114 9663676416 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 1146098 (mod 8388608): B = 1320304978 (mod 9663676416), clock 30, endpoint 17643845 + 129140163 z. -/
def route868 : Chain :=
  ⟨⟨1320304978, 9663676416⟩, 30, [], 30⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1320304978 9663676416 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 1146218 (mod 8388608): B = 1320443218 (mod 9663676416), clock 30, endpoint 52937075 + 387420489 z. -/
def route869 : Chain :=
  ⟨⟨1320443218, 9663676416⟩, 30, [], 30⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1320443218 9663676416 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 1146254 (mod 8388608): B = 1320484690 (mod 9663676416), clock 30, endpoint 476448635 + 3486784401 z. -/
def route870 : Chain :=
  ⟨⟨1320484690, 9663676416⟩, 30, [], 30⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1320484690 9663676416 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 1146438 (mod 8388608): B = 1320696658 (mod 9663676416), clock 30, endpoint 52947236 + 387420489 z. -/
def route871 : Chain :=
  ⟨⟨1320696658, 9663676416⟩, 30, [], 30⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1320696658 9663676416 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 1146927 (mod 8388608): B = 1321259986 (mod 9663676416), clock 30, endpoint 476728373 + 3486784401 z. -/
def route872 : Chain :=
  ⟨⟨1321259986, 9663676416⟩, 30, [], 30⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1321259986 9663676416 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 1146929 (mod 8388608): B = 1321262290 (mod 9663676416), clock 30, endpoint 158909735 + 1162261467 z. -/
def route873 : Chain :=
  ⟨⟨1321262290, 9663676416⟩, 30, [], 30⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1321262290 9663676416 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 1147320 (mod 8388608): B = 1321712722 (mod 9663676416), clock 30, endpoint 52987970 + 387420489 z. -/
def route874 : Chain :=
  ⟨⟨1321712722, 9663676416⟩, 30, [], 30⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1321712722 9663676416 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 1147347 (mod 8388608): B = 1321743826 (mod 9663676416), clock 30, endpoint 158967650 + 1162261467 z. -/
def route875 : Chain :=
  ⟨⟨1321743826, 9663676416⟩, 30, [], 30⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1321743826 9663676416 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 1147704 (mod 8388608): B = 1322155090 (mod 9663676416), clock 30, endpoint 159017114 + 1162261467 z. -/
def route876 : Chain :=
  ⟨⟨1322155090, 9663676416⟩, 30, [], 30⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1322155090 9663676416 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 1148042 (mod 8388608): B = 1322544466 (mod 9663676416), clock 30, endpoint 53021315 + 387420489 z. -/
def route877 : Chain :=
  ⟨⟨1322544466, 9663676416⟩, 30, [], 30⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1322544466 9663676416 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 1148181 (mod 8388608): B = 1322704594 (mod 9663676416), clock 30, endpoint 17675912 + 129140163 z. -/
def route878 : Chain :=
  ⟨⟨1322704594, 9663676416⟩, 30, [], 30⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1322704594 9663676416 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 1148516 (mod 8388608): B = 1323090514 (mod 9663676416), clock 30, endpoint 17681069 + 129140163 z. -/
def route879 : Chain :=
  ⟨⟨1323090514, 9663676416⟩, 30, [], 30⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1323090514 9663676416 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 1148726 (mod 8388608): B = 1323332434 (mod 9663676416), clock 30, endpoint 53052905 + 387420489 z. -/
def route880 : Chain :=
  ⟨⟨1323332434, 9663676416⟩, 30, [], 30⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1323332434 9663676416 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 1149944 (mod 8388608): B = 1324735570 (mod 9663676416), clock 30, endpoint 159327470 + 1162261467 z. -/
def route881 : Chain :=
  ⟨⟨1324735570, 9663676416⟩, 30, [], 30⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1324735570 9663676416 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 1150383 (mod 8388608): B = 1325241298 (mod 9663676416), clock 30, endpoint 53129432 + 387420489 z. -/
def route882 : Chain :=
  ⟨⟨1325241298, 9663676416⟩, 30, [], 30⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1325241298 9663676416 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 1150430 (mod 8388608): B = 1325295442 (mod 9663676416), clock 30, endpoint 17710535 + 129140163 z. -/
def route883 : Chain :=
  ⟨⟨1325295442, 9663676416⟩, 30, [], 30⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1325295442 9663676416 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 1151326 (mod 8388608): B = 1326327634 (mod 9663676416), clock 30, endpoint 478556849 + 3486784401 z. -/
def route884 : Chain :=
  ⟨⟨1326327634, 9663676416⟩, 30, [], 30⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1326327634 9663676416 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 1151432 (mod 8388608): B = 1326449746 (mod 9663676416), clock 30, endpoint 53177879 + 387420489 z. -/
def route885 : Chain :=
  ⟨⟨1326449746, 9663676416⟩, 30, [], 30⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1326449746 9663676416 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 1151886 (mod 8388608): B = 1326972754 (mod 9663676416), clock 30, endpoint 478789616 + 3486784401 z. -/
def route886 : Chain :=
  ⟨⟨1326972754, 9663676416⟩, 30, [], 30⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1326972754 9663676416 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 1152239 (mod 8388608): B = 1327379410 (mod 9663676416), clock 30, endpoint 5912795 + 43046721 z. -/
def route887 : Chain :=
  ⟨⟨1327379410, 9663676416⟩, 30, [], 30⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1327379410 9663676416 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 1152581 (mod 8388608): B = 1327773394 (mod 9663676416), clock 30, endpoint 5914550 + 43046721 z. -/
def route888 : Chain :=
  ⟨⟨1327773394, 9663676416⟩, 30, [], 30⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1327773394 9663676416 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 1152734 (mod 8388608): B = 1327949650 (mod 9663676416), clock 30, endpoint 17746004 + 129140163 z. -/
def route889 : Chain :=
  ⟨⟨1327949650, 9663676416⟩, 30, [], 30⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1327949650 9663676416 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 1153030 (mod 8388608): B = 1328290642 (mod 9663676416), clock 30, endpoint 5916854 + 43046721 z. -/
def route890 : Chain :=
  ⟨⟨1328290642, 9663676416⟩, 30, [], 30⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1328290642 9663676416 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 1153803 (mod 8388608): B = 1329181138 (mod 9663676416), clock 30, endpoint 53287382 + 387420489 z. -/
def route891 : Chain :=
  ⟨⟨1329181138, 9663676416⟩, 30, [], 30⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1329181138 9663676416 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 1153903 (mod 8388608): B = 1329296338 (mod 9663676416), clock 30, endpoint 159875999 + 1162261467 z. -/
def route892 : Chain :=
  ⟨⟨1329296338, 9663676416⟩, 30, [], 30⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1329296338 9663676416 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 1154001 (mod 8388608): B = 1329409234 (mod 9663676416), clock 30, endpoint 53296526 + 387420489 z. -/
def route893 : Chain :=
  ⟨⟨1329409234, 9663676416⟩, 30, [], 30⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1329409234 9663676416 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 1154102 (mod 8388608): B = 1329525586 (mod 9663676416), clock 30, endpoint 17767064 + 129140163 z. -/
def route894 : Chain :=
  ⟨⟨1329525586, 9663676416⟩, 30, [], 30⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1329525586 9663676416 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 1154183 (mod 8388608): B = 1329618898 (mod 9663676416), clock 30, endpoint 53304932 + 387420489 z. -/
def route895 : Chain :=
  ⟨⟨1329618898, 9663676416⟩, 30, [], 30⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1329618898 9663676416 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 1154560 (mod 8388608): B = 1330053202 (mod 9663676416), clock 30, endpoint 159967028 + 1162261467 z. -/
def route896 : Chain :=
  ⟨⟨1330053202, 9663676416⟩, 30, [], 30⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1330053202 9663676416 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 1154937 (mod 8388608): B = 1330487506 (mod 9663676416), clock 30, endpoint 1975547 + 14348907 z. -/
def route897 : Chain :=
  ⟨⟨1330487506, 9663676416⟩, 30, [], 30⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1330487506 9663676416 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 1155190 (mod 8388608): B = 1330778962 (mod 9663676416), clock 30, endpoint 160054319 + 1162261467 z. -/
def route898 : Chain :=
  ⟨⟨1330778962, 9663676416⟩, 30, [], 30⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1330778962 9663676416 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 1155673 (mod 8388608): B = 1331335378 (mod 9663676416), clock 30, endpoint 53373746 + 387420489 z. -/
def route899 : Chain :=
  ⟨⟨1331335378, 9663676416⟩, 30, [], 30⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1331335378 9663676416 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 1155894 (mod 8388608): B = 1331589970 (mod 9663676416), clock 30, endpoint 480455570 + 3486784401 z. -/
def route900 : Chain :=
  ⟨⟨1331589970, 9663676416⟩, 30, [], 30⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1331589970 9663676416 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 1156243 (mod 8388608): B = 1331992018 (mod 9663676416), clock 30, endpoint 53400071 + 387420489 z. -/
def route901 : Chain :=
  ⟨⟨1331992018, 9663676416⟩, 30, [], 30⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1331992018 9663676416 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 1156418 (mod 8388608): B = 1332193618 (mod 9663676416), clock 30, endpoint 53408153 + 387420489 z. -/
def route902 : Chain :=
  ⟨⟨1332193618, 9663676416⟩, 30, [], 30⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1332193618 9663676416 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 1156463 (mod 8388608): B = 1332245458 (mod 9663676416), clock 30, endpoint 53410232 + 387420489 z. -/
def route903 : Chain :=
  ⟨⟨1332245458, 9663676416⟩, 30, [], 30⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1332245458 9663676416 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 1157304 (mod 8388608): B = 1333214290 (mod 9663676416), clock 30, endpoint 1443124937 + 10460353203 z. -/
def route904 : Chain :=
  ⟨⟨1333214290, 9663676416⟩, 30, [], 30⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1333214290 9663676416 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 1157418 (mod 8388608): B = 1333345618 (mod 9663676416), clock 30, endpoint 1443267092 + 10460353203 z. -/
def route905 : Chain :=
  ⟨⟨1333345618, 9663676416⟩, 30, [], 30⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1333345618 9663676416 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 1158003 (mod 8388608): B = 1334019538 (mod 9663676416), clock 30, endpoint 160444064 + 1162261467 z. -/
def route906 : Chain :=
  ⟨⟨1334019538, 9663676416⟩, 30, [], 30⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1334019538 9663676416 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 1158189 (mod 8388608): B = 1334233810 (mod 9663676416), clock 30, endpoint 17829983 + 129140163 z. -/
def route907 : Chain :=
  ⟨⟨1334233810, 9663676416⟩, 30, [], 30⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1334233810 9663676416 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 1158199 (mod 8388608): B = 1334245330 (mod 9663676416), clock 30, endpoint 17830136 + 129140163 z. -/
def route908 : Chain :=
  ⟨⟨1334245330, 9663676416⟩, 30, [], 30⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1334245330 9663676416 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 1159191 (mod 8388608): B = 1335388114 (mod 9663676416), clock 30, endpoint 481825991 + 3486784401 z. -/
def route909 : Chain :=
  ⟨⟨1335388114, 9663676416⟩, 30, [], 30⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1335388114 9663676416 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 1159371 (mod 8388608): B = 1335595474 (mod 9663676416), clock 30, endpoint 160633604 + 1162261467 z. -/
def route910 : Chain :=
  ⟨⟨1335595474, 9663676416⟩, 30, [], 30⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1335595474 9663676416 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 1159527 (mod 8388608): B = 1335775186 (mod 9663676416), clock 30, endpoint 481965653 + 3486784401 z. -/
def route911 : Chain :=
  ⟨⟨1335775186, 9663676416⟩, 30, [], 30⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1335775186 9663676416 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 1159543 (mod 8388608): B = 1335793618 (mod 9663676416), clock 30, endpoint 17850827 + 129140163 z. -/
def route912 : Chain :=
  ⟨⟨1335793618, 9663676416⟩, 30, [], 30⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1335793618 9663676416 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 1159807 (mod 8388608): B = 1336097746 (mod 9663676416), clock 30, endpoint 53564672 + 387420489 z. -/
def route913 : Chain :=
  ⟨⟨1336097746, 9663676416⟩, 30, [], 30⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1336097746 9663676416 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 1160327 (mod 8388608): B = 1336696786 (mod 9663676416), clock 30, endpoint 17862896 + 129140163 z. -/
def route914 : Chain :=
  ⟨⟨1336696786, 9663676416⟩, 30, [], 30⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1336696786 9663676416 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 1160410 (mod 8388608): B = 1336792402 (mod 9663676416), clock 30, endpoint 160777559 + 1162261467 z. -/
def route915 : Chain :=
  ⟨⟨1336792402, 9663676416⟩, 30, [], 30⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1336792402 9663676416 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 1161208 (mod 8388608): B = 1337711698 (mod 9663676416), clock 30, endpoint 160888124 + 1162261467 z. -/
def route916 : Chain :=
  ⟨⟨1337711698, 9663676416⟩, 30, [], 30⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1337711698 9663676416 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 1161522 (mod 8388608): B = 1338073426 (mod 9663676416), clock 30, endpoint 160931630 + 1162261467 z. -/
def route917 : Chain :=
  ⟨⟨1338073426, 9663676416⟩, 30, [], 30⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1338073426 9663676416 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 1161619 (mod 8388608): B = 1338185170 (mod 9663676416), clock 30, endpoint 17882786 + 129140163 z. -/
def route918 : Chain :=
  ⟨⟨1338185170, 9663676416⟩, 30, [], 30⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1338185170 9663676416 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 1161694 (mod 8388608): B = 1338271570 (mod 9663676416), clock 30, endpoint 5961314 + 43046721 z. -/
def route919 : Chain :=
  ⟨⟨1338271570, 9663676416⟩, 30, [], 30⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1338271570 9663676416 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 1161723 (mod 8388608): B = 1338304978 (mod 9663676416), clock 30, endpoint 53653160 + 387420489 z. -/
def route920 : Chain :=
  ⟨⟨1338304978, 9663676416⟩, 30, [], 30⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1338304978 9663676416 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 1161940 (mod 8388608): B = 1338554962 (mod 9663676416), clock 30, endpoint 160989545 + 1162261467 z. -/
def route921 : Chain :=
  ⟨⟨1338554962, 9663676416⟩, 30, [], 30⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1338554962 9663676416 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 1162238 (mod 8388608): B = 1338898258 (mod 9663676416), clock 30, endpoint 483092498 + 3486784401 z. -/
def route922 : Chain :=
  ⟨⟨1338898258, 9663676416⟩, 30, [], 30⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1338898258 9663676416 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 1162354 (mod 8388608): B = 1339031890 (mod 9663676416), clock 30, endpoint 53682302 + 387420489 z. -/
def route923 : Chain :=
  ⟨⟨1339031890, 9663676416⟩, 30, [], 30⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1339031890 9663676416 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 1162423 (mod 8388608): B = 1339111378 (mod 9663676416), clock 30, endpoint 4348524548 + 31381059609 z. -/
def route924 : Chain :=
  ⟨⟨1339111378, 9663676416⟩, 30, [], 30⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1339111378 9663676416 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 1162548 (mod 8388608): B = 1339255378 (mod 9663676416), clock 30, endpoint 161073785 + 1162261467 z. -/
def route925 : Chain :=
  ⟨⟨1339255378, 9663676416⟩, 30, [], 30⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1339255378 9663676416 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 1162878 (mod 8388608): B = 1339635538 (mod 9663676416), clock 30, endpoint 53706503 + 387420489 z. -/
def route926 : Chain :=
  ⟨⟨1339635538, 9663676416⟩, 30, [], 30⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1339635538 9663676416 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 1162946 (mod 8388608): B = 1339713874 (mod 9663676416), clock 30, endpoint 161128928 + 1162261467 z. -/
def route927 : Chain :=
  ⟨⟨1339713874, 9663676416⟩, 30, [], 30⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1339713874 9663676416 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 1163103 (mod 8388608): B = 1339894738 (mod 9663676416), clock 30, endpoint 161150681 + 1162261467 z. -/
def route928 : Chain :=
  ⟨⟨1339894738, 9663676416⟩, 30, [], 30⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1339894738 9663676416 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 1163266 (mod 8388608): B = 1340082514 (mod 9663676416), clock 30, endpoint 53724422 + 387420489 z. -/
def route929 : Chain :=
  ⟨⟨1340082514, 9663676416⟩, 30, [], 30⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1340082514 9663676416 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 1163422 (mod 8388608): B = 1340262226 (mod 9663676416), clock 30, endpoint 161194880 + 1162261467 z. -/
def route930 : Chain :=
  ⟨⟨1340262226, 9663676416⟩, 30, [], 30⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1340262226 9663676416 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 1163608 (mod 8388608): B = 1340476498 (mod 9663676416), clock 30, endpoint 53740217 + 387420489 z. -/
def route931 : Chain :=
  ⟨⟨1340476498, 9663676416⟩, 30, [], 30⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1340476498 9663676416 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 1163619 (mod 8388608): B = 1340489170 (mod 9663676416), clock 30, endpoint 161222177 + 1162261467 z. -/
def route932 : Chain :=
  ⟨⟨1340489170, 9663676416⟩, 30, [], 30⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1340489170 9663676416 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 1163749 (mod 8388608): B = 1340638930 (mod 9663676416), clock 30, endpoint 161240186 + 1162261467 z. -/
def route933 : Chain :=
  ⟨⟨1340638930, 9663676416⟩, 30, [], 30⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1340638930 9663676416 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 1163943 (mod 8388608): B = 1340862418 (mod 9663676416), clock 30, endpoint 483801194 + 3486784401 z. -/
def route934 : Chain :=
  ⟨⟨1340862418, 9663676416⟩, 30, [], 30⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1340862418 9663676416 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 1164089 (mod 8388608): B = 1341030610 (mod 9663676416), clock 30, endpoint 17920811 + 129140163 z. -/
def route935 : Chain :=
  ⟨⟨1341030610, 9663676416⟩, 30, [], 30⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1341030610 9663676416 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 1164102 (mod 8388608): B = 1341045586 (mod 9663676416), clock 30, endpoint 53763032 + 387420489 z. -/
def route936 : Chain :=
  ⟨⟨1341045586, 9663676416⟩, 30, [], 30⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1341045586 9663676416 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 1164520 (mod 8388608): B = 1341527122 (mod 9663676416), clock 30, endpoint 53782337 + 387420489 z. -/
def route937 : Chain :=
  ⟨⟨1341527122, 9663676416⟩, 30, [], 30⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1341527122 9663676416 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 1164847 (mod 8388608): B = 1341903826 (mod 9663676416), clock 30, endpoint 53797439 + 387420489 z. -/
def route938 : Chain :=
  ⟨⟨1341903826, 9663676416⟩, 30, [], 30⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1341903826 9663676416 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 1165711 (mod 8388608): B = 1342899154 (mod 9663676416), clock 30, endpoint 53837342 + 387420489 z. -/
def route939 : Chain :=
  ⟨⟨1342899154, 9663676416⟩, 30, [], 30⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1342899154 9663676416 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 1165738 (mod 8388608): B = 1342930258 (mod 9663676416), clock 30, endpoint 161515766 + 1162261467 z. -/
def route940 : Chain :=
  ⟨⟨1342930258, 9663676416⟩, 30, [], 30⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1342930258 9663676416 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 1165842 (mod 8388608): B = 1343050066 (mod 9663676416), clock 30, endpoint 1453771577 + 10460353203 z. -/
def route941 : Chain :=
  ⟨⟨1343050066, 9663676416⟩, 30, [], 30⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1343050066 9663676416 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 1166080 (mod 8388608): B = 1343324242 (mod 9663676416), clock 30, endpoint 161563151 + 1162261467 z. -/
def route942 : Chain :=
  ⟨⟨1343324242, 9663676416⟩, 30, [], 30⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1343324242 9663676416 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 1166248 (mod 8388608): B = 1343517778 (mod 9663676416), clock 30, endpoint 17954048 + 129140163 z. -/
def route943 : Chain :=
  ⟨⟨1343517778, 9663676416⟩, 30, [], 30⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1343517778 9663676416 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 1166462 (mod 8388608): B = 1343764306 (mod 9663676416), clock 30, endpoint 161616080 + 1162261467 z. -/
def route944 : Chain :=
  ⟨⟨1343764306, 9663676416⟩, 30, [], 30⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1343764306 9663676416 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 1166590 (mod 8388608): B = 1343911762 (mod 9663676416), clock 30, endpoint 17959313 + 129140163 z. -/
def route945 : Chain :=
  ⟨⟨1343911762, 9663676416⟩, 30, [], 30⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1343911762 9663676416 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 1166594 (mod 8388608): B = 1343916370 (mod 9663676416), clock 30, endpoint 484903100 + 3486784401 z. -/
def route946 : Chain :=
  ⟨⟨1343916370, 9663676416⟩, 30, [], 30⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1343916370 9663676416 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 1166702 (mod 8388608): B = 1344040786 (mod 9663676416), clock 30, endpoint 484947992 + 3486784401 z. -/
def route947 : Chain :=
  ⟨⟨1344040786, 9663676416⟩, 30, [], 30⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1344040786 9663676416 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 1167158 (mod 8388608): B = 1344566098 (mod 9663676416), clock 30, endpoint 485137532 + 3486784401 z. -/
def route948 : Chain :=
  ⟨⟨1344566098, 9663676416⟩, 30, [], 30⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1344566098 9663676416 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 1167492 (mod 8388608): B = 1344950866 (mod 9663676416), clock 30, endpoint 53919596 + 387420489 z. -/
def route949 : Chain :=
  ⟨⟨1344950866, 9663676416⟩, 30, [], 30⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1344950866 9663676416 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 1167880 (mod 8388608): B = 1345397842 (mod 9663676416), clock 30, endpoint 485437637 + 3486784401 z. -/
def route950 : Chain :=
  ⟨⟨1345397842, 9663676416⟩, 30, [], 30⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1345397842 9663676416 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 1168370 (mod 8388608): B = 1345962322 (mod 9663676416), clock 30, endpoint 485641307 + 3486784401 z. -/
def route951 : Chain :=
  ⟨⟨1345962322, 9663676416⟩, 30, [], 30⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1345962322 9663676416 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 1168450 (mod 8388608): B = 1346054482 (mod 9663676416), clock 30, endpoint 485674562 + 3486784401 z. -/
def route952 : Chain :=
  ⟨⟨1346054482, 9663676416⟩, 30, [], 30⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1346054482 9663676416 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 1168602 (mod 8388608): B = 1346229586 (mod 9663676416), clock 30, endpoint 485737739 + 3486784401 z. -/
def route953 : Chain :=
  ⟨⟨1346229586, 9663676416⟩, 30, [], 30⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1346229586 9663676416 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 1168692 (mod 8388608): B = 1346333266 (mod 9663676416), clock 30, endpoint 53975018 + 387420489 z. -/
def route954 : Chain :=
  ⟨⟨1346333266, 9663676416⟩, 30, [], 30⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1346333266 9663676416 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 1169034 (mod 8388608): B = 1346727250 (mod 9663676416), clock 30, endpoint 53990813 + 387420489 z. -/
def route955 : Chain :=
  ⟨⟨1346727250, 9663676416⟩, 30, [], 30⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1346727250 9663676416 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 1169331 (mod 8388608): B = 1347069394 (mod 9663676416), clock 30, endpoint 54004529 + 387420489 z. -/
def route956 : Chain :=
  ⟨⟨1347069394, 9663676416⟩, 30, [], 30⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1347069394 9663676416 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 1169393 (mod 8388608): B = 1347140818 (mod 9663676416), clock 30, endpoint 162022175 + 1162261467 z. -/
def route957 : Chain :=
  ⟨⟨1347140818, 9663676416⟩, 30, [], 30⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1347140818 9663676416 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 1169523 (mod 8388608): B = 1347290578 (mod 9663676416), clock 30, endpoint 162040187 + 1162261467 z. -/
def route958 : Chain :=
  ⟨⟨1347290578, 9663676416⟩, 30, [], 30⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1347290578 9663676416 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 1169673 (mod 8388608): B = 1347463378 (mod 9663676416), clock 30, endpoint 54020324 + 387420489 z. -/
def route959 : Chain :=
  ⟨⟨1347463378, 9663676416⟩, 30, [], 30⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1347463378 9663676416 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 1170046 (mod 8388608): B = 1347893074 (mod 9663676416), clock 30, endpoint 486337952 + 3486784401 z. -/
def route960 : Chain :=
  ⟨⟨1347893074, 9663676416⟩, 30, [], 30⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1347893074 9663676416 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 1170162 (mod 8388608): B = 1348026706 (mod 9663676416), clock 30, endpoint 486386165 + 3486784401 z. -/
def route961 : Chain :=
  ⟨⟨1348026706, 9663676416⟩, 30, [], 30⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1348026706 9663676416 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 1170354 (mod 8388608): B = 1348247890 (mod 9663676416), clock 30, endpoint 162155324 + 1162261467 z. -/
def route962 : Chain :=
  ⟨⟨1348247890, 9663676416⟩, 30, [], 30⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1348247890 9663676416 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 1170388 (mod 8388608): B = 1348287058 (mod 9663676416), clock 30, endpoint 486480107 + 3486784401 z. -/
def route963 : Chain :=
  ⟨⟨1348287058, 9663676416⟩, 30, [], 30⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1348287058 9663676416 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 1170506 (mod 8388608): B = 1348422994 (mod 9663676416), clock 30, endpoint 162176384 + 1162261467 z. -/
def route964 : Chain :=
  ⟨⟨1348422994, 9663676416⟩, 30, [], 30⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1348422994 9663676416 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 1170675 (mod 8388608): B = 1348617682 (mod 9663676416), clock 30, endpoint 162199799 + 1162261467 z. -/
def route965 : Chain :=
  ⟨⟨1348617682, 9663676416⟩, 30, [], 30⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1348617682 9663676416 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 1170696 (mod 8388608): B = 1348641874 (mod 9663676416), clock 30, endpoint 162202709 + 1162261467 z. -/
def route966 : Chain :=
  ⟨⟨1348641874, 9663676416⟩, 30, [], 30⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1348641874 9663676416 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 1170711 (mod 8388608): B = 1348659154 (mod 9663676416), clock 30, endpoint 162204788 + 1162261467 z. -/
def route967 : Chain :=
  ⟨⟨1348659154, 9663676416⟩, 30, [], 30⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1348659154 9663676416 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 1170859 (mod 8388608): B = 1348829650 (mod 9663676416), clock 30, endpoint 54075098 + 387420489 z. -/
def route968 : Chain :=
  ⟨⟨1348829650, 9663676416⟩, 30, [], 30⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1348829650 9663676416 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 1170881 (mod 8388608): B = 1348854994 (mod 9663676416), clock 30, endpoint 162228341 + 1162261467 z. -/
def route969 : Chain :=
  ⟨⟨1348854994, 9663676416⟩, 30, [], 30⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1348854994 9663676416 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 1171239 (mod 8388608): B = 1349267410 (mod 9663676416), clock 30, endpoint 54092648 + 387420489 z. -/
def route970 : Chain :=
  ⟨⟨1349267410, 9663676416⟩, 30, [], 30⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1349267410 9663676416 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 1171271 (mod 8388608): B = 1349304274 (mod 9663676416), clock 30, endpoint 18031376 + 129140163 z. -/
def route971 : Chain :=
  ⟨⟨1349304274, 9663676416⟩, 30, [], 30⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1349304274 9663676416 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 1171304 (mod 8388608): B = 1349342290 (mod 9663676416), clock 30, endpoint 162286949 + 1162261467 z. -/
def route972 : Chain :=
  ⟨⟨1349342290, 9663676416⟩, 30, [], 30⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1349342290 9663676416 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 1171384 (mod 8388608): B = 1349434450 (mod 9663676416), clock 30, endpoint 486894098 + 3486784401 z. -/
def route973 : Chain :=
  ⟨⟨1349434450, 9663676416⟩, 30, [], 30⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1349434450 9663676416 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 1171395 (mod 8388608): B = 1349447122 (mod 9663676416), clock 30, endpoint 162299558 + 1162261467 z. -/
def route974 : Chain :=
  ⟨⟨1349447122, 9663676416⟩, 30, [], 30⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1349447122 9663676416 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 1172022 (mod 8388608): B = 1350169426 (mod 9663676416), clock 30, endpoint 54128810 + 387420489 z. -/
def route975 : Chain :=
  ⟨⟨1350169426, 9663676416⟩, 30, [], 30⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1350169426 9663676416 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 1172482 (mod 8388608): B = 1350699346 (mod 9663676416), clock 30, endpoint 162450164 + 1162261467 z. -/
def route976 : Chain :=
  ⟨⟨1350699346, 9663676416⟩, 30, [], 30⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1350699346 9663676416 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 1172625 (mod 8388608): B = 1350864082 (mod 9663676416), clock 30, endpoint 18052220 + 129140163 z. -/
def route977 : Chain :=
  ⟨⟨1350864082, 9663676416⟩, 30, [], 30⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1350864082 9663676416 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 1172635 (mod 8388608): B = 1350875602 (mod 9663676416), clock 30, endpoint 54157121 + 387420489 z. -/
def route978 : Chain :=
  ⟨⟨1350875602, 9663676416⟩, 30, [], 30⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1350875602 9663676416 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 1173127 (mod 8388608): B = 1351442386 (mod 9663676416), clock 30, endpoint 487618589 + 3486784401 z. -/
def route979 : Chain :=
  ⟨⟨1351442386, 9663676416⟩, 30, [], 30⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1351442386 9663676416 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 1173851 (mod 8388608): B = 1352276434 (mod 9663676416), clock 30, endpoint 54213281 + 387420489 z. -/
def route980 : Chain :=
  ⟨⟨1352276434, 9663676416⟩, 30, [], 30⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1352276434 9663676416 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 1175359 (mod 8388608): B = 1354013650 (mod 9663676416), clock 30, endpoint 488546336 + 3486784401 z. -/
def route981 : Chain :=
  ⟨⟨1354013650, 9663676416⟩, 30, [], 30⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1354013650 9663676416 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 1175375 (mod 8388608): B = 1354032082 (mod 9663676416), clock 30, endpoint 18094556 + 129140163 z. -/
def route982 : Chain :=
  ⟨⟨1354032082, 9663676416⟩, 30, [], 30⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1354032082 9663676416 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 1175511 (mod 8388608): B = 1354188754 (mod 9663676416), clock 30, endpoint 488609516 + 3486784401 z. -/
def route983 : Chain :=
  ⟨⟨1354188754, 9663676416⟩, 30, [], 30⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1354188754 9663676416 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 1176278 (mod 8388608): B = 1355072338 (mod 9663676416), clock 30, endpoint 54325370 + 387420489 z. -/
def route984 : Chain :=
  ⟨⟨1355072338, 9663676416⟩, 30, [], 30⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1355072338 9663676416 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 1176794 (mod 8388608): B = 1355666770 (mod 9663676416), clock 30, endpoint 489142802 + 3486784401 z. -/
def route985 : Chain :=
  ⟨⟨1355666770, 9663676416⟩, 30, [], 30⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1355666770 9663676416 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 1176995 (mod 8388608): B = 1355898322 (mod 9663676416), clock 30, endpoint 18119495 + 129140163 z. -/
def route986 : Chain :=
  ⟨⟨1355898322, 9663676416⟩, 30, [], 30⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1355898322 9663676416 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 1177342 (mod 8388608): B = 1356298066 (mod 9663676416), clock 30, endpoint 54374510 + 387420489 z. -/
def route987 : Chain :=
  ⟨⟨1356298066, 9663676416⟩, 30, [], 30⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1356298066 9663676416 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 1177805 (mod 8388608): B = 1356831442 (mod 9663676416), clock 30, endpoint 163187678 + 1162261467 z. -/
def route988 : Chain :=
  ⟨⟨1356831442, 9663676416⟩, 30, [], 30⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1356831442 9663676416 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 1177988 (mod 8388608): B = 1357042258 (mod 9663676416), clock 30, endpoint 54404345 + 387420489 z. -/
def route989 : Chain :=
  ⟨⟨1357042258, 9663676416⟩, 30, [], 30⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1357042258 9663676416 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 1178070 (mod 8388608): B = 1357136722 (mod 9663676416), clock 30, endpoint 489673181 + 3486784401 z. -/
def route990 : Chain :=
  ⟨⟨1357136722, 9663676416⟩, 30, [], 30⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1357136722 9663676416 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 1178072 (mod 8388608): B = 1357139026 (mod 9663676416), clock 30, endpoint 54408224 + 387420489 z. -/
def route991 : Chain :=
  ⟨⟨1357139026, 9663676416⟩, 30, [], 30⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1357139026 9663676416 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 1178114 (mod 8388608): B = 1357187410 (mod 9663676416), clock 30, endpoint 163230491 + 1162261467 z. -/
def route992 : Chain :=
  ⟨⟨1357187410, 9663676416⟩, 30, [], 30⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1357187410 9663676416 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 1178425 (mod 8388608): B = 1357545682 (mod 9663676416), clock 30, endpoint 163273583 + 1162261467 z. -/
def route993 : Chain :=
  ⟨⟨1357545682, 9663676416⟩, 30, [], 30⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1357545682 9663676416 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 1178578 (mod 8388608): B = 1357721938 (mod 9663676416), clock 30, endpoint 1469653004 + 10460353203 z. -/
def route994 : Chain :=
  ⟨⟨1357721938, 9663676416⟩, 30, [], 30⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1357721938 9663676416 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 1178642 (mod 8388608): B = 1357795666 (mod 9663676416), clock 30, endpoint 54434549 + 387420489 z. -/
def route995 : Chain :=
  ⟨⟨1357795666, 9663676416⟩, 30, [], 30⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1357795666 9663676416 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 1178773 (mod 8388608): B = 1357946578 (mod 9663676416), clock 30, endpoint 6048956 + 43046721 z. -/
def route996 : Chain :=
  ⟨⟨1357946578, 9663676416⟩, 30, [], 30⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1357946578 9663676416 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 1178783 (mod 8388608): B = 1357958098 (mod 9663676416), clock 30, endpoint 163323182 + 1162261467 z. -/
def route997 : Chain :=
  ⟨⟨1357958098, 9663676416⟩, 30, [], 30⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1357958098 9663676416 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 1179202 (mod 8388608): B = 1358440786 (mod 9663676416), clock 30, endpoint 54460412 + 387420489 z. -/
def route998 : Chain :=
  ⟨⟨1358440786, 9663676416⟩, 30, [], 30⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1358440786 9663676416 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 1179699 (mod 8388608): B = 1359013330 (mod 9663676416), clock 30, endpoint 490350287 + 3486784401 z. -/
def route999 : Chain :=
  ⟨⟨1359013330, 9663676416⟩, 30, [], 30⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1359013330 9663676416 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 1179799 (mod 8388608): B = 1359128530 (mod 9663676416), clock 30, endpoint 163463951 + 1162261467 z. -/
def route1000 : Chain :=
  ⟨⟨1359128530, 9663676416⟩, 30, [], 30⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1359128530 9663676416 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 1179845 (mod 8388608): B = 1359181522 (mod 9663676416), clock 30, endpoint 18163370 + 129140163 z. -/
def route1001 : Chain :=
  ⟨⟨1359181522, 9663676416⟩, 30, [], 30⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1359181522 9663676416 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 1180079 (mod 8388608): B = 1359451090 (mod 9663676416), clock 30, endpoint 490508237 + 3486784401 z. -/
def route1002 : Chain :=
  ⟨⟨1359451090, 9663676416⟩, 30, [], 30⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1359451090 9663676416 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 1180135 (mod 8388608): B = 1359515602 (mod 9663676416), clock 30, endpoint 163510508 + 1162261467 z. -/
def route1003 : Chain :=
  ⟨⟨1359515602, 9663676416⟩, 30, [], 30⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1359515602 9663676416 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 1180151 (mod 8388608): B = 1359534034 (mod 9663676416), clock 30, endpoint 163512722 + 1162261467 z. -/
def route1004 : Chain :=
  ⟨⟨1359534034, 9663676416⟩, 30, [], 30⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1359534034 9663676416 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 1180280 (mod 8388608): B = 1359682642 (mod 9663676416), clock 30, endpoint 163530596 + 1162261467 z. -/
def route1005 : Chain :=
  ⟨⟨1359682642, 9663676416⟩, 30, [], 30⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1359682642 9663676416 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 1180679 (mod 8388608): B = 1360142290 (mod 9663676416), clock 30, endpoint 54528626 + 387420489 z. -/
def route1006 : Chain :=
  ⟨⟨1360142290, 9663676416⟩, 30, [], 30⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1360142290 9663676416 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 1181043 (mod 8388608): B = 1360561618 (mod 9663676416), clock 30, endpoint 163636310 + 1162261467 z. -/
def route1007 : Chain :=
  ⟨⟨1360561618, 9663676416⟩, 30, [], 30⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1360561618 9663676416 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 1181896 (mod 8388608): B = 1361544274 (mod 9663676416), clock 30, endpoint 163754495 + 1162261467 z. -/
def route1008 : Chain :=
  ⟨⟨1361544274, 9663676416⟩, 30, [], 30⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1361544274 9663676416 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 1182004 (mod 8388608): B = 1361668690 (mod 9663676416), clock 30, endpoint 18196607 + 129140163 z. -/
def route1009 : Chain :=
  ⟨⟨1361668690, 9663676416⟩, 30, [], 30⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1361668690 9663676416 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 1182026 (mod 8388608): B = 1361694034 (mod 9663676416), clock 30, endpoint 163772507 + 1162261467 z. -/
def route1010 : Chain :=
  ⟨⟨1361694034, 9663676416⟩, 30, [], 30⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1361694034 9663676416 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 1182102 (mod 8388608): B = 1361781586 (mod 9663676416), clock 30, endpoint 163783037 + 1162261467 z. -/
def route1011 : Chain :=
  ⟨⟨1361781586, 9663676416⟩, 30, [], 30⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1361781586 9663676416 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 1182344 (mod 8388608): B = 1362060370 (mod 9663676416), clock 30, endpoint 491449700 + 3486784401 z. -/
def route1012 : Chain :=
  ⟨⟨1362060370, 9663676416⟩, 30, [], 30⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1362060370 9663676416 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 1182352 (mod 8388608): B = 1362069586 (mod 9663676416), clock 30, endpoint 163817675 + 1162261467 z. -/
def route1013 : Chain :=
  ⟨⟨1362069586, 9663676416⟩, 30, [], 30⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1362069586 9663676416 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 1182878 (mod 8388608): B = 1362675538 (mod 9663676416), clock 30, endpoint 18210062 + 129140163 z. -/
def route1014 : Chain :=
  ⟨⟨1362675538, 9663676416⟩, 30, [], 30⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1362675538 9663676416 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 1183380 (mod 8388608): B = 1363253842 (mod 9663676416), clock 30, endpoint 491880320 + 3486784401 z. -/
def route1015 : Chain :=
  ⟨⟨1363253842, 9663676416⟩, 30, [], 30⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1363253842 9663676416 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 1183498 (mod 8388608): B = 1363389778 (mod 9663676416), clock 30, endpoint 54658820 + 387420489 z. -/
def route1016 : Chain :=
  ⟨⟨1363389778, 9663676416⟩, 30, [], 30⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1363389778 9663676416 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 1183661 (mod 8388608): B = 1363577554 (mod 9663676416), clock 30, endpoint 6074039 + 43046721 z. -/
def route1017 : Chain :=
  ⟨⟨1363577554, 9663676416⟩, 30, [], 30⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1363577554 9663676416 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 1183681 (mod 8388608): B = 1363600594 (mod 9663676416), clock 30, endpoint 54667271 + 387420489 z. -/
def route1018 : Chain :=
  ⟨⟨1363600594, 9663676416⟩, 30, [], 30⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1363600594 9663676416 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 1184202 (mod 8388608): B = 1364200786 (mod 9663676416), clock 30, endpoint 492221990 + 3486784401 z. -/
def route1019 : Chain :=
  ⟨⟨1364200786, 9663676416⟩, 30, [], 30⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1364200786 9663676416 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 1185175 (mod 8388608): B = 1365321682 (mod 9663676416), clock 30, endpoint 164208809 + 1162261467 z. -/
def route1020 : Chain :=
  ⟨⟨1365321682, 9663676416⟩, 30, [], 30⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1365321682 9663676416 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 1185557 (mod 8388608): B = 1365761746 (mod 9663676416), clock 30, endpoint 54753914 + 387420489 z. -/
def route1021 : Chain :=
  ⟨⟨1365761746, 9663676416⟩, 30, [], 30⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1365761746 9663676416 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 1185619 (mod 8388608): B = 1365833170 (mod 9663676416), clock 30, endpoint 54756776 + 387420489 z. -/
def route1022 : Chain :=
  ⟨⟨1365833170, 9663676416⟩, 30, [], 30⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1365833170 9663676416 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 1185847 (mod 8388608): B = 1366095826 (mod 9663676416), clock 30, endpoint 54767306 + 387420489 z. -/
def route1023 : Chain :=
  ⟨⟨1366095826, 9663676416⟩, 30, [], 30⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1366095826 9663676416 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 1185941 (mod 8388608): B = 1366204114 (mod 9663676416), clock 30, endpoint 6085739 + 43046721 z. -/
def route1024 : Chain :=
  ⟨⟨1366204114, 9663676416⟩, 30, [], 30⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1366204114 9663676416 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 1186159 (mod 8388608): B = 1366455250 (mod 9663676416), clock 30, endpoint 54781715 + 387420489 z. -/
def route1025 : Chain :=
  ⟨⟨1366455250, 9663676416⟩, 30, [], 30⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1366455250 9663676416 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 1186490 (mod 8388608): B = 1366836562 (mod 9663676416), clock 30, endpoint 164391005 + 1162261467 z. -/
def route1026 : Chain :=
  ⟨⟨1366836562, 9663676416⟩, 30, [], 30⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1366836562 9663676416 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 1186645 (mod 8388608): B = 1367015122 (mod 9663676416), clock 30, endpoint 54804161 + 387420489 z. -/
def route1027 : Chain :=
  ⟨⟨1367015122, 9663676416⟩, 30, [], 30⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1367015122 9663676416 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 1186946 (mod 8388608): B = 1367361874 (mod 9663676416), clock 30, endpoint 164454185 + 1162261467 z. -/
def route1028 : Chain :=
  ⟨⟨1367361874, 9663676416⟩, 30, [], 30⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1367361874 9663676416 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 1187022 (mod 8388608): B = 1367449426 (mod 9663676416), clock 30, endpoint 164464715 + 1162261467 z. -/
def route1029 : Chain :=
  ⟨⟨1367449426, 9663676416⟩, 30, [], 30⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1367449426 9663676416 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 1187136 (mod 8388608): B = 1367580754 (mod 9663676416), clock 30, endpoint 164480510 + 1162261467 z. -/
def route1030 : Chain :=
  ⟨⟨1367580754, 9663676416⟩, 30, [], 30⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1367580754 9663676416 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 1187854 (mod 8388608): B = 1368407890 (mod 9663676416), clock 30, endpoint 54859997 + 387420489 z. -/
def route1031 : Chain :=
  ⟨⟨1368407890, 9663676416⟩, 30, [], 30⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1368407890 9663676416 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 1187967 (mod 8388608): B = 1368538066 (mod 9663676416), clock 30, endpoint 164595647 + 1162261467 z. -/
def route1032 : Chain :=
  ⟨⟨1368538066, 9663676416⟩, 30, [], 30⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1368538066 9663676416 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 1188013 (mod 8388608): B = 1368591058 (mod 9663676416), clock 30, endpoint 54867341 + 387420489 z. -/
def route1033 : Chain :=
  ⟨⟨1368591058, 9663676416⟩, 30, [], 30⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1368591058 9663676416 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 1188082 (mod 8388608): B = 1368670546 (mod 9663676416), clock 30, endpoint 54870527 + 387420489 z. -/
def route1034 : Chain :=
  ⟨⟨1368670546, 9663676416⟩, 30, [], 30⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1368670546 9663676416 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 1188243 (mod 8388608): B = 1368856018 (mod 9663676416), clock 30, endpoint 18292655 + 129140163 z. -/
def route1035 : Chain :=
  ⟨⟨1368856018, 9663676416⟩, 30, [], 30⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1368856018 9663676416 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 1188359 (mod 8388608): B = 1368989650 (mod 9663676416), clock 30, endpoint 164649959 + 1162261467 z. -/
def route1036 : Chain :=
  ⟨⟨1368989650, 9663676416⟩, 30, [], 30⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1368989650 9663676416 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 1188456 (mod 8388608): B = 1369101394 (mod 9663676416), clock 30, endpoint 164663399 + 1162261467 z. -/
def route1037 : Chain :=
  ⟨⟨1369101394, 9663676416⟩, 30, [], 30⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1369101394 9663676416 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 1188799 (mod 8388608): B = 1369496530 (mod 9663676416), clock 30, endpoint 18301214 + 129140163 z. -/
def route1038 : Chain :=
  ⟨⟨1369496530, 9663676416⟩, 30, [], 30⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1369496530 9663676416 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 1189127 (mod 8388608): B = 1369874386 (mod 9663676416), clock 30, endpoint 164756369 + 1162261467 z. -/
def route1039 : Chain :=
  ⟨⟨1369874386, 9663676416⟩, 30, [], 30⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1369874386 9663676416 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 1189439 (mod 8388608): B = 1370233810 (mod 9663676416), clock 30, endpoint 164799596 + 1162261467 z. -/
def route1040 : Chain :=
  ⟨⟨1370233810, 9663676416⟩, 30, [], 30⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1370233810 9663676416 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 1189697 (mod 8388608): B = 1370531026 (mod 9663676416), clock 30, endpoint 164835344 + 1162261467 z. -/
def route1041 : Chain :=
  ⟨⟨1370531026, 9663676416⟩, 30, [], 30⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1370531026 9663676416 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 1190963 (mod 8388608): B = 1371989458 (mod 9663676416), clock 30, endpoint 495032249 + 3486784401 z. -/
def route1042 : Chain :=
  ⟨⟨1371989458, 9663676416⟩, 30, [], 30⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1371989458 9663676416 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 1191692 (mod 8388608): B = 1372829266 (mod 9663676416), clock 30, endpoint 55037252 + 387420489 z. -/
def route1043 : Chain :=
  ⟨⟨1372829266, 9663676416⟩, 30, [], 30⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1372829266 9663676416 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 1192362 (mod 8388608): B = 1373601106 (mod 9663676416), clock 30, endpoint 165204584 + 1162261467 z. -/
def route1044 : Chain :=
  ⟨⟨1373601106, 9663676416⟩, 30, [], 30⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1373601106 9663676416 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 1192711 (mod 8388608): B = 1374003154 (mod 9663676416), clock 30, endpoint 495758819 + 3486784401 z. -/
def route1045 : Chain :=
  ⟨⟨1374003154, 9663676416⟩, 30, [], 30⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1374003154 9663676416 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 1192931 (mod 8388608): B = 1374256594 (mod 9663676416), clock 30, endpoint 18364826 + 129140163 z. -/
def route1046 : Chain :=
  ⟨⟨1374256594, 9663676416⟩, 30, [], 30⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1374256594 9663676416 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 1193076 (mod 8388608): B = 1374423634 (mod 9663676416), clock 30, endpoint 495910532 + 3486784401 z. -/
def route1047 : Chain :=
  ⟨⟨1374423634, 9663676416⟩, 30, [], 30⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1374423634 9663676416 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 1193300 (mod 8388608): B = 1374681682 (mod 9663676416), clock 30, endpoint 165334547 + 1162261467 z. -/
def route1048 : Chain :=
  ⟨⟨1374681682, 9663676416⟩, 30, [], 30⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1374681682 9663676416 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 1193395 (mod 8388608): B = 1374791122 (mod 9663676416), clock 30, endpoint 496043129 + 3486784401 z. -/
def route1049 : Chain :=
  ⟨⟨1374791122, 9663676416⟩, 30, [], 30⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1374791122 9663676416 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 1193410 (mod 8388608): B = 1374808402 (mod 9663676416), clock 30, endpoint 55116596 + 387420489 z. -/
def route1050 : Chain :=
  ⟨⟨1374808402, 9663676416⟩, 30, [], 30⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1374808402 9663676416 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 1193592 (mod 8388608): B = 1375018066 (mod 9663676416), clock 30, endpoint 55125002 + 387420489 z. -/
def route1051 : Chain :=
  ⟨⟨1375018066, 9663676416⟩, 30, [], 30⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1375018066 9663676416 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 1193701 (mod 8388608): B = 1375143634 (mod 9663676416), clock 30, endpoint 18376679 + 129140163 z. -/
def route1052 : Chain :=
  ⟨⟨1375143634, 9663676416⟩, 30, [], 30⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1375143634 9663676416 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 1193832 (mod 8388608): B = 1375294546 (mod 9663676416), clock 30, endpoint 165408257 + 1162261467 z. -/
def route1053 : Chain :=
  ⟨⟨1375294546, 9663676416⟩, 30, [], 30⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1375294546 9663676416 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 1193849 (mod 8388608): B = 1375314130 (mod 9663676416), clock 30, endpoint 6126320 + 43046721 z. -/
def route1054 : Chain :=
  ⟨⟨1375314130, 9663676416⟩, 30, [], 30⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1375314130 9663676416 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 1194018 (mod 8388608): B = 1375508818 (mod 9663676416), clock 30, endpoint 55144676 + 387420489 z. -/
def route1055 : Chain :=
  ⟨⟨1375508818, 9663676416⟩, 30, [], 30⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1375508818 9663676416 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 1194164 (mod 8388608): B = 1375677010 (mod 9663676416), clock 30, endpoint 18383807 + 129140163 z. -/
def route1056 : Chain :=
  ⟨⟨1375677010, 9663676416⟩, 30, [], 30⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1375677010 9663676416 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 1194382 (mod 8388608): B = 1375928146 (mod 9663676416), clock 30, endpoint 165484460 + 1162261467 z. -/
def route1057 : Chain :=
  ⟨⟨1375928146, 9663676416⟩, 30, [], 30⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1375928146 9663676416 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 1194605 (mod 8388608): B = 1376185042 (mod 9663676416), clock 30, endpoint 6130199 + 43046721 z. -/
def route1058 : Chain :=
  ⟨⟨1376185042, 9663676416⟩, 30, [], 30⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1376185042 9663676416 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 1194724 (mod 8388608): B = 1376322130 (mod 9663676416), clock 30, endpoint 165531845 + 1162261467 z. -/
def route1059 : Chain :=
  ⟨⟨1376322130, 9663676416⟩, 30, [], 30⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1376322130 9663676416 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 1194765 (mod 8388608): B = 1376369362 (mod 9663676416), clock 30, endpoint 18393059 + 129140163 z. -/
def route1060 : Chain :=
  ⟨⟨1376369362, 9663676416⟩, 30, [], 30⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1376369362 9663676416 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 1194846 (mod 8388608): B = 1376462674 (mod 9663676416), clock 30, endpoint 55182917 + 387420489 z. -/
def route1061 : Chain :=
  ⟨⟨1376462674, 9663676416⟩, 30, [], 30⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1376462674 9663676416 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 1194854 (mod 8388608): B = 1376471890 (mod 9663676416), clock 30, endpoint 55183286 + 387420489 z. -/
def route1062 : Chain :=
  ⟨⟨1376471890, 9663676416⟩, 30, [], 30⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1376471890 9663676416 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 1194968 (mod 8388608): B = 1376603218 (mod 9663676416), clock 30, endpoint 55188551 + 387420489 z. -/
def route1063 : Chain :=
  ⟨⟨1376603218, 9663676416⟩, 30, [], 30⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1376603218 9663676416 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 1195677 (mod 8388608): B = 1377419986 (mod 9663676416), clock 30, endpoint 18407099 + 129140163 z. -/
def route1064 : Chain :=
  ⟨⟨1377419986, 9663676416⟩, 30, [], 30⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1377419986 9663676416 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 1196087 (mod 8388608): B = 1377892306 (mod 9663676416), clock 30, endpoint 165720692 + 1162261467 z. -/
def route1065 : Chain :=
  ⟨⟨1377892306, 9663676416⟩, 30, [], 30⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1377892306 9663676416 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 1196230 (mod 8388608): B = 1378057042 (mod 9663676416), clock 30, endpoint 18415613 + 129140163 z. -/
def route1066 : Chain :=
  ⟨⟨1378057042, 9663676416⟩, 30, [], 30⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1378057042 9663676416 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 1196416 (mod 8388608): B = 1378271314 (mod 9663676416), clock 30, endpoint 165766277 + 1162261467 z. -/
def route1067 : Chain :=
  ⟨⟨1378271314, 9663676416⟩, 30, [], 30⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1378271314 9663676416 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 1196595 (mod 8388608): B = 1378477522 (mod 9663676416), clock 30, endpoint 497373230 + 3486784401 z. -/
def route1068 : Chain :=
  ⟨⟨1378477522, 9663676416⟩, 30, [], 30⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1378477522 9663676416 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 1196758 (mod 8388608): B = 1378665298 (mod 9663676416), clock 30, endpoint 165813662 + 1162261467 z. -/
def route1069 : Chain :=
  ⟨⟨1378665298, 9663676416⟩, 30, [], 30⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1378665298 9663676416 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 1196846 (mod 8388608): B = 1378766674 (mod 9663676416), clock 30, endpoint 4477298024 + 31381059609 z. -/
def route1070 : Chain :=
  ⟨⟨1378766674, 9663676416⟩, 30, [], 30⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1378766674 9663676416 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 1196902 (mod 8388608): B = 1378831186 (mod 9663676416), clock 30, endpoint 165833612 + 1162261467 z. -/
def route1071 : Chain :=
  ⟨⟨1378831186, 9663676416⟩, 30, [], 30⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1378831186 9663676416 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 1197554 (mod 8388608): B = 1379582290 (mod 9663676416), clock 30, endpoint 165923948 + 1162261467 z. -/
def route1072 : Chain :=
  ⟨⟨1379582290, 9663676416⟩, 30, [], 30⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1379582290 9663676416 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 1197934 (mod 8388608): B = 1380020050 (mod 9663676416), clock 30, endpoint 165976598 + 1162261467 z. -/
def route1073 : Chain :=
  ⟨⟨1380020050, 9663676416⟩, 30, [], 30⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1380020050 9663676416 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 1198184 (mod 8388608): B = 1380308050 (mod 9663676416), clock 30, endpoint 166011236 + 1162261467 z. -/
def route1074 : Chain :=
  ⟨⟨1380308050, 9663676416⟩, 30, [], 30⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1380308050 9663676416 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 1198200 (mod 8388608): B = 1380326482 (mod 9663676416), clock 30, endpoint 166013453 + 1162261467 z. -/
def route1075 : Chain :=
  ⟨⟨1380326482, 9663676416⟩, 30, [], 30⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1380326482 9663676416 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 1198238 (mod 8388608): B = 1380370258 (mod 9663676416), clock 30, endpoint 166018718 + 1162261467 z. -/
def route1076 : Chain :=
  ⟨⟨1380370258, 9663676416⟩, 30, [], 30⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1380370258 9663676416 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 1198259 (mod 8388608): B = 1380394450 (mod 9663676416), clock 30, endpoint 55340543 + 387420489 z. -/
def route1077 : Chain :=
  ⟨⟨1380394450, 9663676416⟩, 30, [], 30⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1380394450 9663676416 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 1198390 (mod 8388608): B = 1380545362 (mod 9663676416), clock 30, endpoint 166039778 + 1162261467 z. -/
def route1078 : Chain :=
  ⟨⟨1380545362, 9663676416⟩, 30, [], 30⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1380545362 9663676416 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 1198646 (mod 8388608): B = 1380840274 (mod 9663676416), clock 30, endpoint 55358417 + 387420489 z. -/
def route1079 : Chain :=
  ⟨⟨1380840274, 9663676416⟩, 30, [], 30⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1380840274 9663676416 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 1198984 (mod 8388608): B = 1381229650 (mod 9663676416), clock 30, endpoint 498366233 + 3486784401 z. -/
def route1080 : Chain :=
  ⟨⟨1381229650, 9663676416⟩, 30, [], 30⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1381229650 9663676416 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 1199855 (mod 8388608): B = 1382233042 (mod 9663676416), clock 30, endpoint 55414253 + 387420489 z. -/
def route1081 : Chain :=
  ⟨⟨1382233042, 9663676416⟩, 30, [], 30⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1382233042 9663676416 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 1199969 (mod 8388608): B = 1382364370 (mod 9663676416), clock 30, endpoint 55419518 + 387420489 z. -/
def route1082 : Chain :=
  ⟨⟨1382364370, 9663676416⟩, 30, [], 30⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1382364370 9663676416 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 1200114 (mod 8388608): B = 1382531410 (mod 9663676416), clock 30, endpoint 498835928 + 3486784401 z. -/
def route1083 : Chain :=
  ⟨⟨1382531410, 9663676416⟩, 30, [], 30⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1382531410 9663676416 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 1201459 (mod 8388608): B = 1384080850 (mod 9663676416), clock 30, endpoint 55488332 + 387420489 z. -/
def route1084 : Chain :=
  ⟨⟨1384080850, 9663676416⟩, 30, [], 30⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1384080850 9663676416 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 1201513 (mod 8388608): B = 1384143058 (mod 9663676416), clock 30, endpoint 166472477 + 1162261467 z. -/
def route1085 : Chain :=
  ⟨⟨1384143058, 9663676416⟩, 30, [], 30⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1384143058 9663676416 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 1201831 (mod 8388608): B = 1384509394 (mod 9663676416), clock 30, endpoint 55505513 + 387420489 z. -/
def route1086 : Chain :=
  ⟨⟨1384509394, 9663676416⟩, 30, [], 30⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1384509394 9663676416 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 1202021 (mod 8388608): B = 1384728274 (mod 9663676416), clock 30, endpoint 55514288 + 387420489 z. -/
def route1087 : Chain :=
  ⟨⟨1384728274, 9663676416⟩, 30, [], 30⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1384728274 9663676416 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 1202322 (mod 8388608): B = 1385075026 (mod 9663676416), clock 30, endpoint 166584566 + 1162261467 z. -/
def route1088 : Chain :=
  ⟨⟨1385075026, 9663676416⟩, 30, [], 30⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1385075026 9663676416 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 1202360 (mod 8388608): B = 1385118802 (mod 9663676416), clock 30, endpoint 166589831 + 1162261467 z. -/
def route1089 : Chain :=
  ⟨⟨1385118802, 9663676416⟩, 30, [], 30⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1385118802 9663676416 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 1203586 (mod 8388608): B = 1386531154 (mod 9663676416), clock 30, endpoint 500279087 + 3486784401 z. -/
def route1090 : Chain :=
  ⟨⟨1386531154, 9663676416⟩, 30, [], 30⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1386531154 9663676416 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 1203663 (mod 8388608): B = 1386619858 (mod 9663676416), clock 30, endpoint 55590122 + 387420489 z. -/
def route1091 : Chain :=
  ⟨⟨1386619858, 9663676416⟩, 30, [], 30⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1386619858 9663676416 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 1203731 (mod 8388608): B = 1386698194 (mod 9663676416), clock 30, endpoint 55593263 + 387420489 z. -/
def route1092 : Chain :=
  ⟨⟨1386698194, 9663676416⟩, 30, [], 30⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1386698194 9663676416 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 1203961 (mod 8388608): B = 1386963154 (mod 9663676416), clock 30, endpoint 18534629 + 129140163 z. -/
def route1093 : Chain :=
  ⟨⟨1386963154, 9663676416⟩, 30, [], 30⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1386963154 9663676416 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 1204180 (mod 8388608): B = 1387215442 (mod 9663676416), clock 30, endpoint 55613999 + 387420489 z. -/
def route1094 : Chain :=
  ⟨⟨1387215442, 9663676416⟩, 30, [], 30⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1387215442 9663676416 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 1204271 (mod 8388608): B = 1387320274 (mod 9663676416), clock 30, endpoint 55618202 + 387420489 z. -/
def route1095 : Chain :=
  ⟨⟨1387320274, 9663676416⟩, 30, [], 30⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1387320274 9663676416 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 1204909 (mod 8388608): B = 1388055250 (mod 9663676416), clock 30, endpoint 500829014 + 3486784401 z. -/
def route1096 : Chain :=
  ⟨⟨1388055250, 9663676416⟩, 30, [], 30⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1388055250 9663676416 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 1205187 (mod 8388608): B = 1388375506 (mod 9663676416), clock 30, endpoint 166981520 + 1162261467 z. -/
def route1097 : Chain :=
  ⟨⟨1388375506, 9663676416⟩, 30, [], 30⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1388375506 9663676416 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 1205327 (mod 8388608): B = 1388536786 (mod 9663676416), clock 30, endpoint 55666973 + 387420489 z. -/
def route1098 : Chain :=
  ⟨⟨1388536786, 9663676416⟩, 30, [], 30⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1388536786 9663676416 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 1205695 (mod 8388608): B = 1388960722 (mod 9663676416), clock 30, endpoint 18561323 + 129140163 z. -/
def route1099 : Chain :=
  ⟨⟨1388960722, 9663676416⟩, 30, [], 30⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1388960722 9663676416 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 1206355 (mod 8388608): B = 1389721042 (mod 9663676416), clock 30, endpoint 18571484 + 129140163 z. -/
def route1100 : Chain :=
  ⟨⟨1389721042, 9663676416⟩, 30, [], 30⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1389721042 9663676416 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 1206733 (mod 8388608): B = 1390156498 (mod 9663676416), clock 30, endpoint 55731908 + 387420489 z. -/
def route1101 : Chain :=
  ⟨⟨1390156498, 9663676416⟩, 30, [], 30⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1390156498 9663676416 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 1206904 (mod 8388608): B = 1390353490 (mod 9663676416), clock 30, endpoint 501658238 + 3486784401 z. -/
def route1102 : Chain :=
  ⟨⟨1390353490, 9663676416⟩, 30, [], 30⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1390353490 9663676416 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 1207291 (mod 8388608): B = 1390799314 (mod 9663676416), clock 30, endpoint 18585893 + 129140163 z. -/
def route1103 : Chain :=
  ⟨⟨1390799314, 9663676416⟩, 30, [], 30⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1390799314 9663676416 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 1207954 (mod 8388608): B = 1391563090 (mod 9663676416), clock 30, endpoint 167364893 + 1162261467 z. -/
def route1104 : Chain :=
  ⟨⟨1391563090, 9663676416⟩, 30, [], 30⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1391563090 9663676416 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 1208005 (mod 8388608): B = 1391621842 (mod 9663676416), clock 30, endpoint 2066321 + 14348907 z. -/
def route1105 : Chain :=
  ⟨⟨1391621842, 9663676416⟩, 30, [], 30⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1391621842 9663676416 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 1208376 (mod 8388608): B = 1392049234 (mod 9663676416), clock 30, endpoint 502270085 + 3486784401 z. -/
def route1106 : Chain :=
  ⟨⟨1392049234, 9663676416⟩, 30, [], 30⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1392049234 9663676416 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 1208384 (mod 8388608): B = 1392058450 (mod 9663676416), clock 30, endpoint 167424470 + 1162261467 z. -/
def route1107 : Chain :=
  ⟨⟨1392058450, 9663676416⟩, 30, [], 30⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1392058450 9663676416 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 1208436 (mod 8388608): B = 1392118354 (mod 9663676416), clock 30, endpoint 55810559 + 387420489 z. -/
def route1108 : Chain :=
  ⟨⟨1392118354, 9663676416⟩, 30, [], 30⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1392118354 9663676416 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 1208552 (mod 8388608): B = 1392251986 (mod 9663676416), clock 30, endpoint 167447747 + 1162261467 z. -/
def route1109 : Chain :=
  ⟨⟨1392251986, 9663676416⟩, 30, [], 30⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1392251986 9663676416 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 1208606 (mod 8388608): B = 1392314194 (mod 9663676416), clock 30, endpoint 6202046 + 43046721 z. -/
def route1110 : Chain :=
  ⟨⟨1392314194, 9663676416⟩, 30, [], 30⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1392314194 9663676416 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 1208659 (mod 8388608): B = 1392375250 (mod 9663676416), clock 30, endpoint 18606953 + 129140163 z. -/
def route1111 : Chain :=
  ⟨⟨1392375250, 9663676416⟩, 30, [], 30⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1392375250 9663676416 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 1208671 (mod 8388608): B = 1392389074 (mod 9663676416), clock 30, endpoint 55821413 + 387420489 z. -/
def route1112 : Chain :=
  ⟨⟨1392389074, 9663676416⟩, 30, [], 30⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1392389074 9663676416 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 1209014 (mod 8388608): B = 1392784210 (mod 9663676416), clock 30, endpoint 55837253 + 387420489 z. -/
def route1113 : Chain :=
  ⟨⟨1392784210, 9663676416⟩, 30, [], 30⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1392784210 9663676416 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 1209550 (mod 8388608): B = 1393401682 (mod 9663676416), clock 30, endpoint 167586023 + 1162261467 z. -/
def route1114 : Chain :=
  ⟨⟨1393401682, 9663676416⟩, 30, [], 30⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1393401682 9663676416 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 1209652 (mod 8388608): B = 1393519186 (mod 9663676416), clock 30, endpoint 55866719 + 387420489 z. -/
def route1115 : Chain :=
  ⟨⟨1393519186, 9663676416⟩, 30, [], 30⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1393519186 9663676416 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 1209664 (mod 8388608): B = 1393533010 (mod 9663676416), clock 30, endpoint 167601818 + 1162261467 z. -/
def route1116 : Chain :=
  ⟨⟨1393533010, 9663676416⟩, 30, [], 30⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1393533010 9663676416 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 1209812 (mod 8388608): B = 1393703506 (mod 9663676416), clock 30, endpoint 55874108 + 387420489 z. -/
def route1117 : Chain :=
  ⟨⟨1393703506, 9663676416⟩, 30, [], 30⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1393703506 9663676416 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 1210117 (mod 8388608): B = 1394054866 (mod 9663676416), clock 30, endpoint 18629399 + 129140163 z. -/
def route1118 : Chain :=
  ⟨⟨1394054866, 9663676416⟩, 30, [], 30⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1394054866 9663676416 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 1210437 (mod 8388608): B = 1394423506 (mod 9663676416), clock 30, endpoint 6211442 + 43046721 z. -/
def route1119 : Chain :=
  ⟨⟨1394423506, 9663676416⟩, 30, [], 30⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1394423506 9663676416 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 1210675 (mod 8388608): B = 1394697682 (mod 9663676416), clock 30, endpoint 167741894 + 1162261467 z. -/
def route1120 : Chain :=
  ⟨⟨1394697682, 9663676416⟩, 30, [], 30⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1394697682 9663676416 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 1210680 (mod 8388608): B = 1394703442 (mod 9663676416), clock 30, endpoint 18638066 + 129140163 z. -/
def route1121 : Chain :=
  ⟨⟨1394703442, 9663676416⟩, 30, [], 30⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1394703442 9663676416 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 1210686 (mod 8388608): B = 1394710354 (mod 9663676416), clock 30, endpoint 55914473 + 387420489 z. -/
def route1122 : Chain :=
  ⟨⟨1394710354, 9663676416⟩, 30, [], 30⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1394710354 9663676416 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 1210690 (mod 8388608): B = 1394714962 (mod 9663676416), clock 30, endpoint 167743973 + 1162261467 z. -/
def route1123 : Chain :=
  ⟨⟨1394714962, 9663676416⟩, 30, [], 30⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1394714962 9663676416 :=
  path (face J) hinv route1123 (by decide +kernel)

/-- n = 1210762 (mod 8388608): B = 1394797906 (mod 9663676416), clock 30, endpoint 55917983 + 387420489 z. -/
def route1124 : Chain :=
  ⟨⟨1394797906, 9663676416⟩, 30, [], 30⟩

theorem line1124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1394797906 9663676416 :=
  path (face J) hinv route1124 (by decide +kernel)

/-- n = 1211134 (mod 8388608): B = 1395226450 (mod 9663676416), clock 30, endpoint 55935164 + 387420489 z. -/
def route1125 : Chain :=
  ⟨⟨1395226450, 9663676416⟩, 30, [], 30⟩

theorem line1125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1395226450 9663676416 :=
  path (face J) hinv route1125 (by decide +kernel)

/-- n = 1211446 (mod 8388608): B = 1395585874 (mod 9663676416), clock 30, endpoint 55949573 + 387420489 z. -/
def route1126 : Chain :=
  ⟨⟨1395585874, 9663676416⟩, 30, [], 30⟩

theorem line1126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1395585874 9663676416 :=
  path (face J) hinv route1126 (by decide +kernel)

/-- n = 1212286 (mod 8388608): B = 1396553554 (mod 9663676416), clock 30, endpoint 167965103 + 1162261467 z. -/
def route1127 : Chain :=
  ⟨⟨1396553554, 9663676416⟩, 30, [], 30⟩

theorem line1127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1396553554 9663676416 :=
  path (face J) hinv route1127 (by decide +kernel)

/-- n = 1213386 (mod 8388608): B = 1397820754 (mod 9663676416), clock 30, endpoint 168117509 + 1162261467 z. -/
def route1128 : Chain :=
  ⟨⟨1397820754, 9663676416⟩, 30, [], 30⟩

theorem line1128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1397820754 9663676416 :=
  path (face J) hinv route1128 (by decide +kernel)

/-- n = 1214016 (mod 8388608): B = 1398546514 (mod 9663676416), clock 30, endpoint 168204797 + 1162261467 z. -/
def route1129 : Chain :=
  ⟨⟨1398546514, 9663676416⟩, 30, [], 30⟩

theorem line1129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1398546514 9663676416 :=
  path (face J) hinv route1129 (by decide +kernel)

/-- n = 1214319 (mod 8388608): B = 1398895570 (mod 9663676416), clock 30, endpoint 56082260 + 387420489 z. -/
def route1130 : Chain :=
  ⟨⟨1398895570, 9663676416⟩, 30, [], 30⟩

theorem line1130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1398895570 9663676416 :=
  path (face J) hinv route1130 (by decide +kernel)

/-- n = 1214774 (mod 8388608): B = 1399419730 (mod 9663676416), clock 30, endpoint 504929459 + 3486784401 z. -/
def route1131 : Chain :=
  ⟨⟨1399419730, 9663676416⟩, 30, [], 30⟩

theorem line1131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1399419730 9663676416 :=
  path (face J) hinv route1131 (by decide +kernel)

/-- n = 1214808 (mod 8388608): B = 1399458898 (mod 9663676416), clock 30, endpoint 18701615 + 129140163 z. -/
def route1132 : Chain :=
  ⟨⟨1399458898, 9663676416⟩, 30, [], 30⟩

theorem line1132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1399458898 9663676416 :=
  path (face J) hinv route1132 (by decide +kernel)

/-- n = 1215629 (mod 8388608): B = 1400404690 (mod 9663676416), clock 30, endpoint 2079362 + 14348907 z. -/
def route1133 : Chain :=
  ⟨⟨1400404690, 9663676416⟩, 30, [], 30⟩

theorem line1133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1400404690 9663676416 :=
  path (face J) hinv route1133 (by decide +kernel)

/-- n = 1215946 (mod 8388608): B = 1400769874 (mod 9663676416), clock 30, endpoint 505416611 + 3486784401 z. -/
def route1134 : Chain :=
  ⟨⟨1400769874, 9663676416⟩, 30, [], 30⟩

theorem line1134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1400769874 9663676416 :=
  path (face J) hinv route1134 (by decide +kernel)

/-- n = 1216371 (mod 8388608): B = 1401259474 (mod 9663676416), clock 30, endpoint 56177030 + 387420489 z. -/
def route1135 : Chain :=
  ⟨⟨1401259474, 9663676416⟩, 30, [], 30⟩

theorem line1135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1401259474 9663676416 :=
  path (face J) hinv route1135 (by decide +kernel)

/-- n = 1216687 (mod 8388608): B = 1401623506 (mod 9663676416), clock 30, endpoint 1517173841 + 10460353203 z. -/
def route1136 : Chain :=
  ⟨⟨1401623506, 9663676416⟩, 30, [], 30⟩

theorem line1136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1401623506 9663676416 :=
  path (face J) hinv route1136 (by decide +kernel)

/-- n = 1217169 (mod 8388608): B = 1402178770 (mod 9663676416), clock 30, endpoint 56213885 + 387420489 z. -/
def route1137 : Chain :=
  ⟨⟨1402178770, 9663676416⟩, 30, [], 30⟩

theorem line1137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1402178770 9663676416 :=
  path (face J) hinv route1137 (by decide +kernel)

/-- n = 1218207 (mod 8388608): B = 1403374546 (mod 9663676416), clock 30, endpoint 168785471 + 1162261467 z. -/
def route1138 : Chain :=
  ⟨⟨1403374546, 9663676416⟩, 30, [], 30⟩

theorem line1138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1403374546 9663676416 :=
  path (face J) hinv route1138 (by decide +kernel)

/-- n = 1218403 (mod 8388608): B = 1403600338 (mod 9663676416), clock 30, endpoint 6252320 + 43046721 z. -/
def route1139 : Chain :=
  ⟨⟨1403600338, 9663676416⟩, 30, [], 30⟩

theorem line1139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1403600338 9663676416 :=
  path (face J) hinv route1139 (by decide +kernel)

/-- n = 1218767 (mod 8388608): B = 1404019666 (mod 9663676416), clock 30, endpoint 18762563 + 129140163 z. -/
def route1140 : Chain :=
  ⟨⟨1404019666, 9663676416⟩, 30, [], 30⟩

theorem line1140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1404019666 9663676416 :=
  path (face J) hinv route1140 (by decide +kernel)

/-- n = 1218881 (mod 8388608): B = 1404150994 (mod 9663676416), clock 30, endpoint 18764318 + 129140163 z. -/
def route1141 : Chain :=
  ⟨⟨1404150994, 9663676416⟩, 30, [], 30⟩

theorem line1141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1404150994 9663676416 :=
  path (face J) hinv route1141 (by decide +kernel)

/-- n = 1218990 (mod 8388608): B = 1404276562 (mod 9663676416), clock 30, endpoint 168893957 + 1162261467 z. -/
def route1142 : Chain :=
  ⟨⟨1404276562, 9663676416⟩, 30, [], 30⟩

theorem line1142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1404276562 9663676416 :=
  path (face J) hinv route1142 (by decide +kernel)

/-- n = 1219119 (mod 8388608): B = 1404425170 (mod 9663676416), clock 30, endpoint 168911831 + 1162261467 z. -/
def route1143 : Chain :=
  ⟨⟨1404425170, 9663676416⟩, 30, [], 30⟩

theorem line1143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1404425170 9663676416 :=
  path (face J) hinv route1143 (by decide +kernel)

/-- n = 1219784 (mod 8388608): B = 1405191250 (mod 9663676416), clock 30, endpoint 56334656 + 387420489 z. -/
def route1144 : Chain :=
  ⟨⟨1405191250, 9663676416⟩, 30, [], 30⟩

theorem line1144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1405191250 9663676416 :=
  path (face J) hinv route1144 (by decide +kernel)

/-- n = 1220341 (mod 8388608): B = 1405832914 (mod 9663676416), clock 30, endpoint 6262265 + 43046721 z. -/
def route1145 : Chain :=
  ⟨⟨1405832914, 9663676416⟩, 30, [], 30⟩

theorem line1145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1405832914 9663676416 :=
  path (face J) hinv route1145 (by decide +kernel)

/-- n = 1220387 (mod 8388608): B = 1405885906 (mod 9663676416), clock 30, endpoint 18787502 + 129140163 z. -/
def route1146 : Chain :=
  ⟨⟨1405885906, 9663676416⟩, 30, [], 30⟩

theorem line1146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1405885906 9663676416 :=
  path (face J) hinv route1146 (by decide +kernel)

/-- n = 1220521 (mod 8388608): B = 1406040274 (mod 9663676416), clock 30, endpoint 56368694 + 387420489 z. -/
def route1147 : Chain :=
  ⟨⟨1406040274, 9663676416⟩, 30, [], 30⟩

theorem line1147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1406040274 9663676416 :=
  path (face J) hinv route1147 (by decide +kernel)

/-- n = 1220855 (mod 8388608): B = 1406425042 (mod 9663676416), clock 30, endpoint 56384120 + 387420489 z. -/
def route1148 : Chain :=
  ⟨⟨1406425042, 9663676416⟩, 30, [], 30⟩

theorem line1148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1406425042 9663676416 :=
  path (face J) hinv route1148 (by decide +kernel)

/-- n = 1221266 (mod 8388608): B = 1406898514 (mod 9663676416), clock 30, endpoint 56403101 + 387420489 z. -/
def route1149 : Chain :=
  ⟨⟨1406898514, 9663676416⟩, 30, [], 30⟩

theorem line1149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1406898514 9663676416 :=
  path (face J) hinv route1149 (by decide +kernel)

/-- n = 1221413 (mod 8388608): B = 1407067858 (mod 9663676416), clock 30, endpoint 18803297 + 129140163 z. -/
def route1150 : Chain :=
  ⟨⟨1407067858, 9663676416⟩, 30, [], 30⟩

theorem line1150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1407067858 9663676416 :=
  path (face J) hinv route1150 (by decide +kernel)

/-- n = 1221959 (mod 8388608): B = 1407696850 (mod 9663676416), clock 30, endpoint 18811703 + 129140163 z. -/
def route1151 : Chain :=
  ⟨⟨1407696850, 9663676416⟩, 30, [], 30⟩

theorem line1151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1407696850 9663676416 :=
  path (face J) hinv route1151 (by decide +kernel)

/-- n = 1222195 (mod 8388608): B = 1407968722 (mod 9663676416), clock 30, endpoint 169338017 + 1162261467 z. -/
def route1152 : Chain :=
  ⟨⟨1407968722, 9663676416⟩, 30, [], 30⟩

theorem line1152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1407968722 9663676416 :=
  path (face J) hinv route1152 (by decide +kernel)

/-- n = 1222520 (mod 8388608): B = 1408343122 (mod 9663676416), clock 30, endpoint 56461016 + 387420489 z. -/
def route1153 : Chain :=
  ⟨⟨1408343122, 9663676416⟩, 30, [], 30⟩

theorem line1153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1408343122 9663676416 :=
  path (face J) hinv route1153 (by decide +kernel)

/-- n = 1222629 (mod 8388608): B = 1408468690 (mod 9663676416), clock 30, endpoint 18822017 + 129140163 z. -/
def route1154 : Chain :=
  ⟨⟨1408468690, 9663676416⟩, 30, [], 30⟩

theorem line1154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1408468690 9663676416 :=
  path (face J) hinv route1154 (by decide +kernel)

/-- n = 1223427 (mod 8388608): B = 1409387986 (mod 9663676416), clock 30, endpoint 18834302 + 129140163 z. -/
def route1155 : Chain :=
  ⟨⟨1409387986, 9663676416⟩, 30, [], 30⟩

theorem line1155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1409387986 9663676416 :=
  path (face J) hinv route1155 (by decide +kernel)

/-- n = 1223465 (mod 8388608): B = 1409431762 (mod 9663676416), clock 30, endpoint 18834887 + 129140163 z. -/
def route1156 : Chain :=
  ⟨⟨1409431762, 9663676416⟩, 30, [], 30⟩

theorem line1156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1409431762 9663676416 :=
  path (face J) hinv route1156 (by decide +kernel)

/-- n = 1223658 (mod 8388608): B = 1409654098 (mod 9663676416), clock 30, endpoint 508622156 + 3486784401 z. -/
def route1157 : Chain :=
  ⟨⟨1409654098, 9663676416⟩, 30, [], 30⟩

theorem line1157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1409654098 9663676416 :=
  path (face J) hinv route1157 (by decide +kernel)

/-- n = 1224149 (mod 8388608): B = 1410219730 (mod 9663676416), clock 30, endpoint 18845417 + 129140163 z. -/
def route1158 : Chain :=
  ⟨⟨1410219730, 9663676416⟩, 30, [], 30⟩

theorem line1158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1410219730 9663676416 :=
  path (face J) hinv route1158 (by decide +kernel)

/-- n = 1224595 (mod 8388608): B = 1410733522 (mod 9663676416), clock 30, endpoint 18852284 + 129140163 z. -/
def route1159 : Chain :=
  ⟨⟨1410733522, 9663676416⟩, 30, [], 30⟩

theorem line1159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1410733522 9663676416 :=
  path (face J) hinv route1159 (by decide +kernel)

/-- n = 1224831 (mod 8388608): B = 1411005394 (mod 9663676416), clock 30, endpoint 509109725 + 3486784401 z. -/
def route1160 : Chain :=
  ⟨⟨1411005394, 9663676416⟩, 30, [], 30⟩

theorem line1160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1411005394 9663676416 :=
  path (face J) hinv route1160 (by decide +kernel)

/-- n = 1225682 (mod 8388608): B = 1411985746 (mod 9663676416), clock 30, endpoint 56607050 + 387420489 z. -/
def route1161 : Chain :=
  ⟨⟨1411985746, 9663676416⟩, 30, [], 30⟩

theorem line1161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1411985746 9663676416 :=
  path (face J) hinv route1161 (by decide +kernel)

/-- n = 1226087 (mod 8388608): B = 1412452306 (mod 9663676416), clock 30, endpoint 509631788 + 3486784401 z. -/
def route1162 : Chain :=
  ⟨⟨1412452306, 9663676416⟩, 30, [], 30⟩

theorem line1162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1412452306 9663676416 :=
  path (face J) hinv route1162 (by decide +kernel)

/-- n = 1226264 (mod 8388608): B = 1412656210 (mod 9663676416), clock 30, endpoint 1529116076 + 10460353203 z. -/
def route1163 : Chain :=
  ⟨⟨1412656210, 9663676416⟩, 30, [], 30⟩

theorem line1163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1412656210 9663676416 :=
  path (face J) hinv route1163 (by decide +kernel)

/-- n = 1226366 (mod 8388608): B = 1412773714 (mod 9663676416), clock 30, endpoint 56638640 + 387420489 z. -/
def route1164 : Chain :=
  ⟨⟨1412773714, 9663676416⟩, 30, [], 30⟩

theorem line1164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1412773714 9663676416 :=
  path (face J) hinv route1164 (by decide +kernel)

/-- n = 1226510 (mod 8388608): B = 1412939602 (mod 9663676416), clock 30, endpoint 56645291 + 387420489 z. -/
def route1165 : Chain :=
  ⟨⟨1412939602, 9663676416⟩, 30, [], 30⟩

theorem line1165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1412939602 9663676416 :=
  path (face J) hinv route1165 (by decide +kernel)

/-- n = 1226947 (mod 8388608): B = 1413443026 (mod 9663676416), clock 30, endpoint 169996421 + 1162261467 z. -/
def route1166 : Chain :=
  ⟨⟨1413443026, 9663676416⟩, 30, [], 30⟩

theorem line1166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1413443026 9663676416 :=
  path (face J) hinv route1166 (by decide +kernel)

/-- n = 1226974 (mod 8388608): B = 1413474130 (mod 9663676416), clock 30, endpoint 56666720 + 387420489 z. -/
def route1167 : Chain :=
  ⟨⟨1413474130, 9663676416⟩, 30, [], 30⟩

theorem line1167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1413474130 9663676416 :=
  path (face J) hinv route1167 (by decide +kernel)

/-- n = 1226999 (mod 8388608): B = 1413502930 (mod 9663676416), clock 30, endpoint 18889292 + 129140163 z. -/
def route1168 : Chain :=
  ⟨⟨1413502930, 9663676416⟩, 30, [], 30⟩

theorem line1168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1413502930 9663676416 :=
  path (face J) hinv route1168 (by decide +kernel)

/-- n = 1227138 (mod 8388608): B = 1413663058 (mod 9663676416), clock 30, endpoint 170022881 + 1162261467 z. -/
def route1169 : Chain :=
  ⟨⟨1413663058, 9663676416⟩, 30, [], 30⟩

theorem line1169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1413663058 9663676416 :=
  path (face J) hinv route1169 (by decide +kernel)

/-- n = 1227377 (mod 8388608): B = 1413938386 (mod 9663676416), clock 30, endpoint 56685332 + 387420489 z. -/
def route1170 : Chain :=
  ⟨⟨1413938386, 9663676416⟩, 30, [], 30⟩

theorem line1170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1413938386 9663676416 :=
  path (face J) hinv route1170 (by decide +kernel)

/-- n = 1227506 (mod 8388608): B = 1414086994 (mod 9663676416), clock 30, endpoint 56691290 + 387420489 z. -/
def route1171 : Chain :=
  ⟨⟨1414086994, 9663676416⟩, 30, [], 30⟩

theorem line1171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1414086994 9663676416 :=
  path (face J) hinv route1171 (by decide +kernel)

/-- n = 1227578 (mod 8388608): B = 1414169938 (mod 9663676416), clock 30, endpoint 170083844 + 1162261467 z. -/
def route1172 : Chain :=
  ⟨⟨1414169938, 9663676416⟩, 30, [], 30⟩

theorem line1172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1414169938 9663676416 :=
  path (face J) hinv route1172 (by decide +kernel)

/-- n = 1227582 (mod 8388608): B = 1414174546 (mod 9663676416), clock 30, endpoint 56694800 + 387420489 z. -/
def route1173 : Chain :=
  ⟨⟨1414174546, 9663676416⟩, 30, [], 30⟩

theorem line1173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1414174546 9663676416 :=
  path (face J) hinv route1173 (by decide +kernel)

/-- n = 1227685 (mod 8388608): B = 1414293202 (mod 9663676416), clock 30, endpoint 170098670 + 1162261467 z. -/
def route1174 : Chain :=
  ⟨⟨1414293202, 9663676416⟩, 30, [], 30⟩

theorem line1174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1414293202 9663676416 :=
  path (face J) hinv route1174 (by decide +kernel)

/-- n = 1227955 (mod 8388608): B = 1414604242 (mod 9663676416), clock 30, endpoint 510408236 + 3486784401 z. -/
def route1175 : Chain :=
  ⟨⟨1414604242, 9663676416⟩, 30, [], 30⟩

theorem line1175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1414604242 9663676416 :=
  path (face J) hinv route1175 (by decide +kernel)

/-- n = 1227973 (mod 8388608): B = 1414624978 (mod 9663676416), clock 30, endpoint 170138576 + 1162261467 z. -/
def route1176 : Chain :=
  ⟨⟨1414624978, 9663676416⟩, 30, [], 30⟩

theorem line1176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1414624978 9663676416 :=
  path (face J) hinv route1176 (by decide +kernel)

/-- n = 1228246 (mod 8388608): B = 1414939474 (mod 9663676416), clock 30, endpoint 18908489 + 129140163 z. -/
def route1177 : Chain :=
  ⟨⟨1414939474, 9663676416⟩, 30, [], 30⟩

theorem line1177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1414939474 9663676416 :=
  path (face J) hinv route1177 (by decide +kernel)

/-- n = 1228322 (mod 8388608): B = 1415027026 (mod 9663676416), clock 30, endpoint 18909659 + 129140163 z. -/
def route1178 : Chain :=
  ⟨⟨1415027026, 9663676416⟩, 30, [], 30⟩

theorem line1178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1415027026 9663676416 :=
  path (face J) hinv route1178 (by decide +kernel)

/-- n = 1228327 (mod 8388608): B = 1415032786 (mod 9663676416), clock 30, endpoint 56729207 + 387420489 z. -/
def route1179 : Chain :=
  ⟨⟨1415032786, 9663676416⟩, 30, [], 30⟩

theorem line1179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1415032786 9663676416 :=
  path (face J) hinv route1179 (by decide +kernel)

/-- n = 1229285 (mod 8388608): B = 1416136402 (mod 9663676416), clock 30, endpoint 510961061 + 3486784401 z. -/
def route1180 : Chain :=
  ⟨⟨1416136402, 9663676416⟩, 30, [], 30⟩

theorem line1180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1416136402 9663676416 :=
  path (face J) hinv route1180 (by decide +kernel)

/-- n = 1229479 (mod 8388608): B = 1416359890 (mod 9663676416), clock 30, endpoint 1533125090 + 10460353203 z. -/
def route1181 : Chain :=
  ⟨⟨1416359890, 9663676416⟩, 30, [], 30⟩

theorem line1181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1416359890 9663676416 :=
  path (face J) hinv route1181 (by decide +kernel)

/-- n = 1229809 (mod 8388608): B = 1416740050 (mod 9663676416), clock 30, endpoint 56797652 + 387420489 z. -/
def route1182 : Chain :=
  ⟨⟨1416740050, 9663676416⟩, 30, [], 30⟩

theorem line1182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1416740050 9663676416 :=
  path (face J) hinv route1182 (by decide +kernel)

/-- n = 1229908 (mod 8388608): B = 1416854098 (mod 9663676416), clock 30, endpoint 56802224 + 387420489 z. -/
def route1183 : Chain :=
  ⟨⟨1416854098, 9663676416⟩, 30, [], 30⟩

theorem line1183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1416854098 9663676416 :=
  path (face J) hinv route1183 (by decide +kernel)

/-- n = 1229940 (mod 8388608): B = 1416890962 (mod 9663676416), clock 30, endpoint 170411105 + 1162261467 z. -/
def route1184 : Chain :=
  ⟨⟨1416890962, 9663676416⟩, 30, [], 30⟩

theorem line1184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1416890962 9663676416 :=
  path (face J) hinv route1184 (by decide +kernel)

/-- n = 1230184 (mod 8388608): B = 1417172050 (mod 9663676416), clock 30, endpoint 18938324 + 129140163 z. -/
def route1185 : Chain :=
  ⟨⟨1417172050, 9663676416⟩, 30, [], 30⟩

theorem line1185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1417172050 9663676416 :=
  path (face J) hinv route1185 (by decide +kernel)

/-- n = 1230264 (mod 8388608): B = 1417264210 (mod 9663676416), clock 30, endpoint 511367987 + 3486784401 z. -/
def route1186 : Chain :=
  ⟨⟨1417264210, 9663676416⟩, 30, [], 30⟩

theorem line1186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1417264210 9663676416 :=
  path (face J) hinv route1186 (by decide +kernel)

/-- n = 1230474 (mod 8388608): B = 1417506130 (mod 9663676416), clock 30, endpoint 170485094 + 1162261467 z. -/
def route1187 : Chain :=
  ⟨⟨1417506130, 9663676416⟩, 30, [], 30⟩

theorem line1187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1417506130 9663676416 :=
  path (face J) hinv route1187 (by decide +kernel)

/-- n = 1230715 (mod 8388608): B = 1417783762 (mod 9663676416), clock 30, endpoint 6315500 + 43046721 z. -/
def route1188 : Chain :=
  ⟨⟨1417783762, 9663676416⟩, 30, [], 30⟩

theorem line1188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1417783762 9663676416 :=
  path (face J) hinv route1188 (by decide +kernel)

/-- n = 1230949 (mod 8388608): B = 1418053330 (mod 9663676416), clock 30, endpoint 56850302 + 387420489 z. -/
def route1189 : Chain :=
  ⟨⟨1418053330, 9663676416⟩, 30, [], 30⟩

theorem line1189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1418053330 9663676416 :=
  path (face J) hinv route1189 (by decide +kernel)

/-- n = 1231379 (mod 8388608): B = 1418548690 (mod 9663676416), clock 30, endpoint 1535494340 + 10460353203 z. -/
def route1190 : Chain :=
  ⟨⟨1418548690, 9663676416⟩, 30, [], 30⟩

theorem line1190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1418548690 9663676416 :=
  path (face J) hinv route1190 (by decide +kernel)

/-- n = 1231398 (mod 8388608): B = 1418570578 (mod 9663676416), clock 30, endpoint 511839344 + 3486784401 z. -/
def route1191 : Chain :=
  ⟨⟨1418570578, 9663676416⟩, 30, [], 30⟩

theorem line1191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1418570578 9663676416 :=
  path (face J) hinv route1191 (by decide +kernel)

/-- n = 1231595 (mod 8388608): B = 1418797522 (mod 9663676416), clock 30, endpoint 56880137 + 387420489 z. -/
def route1192 : Chain :=
  ⟨⟨1418797522, 9663676416⟩, 30, [], 30⟩

theorem line1192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1418797522 9663676416 :=
  path (face J) hinv route1192 (by decide +kernel)

/-- n = 1231616 (mod 8388608): B = 1418821714 (mod 9663676416), clock 30, endpoint 511929956 + 3486784401 z. -/
def route1193 : Chain :=
  ⟨⟨1418821714, 9663676416⟩, 30, [], 30⟩

theorem line1193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1418821714 9663676416 :=
  path (face J) hinv route1193 (by decide +kernel)

/-- n = 1232120 (mod 8388608): B = 1419402322 (mod 9663676416), clock 30, endpoint 512139449 + 3486784401 z. -/
def route1194 : Chain :=
  ⟨⟨1419402322, 9663676416⟩, 30, [], 30⟩

theorem line1194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1419402322 9663676416 :=
  path (face J) hinv route1194 (by decide +kernel)

/-- n = 1232629 (mod 8388608): B = 1419988690 (mod 9663676416), clock 30, endpoint 2108441 + 14348907 z. -/
def route1195 : Chain :=
  ⟨⟨1419988690, 9663676416⟩, 30, [], 30⟩

theorem line1195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1419988690 9663676416 :=
  path (face J) hinv route1195 (by decide +kernel)

/-- n = 1232711 (mod 8388608): B = 1420083154 (mod 9663676416), clock 30, endpoint 56931680 + 387420489 z. -/
def route1196 : Chain :=
  ⟨⟨1420083154, 9663676416⟩, 30, [], 30⟩

theorem line1196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1420083154 9663676416 :=
  path (face J) hinv route1196 (by decide +kernel)

/-- n = 1233009 (mod 8388608): B = 1420426450 (mod 9663676416), clock 30, endpoint 56945441 + 387420489 z. -/
def route1197 : Chain :=
  ⟨⟨1420426450, 9663676416⟩, 30, [], 30⟩

theorem line1197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1420426450 9663676416 :=
  path (face J) hinv route1197 (by decide +kernel)

/-- n = 1233351 (mod 8388608): B = 1420820434 (mod 9663676416), clock 30, endpoint 56961236 + 387420489 z. -/
def route1198 : Chain :=
  ⟨⟨1420820434, 9663676416⟩, 30, [], 30⟩

theorem line1198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1420820434 9663676416 :=
  path (face J) hinv route1198 (by decide +kernel)

/-- n = 1233685 (mod 8388608): B = 1421205202 (mod 9663676416), clock 30, endpoint 56976662 + 387420489 z. -/
def route1199 : Chain :=
  ⟨⟨1421205202, 9663676416⟩, 30, [], 30⟩

theorem line1199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1421205202 9663676416 :=
  path (face J) hinv route1199 (by decide +kernel)

/-- n = 1234235 (mod 8388608): B = 1421838802 (mod 9663676416), clock 30, endpoint 6333563 + 43046721 z. -/
def route1200 : Chain :=
  ⟨⟨1421838802, 9663676416⟩, 30, [], 30⟩

theorem line1200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1421838802 9663676416 :=
  path (face J) hinv route1200 (by decide +kernel)

/-- n = 1234255 (mod 8388608): B = 1421861842 (mod 9663676416), clock 30, endpoint 57002987 + 387420489 z. -/
def route1201 : Chain :=
  ⟨⟨1421861842, 9663676416⟩, 30, [], 30⟩

theorem line1201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1421861842 9663676416 :=
  path (face J) hinv route1201 (by decide +kernel)

/-- n = 1234328 (mod 8388608): B = 1421945938 (mod 9663676416), clock 30, endpoint 171019073 + 1162261467 z. -/
def route1202 : Chain :=
  ⟨⟨1421945938, 9663676416⟩, 30, [], 30⟩

theorem line1202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1421945938 9663676416 :=
  path (face J) hinv route1202 (by decide +kernel)

/-- n = 1235189 (mod 8388608): B = 1422937810 (mod 9663676416), clock 30, endpoint 6338459 + 43046721 z. -/
def route1203 : Chain :=
  ⟨⟨1422937810, 9663676416⟩, 30, [], 30⟩

theorem line1203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1422937810 9663676416 :=
  path (face J) hinv route1203 (by decide +kernel)

/-- n = 1235967 (mod 8388608): B = 1423834066 (mod 9663676416), clock 30, endpoint 19027352 + 129140163 z. -/
def route1204 : Chain :=
  ⟨⟨1423834066, 9663676416⟩, 30, [], 30⟩

theorem line1204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1423834066 9663676416 :=
  path (face J) hinv route1204 (by decide +kernel)

/-- n = 1236105 (mod 8388608): B = 1423993042 (mod 9663676416), clock 30, endpoint 19029476 + 129140163 z. -/
def route1205 : Chain :=
  ⟨⟨1423993042, 9663676416⟩, 30, [], 30⟩

theorem line1205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1423993042 9663676416 :=
  path (face J) hinv route1205 (by decide +kernel)

/-- n = 1236146 (mod 8388608): B = 1424040274 (mod 9663676416), clock 30, endpoint 513812882 + 3486784401 z. -/
def route1206 : Chain :=
  ⟨⟨1424040274, 9663676416⟩, 30, [], 30⟩

theorem line1206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1424040274 9663676416 :=
  path (face J) hinv route1206 (by decide +kernel)

/-- n = 1236190 (mod 8388608): B = 1424090962 (mod 9663676416), clock 30, endpoint 171277058 + 1162261467 z. -/
def route1207 : Chain :=
  ⟨⟨1424090962, 9663676416⟩, 30, [], 30⟩

theorem line1207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1424090962 9663676416 :=
  path (face J) hinv route1207 (by decide +kernel)

/-- n = 1236395 (mod 8388608): B = 1424327122 (mod 9663676416), clock 30, endpoint 171305462 + 1162261467 z. -/
def route1208 : Chain :=
  ⟨⟨1424327122, 9663676416⟩, 30, [], 30⟩

theorem line1208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1424327122 9663676416 :=
  path (face J) hinv route1208 (by decide +kernel)

/-- n = 1236439 (mod 8388608): B = 1424377810 (mod 9663676416), clock 30, endpoint 513934670 + 3486784401 z. -/
def route1209 : Chain :=
  ⟨⟨1424377810, 9663676416⟩, 30, [], 30⟩

theorem line1209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1424377810 9663676416 :=
  path (face J) hinv route1209 (by decide +kernel)

/-- n = 1236851 (mod 8388608): B = 1424852434 (mod 9663676416), clock 30, endpoint 171368642 + 1162261467 z. -/
def route1210 : Chain :=
  ⟨⟨1424852434, 9663676416⟩, 30, [], 30⟩

theorem line1210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1424852434 9663676416 :=
  path (face J) hinv route1210 (by decide +kernel)

/-- n = 1237995 (mod 8388608): B = 1426170322 (mod 9663676416), clock 30, endpoint 57175715 + 387420489 z. -/
def route1211 : Chain :=
  ⟨⟨1426170322, 9663676416⟩, 30, [], 30⟩

theorem line1211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1426170322 9663676416 :=
  path (face J) hinv route1211 (by decide +kernel)

/-- n = 1238226 (mod 8388608): B = 1426436434 (mod 9663676416), clock 30, endpoint 514677449 + 3486784401 z. -/
def route1212 : Chain :=
  ⟨⟨1426436434, 9663676416⟩, 30, [], 30⟩

theorem line1212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1426436434 9663676416 :=
  path (face J) hinv route1212 (by decide +kernel)

/-- n = 1238531 (mod 8388608): B = 1426787794 (mod 9663676416), clock 30, endpoint 171601409 + 1162261467 z. -/
def route1213 : Chain :=
  ⟨⟨1426787794, 9663676416⟩, 30, [], 30⟩

theorem line1213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1426787794 9663676416 :=
  path (face J) hinv route1213 (by decide +kernel)

/-- n = 1238546 (mod 8388608): B = 1426805074 (mod 9663676416), clock 30, endpoint 1544431376 + 10460353203 z. -/
def route1214 : Chain :=
  ⟨⟨1426805074, 9663676416⟩, 30, [], 30⟩

theorem line1214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1426805074 9663676416 :=
  path (face J) hinv route1214 (by decide +kernel)

/-- n = 1238675 (mod 8388608): B = 1426953682 (mod 9663676416), clock 30, endpoint 171621362 + 1162261467 z. -/
def route1215 : Chain :=
  ⟨⟨1426953682, 9663676416⟩, 30, [], 30⟩

theorem line1215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1426953682 9663676416 :=
  path (face J) hinv route1215 (by decide +kernel)

/-- n = 1238803 (mod 8388608): B = 1427101138 (mod 9663676416), clock 30, endpoint 19071011 + 129140163 z. -/
def route1216 : Chain :=
  ⟨⟨1427101138, 9663676416⟩, 30, [], 30⟩

theorem line1216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1427101138 9663676416 :=
  path (face J) hinv route1216 (by decide +kernel)

/-- n = 1238841 (mod 8388608): B = 1427144914 (mod 9663676416), clock 30, endpoint 19071596 + 129140163 z. -/
def route1217 : Chain :=
  ⟨⟨1427144914, 9663676416⟩, 30, [], 30⟩

theorem line1217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1427144914 9663676416 :=
  path (face J) hinv route1217 (by decide +kernel)

/-- n = 1238846 (mod 8388608): B = 1427150674 (mod 9663676416), clock 30, endpoint 514935164 + 3486784401 z. -/
def route1218 : Chain :=
  ⟨⟨1427150674, 9663676416⟩, 30, [], 30⟩

theorem line1218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1427150674 9663676416 :=
  path (face J) hinv route1218 (by decide +kernel)

/-- n = 1238955 (mod 8388608): B = 1427276242 (mod 9663676416), clock 30, endpoint 19073351 + 129140163 z. -/
def route1219 : Chain :=
  ⟨⟨1427276242, 9663676416⟩, 30, [], 30⟩

theorem line1219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1427276242 9663676416 :=
  path (face J) hinv route1219 (by decide +kernel)

/-- n = 1239705 (mod 8388608): B = 1428140242 (mod 9663676416), clock 30, endpoint 57254690 + 387420489 z. -/
def route1220 : Chain :=
  ⟨⟨1428140242, 9663676416⟩, 30, [], 30⟩

theorem line1220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1428140242 9663676416 :=
  path (face J) hinv route1220 (by decide +kernel)

/-- n = 1239981 (mod 8388608): B = 1428458194 (mod 9663676416), clock 30, endpoint 19089146 + 129140163 z. -/
def route1221 : Chain :=
  ⟨⟨1428458194, 9663676416⟩, 30, [], 30⟩

theorem line1221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1428458194 9663676416 :=
  path (face J) hinv route1221 (by decide +kernel)

/-- n = 1240162 (mod 8388608): B = 1428666706 (mod 9663676416), clock 30, endpoint 171827387 + 1162261467 z. -/
def route1222 : Chain :=
  ⟨⟨1428666706, 9663676416⟩, 30, [], 30⟩

theorem line1222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1428666706 9663676416 :=
  path (face J) hinv route1222 (by decide +kernel)

/-- n = 1240200 (mod 8388608): B = 1428710482 (mod 9663676416), clock 30, endpoint 171832652 + 1162261467 z. -/
def route1223 : Chain :=
  ⟨⟨1428710482, 9663676416⟩, 30, [], 30⟩

theorem line1223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1428710482 9663676416 :=
  path (face J) hinv route1223 (by decide +kernel)

/-- n = 1241007 (mod 8388608): B = 1429640146 (mod 9663676416), clock 30, endpoint 19104941 + 129140163 z. -/
def route1224 : Chain :=
  ⟨⟨1429640146, 9663676416⟩, 30, [], 30⟩

theorem line1224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1429640146 9663676416 :=
  path (face J) hinv route1224 (by decide +kernel)

/-- n = 1241290 (mod 8388608): B = 1429966162 (mod 9663676416), clock 30, endpoint 171983675 + 1162261467 z. -/
def route1225 : Chain :=
  ⟨⟨1429966162, 9663676416⟩, 30, [], 30⟩

theorem line1225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1429966162 9663676416 :=
  path (face J) hinv route1225 (by decide +kernel)

/-- n = 1241400 (mod 8388608): B = 1430092882 (mod 9663676416), clock 30, endpoint 57332972 + 387420489 z. -/
def route1226 : Chain :=
  ⟨⟨1430092882, 9663676416⟩, 30, [], 30⟩

theorem line1226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1430092882 9663676416 :=
  path (face J) hinv route1226 (by decide +kernel)

/-- n = 1241498 (mod 8388608): B = 1430205778 (mod 9663676416), clock 30, endpoint 172012493 + 1162261467 z. -/
def route1227 : Chain :=
  ⟨⟨1430205778, 9663676416⟩, 30, [], 30⟩

theorem line1227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1430205778 9663676416 :=
  path (face J) hinv route1227 (by decide +kernel)

/-- n = 1241590 (mod 8388608): B = 1430311762 (mod 9663676416), clock 30, endpoint 57341747 + 387420489 z. -/
def route1228 : Chain :=
  ⟨⟨1430311762, 9663676416⟩, 30, [], 30⟩

theorem line1228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1430311762 9663676416 :=
  path (face J) hinv route1228 (by decide +kernel)

/-- n = 1241650 (mod 8388608): B = 1430380882 (mod 9663676416), clock 30, endpoint 172033553 + 1162261467 z. -/
def route1229 : Chain :=
  ⟨⟨1430380882, 9663676416⟩, 30, [], 30⟩

theorem line1229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1430380882 9663676416 :=
  path (face J) hinv route1229 (by decide +kernel)

/-- n = 1241661 (mod 8388608): B = 1430393554 (mod 9663676416), clock 30, endpoint 19115009 + 129140163 z. -/
def route1230 : Chain :=
  ⟨⟨1430393554, 9663676416⟩, 30, [], 30⟩

theorem line1230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1430393554 9663676416 :=
  path (face J) hinv route1230 (by decide +kernel)

/-- n = 1241767 (mod 8388608): B = 1430515666 (mod 9663676416), clock 30, endpoint 516149291 + 3486784401 z. -/
def route1231 : Chain :=
  ⟨⟨1430515666, 9663676416⟩, 30, [], 30⟩

theorem line1231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1430515666 9663676416 :=
  path (face J) hinv route1231 (by decide +kernel)

/-- n = 1241919 (mod 8388608): B = 1430690770 (mod 9663676416), clock 30, endpoint 516212471 + 3486784401 z. -/
def route1232 : Chain :=
  ⟨⟨1430690770, 9663676416⟩, 30, [], 30⟩

theorem line1232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1430690770 9663676416 :=
  path (face J) hinv route1232 (by decide +kernel)

/-- n = 1242147 (mod 8388608): B = 1430953426 (mod 9663676416), clock 30, endpoint 19122491 + 129140163 z. -/
def route1233 : Chain :=
  ⟨⟨1430953426, 9663676416⟩, 30, [], 30⟩

theorem line1233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1430953426 9663676416 :=
  path (face J) hinv route1233 (by decide +kernel)

/-- n = 1242225 (mod 8388608): B = 1431043282 (mod 9663676416), clock 30, endpoint 172113221 + 1162261467 z. -/
def route1234 : Chain :=
  ⟨⟨1431043282, 9663676416⟩, 30, [], 30⟩

theorem line1234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1431043282 9663676416 :=
  path (face J) hinv route1234 (by decide +kernel)

/-- n = 1242350 (mod 8388608): B = 1431187282 (mod 9663676416), clock 30, endpoint 57376847 + 387420489 z. -/
def route1235 : Chain :=
  ⟨⟨1431187282, 9663676416⟩, 30, [], 30⟩

theorem line1235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1431187282 9663676416 :=
  path (face J) hinv route1235 (by decide +kernel)

/-- n = 1242354 (mod 8388608): B = 1431191890 (mod 9663676416), clock 30, endpoint 172131095 + 1162261467 z. -/
def route1236 : Chain :=
  ⟨⟨1431191890, 9663676416⟩, 30, [], 30⟩

theorem line1236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1431191890 9663676416 :=
  path (face J) hinv route1236 (by decide +kernel)

/-- n = 1242456 (mod 8388608): B = 1431309394 (mod 9663676416), clock 30, endpoint 57381743 + 387420489 z. -/
def route1237 : Chain :=
  ⟨⟨1431309394, 9663676416⟩, 30, [], 30⟩

theorem line1237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1431309394 9663676416 :=
  path (face J) hinv route1237 (by decide +kernel)

/-- n = 1242501 (mod 8388608): B = 1431361234 (mod 9663676416), clock 30, endpoint 57383822 + 387420489 z. -/
def route1238 : Chain :=
  ⟨⟨1431361234, 9663676416⟩, 30, [], 30⟩

theorem line1238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1431361234 9663676416 :=
  path (face J) hinv route1238 (by decide +kernel)

/-- n = 1243142 (mod 8388608): B = 1432099666 (mod 9663676416), clock 30, endpoint 19137809 + 129140163 z. -/
def route1239 : Chain :=
  ⟨⟨1432099666, 9663676416⟩, 30, [], 30⟩

theorem line1239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1432099666 9663676416 :=
  path (face J) hinv route1239 (by decide +kernel)

/-- n = 1243413 (mod 8388608): B = 1432411858 (mod 9663676416), clock 30, endpoint 57425942 + 387420489 z. -/
def route1240 : Chain :=
  ⟨⟨1432411858, 9663676416⟩, 30, [], 30⟩

theorem line1240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1432411858 9663676416 :=
  path (face J) hinv route1240 (by decide +kernel)

/-- n = 1243783 (mod 8388608): B = 1432838098 (mod 9663676416), clock 30, endpoint 172329086 + 1162261467 z. -/
def route1241 : Chain :=
  ⟨⟨1432838098, 9663676416⟩, 30, [], 30⟩

theorem line1241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1432838098 9663676416 :=
  path (face J) hinv route1241 (by decide +kernel)

/-- n = 1244391 (mod 8388608): B = 1433538514 (mod 9663676416), clock 30, endpoint 172413326 + 1162261467 z. -/
def route1242 : Chain :=
  ⟨⟨1433538514, 9663676416⟩, 30, [], 30⟩

theorem line1242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1433538514 9663676416 :=
  path (face J) hinv route1242 (by decide +kernel)

/-- n = 1244496 (mod 8388608): B = 1433659474 (mod 9663676416), clock 30, endpoint 19158653 + 129140163 z. -/
def route1243 : Chain :=
  ⟨⟨1433659474, 9663676416⟩, 30, [], 30⟩

theorem line1243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1433659474 9663676416 :=
  path (face J) hinv route1243 (by decide +kernel)

/-- n = 1244615 (mod 8388608): B = 1433796562 (mod 9663676416), clock 30, endpoint 57481454 + 387420489 z. -/
def route1244 : Chain :=
  ⟨⟨1433796562, 9663676416⟩, 30, [], 30⟩

theorem line1244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1433796562 9663676416 :=
  path (face J) hinv route1244 (by decide +kernel)

/-- n = 1245622 (mod 8388608): B = 1434956626 (mod 9663676416), clock 30, endpoint 172583885 + 1162261467 z. -/
def route1245 : Chain :=
  ⟨⟨1434956626, 9663676416⟩, 30, [], 30⟩

theorem line1245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1434956626 9663676416 :=
  path (face J) hinv route1245 (by decide +kernel)

/-- n = 1245908 (mod 8388608): B = 1435286098 (mod 9663676416), clock 30, endpoint 172623509 + 1162261467 z. -/
def route1246 : Chain :=
  ⟨⟨1435286098, 9663676416⟩, 30, [], 30⟩

theorem line1246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1435286098 9663676416 :=
  path (face J) hinv route1246 (by decide +kernel)

/-- n = 1246016 (mod 8388608): B = 1435410514 (mod 9663676416), clock 30, endpoint 19182053 + 129140163 z. -/
def route1247 : Chain :=
  ⟨⟨1435410514, 9663676416⟩, 30, [], 30⟩

theorem line1247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1435410514 9663676416 :=
  path (face J) hinv route1247 (by decide +kernel)

/-- n = 1246448 (mod 8388608): B = 1435908178 (mod 9663676416), clock 30, endpoint 19188704 + 129140163 z. -/
def route1248 : Chain :=
  ⟨⟨1435908178, 9663676416⟩, 30, [], 30⟩

theorem line1248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1435908178 9663676416 :=
  path (face J) hinv route1248 (by decide +kernel)

/-- n = 1246917 (mod 8388608): B = 1436448466 (mod 9663676416), clock 30, endpoint 6398642 + 43046721 z. -/
def route1249 : Chain :=
  ⟨⟨1436448466, 9663676416⟩, 30, [], 30⟩

theorem line1249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1436448466 9663676416 :=
  path (face J) hinv route1249 (by decide +kernel)

/-- n = 1247078 (mod 8388608): B = 1436633938 (mod 9663676416), clock 30, endpoint 518356847 + 3486784401 z. -/
def route1250 : Chain :=
  ⟨⟨1436633938, 9663676416⟩, 30, [], 30⟩

theorem line1250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1436633938 9663676416 :=
  path (face J) hinv route1250 (by decide +kernel)

/-- n = 1248035 (mod 8388608): B = 1437736402 (mod 9663676416), clock 30, endpoint 57639404 + 387420489 z. -/
def route1251 : Chain :=
  ⟨⟨1437736402, 9663676416⟩, 30, [], 30⟩

theorem line1251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1437736402 9663676416 :=
  path (face J) hinv route1251 (by decide +kernel)

/-- n = 1248705 (mod 8388608): B = 1438508242 (mod 9663676416), clock 30, endpoint 173011040 + 1162261467 z. -/
def route1252 : Chain :=
  ⟨⟨1438508242, 9663676416⟩, 30, [], 30⟩

theorem line1252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1438508242 9663676416 :=
  path (face J) hinv route1252 (by decide +kernel)

/-- n = 1248719 (mod 8388608): B = 1438524370 (mod 9663676416), clock 30, endpoint 57670994 + 387420489 z. -/
def route1253 : Chain :=
  ⟨⟨1438524370, 9663676416⟩, 30, [], 30⟩

theorem line1253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1438524370 9663676416 :=
  path (face J) hinv route1253 (by decide +kernel)

/-- n = 1248877 (mod 8388608): B = 1438706386 (mod 9663676416), clock 30, endpoint 19226099 + 129140163 z. -/
def route1254 : Chain :=
  ⟨⟨1438706386, 9663676416⟩, 30, [], 30⟩

theorem line1254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1438706386 9663676416 :=
  path (face J) hinv route1254 (by decide +kernel)

/-- n = 1249259 (mod 8388608): B = 1439146450 (mod 9663676416), clock 30, endpoint 57695933 + 387420489 z. -/
def route1255 : Chain :=
  ⟨⟨1439146450, 9663676416⟩, 30, [], 30⟩

theorem line1255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1439146450 9663676416 :=
  path (face J) hinv route1255 (by decide +kernel)

/-- n = 1249601 (mod 8388608): B = 1439540434 (mod 9663676416), clock 30, endpoint 57711728 + 387420489 z. -/
def route1256 : Chain :=
  ⟨⟨1439540434, 9663676416⟩, 30, [], 30⟩

theorem line1256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1439540434 9663676416 :=
  path (face J) hinv route1256 (by decide +kernel)

/-- n = 1249783 (mod 8388608): B = 1439750098 (mod 9663676416), clock 30, endpoint 57720134 + 387420489 z. -/
def route1257 : Chain :=
  ⟨⟨1439750098, 9663676416⟩, 30, [], 30⟩

theorem line1257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1439750098 9663676416 :=
  path (face J) hinv route1257 (by decide +kernel)

/-- n = 1250122 (mod 8388608): B = 1440140626 (mod 9663676416), clock 30, endpoint 173207369 + 1162261467 z. -/
def route1258 : Chain :=
  ⟨⟨1440140626, 9663676416⟩, 30, [], 30⟩

theorem line1258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1440140626 9663676416 :=
  path (face J) hinv route1258 (by decide +kernel)

/-- n = 1250137 (mod 8388608): B = 1440157906 (mod 9663676416), clock 30, endpoint 173209448 + 1162261467 z. -/
def route1259 : Chain :=
  ⟨⟨1440157906, 9663676416⟩, 30, [], 30⟩

theorem line1259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1440157906 9663676416 :=
  path (face J) hinv route1259 (by decide +kernel)

/-- n = 1250198 (mod 8388608): B = 1440228178 (mod 9663676416), clock 30, endpoint 173217899 + 1162261467 z. -/
def route1260 : Chain :=
  ⟨⟨1440228178, 9663676416⟩, 30, [], 30⟩

theorem line1260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1440228178 9663676416 :=
  path (face J) hinv route1260 (by decide +kernel)

/-- n = 1250213 (mod 8388608): B = 1440245458 (mod 9663676416), clock 30, endpoint 173219978 + 1162261467 z. -/
def route1261 : Chain :=
  ⟨⟨1440245458, 9663676416⟩, 30, [], 30⟩

theorem line1261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1440245458 9663676416 :=
  path (face J) hinv route1261 (by decide +kernel)

/-- n = 1250246 (mod 8388608): B = 1440283474 (mod 9663676416), clock 30, endpoint 57741518 + 387420489 z. -/
def route1262 : Chain :=
  ⟨⟨1440283474, 9663676416⟩, 30, [], 30⟩

theorem line1262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1440283474 9663676416 :=
  path (face J) hinv route1262 (by decide +kernel)

/-- n = 1250350 (mod 8388608): B = 1440403282 (mod 9663676416), clock 30, endpoint 173238959 + 1162261467 z. -/
def route1263 : Chain :=
  ⟨⟨1440403282, 9663676416⟩, 30, [], 30⟩

theorem line1263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1440403282 9663676416 :=
  path (face J) hinv route1263 (by decide +kernel)

/-- n = 1250431 (mod 8388608): B = 1440496594 (mod 9663676416), clock 30, endpoint 19250021 + 129140163 z. -/
def route1264 : Chain :=
  ⟨⟨1440496594, 9663676416⟩, 30, [], 30⟩

theorem line1264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1440496594 9663676416 :=
  path (face J) hinv route1264 (by decide +kernel)

/-- n = 1250606 (mod 8388608): B = 1440698194 (mod 9663676416), clock 30, endpoint 173274428 + 1162261467 z. -/
def route1265 : Chain :=
  ⟨⟨1440698194, 9663676416⟩, 30, [], 30⟩

theorem line1265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1440698194 9663676416 :=
  path (face J) hinv route1265 (by decide +kernel)

/-- n = 1250654 (mod 8388608): B = 1440753490 (mod 9663676416), clock 30, endpoint 173281079 + 1162261467 z. -/
def route1266 : Chain :=
  ⟨⟨1440753490, 9663676416⟩, 30, [], 30⟩

theorem line1266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1440753490 9663676416 :=
  path (face J) hinv route1266 (by decide +kernel)

/-- n = 1250771 (mod 8388608): B = 1440888274 (mod 9663676416), clock 30, endpoint 57765764 + 387420489 z. -/
def route1267 : Chain :=
  ⟨⟨1440888274, 9663676416⟩, 30, [], 30⟩

theorem line1267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1440888274 9663676416 :=
  path (face J) hinv route1267 (by decide +kernel)

/-- n = 1250962 (mod 8388608): B = 1441108306 (mod 9663676416), clock 30, endpoint 519971258 + 3486784401 z. -/
def route1268 : Chain :=
  ⟨⟨1441108306, 9663676416⟩, 30, [], 30⟩

theorem line1268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1441108306 9663676416 :=
  path (face J) hinv route1268 (by decide +kernel)

/-- n = 1250979 (mod 8388608): B = 1441127890 (mod 9663676416), clock 30, endpoint 6419486 + 43046721 z. -/
def route1269 : Chain :=
  ⟨⟨1441127890, 9663676416⟩, 30, [], 30⟩

theorem line1269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1441127890 9663676416 :=
  path (face J) hinv route1269 (by decide +kernel)

/-- n = 1251093 (mod 8388608): B = 1441259218 (mod 9663676416), clock 30, endpoint 6420071 + 43046721 z. -/
def route1270 : Chain :=
  ⟨⟨1441259218, 9663676416⟩, 30, [], 30⟩

theorem line1270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1441259218 9663676416 :=
  path (face J) hinv route1270 (by decide +kernel)

/-- n = 1251455 (mod 8388608): B = 1441676242 (mod 9663676416), clock 30, endpoint 57797354 + 387420489 z. -/
def route1271 : Chain :=
  ⟨⟨1441676242, 9663676416⟩, 30, [], 30⟩

theorem line1271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1441676242 9663676416 :=
  path (face J) hinv route1271 (by decide +kernel)

/-- n = 1252127 (mod 8388608): B = 1442450386 (mod 9663676416), clock 30, endpoint 19276130 + 129140163 z. -/
def route1272 : Chain :=
  ⟨⟨1442450386, 9663676416⟩, 30, [], 30⟩

theorem line1272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1442450386 9663676416 :=
  path (face J) hinv route1272 (by decide +kernel)

/-- n = 1252367 (mod 8388608): B = 1442726866 (mod 9663676416), clock 30, endpoint 57839474 + 387420489 z. -/
def route1273 : Chain :=
  ⟨⟨1442726866, 9663676416⟩, 30, [], 30⟩

theorem line1273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1442726866 9663676416 :=
  path (face J) hinv route1273 (by decide +kernel)

/-- n = 1252713 (mod 8388608): B = 1443125458 (mod 9663676416), clock 30, endpoint 173566358 + 1162261467 z. -/
def route1274 : Chain :=
  ⟨⟨1443125458, 9663676416⟩, 30, [], 30⟩

theorem line1274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1443125458 9663676416 :=
  path (face J) hinv route1274 (by decide +kernel)

/-- n = 1252811 (mod 8388608): B = 1443238354 (mod 9663676416), clock 30, endpoint 19286660 + 129140163 z. -/
def route1275 : Chain :=
  ⟨⟨1443238354, 9663676416⟩, 30, [], 30⟩

theorem line1275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1443238354 9663676416 :=
  path (face J) hinv route1275 (by decide +kernel)

/-- n = 1253609 (mod 8388608): B = 1444157650 (mod 9663676416), clock 30, endpoint 19298945 + 129140163 z. -/
def route1276 : Chain :=
  ⟨⟨1444157650, 9663676416⟩, 30, [], 30⟩

theorem line1276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1444157650 9663676416 :=
  path (face J) hinv route1276 (by decide +kernel)

/-- n = 1253837 (mod 8388608): B = 1444420306 (mod 9663676416), clock 30, endpoint 19302455 + 129140163 z. -/
def route1277 : Chain :=
  ⟨⟨1444420306, 9663676416⟩, 30, [], 30⟩

theorem line1277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1444420306 9663676416 :=
  path (face J) hinv route1277 (by decide +kernel)

/-- n = 1254735 (mod 8388608): B = 1445454802 (mod 9663676416), clock 30, endpoint 173846513 + 1162261467 z. -/
def route1278 : Chain :=
  ⟨⟨1445454802, 9663676416⟩, 30, [], 30⟩

theorem line1278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1445454802 9663676416 :=
  path (face J) hinv route1278 (by decide +kernel)

/-- n = 1255319 (mod 8388608): B = 1446127570 (mod 9663676416), clock 30, endpoint 19325270 + 129140163 z. -/
def route1279 : Chain :=
  ⟨⟨1446127570, 9663676416⟩, 30, [], 30⟩

theorem line1279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1446127570 9663676416 :=
  path (face J) hinv route1279 (by decide +kernel)

/-- n = 1255438 (mod 8388608): B = 1446264658 (mod 9663676416), clock 30, endpoint 57981305 + 387420489 z. -/
def route1280 : Chain :=
  ⟨⟨1446264658, 9663676416⟩, 30, [], 30⟩

theorem line1280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1446264658 9663676416 :=
  path (face J) hinv route1280 (by decide +kernel)

/-- n = 1255471 (mod 8388608): B = 1446302674 (mod 9663676416), clock 30, endpoint 19327610 + 129140163 z. -/
def route1281 : Chain :=
  ⟨⟨1446302674, 9663676416⟩, 30, [], 30⟩

theorem line1281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1446302674 9663676416 :=
  path (face J) hinv route1281 (by decide +kernel)

/-- n = 1255597 (mod 8388608): B = 1446447826 (mod 9663676416), clock 30, endpoint 57988649 + 387420489 z. -/
def route1282 : Chain :=
  ⟨⟨1446447826, 9663676416⟩, 30, [], 30⟩

theorem line1282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1446447826 9663676416 :=
  path (face J) hinv route1282 (by decide +kernel)

/-- n = 1255813 (mod 8388608): B = 1446696658 (mod 9663676416), clock 30, endpoint 19332875 + 129140163 z. -/
def route1283 : Chain :=
  ⟨⟨1446696658, 9663676416⟩, 30, [], 30⟩

theorem line1283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1446696658 9663676416 :=
  path (face J) hinv route1283 (by decide +kernel)

/-- n = 1256079 (mod 8388608): B = 1447003090 (mod 9663676416), clock 30, endpoint 19336970 + 129140163 z. -/
def route1284 : Chain :=
  ⟨⟨1447003090, 9663676416⟩, 30, [], 30⟩

theorem line1284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1447003090 9663676416 :=
  path (face J) hinv route1284 (by decide +kernel)

/-- n = 1256119 (mod 8388608): B = 1447049170 (mod 9663676416), clock 30, endpoint 1566344405 + 10460353203 z. -/
def route1285 : Chain :=
  ⟨⟨1447049170, 9663676416⟩, 30, [], 30⟩

theorem line1285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1447049170 9663676416 :=
  path (face J) hinv route1285 (by decide +kernel)

/-- n = 1256167 (mod 8388608): B = 1447104466 (mod 9663676416), clock 30, endpoint 58014974 + 387420489 z. -/
def route1286 : Chain :=
  ⟨⟨1447104466, 9663676416⟩, 30, [], 30⟩

theorem line1286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1447104466 9663676416 :=
  path (face J) hinv route1286 (by decide +kernel)

/-- n = 1256274 (mod 8388608): B = 1447227730 (mod 9663676416), clock 30, endpoint 58019915 + 387420489 z. -/
def route1287 : Chain :=
  ⟨⟨1447227730, 9663676416⟩, 30, [], 30⟩

theorem line1287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1447227730 9663676416 :=
  path (face J) hinv route1287 (by decide +kernel)

/-- n = 1256281 (mod 8388608): B = 1447235794 (mod 9663676416), clock 30, endpoint 58020239 + 387420489 z. -/
def route1288 : Chain :=
  ⟨⟨1447235794, 9663676416⟩, 30, [], 30⟩

theorem line1288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1447235794 9663676416 :=
  path (face J) hinv route1288 (by decide +kernel)

/-- n = 1256754 (mod 8388608): B = 1447780690 (mod 9663676416), clock 30, endpoint 174126248 + 1162261467 z. -/
def route1289 : Chain :=
  ⟨⟨1447780690, 9663676416⟩, 30, [], 30⟩

theorem line1289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1447780690 9663676416 :=
  path (face J) hinv route1289 (by decide +kernel)

/-- n = 1256775 (mod 8388608): B = 1447804882 (mod 9663676416), clock 30, endpoint 174129158 + 1162261467 z. -/
def route1290 : Chain :=
  ⟨⟨1447804882, 9663676416⟩, 30, [], 30⟩

theorem line1290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1447804882 9663676416 :=
  path (face J) hinv route1290 (by decide +kernel)

/-- n = 1256932 (mod 8388608): B = 1447985746 (mod 9663676416), clock 30, endpoint 174150911 + 1162261467 z. -/
def route1291 : Chain :=
  ⟨⟨1447985746, 9663676416⟩, 30, [], 30⟩

theorem line1291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1447985746 9663676416 :=
  path (face J) hinv route1291 (by decide +kernel)

/-- n = 1256935 (mod 8388608): B = 1447989202 (mod 9663676416), clock 30, endpoint 6450050 + 43046721 z. -/
def route1292 : Chain :=
  ⟨⟨1447989202, 9663676416⟩, 30, [], 30⟩

theorem line1292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1447989202 9663676416 :=
  path (face J) hinv route1292 (by decide +kernel)

/-- n = 1257065 (mod 8388608): B = 1448138962 (mod 9663676416), clock 30, endpoint 522508016 + 3486784401 z. -/
def route1293 : Chain :=
  ⟨⟨1448138962, 9663676416⟩, 30, [], 30⟩

theorem line1293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1448138962 9663676416 :=
  path (face J) hinv route1293 (by decide +kernel)

/-- n = 1257285 (mod 8388608): B = 1448392402 (mod 9663676416), clock 30, endpoint 19355537 + 129140163 z. -/
def route1294 : Chain :=
  ⟨⟨1448392402, 9663676416⟩, 30, [], 30⟩

theorem line1294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1448392402 9663676416 :=
  path (face J) hinv route1294 (by decide +kernel)

/-- n = 1257938 (mod 8388608): B = 1449144658 (mod 9663676416), clock 30, endpoint 174290294 + 1162261467 z. -/
def route1295 : Chain :=
  ⟨⟨1449144658, 9663676416⟩, 30, [], 30⟩

theorem line1295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1449144658 9663676416 :=
  path (face J) hinv route1295 (by decide +kernel)

/-- n = 1258030 (mod 8388608): B = 1449250642 (mod 9663676416), clock 30, endpoint 58101014 + 387420489 z. -/
def route1296 : Chain :=
  ⟨⟨1449250642, 9663676416⟩, 30, [], 30⟩

theorem line1296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1449250642 9663676416 :=
  path (face J) hinv route1296 (by decide +kernel)

/-- n = 1258286 (mod 8388608): B = 1449545554 (mod 9663676416), clock 30, endpoint 1569046589 + 10460353203 z. -/
def route1297 : Chain :=
  ⟨⟨1449545554, 9663676416⟩, 30, [], 30⟩

theorem line1297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1449545554 9663676416 :=
  path (face J) hinv route1297 (by decide +kernel)

/-- n = 1258638 (mod 8388608): B = 1449951058 (mod 9663676416), clock 30, endpoint 58129094 + 387420489 z. -/
def route1298 : Chain :=
  ⟨⟨1449951058, 9663676416⟩, 30, [], 30⟩

theorem line1298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1449951058 9663676416 :=
  path (face J) hinv route1298 (by decide +kernel)

/-- n = 1259163 (mod 8388608): B = 1450555858 (mod 9663676416), clock 30, endpoint 2153828 + 14348907 z. -/
def route1299 : Chain :=
  ⟨⟨1450555858, 9663676416⟩, 30, [], 30⟩

theorem line1299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1450555858 9663676416 :=
  path (face J) hinv route1299 (by decide +kernel)

/-- n = 1259316 (mod 8388608): B = 1450732114 (mod 9663676416), clock 30, endpoint 19386803 + 129140163 z. -/
def route1300 : Chain :=
  ⟨⟨1450732114, 9663676416⟩, 30, [], 30⟩

theorem line1300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1450732114 9663676416 :=
  path (face J) hinv route1300 (by decide +kernel)

/-- n = 1259345 (mod 8388608): B = 1450765522 (mod 9663676416), clock 30, endpoint 58161746 + 387420489 z. -/
def route1301 : Chain :=
  ⟨⟨1450765522, 9663676416⟩, 30, [], 30⟩

theorem line1301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1450765522 9663676416 :=
  path (face J) hinv route1301 (by decide +kernel)

/-- n = 1259543 (mod 8388608): B = 1450993618 (mod 9663676416), clock 30, endpoint 523538012 + 3486784401 z. -/
def route1302 : Chain :=
  ⟨⟨1450993618, 9663676416⟩, 30, [], 30⟩

theorem line1302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1450993618 9663676416 :=
  path (face J) hinv route1302 (by decide +kernel)

/-- n = 1259550 (mod 8388608): B = 1451001682 (mod 9663676416), clock 30, endpoint 58171214 + 387420489 z. -/
def route1303 : Chain :=
  ⟨⟨1451001682, 9663676416⟩, 30, [], 30⟩

theorem line1303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1451001682 9663676416 :=
  path (face J) hinv route1303 (by decide +kernel)

/-- n = 1259725 (mod 8388608): B = 1451203282 (mod 9663676416), clock 30, endpoint 58179296 + 387420489 z. -/
def route1304 : Chain :=
  ⟨⟨1451203282, 9663676416⟩, 30, [], 30⟩

theorem line1304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1451203282 9663676416 :=
  path (face J) hinv route1304 (by decide +kernel)

/-- n = 1259839 (mod 8388608): B = 1451334610 (mod 9663676416), clock 30, endpoint 58184561 + 387420489 z. -/
def route1305 : Chain :=
  ⟨⟨1451334610, 9663676416⟩, 30, [], 30⟩

theorem line1305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1451334610 9663676416 :=
  path (face J) hinv route1305 (by decide +kernel)

/-- n = 1260023 (mod 8388608): B = 1451546578 (mod 9663676416), clock 30, endpoint 174579176 + 1162261467 z. -/
def route1306 : Chain :=
  ⟨⟨1451546578, 9663676416⟩, 30, [], 30⟩

theorem line1306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1451546578 9663676416 :=
  path (face J) hinv route1306 (by decide +kernel)

/-- n = 1260214 (mod 8388608): B = 1451766610 (mod 9663676416), clock 30, endpoint 19400627 + 129140163 z. -/
def route1307 : Chain :=
  ⟨⟨1451766610, 9663676416⟩, 30, [], 30⟩

theorem line1307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1451766610 9663676416 :=
  path (face J) hinv route1307 (by decide +kernel)

/-- n = 1260903 (mod 8388608): B = 1452560338 (mod 9663676416), clock 30, endpoint 58233701 + 387420489 z. -/
def route1308 : Chain :=
  ⟨⟨1452560338, 9663676416⟩, 30, [], 30⟩

theorem line1308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1452560338 9663676416 :=
  path (face J) hinv route1308 (by decide +kernel)

/-- n = 1261011 (mod 8388608): B = 1452684754 (mod 9663676416), clock 30, endpoint 174716066 + 1162261467 z. -/
def route1309 : Chain :=
  ⟨⟨1452684754, 9663676416⟩, 30, [], 30⟩

theorem line1309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1452684754 9663676416 :=
  path (face J) hinv route1309 (by decide +kernel)

/-- n = 1261135 (mod 8388608): B = 1452827602 (mod 9663676416), clock 30, endpoint 174733247 + 1162261467 z. -/
def route1310 : Chain :=
  ⟨⟨1452827602, 9663676416⟩, 30, [], 30⟩

theorem line1310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1452827602 9663676416 :=
  path (face J) hinv route1310 (by decide +kernel)

/-- n = 1261528 (mod 8388608): B = 1453280338 (mod 9663676416), clock 30, endpoint 174787697 + 1162261467 z. -/
def route1311 : Chain :=
  ⟨⟨1453280338, 9663676416⟩, 30, [], 30⟩

theorem line1311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1453280338 9663676416 :=
  path (face J) hinv route1311 (by decide +kernel)

/-- n = 1262264 (mod 8388608): B = 1454128210 (mod 9663676416), clock 30, endpoint 524669015 + 3486784401 z. -/
def route1312 : Chain :=
  ⟨⟨1454128210, 9663676416⟩, 30, [], 30⟩

theorem line1312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1454128210 9663676416 :=
  path (face J) hinv route1312 (by decide +kernel)

/-- n = 1263090 (mod 8388608): B = 1455079762 (mod 9663676416), clock 30, endpoint 525012347 + 3486784401 z. -/
def route1313 : Chain :=
  ⟨⟨1455079762, 9663676416⟩, 30, [], 30⟩

theorem line1313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1455079762 9663676416 :=
  path (face J) hinv route1313 (by decide +kernel)

/-- n = 1263125 (mod 8388608): B = 1455120082 (mod 9663676416), clock 30, endpoint 2160605 + 14348907 z. -/
def route1314 : Chain :=
  ⟨⟨1455120082, 9663676416⟩, 30, [], 30⟩

theorem line1314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1455120082 9663676416 :=
  path (face J) hinv route1314 (by decide +kernel)

/-- n = 1263297 (mod 8388608): B = 1455318226 (mod 9663676416), clock 30, endpoint 58344266 + 387420489 z. -/
def route1315 : Chain :=
  ⟨⟨1455318226, 9663676416⟩, 30, [], 30⟩

theorem line1315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1455318226 9663676416 :=
  path (face J) hinv route1315 (by decide +kernel)

/-- n = 1263558 (mod 8388608): B = 1455618898 (mod 9663676416), clock 30, endpoint 19452107 + 129140163 z. -/
def route1316 : Chain :=
  ⟨⟨1455618898, 9663676416⟩, 30, [], 30⟩

theorem line1316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1455618898 9663676416 :=
  path (face J) hinv route1316 (by decide +kernel)

/-- n = 1263736 (mod 8388608): B = 1455823954 (mod 9663676416), clock 30, endpoint 525280862 + 3486784401 z. -/
def route1317 : Chain :=
  ⟨⟨1455823954, 9663676416⟩, 30, [], 30⟩

theorem line1317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1455823954 9663676416 :=
  path (face J) hinv route1317 (by decide +kernel)

/-- n = 1264183 (mod 8388608): B = 1456338898 (mod 9663676416), clock 30, endpoint 1576399988 + 10460353203 z. -/
def route1318 : Chain :=
  ⟨⟨1456338898, 9663676416⟩, 30, [], 30⟩

theorem line1318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1456338898 9663676416 :=
  path (face J) hinv route1318 (by decide +kernel)

/-- n = 1264667 (mod 8388608): B = 1456896466 (mod 9663676416), clock 30, endpoint 19469180 + 129140163 z. -/
def route1319 : Chain :=
  ⟨⟨1456896466, 9663676416⟩, 30, [], 30⟩

theorem line1319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1456896466 9663676416 :=
  path (face J) hinv route1319 (by decide +kernel)

/-- n = 1264794 (mod 8388608): B = 1457042770 (mod 9663676416), clock 30, endpoint 525720626 + 3486784401 z. -/
def route1320 : Chain :=
  ⟨⟨1457042770, 9663676416⟩, 30, [], 30⟩

theorem line1320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1457042770 9663676416 :=
  path (face J) hinv route1320 (by decide +kernel)

/-- n = 1265183 (mod 8388608): B = 1457490898 (mod 9663676416), clock 30, endpoint 175294106 + 1162261467 z. -/
def route1321 : Chain :=
  ⟨⟨1457490898, 9663676416⟩, 30, [], 30⟩

theorem line1321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1457490898 9663676416 :=
  path (face J) hinv route1321 (by decide +kernel)

/-- n = 1265401 (mod 8388608): B = 1457742034 (mod 9663676416), clock 30, endpoint 58441439 + 387420489 z. -/
def route1322 : Chain :=
  ⟨⟨1457742034, 9663676416⟩, 30, [], 30⟩

theorem line1322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1457742034 9663676416 :=
  path (face J) hinv route1322 (by decide +kernel)

/-- n = 1265688 (mod 8388608): B = 1458072658 (mod 9663676416), clock 30, endpoint 175364075 + 1162261467 z. -/
def route1323 : Chain :=
  ⟨⟨1458072658, 9663676416⟩, 30, [], 30⟩

theorem line1323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1458072658 9663676416 :=
  path (face J) hinv route1323 (by decide +kernel)

/-- n = 1265775 (mod 8388608): B = 1458172882 (mod 9663676416), clock 30, endpoint 58458710 + 387420489 z. -/
def route1324 : Chain :=
  ⟨⟨1458172882, 9663676416⟩, 30, [], 30⟩

theorem line1324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1458172882 9663676416 :=
  path (face J) hinv route1324 (by decide +kernel)

/-- n = 1266030 (mod 8388608): B = 1458466642 (mod 9663676416), clock 30, endpoint 175411460 + 1162261467 z. -/
def route1325 : Chain :=
  ⟨⟨1458466642, 9663676416⟩, 30, [], 30⟩

theorem line1325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1458466642 9663676416 :=
  path (face J) hinv route1325 (by decide +kernel)

/-- n = 1266033 (mod 8388608): B = 1458470098 (mod 9663676416), clock 30, endpoint 58470626 + 387420489 z. -/
def route1326 : Chain :=
  ⟨⟨1458470098, 9663676416⟩, 30, [], 30⟩

theorem line1326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1458470098 9663676416 :=
  path (face J) hinv route1326 (by decide +kernel)

/-- n = 1266263 (mod 8388608): B = 1458735058 (mod 9663676416), clock 30, endpoint 19493750 + 129140163 z. -/
def route1327 : Chain :=
  ⟨⟨1458735058, 9663676416⟩, 30, [], 30⟩

theorem line1327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1458735058 9663676416 :=
  path (face J) hinv route1327 (by decide +kernel)

/-- n = 1266410 (mod 8388608): B = 1458904402 (mod 9663676416), clock 30, endpoint 175464110 + 1162261467 z. -/
def route1328 : Chain :=
  ⟨⟨1458904402, 9663676416⟩, 30, [], 30⟩

theorem line1328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1458904402 9663676416 :=
  path (face J) hinv route1328 (by decide +kernel)

/-- n = 1266486 (mod 8388608): B = 1458991954 (mod 9663676416), clock 30, endpoint 175474640 + 1162261467 z. -/
def route1329 : Chain :=
  ⟨⟨1458991954, 9663676416⟩, 30, [], 30⟩

theorem line1329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1458991954 9663676416 :=
  path (face J) hinv route1329 (by decide +kernel)

/-- n = 1266489 (mod 8388608): B = 1458995410 (mod 9663676416), clock 30, endpoint 58491686 + 387420489 z. -/
def route1330 : Chain :=
  ⟨⟨1458995410, 9663676416⟩, 30, [], 30⟩

theorem line1330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1458995410 9663676416 :=
  path (face J) hinv route1330 (by decide +kernel)

/-- n = 1266611 (mod 8388608): B = 1459135954 (mod 9663676416), clock 30, endpoint 58497320 + 387420489 z. -/
def route1331 : Chain :=
  ⟨⟨1459135954, 9663676416⟩, 30, [], 30⟩

theorem line1331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1459135954 9663676416 :=
  path (face J) hinv route1331 (by decide +kernel)

/-- n = 1266946 (mod 8388608): B = 1459521874 (mod 9663676416), clock 30, endpoint 526615121 + 3486784401 z. -/
def route1332 : Chain :=
  ⟨⟨1459521874, 9663676416⟩, 30, [], 30⟩

theorem line1332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1459521874 9663676416 :=
  path (face J) hinv route1332 (by decide +kernel)

/-- n = 1267288 (mod 8388608): B = 1459915858 (mod 9663676416), clock 30, endpoint 526757276 + 3486784401 z. -/
def route1333 : Chain :=
  ⟨⟨1459915858, 9663676416⟩, 30, [], 30⟩

theorem line1333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1459915858 9663676416 :=
  path (face J) hinv route1333 (by decide +kernel)

/-- n = 1267512 (mod 8388608): B = 1460173906 (mod 9663676416), clock 30, endpoint 175616795 + 1162261467 z. -/
def route1334 : Chain :=
  ⟨⟨1460173906, 9663676416⟩, 30, [], 30⟩

theorem line1334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1460173906 9663676416 :=
  path (face J) hinv route1334 (by decide +kernel)

/-- n = 1267730 (mod 8388608): B = 1460425042 (mod 9663676416), clock 30, endpoint 175646999 + 1162261467 z. -/
def route1335 : Chain :=
  ⟨⟨1460425042, 9663676416⟩, 30, [], 30⟩

theorem line1335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1460425042 9663676416 :=
  path (face J) hinv route1335 (by decide +kernel)

/-- n = 1267850 (mod 8388608): B = 1460563282 (mod 9663676416), clock 30, endpoint 58554542 + 387420489 z. -/
def route1336 : Chain :=
  ⟨⟨1460563282, 9663676416⟩, 30, [], 30⟩

theorem line1336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1460563282 9663676416 :=
  path (face J) hinv route1336 (by decide +kernel)

/-- n = 1268119 (mod 8388608): B = 1460873170 (mod 9663676416), clock 30, endpoint 527102687 + 3486784401 z. -/
def route1337 : Chain :=
  ⟨⟨1460873170, 9663676416⟩, 30, [], 30⟩

theorem line1337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1460873170 9663676416 :=
  path (face J) hinv route1337 (by decide +kernel)

/-- n = 1269199 (mod 8388608): B = 1462117330 (mod 9663676416), clock 30, endpoint 175850534 + 1162261467 z. -/
def route1338 : Chain :=
  ⟨⟨1462117330, 9663676416⟩, 30, [], 30⟩

theorem line1338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1462117330 9663676416 :=
  path (face J) hinv route1338 (by decide +kernel)

/-- n = 1269341 (mod 8388608): B = 1462280914 (mod 9663676416), clock 30, endpoint 19541135 + 129140163 z. -/
def route1339 : Chain :=
  ⟨⟨1462280914, 9663676416⟩, 30, [], 30⟩

theorem line1339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1462280914 9663676416 :=
  path (face J) hinv route1339 (by decide +kernel)

/-- n = 1269762 (mod 8388608): B = 1462765906 (mod 9663676416), clock 30, endpoint 1583356835 + 10460353203 z. -/
def route1340 : Chain :=
  ⟨⟨1462765906, 9663676416⟩, 30, [], 30⟩

theorem line1340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1462765906 9663676416 :=
  path (face J) hinv route1340 (by decide +kernel)

/-- n = 1269902 (mod 8388608): B = 1462927186 (mod 9663676416), clock 30, endpoint 58649312 + 387420489 z. -/
def route1341 : Chain :=
  ⟨⟨1462927186, 9663676416⟩, 30, [], 30⟩

theorem line1341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1462927186 9663676416 :=
  path (face J) hinv route1341 (by decide +kernel)

/-- n = 1270807 (mod 8388608): B = 1463969746 (mod 9663676416), clock 30, endpoint 528219974 + 3486784401 z. -/
def route1342 : Chain :=
  ⟨⟨1463969746, 9663676416⟩, 30, [], 30⟩

theorem line1342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1463969746 9663676416 :=
  path (face J) hinv route1342 (by decide +kernel)

/-- n = 1271151 (mod 8388608): B = 1464366034 (mod 9663676416), clock 30, endpoint 19568999 + 129140163 z. -/
def route1343 : Chain :=
  ⟨⟨1464366034, 9663676416⟩, 30, [], 30⟩

theorem line1343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1464366034 9663676416 :=
  path (face J) hinv route1343 (by decide +kernel)

/-- n = 1271871 (mod 8388608): B = 1465195474 (mod 9663676416), clock 30, endpoint 528662234 + 3486784401 z. -/
def route1344 : Chain :=
  ⟨⟨1465195474, 9663676416⟩, 30, [], 30⟩

theorem line1344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1465195474 9663676416 :=
  path (face J) hinv route1344 (by decide +kernel)

/-- n = 1271966 (mod 8388608): B = 1465304914 (mod 9663676416), clock 30, endpoint 176233907 + 1162261467 z. -/
def route1345 : Chain :=
  ⟨⟨1465304914, 9663676416⟩, 30, [], 30⟩

theorem line1345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1465304914 9663676416 :=
  path (face J) hinv route1345 (by decide +kernel)

/-- n = 1272168 (mod 8388608): B = 1465537618 (mod 9663676416), clock 30, endpoint 176261894 + 1162261467 z. -/
def route1346 : Chain :=
  ⟨⟨1465537618, 9663676416⟩, 30, [], 30⟩

theorem line1346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1465537618 9663676416 :=
  path (face J) hinv route1346 (by decide +kernel)

/-- n = 1272342 (mod 8388608): B = 1465738066 (mod 9663676416), clock 30, endpoint 58762001 + 387420489 z. -/
def route1347 : Chain :=
  ⟨⟨1465738066, 9663676416⟩, 30, [], 30⟩

theorem line1347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1465738066 9663676416 :=
  path (face J) hinv route1347 (by decide +kernel)

/-- n = 1272548 (mod 8388608): B = 1465975378 (mod 9663676416), clock 30, endpoint 176314544 + 1162261467 z. -/
def route1348 : Chain :=
  ⟨⟨1465975378, 9663676416⟩, 30, [], 30⟩

theorem line1348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1465975378 9663676416 :=
  path (face J) hinv route1348 (by decide +kernel)

/-- n = 1272570 (mod 8388608): B = 1466000722 (mod 9663676416), clock 30, endpoint 58772531 + 387420489 z. -/
def route1349 : Chain :=
  ⟨⟨1466000722, 9663676416⟩, 30, [], 30⟩

theorem line1349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1466000722 9663676416 :=
  path (face J) hinv route1349 (by decide +kernel)

/-- n = 1272950 (mod 8388608): B = 1466438482 (mod 9663676416), clock 30, endpoint 58790081 + 387420489 z. -/
def route1350 : Chain :=
  ⟨⟨1466438482, 9663676416⟩, 30, [], 30⟩

theorem line1350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1466438482 9663676416 :=
  path (face J) hinv route1350 (by decide +kernel)

/-- n = 1272986 (mod 8388608): B = 1466479954 (mod 9663676416), clock 30, endpoint 529125689 + 3486784401 z. -/
def route1351 : Chain :=
  ⟨⟨1466479954, 9663676416⟩, 30, [], 30⟩

theorem line1351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1466479954 9663676416 :=
  path (face J) hinv route1351 (by decide +kernel)

/-- n = 1273064 (mod 8388608): B = 1466569810 (mod 9663676416), clock 30, endpoint 58795346 + 387420489 z. -/
def route1352 : Chain :=
  ⟨⟨1466569810, 9663676416⟩, 30, [], 30⟩

theorem line1352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1466569810 9663676416 :=
  path (face J) hinv route1352 (by decide +kernel)

/-- n = 1273239 (mod 8388608): B = 1466771410 (mod 9663676416), clock 30, endpoint 529230854 + 3486784401 z. -/
def route1353 : Chain :=
  ⟨⟨1466771410, 9663676416⟩, 30, [], 30⟩

theorem line1353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1466771410 9663676416 :=
  path (face J) hinv route1353 (by decide +kernel)

/-- n = 1273246 (mod 8388608): B = 1466779474 (mod 9663676416), clock 30, endpoint 58803752 + 387420489 z. -/
def route1354 : Chain :=
  ⟨⟨1466779474, 9663676416⟩, 30, [], 30⟩

theorem line1354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1466779474 9663676416 :=
  path (face J) hinv route1354 (by decide +kernel)

/-- n = 1273451 (mod 8388608): B = 1467015634 (mod 9663676416), clock 30, endpoint 6534803 + 43046721 z. -/
def route1355 : Chain :=
  ⟨⟨1467015634, 9663676416⟩, 30, [], 30⟩

theorem line1355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1467015634 9663676416 :=
  path (face J) hinv route1355 (by decide +kernel)

/-- n = 1273482 (mod 8388608): B = 1467051346 (mod 9663676416), clock 30, endpoint 58814651 + 387420489 z. -/
def route1356 : Chain :=
  ⟨⟨1467051346, 9663676416⟩, 30, [], 30⟩

theorem line1356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1467051346 9663676416 :=
  path (face J) hinv route1356 (by decide +kernel)

/-- n = 1274088 (mod 8388608): B = 1467749458 (mod 9663676416), clock 30, endpoint 529583744 + 3486784401 z. -/
def route1357 : Chain :=
  ⟨⟨1467749458, 9663676416⟩, 30, [], 30⟩

theorem line1357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1467749458 9663676416 :=
  path (face J) hinv route1357 (by decide +kernel)

/-- n = 1274280 (mod 8388608): B = 1467970642 (mod 9663676416), clock 30, endpoint 58851506 + 387420489 z. -/
def route1358 : Chain :=
  ⟨⟨1467970642, 9663676416⟩, 30, [], 30⟩

theorem line1358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1467970642 9663676416 :=
  path (face J) hinv route1358 (by decide +kernel)

/-- n = 1274318 (mod 8388608): B = 1468014418 (mod 9663676416), clock 30, endpoint 58853261 + 387420489 z. -/
def route1359 : Chain :=
  ⟨⟨1468014418, 9663676416⟩, 30, [], 30⟩

theorem line1359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1468014418 9663676416 :=
  path (face J) hinv route1359 (by decide +kernel)

/-- n = 1274495 (mod 8388608): B = 1468218322 (mod 9663676416), clock 30, endpoint 19620479 + 129140163 z. -/
def route1360 : Chain :=
  ⟨⟨1468218322, 9663676416⟩, 30, [], 30⟩

theorem line1360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1468218322 9663676416 :=
  path (face J) hinv route1360 (by decide +kernel)

/-- n = 1275127 (mod 8388608): B = 1468946386 (mod 9663676416), clock 30, endpoint 176671874 + 1162261467 z. -/
def route1361 : Chain :=
  ⟨⟨1468946386, 9663676416⟩, 30, [], 30⟩

theorem line1361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1468946386 9663676416 :=
  path (face J) hinv route1361 (by decide +kernel)

/-- n = 1275131 (mod 8388608): B = 1468950994 (mod 9663676416), clock 30, endpoint 58890809 + 387420489 z. -/
def route1362 : Chain :=
  ⟨⟨1468950994, 9663676416⟩, 30, [], 30⟩

theorem line1362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1468950994 9663676416 :=
  path (face J) hinv route1362 (by decide +kernel)

/-- n = 1275614 (mod 8388608): B = 1469507410 (mod 9663676416), clock 30, endpoint 176739347 + 1162261467 z. -/
def route1363 : Chain :=
  ⟨⟨1469507410, 9663676416⟩, 30, [], 30⟩

theorem line1363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1469507410 9663676416 :=
  path (face J) hinv route1363 (by decide +kernel)

/-- n = 1276055 (mod 8388608): B = 1470015442 (mod 9663676416), clock 30, endpoint 176800448 + 1162261467 z. -/
def route1364 : Chain :=
  ⟨⟨1470015442, 9663676416⟩, 30, [], 30⟩

theorem line1364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1470015442 9663676416 :=
  path (face J) hinv route1364 (by decide +kernel)

/-- n = 1276116 (mod 8388608): B = 1470085714 (mod 9663676416), clock 30, endpoint 176808899 + 1162261467 z. -/
def route1365 : Chain :=
  ⟨⟨1470085714, 9663676416⟩, 30, [], 30⟩

theorem line1365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1470085714 9663676416 :=
  path (face J) hinv route1365 (by decide +kernel)

/-- n = 1277322 (mod 8388608): B = 1471475026 (mod 9663676416), clock 30, endpoint 176975993 + 1162261467 z. -/
def route1366 : Chain :=
  ⟨⟨1471475026, 9663676416⟩, 30, [], 30⟩

theorem line1366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1471475026 9663676416 :=
  path (face J) hinv route1366 (by decide +kernel)

/-- n = 1277778 (mod 8388608): B = 1472000338 (mod 9663676416), clock 30, endpoint 177039173 + 1162261467 z. -/
def route1367 : Chain :=
  ⟨⟨1472000338, 9663676416⟩, 30, [], 30⟩

theorem line1367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1472000338 9663676416 :=
  path (face J) hinv route1367 (by decide +kernel)

/-- n = 1277912 (mod 8388608): B = 1472154706 (mod 9663676416), clock 30, endpoint 531173216 + 3486784401 z. -/
def route1368 : Chain :=
  ⟨⟨1472154706, 9663676416⟩, 30, [], 30⟩

theorem line1368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1472154706 9663676416 :=
  path (face J) hinv route1368 (by decide +kernel)

/-- n = 1278210 (mod 8388608): B = 1472498002 (mod 9663676416), clock 30, endpoint 531297083 + 3486784401 z. -/
def route1369 : Chain :=
  ⟨⟨1472498002, 9663676416⟩, 30, [], 30⟩

theorem line1369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1472498002 9663676416 :=
  path (face J) hinv route1369 (by decide +kernel)

/-- n = 1278552 (mod 8388608): B = 1472891986 (mod 9663676416), clock 30, endpoint 531439238 + 3486784401 z. -/
def route1370 : Chain :=
  ⟨⟨1472891986, 9663676416⟩, 30, [], 30⟩

theorem line1370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1472891986 9663676416 :=
  path (face J) hinv route1370 (by decide +kernel)

/-- n = 1278642 (mod 8388608): B = 1472995666 (mod 9663676416), clock 30, endpoint 177158882 + 1162261467 z. -/
def route1371 : Chain :=
  ⟨⟨1472995666, 9663676416⟩, 30, [], 30⟩

theorem line1371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1472995666 9663676416 :=
  path (face J) hinv route1371 (by decide +kernel)

/-- n = 1278706 (mod 8388608): B = 1473069394 (mod 9663676416), clock 30, endpoint 19685306 + 129140163 z. -/
def route1372 : Chain :=
  ⟨⟨1473069394, 9663676416⟩, 30, [], 30⟩

theorem line1372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1473069394 9663676416 :=
  path (face J) hinv route1372 (by decide +kernel)

/-- n = 1278922 (mod 8388608): B = 1473318226 (mod 9663676416), clock 30, endpoint 531593030 + 3486784401 z. -/
def route1373 : Chain :=
  ⟨⟨1473318226, 9663676416⟩, 30, [], 30⟩

theorem line1373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1473318226 9663676416 :=
  path (face J) hinv route1373 (by decide +kernel)

/-- n = 1279010 (mod 8388608): B = 1473419602 (mod 9663676416), clock 30, endpoint 19689986 + 129140163 z. -/
def route1374 : Chain :=
  ⟨⟨1473419602, 9663676416⟩, 30, [], 30⟩

theorem line1374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1473419602 9663676416 :=
  path (face J) hinv route1374 (by decide +kernel)

/-- n = 1279174 (mod 8388608): B = 1473608530 (mod 9663676416), clock 30, endpoint 59077532 + 387420489 z. -/
def route1375 : Chain :=
  ⟨⟨1473608530, 9663676416⟩, 30, [], 30⟩

theorem line1375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1473608530 9663676416 :=
  path (face J) hinv route1375 (by decide +kernel)

/-- n = 1279583 (mod 8388608): B = 1474079698 (mod 9663676416), clock 30, endpoint 531867779 + 3486784401 z. -/
def route1376 : Chain :=
  ⟨⟨1474079698, 9663676416⟩, 30, [], 30⟩

theorem line1376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1474079698 9663676416 :=
  path (face J) hinv route1376 (by decide +kernel)

/-- n = 1279958 (mod 8388608): B = 1474511698 (mod 9663676416), clock 30, endpoint 532023653 + 3486784401 z. -/
def route1377 : Chain :=
  ⟨⟨1474511698, 9663676416⟩, 30, [], 30⟩

theorem line1377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1474511698 9663676416 :=
  path (face J) hinv route1377 (by decide +kernel)

/-- n = 1279983 (mod 8388608): B = 1474540498 (mod 9663676416), clock 30, endpoint 2189441 + 14348907 z. -/
def route1378 : Chain :=
  ⟨⟨1474540498, 9663676416⟩, 30, [], 30⟩

theorem line1378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1474540498 9663676416 :=
  path (face J) hinv route1378 (by decide +kernel)

/-- n = 1280092 (mod 8388608): B = 1474666066 (mod 9663676416), clock 30, endpoint 59119928 + 387420489 z. -/
def route1379 : Chain :=
  ⟨⟨1474666066, 9663676416⟩, 30, [], 30⟩

theorem line1379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1474666066 9663676416 :=
  path (face J) hinv route1379 (by decide +kernel)

/-- n = 1280207 (mod 8388608): B = 1474798546 (mod 9663676416), clock 30, endpoint 59125241 + 387420489 z. -/
def route1380 : Chain :=
  ⟨⟨1474798546, 9663676416⟩, 30, [], 30⟩

theorem line1380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1474798546 9663676416 :=
  path (face J) hinv route1380 (by decide +kernel)

/-- n = 1280535 (mod 8388608): B = 1475176402 (mod 9663676416), clock 30, endpoint 59140388 + 387420489 z. -/
def route1381 : Chain :=
  ⟨⟨1475176402, 9663676416⟩, 30, [], 30⟩

theorem line1381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1475176402 9663676416 :=
  path (face J) hinv route1381 (by decide +kernel)

/-- n = 1280611 (mod 8388608): B = 1475263954 (mod 9663676416), clock 30, endpoint 59143898 + 387420489 z. -/
def route1382 : Chain :=
  ⟨⟨1475263954, 9663676416⟩, 30, [], 30⟩

theorem line1382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1475263954 9663676416 :=
  path (face J) hinv route1382 (by decide +kernel)

/-- n = 1281031 (mod 8388608): B = 1475747794 (mod 9663676416), clock 30, endpoint 177489884 + 1162261467 z. -/
def route1383 : Chain :=
  ⟨⟨1475747794, 9663676416⟩, 30, [], 30⟩

theorem line1383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1475747794 9663676416 :=
  path (face J) hinv route1383 (by decide +kernel)

/-- n = 1281447 (mod 8388608): B = 1476227026 (mod 9663676416), clock 30, endpoint 59182508 + 387420489 z. -/
def route1384 : Chain :=
  ⟨⟨1476227026, 9663676416⟩, 30, [], 30⟩

theorem line1384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1476227026 9663676416 :=
  path (face J) hinv route1384 (by decide +kernel)

/-- n = 1281639 (mod 8388608): B = 1476448210 (mod 9663676416), clock 30, endpoint 177574124 + 1162261467 z. -/
def route1385 : Chain :=
  ⟨⟨1476448210, 9663676416⟩, 30, [], 30⟩

theorem line1385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1476448210 9663676416 :=
  path (face J) hinv route1385 (by decide +kernel)

/-- n = 1281784 (mod 8388608): B = 1476615250 (mod 9663676416), clock 30, endpoint 19732691 + 129140163 z. -/
def route1386 : Chain :=
  ⟨⟨1476615250, 9663676416⟩, 30, [], 30⟩

theorem line1386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1476615250 9663676416 :=
  path (face J) hinv route1386 (by decide +kernel)

/-- n = 1281801 (mod 8388608): B = 1476634834 (mod 9663676416), clock 30, endpoint 177596570 + 1162261467 z. -/
def route1387 : Chain :=
  ⟨⟨1476634834, 9663676416⟩, 30, [], 30⟩

theorem line1387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1476634834 9663676416 :=
  path (face J) hinv route1387 (by decide +kernel)

/-- n = 1281896 (mod 8388608): B = 1476744274 (mod 9663676416), clock 30, endpoint 532829198 + 3486784401 z. -/
def route1388 : Chain :=
  ⟨⟨1476744274, 9663676416⟩, 30, [], 30⟩

theorem line1388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1476744274 9663676416 :=
  path (face J) hinv route1388 (by decide +kernel)

/-- n = 1281991 (mod 8388608): B = 1476853714 (mod 9663676416), clock 30, endpoint 177622895 + 1162261467 z. -/
def route1389 : Chain :=
  ⟨⟨1476853714, 9663676416⟩, 30, [], 30⟩

theorem line1389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1476853714 9663676416 :=
  path (face J) hinv route1389 (by decide +kernel)

/-- n = 1282095 (mod 8388608): B = 1476973522 (mod 9663676416), clock 30, endpoint 177637304 + 1162261467 z. -/
def route1390 : Chain :=
  ⟨⟨1476973522, 9663676416⟩, 30, [], 30⟩

theorem line1390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1476973522 9663676416 :=
  path (face J) hinv route1390 (by decide +kernel)

/-- n = 1282253 (mod 8388608): B = 1477155538 (mod 9663676416), clock 30, endpoint 59219732 + 387420489 z. -/
def route1391 : Chain :=
  ⟨⟨1477155538, 9663676416⟩, 30, [], 30⟩

theorem line1391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1477155538 9663676416 :=
  path (face J) hinv route1391 (by decide +kernel)

/-- n = 1282519 (mod 8388608): B = 1477461970 (mod 9663676416), clock 30, endpoint 59232017 + 387420489 z. -/
def route1392 : Chain :=
  ⟨⟨1477461970, 9663676416⟩, 30, [], 30⟩

theorem line1392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1477461970 9663676416 :=
  path (face J) hinv route1392 (by decide +kernel)

/-- n = 1282595 (mod 8388608): B = 1477549522 (mod 9663676416), clock 30, endpoint 59235527 + 387420489 z. -/
def route1393 : Chain :=
  ⟨⟨1477549522, 9663676416⟩, 30, [], 30⟩

theorem line1393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1477549522 9663676416 :=
  path (face J) hinv route1393 (by decide +kernel)

/-- n = 1282698 (mod 8388608): B = 1477668178 (mod 9663676416), clock 30, endpoint 177720851 + 1162261467 z. -/
def route1394 : Chain :=
  ⟨⟨1477668178, 9663676416⟩, 30, [], 30⟩

theorem line1394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1477668178 9663676416 :=
  path (face J) hinv route1394 (by decide +kernel)

/-- n = 1282706 (mod 8388608): B = 1477677394 (mod 9663676416), clock 30, endpoint 533165876 + 3486784401 z. -/
def route1395 : Chain :=
  ⟨⟨1477677394, 9663676416⟩, 30, [], 30⟩

theorem line1395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1477677394 9663676416 :=
  path (face J) hinv route1395 (by decide +kernel)

/-- n = 1282936 (mod 8388608): B = 1477942354 (mod 9663676416), clock 30, endpoint 59251277 + 387420489 z. -/
def route1396 : Chain :=
  ⟨⟨1477942354, 9663676416⟩, 30, [], 30⟩

theorem line1396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1477942354 9663676416 :=
  path (face J) hinv route1396 (by decide +kernel)

/-- n = 1283431 (mod 8388608): B = 1478512594 (mod 9663676416), clock 30, endpoint 59274137 + 387420489 z. -/
def route1397 : Chain :=
  ⟨⟨1478512594, 9663676416⟩, 30, [], 30⟩

theorem line1397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1478512594 9663676416 :=
  path (face J) hinv route1397 (by decide +kernel)

/-- n = 1283463 (mod 8388608): B = 1478549458 (mod 9663676416), clock 30, endpoint 19758539 + 129140163 z. -/
def route1398 : Chain :=
  ⟨⟨1478549458, 9663676416⟩, 30, [], 30⟩

theorem line1398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1478549458 9663676416 :=
  path (face J) hinv route1398 (by decide +kernel)

/-- n = 1283575 (mod 8388608): B = 1478678482 (mod 9663676416), clock 30, endpoint 59280788 + 387420489 z. -/
def route1399 : Chain :=
  ⟨⟨1478678482, 9663676416⟩, 30, [], 30⟩

theorem line1399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1478678482 9663676416 :=
  path (face J) hinv route1399 (by decide +kernel)

/-- n = 1283682 (mod 8388608): B = 1478801746 (mod 9663676416), clock 30, endpoint 59285729 + 387420489 z. -/
def route1400 : Chain :=
  ⟨⟨1478801746, 9663676416⟩, 30, [], 30⟩

theorem line1400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1478801746 9663676416 :=
  path (face J) hinv route1400 (by decide +kernel)

/-- n = 1284094 (mod 8388608): B = 1479276370 (mod 9663676416), clock 30, endpoint 177914270 + 1162261467 z. -/
def route1401 : Chain :=
  ⟨⟨1479276370, 9663676416⟩, 30, [], 30⟩

theorem line1401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1479276370 9663676416 :=
  path (face J) hinv route1401 (by decide +kernel)

/-- n = 1284707 (mod 8388608): B = 1479982546 (mod 9663676416), clock 30, endpoint 177999203 + 1162261467 z. -/
def route1402 : Chain :=
  ⟨⟨1479982546, 9663676416⟩, 30, [], 30⟩

theorem line1402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1479982546 9663676416 :=
  path (face J) hinv route1402 (by decide +kernel)

/-- n = 1285419 (mod 8388608): B = 1480802770 (mod 9663676416), clock 30, endpoint 178097852 + 1162261467 z. -/
def route1403 : Chain :=
  ⟨⟨1480802770, 9663676416⟩, 30, [], 30⟩

theorem line1403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1480802770 9663676416 :=
  path (face J) hinv route1403 (by decide +kernel)

/-- n = 1285727 (mod 8388608): B = 1481157586 (mod 9663676416), clock 30, endpoint 534421577 + 3486784401 z. -/
def route1404 : Chain :=
  ⟨⟨1481157586, 9663676416⟩, 30, [], 30⟩

theorem line1404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1481157586 9663676416 :=
  path (face J) hinv route1404 (by decide +kernel)

/-- n = 1286057 (mod 8388608): B = 1481537746 (mod 9663676416), clock 30, endpoint 178186250 + 1162261467 z. -/
def route1405 : Chain :=
  ⟨⟨1481537746, 9663676416⟩, 30, [], 30⟩

theorem line1405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1481537746 9663676416 :=
  path (face J) hinv route1405 (by decide +kernel)

/-- n = 1286392 (mod 8388608): B = 1481923666 (mod 9663676416), clock 30, endpoint 1604093969 + 10460353203 z. -/
def route1406 : Chain :=
  ⟨⟨1481923666, 9663676416⟩, 30, [], 30⟩

theorem line1406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1481923666 9663676416 :=
  path (face J) hinv route1406 (by decide +kernel)

/-- n = 1286577 (mod 8388608): B = 1482136786 (mod 9663676416), clock 30, endpoint 178258295 + 1162261467 z. -/
def route1407 : Chain :=
  ⟨⟨1482136786, 9663676416⟩, 30, [], 30⟩

theorem line1407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1482136786 9663676416 :=
  path (face J) hinv route1407 (by decide +kernel)

/-- n = 1287658 (mod 8388608): B = 1483382098 (mod 9663676416), clock 30, endpoint 178408070 + 1162261467 z. -/
def route1408 : Chain :=
  ⟨⟨1483382098, 9663676416⟩, 30, [], 30⟩

theorem line1408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1483382098 9663676416 :=
  path (face J) hinv route1408 (by decide +kernel)

/-- n = 1287783 (mod 8388608): B = 1483526098 (mod 9663676416), clock 30, endpoint 1605828503 + 10460353203 z. -/
def route1409 : Chain :=
  ⟨⟨1483526098, 9663676416⟩, 30, [], 30⟩

theorem line1409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1483526098 9663676416 :=
  path (face J) hinv route1409 (by decide +kernel)

/-- n = 1287824 (mod 8388608): B = 1483573330 (mod 9663676416), clock 30, endpoint 59477024 + 387420489 z. -/
def route1410 : Chain :=
  ⟨⟨1483573330, 9663676416⟩, 30, [], 30⟩

theorem line1410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1483573330 9663676416 :=
  path (face J) hinv route1410 (by decide +kernel)

/-- n = 1287945 (mod 8388608): B = 1483712722 (mod 9663676416), clock 30, endpoint 59482613 + 387420489 z. -/
def route1411 : Chain :=
  ⟨⟨1483712722, 9663676416⟩, 30, [], 30⟩

theorem line1411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1483712722 9663676416 :=
  path (face J) hinv route1411 (by decide +kernel)

/-- n = 1287978 (mod 8388608): B = 1483750738 (mod 9663676416), clock 30, endpoint 178452407 + 1162261467 z. -/
def route1412 : Chain :=
  ⟨⟨1483750738, 9663676416⟩, 30, [], 30⟩

theorem line1412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1483750738 9663676416 :=
  path (face J) hinv route1412 (by decide +kernel)

/-- n = 1287981 (mod 8388608): B = 1483754194 (mod 9663676416), clock 30, endpoint 59484275 + 387420489 z. -/
def route1413 : Chain :=
  ⟨⟨1483754194, 9663676416⟩, 30, [], 30⟩

theorem line1413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1483754194 9663676416 :=
  path (face J) hinv route1413 (by decide +kernel)

/-- n = 1288000 (mod 8388608): B = 1483776082 (mod 9663676416), clock 30, endpoint 178455455 + 1162261467 z. -/
def route1414 : Chain :=
  ⟨⟨1483776082, 9663676416⟩, 30, [], 30⟩

theorem line1414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1483776082 9663676416 :=
  path (face J) hinv route1414 (by decide +kernel)

/-- n = 1288365 (mod 8388608): B = 1484196562 (mod 9663676416), clock 30, endpoint 19834004 + 129140163 z. -/
def route1415 : Chain :=
  ⟨⟨1484196562, 9663676416⟩, 30, [], 30⟩

theorem line1415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1484196562 9663676416 :=
  path (face J) hinv route1415 (by decide +kernel)

/-- n = 1288824 (mod 8388608): B = 1484725330 (mod 9663676416), clock 30, endpoint 178569623 + 1162261467 z. -/
def route1416 : Chain :=
  ⟨⟨1484725330, 9663676416⟩, 30, [], 30⟩

theorem line1416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1484725330 9663676416 :=
  path (face J) hinv route1416 (by decide +kernel)

/-- n = 1289010 (mod 8388608): B = 1484939602 (mod 9663676416), clock 30, endpoint 59531798 + 387420489 z. -/
def route1417 : Chain :=
  ⟨⟨1484939602, 9663676416⟩, 30, [], 30⟩

theorem line1417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1484939602 9663676416 :=
  path (face J) hinv route1417 (by decide +kernel)

/-- n = 1289055 (mod 8388608): B = 1484991442 (mod 9663676416), clock 30, endpoint 535804883 + 3486784401 z. -/
def route1418 : Chain :=
  ⟨⟨1484991442, 9663676416⟩, 30, [], 30⟩

theorem line1418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1484991442 9663676416 :=
  path (face J) hinv route1418 (by decide +kernel)

/-- n = 1289056 (mod 8388608): B = 1484992594 (mod 9663676416), clock 30, endpoint 535805300 + 3486784401 z. -/
def route1419 : Chain :=
  ⟨⟨1484992594, 9663676416⟩, 30, [], 30⟩

theorem line1419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1484992594 9663676416 :=
  path (face J) hinv route1419 (by decide +kernel)

/-- n = 1289166 (mod 8388608): B = 1485119314 (mod 9663676416), clock 30, endpoint 178617008 + 1162261467 z. -/
def route1420 : Chain :=
  ⟨⟨1485119314, 9663676416⟩, 30, [], 30⟩

theorem line1420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1485119314 9663676416 :=
  path (face J) hinv route1420 (by decide +kernel)

/-- n = 1289280 (mod 8388608): B = 1485250642 (mod 9663676416), clock 30, endpoint 178632803 + 1162261467 z. -/
def route1421 : Chain :=
  ⟨⟨1485250642, 9663676416⟩, 30, [], 30⟩

theorem line1421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1485250642 9663676416 :=
  path (face J) hinv route1421 (by decide +kernel)

/-- n = 1289619 (mod 8388608): B = 1485641170 (mod 9663676416), clock 30, endpoint 19853309 + 129140163 z. -/
def route1422 : Chain :=
  ⟨⟨1485641170, 9663676416⟩, 30, [], 30⟩

theorem line1422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1485641170 9663676416 :=
  path (face J) hinv route1422 (by decide +kernel)

/-- n = 1289736 (mod 8388608): B = 1485775954 (mod 9663676416), clock 30, endpoint 178695983 + 1162261467 z. -/
def route1423 : Chain :=
  ⟨⟨1485775954, 9663676416⟩, 30, [], 30⟩

theorem line1423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1485775954 9663676416 :=
  path (face J) hinv route1423 (by decide +kernel)

/-- n = 1290046 (mod 8388608): B = 1486133074 (mod 9663676416), clock 30, endpoint 6619961 + 43046721 z. -/
def route1424 : Chain :=
  ⟨⟨1486133074, 9663676416⟩, 30, [], 30⟩

theorem line1424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1486133074 9663676416 :=
  path (face J) hinv route1424 (by decide +kernel)

/-- n = 1290213 (mod 8388608): B = 1486325458 (mod 9663676416), clock 30, endpoint 19862453 + 129140163 z. -/
def route1425 : Chain :=
  ⟨⟨1486325458, 9663676416⟩, 30, [], 30⟩

theorem line1425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1486325458 9663676416 :=
  path (face J) hinv route1425 (by decide +kernel)

/-- n = 1290291 (mod 8388608): B = 1486415314 (mod 9663676416), clock 30, endpoint 178772879 + 1162261467 z. -/
def route1426 : Chain :=
  ⟨⟨1486415314, 9663676416⟩, 30, [], 30⟩

theorem line1426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1486415314 9663676416 :=
  path (face J) hinv route1426 (by decide +kernel)

/-- n = 1290340 (mod 8388608): B = 1486471762 (mod 9663676416), clock 30, endpoint 59593223 + 387420489 z. -/
def route1427 : Chain :=
  ⟨⟨1486471762, 9663676416⟩, 30, [], 30⟩

theorem line1427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1486471762 9663676416 :=
  path (face J) hinv route1427 (by decide +kernel)

/-- n = 1290623 (mod 8388608): B = 1486797778 (mod 9663676416), clock 30, endpoint 6622922 + 43046721 z. -/
def route1428 : Chain :=
  ⟨⟨1486797778, 9663676416⟩, 30, [], 30⟩

theorem line1428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1486797778 9663676416 :=
  path (face J) hinv route1428 (by decide +kernel)

/-- n = 1291001 (mod 8388608): B = 1487233234 (mod 9663676416), clock 30, endpoint 19874585 + 129140163 z. -/
def route1429 : Chain :=
  ⟨⟨1487233234, 9663676416⟩, 30, [], 30⟩

theorem line1429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1487233234 9663676416 :=
  path (face J) hinv route1429 (by decide +kernel)

/-- n = 1291431 (mod 8388608): B = 1487728594 (mod 9663676416), clock 30, endpoint 178930829 + 1162261467 z. -/
def route1430 : Chain :=
  ⟨⟨1487728594, 9663676416⟩, 30, [], 30⟩

theorem line1430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1487728594 9663676416 :=
  path (face J) hinv route1430 (by decide +kernel)

/-- n = 1291735 (mod 8388608): B = 1488078802 (mod 9663676416), clock 30, endpoint 178972949 + 1162261467 z. -/
def route1431 : Chain :=
  ⟨⟨1488078802, 9663676416⟩, 30, [], 30⟩

theorem line1431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1488078802 9663676416 :=
  path (face J) hinv route1431 (by decide +kernel)

/-- n = 1292676 (mod 8388608): B = 1489162834 (mod 9663676416), clock 30, endpoint 19900370 + 129140163 z. -/
def route1432 : Chain :=
  ⟨⟨1489162834, 9663676416⟩, 30, [], 30⟩

theorem line1432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1489162834 9663676416 :=
  path (face J) hinv route1432 (by decide +kernel)

/-- n = 1292888 (mod 8388608): B = 1489407058 (mod 9663676416), clock 30, endpoint 179132699 + 1162261467 z. -/
def route1433 : Chain :=
  ⟨⟨1489407058, 9663676416⟩, 30, [], 30⟩

theorem line1433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1489407058 9663676416 :=
  path (face J) hinv route1433 (by decide +kernel)

/-- n = 1292942 (mod 8388608): B = 1489469266 (mod 9663676416), clock 30, endpoint 19904465 + 129140163 z. -/
def route1434 : Chain :=
  ⟨⟨1489469266, 9663676416⟩, 30, [], 30⟩

theorem line1434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1489469266 9663676416 :=
  path (face J) hinv route1434 (by decide +kernel)

/-- n = 1293118 (mod 8388608): B = 1489672018 (mod 9663676416), clock 30, endpoint 179164568 + 1162261467 z. -/
def route1435 : Chain :=
  ⟨⟨1489672018, 9663676416⟩, 30, [], 30⟩

theorem line1435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1489672018 9663676416 :=
  path (face J) hinv route1435 (by decide +kernel)

/-- n = 1293230 (mod 8388608): B = 1489801042 (mod 9663676416), clock 30, endpoint 179180084 + 1162261467 z. -/
def route1436 : Chain :=
  ⟨⟨1489801042, 9663676416⟩, 30, [], 30⟩

theorem line1436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1489801042 9663676416 :=
  path (face J) hinv route1436 (by decide +kernel)

/-- n = 1293479 (mod 8388608): B = 1490087890 (mod 9663676416), clock 30, endpoint 59738195 + 387420489 z. -/
def route1437 : Chain :=
  ⟨⟨1490087890, 9663676416⟩, 30, [], 30⟩

theorem line1437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1490087890 9663676416 :=
  path (face J) hinv route1437 (by decide +kernel)

/-- n = 1293491 (mod 8388608): B = 1490101714 (mod 9663676416), clock 30, endpoint 1612946216 + 10460353203 z. -/
def route1438 : Chain :=
  ⟨⟨1490101714, 9663676416⟩, 30, [], 30⟩

theorem line1438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1490101714 9663676416 :=
  path (face J) hinv route1438 (by decide +kernel)

/-- n = 1293496 (mod 8388608): B = 1490107474 (mod 9663676416), clock 30, endpoint 179216939 + 1162261467 z. -/
def route1439 : Chain :=
  ⟨⟨1490107474, 9663676416⟩, 30, [], 30⟩

theorem line1439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1490107474 9663676416 :=
  path (face J) hinv route1439 (by decide +kernel)

/-- n = 1293518 (mod 8388608): B = 1490132818 (mod 9663676416), clock 30, endpoint 179219987 + 1162261467 z. -/
def route1440 : Chain :=
  ⟨⟨1490132818, 9663676416⟩, 30, [], 30⟩

theorem line1440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1490132818 9663676416 :=
  path (face J) hinv route1440 (by decide +kernel)

/-- n = 1295397 (mod 8388608): B = 1492297426 (mod 9663676416), clock 30, endpoint 6647420 + 43046721 z. -/
def route1441 : Chain :=
  ⟨⟨1492297426, 9663676416⟩, 30, [], 30⟩

theorem line1441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1492297426 9663676416 :=
  path (face J) hinv route1441 (by decide +kernel)

/-- n = 1295683 (mod 8388608): B = 1492626898 (mod 9663676416), clock 30, endpoint 59839985 + 387420489 z. -/
def route1442 : Chain :=
  ⟨⟨1492626898, 9663676416⟩, 30, [], 30⟩

theorem line1442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1492626898 9663676416 :=
  path (face J) hinv route1442 (by decide +kernel)

/-- n = 1295759 (mod 8388608): B = 1492714450 (mod 9663676416), clock 30, endpoint 59843495 + 387420489 z. -/
def route1443 : Chain :=
  ⟨⟨1492714450, 9663676416⟩, 30, [], 30⟩

theorem line1443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1492714450 9663676416 :=
  path (face J) hinv route1443 (by decide +kernel)

/-- n = 1296497 (mod 8388608): B = 1493564626 (mod 9663676416), clock 30, endpoint 538898204 + 3486784401 z. -/
def route1444 : Chain :=
  ⟨⟨1493564626, 9663676416⟩, 30, [], 30⟩

theorem line1444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1493564626 9663676416 :=
  path (face J) hinv route1444 (by decide +kernel)

/-- n = 1296531 (mod 8388608): B = 1493603794 (mod 9663676416), clock 30, endpoint 1616737016 + 10460353203 z. -/
def route1445 : Chain :=
  ⟨⟨1493603794, 9663676416⟩, 30, [], 30⟩

theorem line1445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1493603794 9663676416 :=
  path (face J) hinv route1445 (by decide +kernel)

/-- n = 1296686 (mod 8388608): B = 1493782354 (mod 9663676416), clock 30, endpoint 538976762 + 3486784401 z. -/
def route1446 : Chain :=
  ⟨⟨1493782354, 9663676416⟩, 30, [], 30⟩

theorem line1446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1493782354 9663676416 :=
  path (face J) hinv route1446 (by decide +kernel)

/-- n = 1296839 (mod 8388608): B = 1493958610 (mod 9663676416), clock 30, endpoint 539040359 + 3486784401 z. -/
def route1447 : Chain :=
  ⟨⟨1493958610, 9663676416⟩, 30, [], 30⟩

theorem line1447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1493958610 9663676416 :=
  path (face J) hinv route1447 (by decide +kernel)

/-- n = 1296901 (mod 8388608): B = 1494030034 (mod 9663676416), clock 30, endpoint 19965413 + 129140163 z. -/
def route1448 : Chain :=
  ⟨⟨1494030034, 9663676416⟩, 30, [], 30⟩

theorem line1448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1494030034 9663676416 :=
  path (face J) hinv route1448 (by decide +kernel)

/-- n = 1296965 (mod 8388608): B = 1494103762 (mod 9663676416), clock 30, endpoint 59899196 + 387420489 z. -/
def route1449 : Chain :=
  ⟨⟨1494103762, 9663676416⟩, 30, [], 30⟩

theorem line1449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1494103762 9663676416 :=
  path (face J) hinv route1449 (by decide +kernel)

/-- n = 1297241 (mod 8388608): B = 1494421714 (mod 9663676416), clock 30, endpoint 59911940 + 387420489 z. -/
def route1450 : Chain :=
  ⟨⟨1494421714, 9663676416⟩, 30, [], 30⟩

theorem line1450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1494421714 9663676416 :=
  path (face J) hinv route1450 (by decide +kernel)

/-- n = 1297244 (mod 8388608): B = 1494425170 (mod 9663676416), clock 30, endpoint 19970693 + 129140163 z. -/
def route1451 : Chain :=
  ⟨⟨1494425170, 9663676416⟩, 30, [], 30⟩

theorem line1451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1494425170 9663676416 :=
  path (face J) hinv route1451 (by decide +kernel)

/-- n = 1297247 (mod 8388608): B = 1494428626 (mod 9663676416), clock 30, endpoint 539209946 + 3486784401 z. -/
def route1452 : Chain :=
  ⟨⟨1494428626, 9663676416⟩, 30, [], 30⟩

theorem line1452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1494428626 9663676416 :=
  path (face J) hinv route1452 (by decide +kernel)

/-- n = 1297439 (mod 8388608): B = 1494649810 (mod 9663676416), clock 30, endpoint 59921084 + 387420489 z. -/
def route1453 : Chain :=
  ⟨⟨1494649810, 9663676416⟩, 30, [], 30⟩

theorem line1453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1494649810 9663676416 :=
  path (face J) hinv route1453 (by decide +kernel)

/-- n = 1297671 (mod 8388608): B = 1494917074 (mod 9663676416), clock 30, endpoint 179795396 + 1162261467 z. -/
def route1454 : Chain :=
  ⟨⟨1494917074, 9663676416⟩, 30, [], 30⟩

theorem line1454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1494917074 9663676416 :=
  path (face J) hinv route1454 (by decide +kernel)

/-- n = 1297728 (mod 8388608): B = 1494982738 (mod 9663676416), clock 30, endpoint 539409881 + 3486784401 z. -/
def route1455 : Chain :=
  ⟨⟨1494982738, 9663676416⟩, 30, [], 30⟩

theorem line1455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1494982738 9663676416 :=
  path (face J) hinv route1455 (by decide +kernel)

/-- n = 1297743 (mod 8388608): B = 1495000018 (mod 9663676416), clock 30, endpoint 59935124 + 387420489 z. -/
def route1456 : Chain :=
  ⟨⟨1495000018, 9663676416⟩, 30, [], 30⟩

theorem line1456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1495000018 9663676416 :=
  path (face J) hinv route1456 (by decide +kernel)

/-- n = 1297846 (mod 8388608): B = 1495118674 (mod 9663676416), clock 30, endpoint 179819642 + 1162261467 z. -/
def route1457 : Chain :=
  ⟨⟨1495118674, 9663676416⟩, 30, [], 30⟩

theorem line1457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1495118674 9663676416 :=
  path (face J) hinv route1457 (by decide +kernel)

/-- n = 1297958 (mod 8388608): B = 1495247698 (mod 9663676416), clock 30, endpoint 19981685 + 129140163 z. -/
def route1458 : Chain :=
  ⟨⟨1495247698, 9663676416⟩, 30, [], 30⟩

theorem line1458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1495247698 9663676416 :=
  path (face J) hinv route1458 (by decide +kernel)

/-- n = 1297998 (mod 8388608): B = 1495293778 (mod 9663676416), clock 30, endpoint 179840702 + 1162261467 z. -/
def route1459 : Chain :=
  ⟨⟨1495293778, 9663676416⟩, 30, [], 30⟩

theorem line1459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1495293778 9663676416 :=
  path (face J) hinv route1459 (by decide +kernel)

/-- n = 1298036 (mod 8388608): B = 1495337554 (mod 9663676416), clock 30, endpoint 179845967 + 1162261467 z. -/
def route1460 : Chain :=
  ⟨⟨1495337554, 9663676416⟩, 30, [], 30⟩

theorem line1460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1495337554 9663676416 :=
  path (face J) hinv route1460 (by decide +kernel)

/-- n = 1298247 (mod 8388608): B = 1495580626 (mod 9663676416), clock 30, endpoint 6662045 + 43046721 z. -/
def route1461 : Chain :=
  ⟨⟨1495580626, 9663676416⟩, 30, [], 30⟩

theorem line1461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1495580626 9663676416 :=
  path (face J) hinv route1461 (by decide +kernel)

/-- n = 1298267 (mod 8388608): B = 1495603666 (mod 9663676416), clock 30, endpoint 59959325 + 387420489 z. -/
def route1462 : Chain :=
  ⟨⟨1495603666, 9663676416⟩, 30, [], 30⟩

theorem line1462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1495603666 9663676416 :=
  path (face J) hinv route1462 (by decide +kernel)

/-- n = 1298624 (mod 8388608): B = 1496014930 (mod 9663676416), clock 30, endpoint 1619346917 + 10460353203 z. -/
def route1463 : Chain :=
  ⟨⟨1496014930, 9663676416⟩, 30, [], 30⟩

theorem line1463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1496014930 9663676416 :=
  path (face J) hinv route1463 (by decide +kernel)

/-- n = 1299027 (mod 8388608): B = 1496479186 (mod 9663676416), clock 30, endpoint 59994425 + 387420489 z. -/
def route1464 : Chain :=
  ⟨⟨1496479186, 9663676416⟩, 30, [], 30⟩

theorem line1464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1496479186 9663676416 :=
  path (face J) hinv route1464 (by decide +kernel)

/-- n = 1299077 (mod 8388608): B = 1496536786 (mod 9663676416), clock 30, endpoint 179990201 + 1162261467 z. -/
def route1465 : Chain :=
  ⟨⟨1496536786, 9663676416⟩, 30, [], 30⟩

theorem line1465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1496536786 9663676416 :=
  path (face J) hinv route1465 (by decide +kernel)

/-- n = 1299291 (mod 8388608): B = 1496783314 (mod 9663676416), clock 30, endpoint 60006617 + 387420489 z. -/
def route1466 : Chain :=
  ⟨⟨1496783314, 9663676416⟩, 30, [], 30⟩

theorem line1466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1496783314 9663676416 :=
  path (face J) hinv route1466 (by decide +kernel)

/-- n = 1299407 (mod 8388608): B = 1496916946 (mod 9663676416), clock 30, endpoint 60011975 + 387420489 z. -/
def route1467 : Chain :=
  ⟨⟨1496916946, 9663676416⟩, 30, [], 30⟩

theorem line1467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1496916946 9663676416 :=
  path (face J) hinv route1467 (by decide +kernel)

/-- n = 1299415 (mod 8388608): B = 1496926162 (mod 9663676416), clock 30, endpoint 60012344 + 387420489 z. -/
def route1468 : Chain :=
  ⟨⟨1496926162, 9663676416⟩, 30, [], 30⟩

theorem line1468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1496926162 9663676416 :=
  path (face J) hinv route1468 (by decide +kernel)

/-- n = 1299651 (mod 8388608): B = 1497198034 (mod 9663676416), clock 30, endpoint 20007749 + 129140163 z. -/
def route1469 : Chain :=
  ⟨⟨1497198034, 9663676416⟩, 30, [], 30⟩

theorem line1469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1497198034 9663676416 :=
  path (face J) hinv route1469 (by decide +kernel)

/-- n = 1300003 (mod 8388608): B = 1497603538 (mod 9663676416), clock 30, endpoint 20013167 + 129140163 z. -/
def route1470 : Chain :=
  ⟨⟨1497603538, 9663676416⟩, 30, [], 30⟩

theorem line1470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1497603538 9663676416 :=
  path (face J) hinv route1470 (by decide +kernel)

/-- n = 1300559 (mod 8388608): B = 1498244050 (mod 9663676416), clock 30, endpoint 180195536 + 1162261467 z. -/
def route1471 : Chain :=
  ⟨⟨1498244050, 9663676416⟩, 30, [], 30⟩

theorem line1471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1498244050 9663676416 :=
  path (face J) hinv route1471 (by decide +kernel)

/-- n = 1300901 (mod 8388608): B = 1498638034 (mod 9663676416), clock 30, endpoint 180242921 + 1162261467 z. -/
def route1472 : Chain :=
  ⟨⟨1498638034, 9663676416⟩, 30, [], 30⟩

theorem line1472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1498638034 9663676416 :=
  path (face J) hinv route1472 (by decide +kernel)

/-- n = 1301333 (mod 8388608): B = 1499135698 (mod 9663676416), clock 30, endpoint 20033642 + 129140163 z. -/
def route1473 : Chain :=
  ⟨⟨1499135698, 9663676416⟩, 30, [], 30⟩

theorem line1473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1499135698 9663676416 :=
  path (face J) hinv route1473 (by decide +kernel)

/-- n = 1301811 (mod 8388608): B = 1499686354 (mod 9663676416), clock 30, endpoint 180369002 + 1162261467 z. -/
def route1474 : Chain :=
  ⟨⟨1499686354, 9663676416⟩, 30, [], 30⟩

theorem line1474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1499686354 9663676416 :=
  path (face J) hinv route1474 (by decide +kernel)

/-- n = 1302039 (mod 8388608): B = 1499949010 (mod 9663676416), clock 30, endpoint 180400592 + 1162261467 z. -/
def route1475 : Chain :=
  ⟨⟨1499949010, 9663676416⟩, 30, [], 30⟩

theorem line1475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1499949010 9663676416 :=
  path (face J) hinv route1475 (by decide +kernel)

/-- n = 1302566 (mod 8388608): B = 1500556114 (mod 9663676416), clock 30, endpoint 1624262483 + 10460353203 z. -/
def route1476 : Chain :=
  ⟨⟨1500556114, 9663676416⟩, 30, [], 30⟩

theorem line1476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1500556114 9663676416 :=
  path (face J) hinv route1476 (by decide +kernel)

/-- n = 1302701 (mod 8388608): B = 1500711634 (mod 9663676416), clock 30, endpoint 20054702 + 129140163 z. -/
def route1477 : Chain :=
  ⟨⟨1500711634, 9663676416⟩, 30, [], 30⟩

theorem line1477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1500711634 9663676416 :=
  path (face J) hinv route1477 (by decide +kernel)

/-- n = 1303195 (mod 8388608): B = 1501280722 (mod 9663676416), clock 30, endpoint 20062307 + 129140163 z. -/
def route1478 : Chain :=
  ⟨⟨1501280722, 9663676416⟩, 30, [], 30⟩

theorem line1478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1501280722 9663676416 :=
  path (face J) hinv route1478 (by decide +kernel)

/-- n = 1303383 (mod 8388608): B = 1501497298 (mod 9663676416), clock 30, endpoint 541760420 + 3486784401 z. -/
def route1479 : Chain :=
  ⟨⟨1501497298, 9663676416⟩, 30, [], 30⟩

theorem line1479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1501497298 9663676416 :=
  path (face J) hinv route1479 (by decide +kernel)

/-- n = 1303473 (mod 8388608): B = 1501600978 (mod 9663676416), clock 30, endpoint 180599276 + 1162261467 z. -/
def route1480 : Chain :=
  ⟨⟨1501600978, 9663676416⟩, 30, [], 30⟩

theorem line1480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1501600978 9663676416 :=
  path (face J) hinv route1480 (by decide +kernel)

/-- n = 1303618 (mod 8388608): B = 1501768018 (mod 9663676416), clock 30, endpoint 60206456 + 387420489 z. -/
def route1481 : Chain :=
  ⟨⟨1501768018, 9663676416⟩, 30, [], 30⟩

theorem line1481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1501768018 9663676416 :=
  path (face J) hinv route1481 (by decide +kernel)

/-- n = 1303727 (mod 8388608): B = 1501893586 (mod 9663676416), clock 30, endpoint 20070497 + 129140163 z. -/
def route1482 : Chain :=
  ⟨⟨1501893586, 9663676416⟩, 30, [], 30⟩

theorem line1482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1501893586 9663676416 :=
  path (face J) hinv route1482 (by decide +kernel)

/-- n = 1303826 (mod 8388608): B = 1502007634 (mod 9663676416), clock 30, endpoint 6690674 + 43046721 z. -/
def route1483 : Chain :=
  ⟨⟨1502007634, 9663676416⟩, 30, [], 30⟩

theorem line1483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1502007634 9663676416 :=
  path (face J) hinv route1483 (by decide +kernel)

/-- n = 1304083 (mod 8388608): B = 1502303698 (mod 9663676416), clock 30, endpoint 20075978 + 129140163 z. -/
def route1484 : Chain :=
  ⟨⟨1502303698, 9663676416⟩, 30, [], 30⟩

theorem line1484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1502303698 9663676416 :=
  path (face J) hinv route1484 (by decide +kernel)

/-- n = 1304447 (mod 8388608): B = 1502723026 (mod 9663676416), clock 30, endpoint 4879824122 + 31381059609 z. -/
def route1485 : Chain :=
  ⟨⟨1502723026, 9663676416⟩, 30, [], 30⟩

theorem line1485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1502723026 9663676416 :=
  path (face J) hinv route1485 (by decide +kernel)

/-- n = 1304592 (mod 8388608): B = 1502890066 (mod 9663676416), clock 30, endpoint 180754316 + 1162261467 z. -/
def route1486 : Chain :=
  ⟨⟨1502890066, 9663676416⟩, 30, [], 30⟩

theorem line1486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1502890066 9663676416 :=
  path (face J) hinv route1486 (by decide +kernel)

/-- n = 1304803 (mod 8388608): B = 1503133138 (mod 9663676416), clock 30, endpoint 60261185 + 387420489 z. -/
def route1487 : Chain :=
  ⟨⟨1503133138, 9663676416⟩, 30, [], 30⟩

theorem line1487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1503133138 9663676416 :=
  path (face J) hinv route1487 (by decide +kernel)

/-- n = 1304820 (mod 8388608): B = 1503152722 (mod 9663676416), clock 30, endpoint 180785906 + 1162261467 z. -/
def route1488 : Chain :=
  ⟨⟨1503152722, 9663676416⟩, 30, [], 30⟩

theorem line1488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1503152722 9663676416 :=
  path (face J) hinv route1488 (by decide +kernel)

/-- n = 1305074 (mod 8388608): B = 1503445330 (mod 9663676416), clock 30, endpoint 180821099 + 1162261467 z. -/
def route1489 : Chain :=
  ⟨⟨1503445330, 9663676416⟩, 30, [], 30⟩

theorem line1489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1503445330 9663676416 :=
  path (face J) hinv route1489 (by decide +kernel)

/-- n = 1305109 (mod 8388608): B = 1503485650 (mod 9663676416), clock 30, endpoint 20091773 + 129140163 z. -/
def route1490 : Chain :=
  ⟨⟨1503485650, 9663676416⟩, 30, [], 30⟩

theorem line1490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1503485650 9663676416 :=
  path (face J) hinv route1490 (by decide +kernel)

/-- n = 1305226 (mod 8388608): B = 1503620434 (mod 9663676416), clock 30, endpoint 180842159 + 1162261467 z. -/
def route1491 : Chain :=
  ⟨⟨1503620434, 9663676416⟩, 30, [], 30⟩

theorem line1491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1503620434 9663676416 :=
  path (face J) hinv route1491 (by decide +kernel)

/-- n = 1305330 (mod 8388608): B = 1503740242 (mod 9663676416), clock 30, endpoint 180856568 + 1162261467 z. -/
def route1492 : Chain :=
  ⟨⟨1503740242, 9663676416⟩, 30, [], 30⟩

theorem line1492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1503740242 9663676416 :=
  path (face J) hinv route1492 (by decide +kernel)

/-- n = 1305526 (mod 8388608): B = 1503966034 (mod 9663676416), clock 30, endpoint 60294575 + 387420489 z. -/
def route1493 : Chain :=
  ⟨⟨1503966034, 9663676416⟩, 30, [], 30⟩

theorem line1493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1503966034 9663676416 :=
  path (face J) hinv route1493 (by decide +kernel)

/-- n = 1305551 (mod 8388608): B = 1503994834 (mod 9663676416), clock 30, endpoint 20098577 + 129140163 z. -/
def route1494 : Chain :=
  ⟨⟨1503994834, 9663676416⟩, 30, [], 30⟩

theorem line1494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1503994834 9663676416 :=
  path (face J) hinv route1494 (by decide +kernel)

/-- n = 1305690 (mod 8388608): B = 1504154962 (mod 9663676416), clock 30, endpoint 1628158016 + 10460353203 z. -/
def route1495 : Chain :=
  ⟨⟨1504154962, 9663676416⟩, 30, [], 30⟩

theorem line1495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1504154962 9663676416 :=
  path (face J) hinv route1495 (by decide +kernel)

/-- n = 1305829 (mod 8388608): B = 1504315090 (mod 9663676416), clock 30, endpoint 60308570 + 387420489 z. -/
def route1496 : Chain :=
  ⟨⟨1504315090, 9663676416⟩, 30, [], 30⟩

theorem line1496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1504315090 9663676416 :=
  path (face J) hinv route1496 (by decide +kernel)

/-- n = 1305994 (mod 8388608): B = 1504505170 (mod 9663676416), clock 30, endpoint 1628537096 + 10460353203 z. -/
def route1497 : Chain :=
  ⟨⟨1504505170, 9663676416⟩, 30, [], 30⟩

theorem line1497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1504505170 9663676416 :=
  path (face J) hinv route1497 (by decide +kernel)

/-- n = 1306232 (mod 8388608): B = 1504779346 (mod 9663676416), clock 30, endpoint 180981542 + 1162261467 z. -/
def route1498 : Chain :=
  ⟨⟨1504779346, 9663676416⟩, 30, [], 30⟩

theorem line1498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1504779346 9663676416 :=
  path (face J) hinv route1498 (by decide +kernel)

/-- n = 1306366 (mod 8388608): B = 1504933714 (mod 9663676416), clock 30, endpoint 181000109 + 1162261467 z. -/
def route1499 : Chain :=
  ⟨⟨1504933714, 9663676416⟩, 30, [], 30⟩

theorem line1499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1504933714 9663676416 :=
  path (face J) hinv route1499 (by decide +kernel)

/-- n = 1306742 (mod 8388608): B = 1505366866 (mod 9663676416), clock 30, endpoint 60350735 + 387420489 z. -/
def route1500 : Chain :=
  ⟨⟨1505366866, 9663676416⟩, 30, [], 30⟩

theorem line1500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1505366866 9663676416 :=
  path (face J) hinv route1500 (by decide +kernel)

/-- n = 1306791 (mod 8388608): B = 1505423314 (mod 9663676416), clock 30, endpoint 181058996 + 1162261467 z. -/
def route1501 : Chain :=
  ⟨⟨1505423314, 9663676416⟩, 30, [], 30⟩

theorem line1501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1505423314 9663676416 :=
  path (face J) hinv route1501 (by decide +kernel)

/-- n = 1306797 (mod 8388608): B = 1505430226 (mod 9663676416), clock 30, endpoint 6705920 + 43046721 z. -/
def route1502 : Chain :=
  ⟨⟨1505430226, 9663676416⟩, 30, [], 30⟩

theorem line1502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1505430226 9663676416 :=
  path (face J) hinv route1502 (by decide +kernel)

/-- n = 1306932 (mod 8388608): B = 1505585746 (mod 9663676416), clock 30, endpoint 60359510 + 387420489 z. -/
def route1503 : Chain :=
  ⟨⟨1505585746, 9663676416⟩, 30, [], 30⟩

theorem line1503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1505585746 9663676416 :=
  path (face J) hinv route1503 (by decide +kernel)

/-- n = 1307183 (mod 8388608): B = 1505874898 (mod 9663676416), clock 30, endpoint 543339920 + 3486784401 z. -/
def route1504 : Chain :=
  ⟨⟨1505874898, 9663676416⟩, 30, [], 30⟩

theorem line1504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1505874898 9663676416 :=
  path (face J) hinv route1504 (by decide +kernel)

/-- n = 1308627 (mod 8388608): B = 1507538386 (mod 9663676416), clock 30, endpoint 60437792 + 387420489 z. -/
def route1505 : Chain :=
  ⟨⟨1507538386, 9663676416⟩, 30, [], 30⟩

theorem line1505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1507538386 9663676416 :=
  path (face J) hinv route1505 (by decide +kernel)

/-- n = 1308658 (mod 8388608): B = 1507574098 (mod 9663676416), clock 30, endpoint 4895577083 + 31381059609 z. -/
def route1506 : Chain :=
  ⟨⟨1507574098, 9663676416⟩, 30, [], 30⟩

theorem line1506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1507574098 9663676416 :=
  path (face J) hinv route1506 (by decide +kernel)

/-- n = 1308920 (mod 8388608): B = 1507875922 (mod 9663676416), clock 30, endpoint 181353971 + 1162261467 z. -/
def route1507 : Chain :=
  ⟨⟨1507875922, 9663676416⟩, 30, [], 30⟩

theorem line1507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1507875922 9663676416 :=
  path (face J) hinv route1507 (by decide +kernel)

/-- n = 1309442 (mod 8388608): B = 1508477266 (mod 9663676416), clock 30, endpoint 181426295 + 1162261467 z. -/
def route1508 : Chain :=
  ⟨⟨1508477266, 9663676416⟩, 30, [], 30⟩

theorem line1508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1508477266 9663676416 :=
  path (face J) hinv route1508 (by decide +kernel)

/-- n = 1309534 (mod 8388608): B = 1508583250 (mod 9663676416), clock 30, endpoint 20159894 + 129140163 z. -/
def route1509 : Chain :=
  ⟨⟨1508583250, 9663676416⟩, 30, [], 30⟩

theorem line1509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1508583250 9663676416 :=
  path (face J) hinv route1509 (by decide +kernel)

/-- n = 1309730 (mod 8388608): B = 1508809042 (mod 9663676416), clock 30, endpoint 181466198 + 1162261467 z. -/
def route1510 : Chain :=
  ⟨⟨1508809042, 9663676416⟩, 30, [], 30⟩

theorem line1510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1508809042 9663676416 :=
  path (face J) hinv route1510 (by decide +kernel)

/-- n = 1309880 (mod 8388608): B = 1508981842 (mod 9663676416), clock 30, endpoint 544460942 + 3486784401 z. -/
def route1511 : Chain :=
  ⟨⟨1508981842, 9663676416⟩, 30, [], 30⟩

theorem line1511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1508981842 9663676416 :=
  path (face J) hinv route1511 (by decide +kernel)

/-- n = 1310621 (mod 8388608): B = 1509835474 (mod 9663676416), clock 30, endpoint 2241848 + 14348907 z. -/
def route1512 : Chain :=
  ⟨⟨1509835474, 9663676416⟩, 30, [], 30⟩

theorem line1512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1509835474 9663676416 :=
  path (face J) hinv route1512 (by decide +kernel)

/-- n = 1310720 (mod 8388608): B = 1509949522 (mod 9663676416), clock 30, endpoint 544810094 + 3486784401 z. -/
def route1513 : Chain :=
  ⟨⟨1509949522, 9663676416⟩, 30, [], 30⟩

theorem line1513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1509949522 9663676416 :=
  path (face J) hinv route1513 (by decide +kernel)

/-- n = 1312199 (mod 8388608): B = 1511653330 (mod 9663676416), clock 30, endpoint 60602762 + 387420489 z. -/
def route1514 : Chain :=
  ⟨⟨1511653330, 9663676416⟩, 30, [], 30⟩

theorem line1514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1511653330 9663676416 :=
  path (face J) hinv route1514 (by decide +kernel)

/-- n = 1312625 (mod 8388608): B = 1512144082 (mod 9663676416), clock 30, endpoint 60622436 + 387420489 z. -/
def route1515 : Chain :=
  ⟨⟨1512144082, 9663676416⟩, 30, [], 30⟩

theorem line1515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1512144082 9663676416 :=
  path (face J) hinv route1515 (by decide +kernel)

/-- n = 1312693 (mod 8388608): B = 1512222418 (mod 9663676416), clock 30, endpoint 60625577 + 387420489 z. -/
def route1516 : Chain :=
  ⟨⟨1512222418, 9663676416⟩, 30, [], 30⟩

theorem line1516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1512222418 9663676416 :=
  path (face J) hinv route1516 (by decide +kernel)

/-- n = 1313030 (mod 8388608): B = 1512610642 (mod 9663676416), clock 30, endpoint 20213714 + 129140163 z. -/
def route1517 : Chain :=
  ⟨⟨1512610642, 9663676416⟩, 30, [], 30⟩

theorem line1517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1512610642 9663676416 :=
  path (face J) hinv route1517 (by decide +kernel)

/-- n = 1313427 (mod 8388608): B = 1513067986 (mod 9663676416), clock 30, endpoint 181978427 + 1162261467 z. -/
def route1518 : Chain :=
  ⟨⟨1513067986, 9663676416⟩, 30, [], 30⟩

theorem line1518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1513067986 9663676416 :=
  path (face J) hinv route1518 (by decide +kernel)

/-- n = 1313574 (mod 8388608): B = 1513237330 (mod 9663676416), clock 30, endpoint 60666266 + 387420489 z. -/
def route1519 : Chain :=
  ⟨⟨1513237330, 9663676416⟩, 30, [], 30⟩

theorem line1519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1513237330 9663676416 :=
  path (face J) hinv route1519 (by decide +kernel)

/-- n = 1314010 (mod 8388608): B = 1513739602 (mod 9663676416), clock 30, endpoint 182059202 + 1162261467 z. -/
def route1520 : Chain :=
  ⟨⟨1513739602, 9663676416⟩, 30, [], 30⟩

theorem line1520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1513739602 9663676416 :=
  path (face J) hinv route1520 (by decide +kernel)

/-- n = 1314286 (mod 8388608): B = 1514057554 (mod 9663676416), clock 30, endpoint 182097443 + 1162261467 z. -/
def route1521 : Chain :=
  ⟨⟨1514057554, 9663676416⟩, 30, [], 30⟩

theorem line1521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1514057554 9663676416 :=
  path (face J) hinv route1521 (by decide +kernel)

/-- n = 1314974 (mod 8388608): B = 1514850130 (mod 9663676416), clock 30, endpoint 546578300 + 3486784401 z. -/
def route1522 : Chain :=
  ⟨⟨1514850130, 9663676416⟩, 30, [], 30⟩

theorem line1522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1514850130 9663676416 :=
  path (face J) hinv route1522 (by decide +kernel)

/-- n = 1315042 (mod 8388608): B = 1514928466 (mod 9663676416), clock 30, endpoint 60734063 + 387420489 z. -/
def route1523 : Chain :=
  ⟨⟨1514928466, 9663676416⟩, 30, [], 30⟩

theorem line1523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1514928466 9663676416 :=
  path (face J) hinv route1523 (by decide +kernel)

/-- n = 1315126 (mod 8388608): B = 1515025234 (mod 9663676416), clock 30, endpoint 546641480 + 3486784401 z. -/
def route1524 : Chain :=
  ⟨⟨1515025234, 9663676416⟩, 30, [], 30⟩

theorem line1524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1515025234 9663676416 :=
  path (face J) hinv route1524 (by decide +kernel)

/-- n = 1315127 (mod 8388608): B = 1515026386 (mod 9663676416), clock 30, endpoint 20245997 + 129140163 z. -/
def route1525 : Chain :=
  ⟨⟨1515026386, 9663676416⟩, 30, [], 30⟩

theorem line1525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1515026386 9663676416 :=
  path (face J) hinv route1525 (by decide +kernel)

/-- n = 1315171 (mod 8388608): B = 1515077074 (mod 9663676416), clock 30, endpoint 60740021 + 387420489 z. -/
def route1526 : Chain :=
  ⟨⟨1515077074, 9663676416⟩, 30, [], 30⟩

theorem line1526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1515077074 9663676416 :=
  path (face J) hinv route1526 (by decide +kernel)

/-- n = 1315479 (mod 8388608): B = 1515431890 (mod 9663676416), clock 30, endpoint 182262737 + 1162261467 z. -/
def route1527 : Chain :=
  ⟨⟨1515431890, 9663676416⟩, 30, [], 30⟩

theorem line1527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1515431890 9663676416 :=
  path (face J) hinv route1527 (by decide +kernel)

/-- n = 1315610 (mod 8388608): B = 1515582802 (mod 9663676416), clock 30, endpoint 546842657 + 3486784401 z. -/
def route1528 : Chain :=
  ⟨⟨1515582802, 9663676416⟩, 30, [], 30⟩

theorem line1528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1515582802 9663676416 :=
  path (face J) hinv route1528 (by decide +kernel)

/-- n = 1317082 (mod 8388608): B = 1517278546 (mod 9663676416), clock 30, endpoint 547454504 + 3486784401 z. -/
def route1529 : Chain :=
  ⟨⟨1517278546, 9663676416⟩, 30, [], 30⟩

theorem line1529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1517278546 9663676416 :=
  path (face J) hinv route1529 (by decide +kernel)

/-- n = 1317258 (mod 8388608): B = 1517481298 (mod 9663676416), clock 30, endpoint 1642582982 + 10460353203 z. -/
def route1530 : Chain :=
  ⟨⟨1517481298, 9663676416⟩, 30, [], 30⟩

theorem line1530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1517481298 9663676416 :=
  path (face J) hinv route1530 (by decide +kernel)

/-- n = 1318115 (mod 8388608): B = 1518468562 (mod 9663676416), clock 30, endpoint 20291996 + 129140163 z. -/
def route1531 : Chain :=
  ⟨⟨1518468562, 9663676416⟩, 30, [], 30⟩

theorem line1531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1518468562 9663676416 :=
  path (face J) hinv route1531 (by decide +kernel)

/-- n = 1318195 (mod 8388608): B = 1518560722 (mod 9663676416), clock 30, endpoint 547917131 + 3486784401 z. -/
def route1532 : Chain :=
  ⟨⟨1518560722, 9663676416⟩, 30, [], 30⟩

theorem line1532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1518560722 9663676416 :=
  path (face J) hinv route1532 (by decide +kernel)

/-- n = 1318303 (mod 8388608): B = 1518685138 (mod 9663676416), clock 30, endpoint 547962023 + 3486784401 z. -/
def route1533 : Chain :=
  ⟨⟨1518685138, 9663676416⟩, 30, [], 30⟩

theorem line1533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1518685138 9663676416 :=
  path (face J) hinv route1533 (by decide +kernel)

/-- n = 1319207 (mod 8388608): B = 1519726546 (mod 9663676416), clock 30, endpoint 60926420 + 387420489 z. -/
def route1534 : Chain :=
  ⟨⟨1519726546, 9663676416⟩, 30, [], 30⟩

theorem line1534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1519726546 9663676416 :=
  path (face J) hinv route1534 (by decide +kernel)

/-- n = 1319267 (mod 8388608): B = 1519795666 (mod 9663676416), clock 30, endpoint 60929192 + 387420489 z. -/
def route1535 : Chain :=
  ⟨⟨1519795666, 9663676416⟩, 30, [], 30⟩

theorem line1535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1519795666 9663676416 :=
  path (face J) hinv route1535 (by decide +kernel)

/-- n = 1319887 (mod 8388608): B = 1520509906 (mod 9663676416), clock 30, endpoint 182873477 + 1162261467 z. -/
def route1536 : Chain :=
  ⟨⟨1520509906, 9663676416⟩, 30, [], 30⟩

theorem line1536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1520509906 9663676416 :=
  path (face J) hinv route1536 (by decide +kernel)

/-- n = 1320015 (mod 8388608): B = 1520657362 (mod 9663676416), clock 30, endpoint 20321246 + 129140163 z. -/
def route1537 : Chain :=
  ⟨⟨1520657362, 9663676416⟩, 30, [], 30⟩

theorem line1537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1520657362 9663676416 :=
  path (face J) hinv route1537 (by decide +kernel)

/-- n = 1320051 (mod 8388608): B = 1520698834 (mod 9663676416), clock 30, endpoint 548688593 + 3486784401 z. -/
def route1538 : Chain :=
  ⟨⟨1520698834, 9663676416⟩, 30, [], 30⟩

theorem line1538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1520698834 9663676416 :=
  path (face J) hinv route1538 (by decide +kernel)

/-- n = 1320146 (mod 8388608): B = 1520808274 (mod 9663676416), clock 30, endpoint 182909360 + 1162261467 z. -/
def route1539 : Chain :=
  ⟨⟨1520808274, 9663676416⟩, 30, [], 30⟩

theorem line1539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1520808274 9663676416 :=
  path (face J) hinv route1539 (by decide +kernel)

/-- n = 1320248 (mod 8388608): B = 1520925778 (mod 9663676416), clock 30, endpoint 60974498 + 387420489 z. -/
def route1540 : Chain :=
  ⟨⟨1520925778, 9663676416⟩, 30, [], 30⟩

theorem line1540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1520925778 9663676416 :=
  path (face J) hinv route1540 (by decide +kernel)

/-- n = 1320281 (mod 8388608): B = 1520963794 (mod 9663676416), clock 30, endpoint 20325341 + 129140163 z. -/
def route1541 : Chain :=
  ⟨⟨1520963794, 9663676416⟩, 30, [], 30⟩

theorem line1541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1520963794 9663676416 :=
  path (face J) hinv route1541 (by decide +kernel)

/-- n = 1320386 (mod 8388608): B = 1521084754 (mod 9663676416), clock 30, endpoint 182942612 + 1162261467 z. -/
def route1542 : Chain :=
  ⟨⟨1521084754, 9663676416⟩, 30, [], 30⟩

theorem line1542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1521084754 9663676416 :=
  path (face J) hinv route1542 (by decide +kernel)

/-- n = 1320590 (mod 8388608): B = 1521319762 (mod 9663676416), clock 30, endpoint 60990293 + 387420489 z. -/
def route1543 : Chain :=
  ⟨⟨1521319762, 9663676416⟩, 30, [], 30⟩

theorem line1543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1521319762 9663676416 :=
  path (face J) hinv route1543 (by decide +kernel)

/-- n = 1320906 (mod 8388608): B = 1521683794 (mod 9663676416), clock 30, endpoint 183014660 + 1162261467 z. -/
def route1544 : Chain :=
  ⟨⟨1521683794, 9663676416⟩, 30, [], 30⟩

theorem line1544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1521683794 9663676416 :=
  path (face J) hinv route1544 (by decide +kernel)

/-- n = 1321114 (mod 8388608): B = 1521923410 (mod 9663676416), clock 30, endpoint 183043478 + 1162261467 z. -/
def route1545 : Chain :=
  ⟨⟨1521923410, 9663676416⟩, 30, [], 30⟩

theorem line1545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1521923410 9663676416 :=
  path (face J) hinv route1545 (by decide +kernel)

/-- n = 1321193 (mod 8388608): B = 1522014418 (mod 9663676416), clock 30, endpoint 20339381 + 129140163 z. -/
def route1546 : Chain :=
  ⟨⟨1522014418, 9663676416⟩, 30, [], 30⟩

theorem line1546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1522014418 9663676416 :=
  path (face J) hinv route1546 (by decide +kernel)

/-- n = 1321358 (mod 8388608): B = 1522204498 (mod 9663676416), clock 30, endpoint 61025762 + 387420489 z. -/
def route1547 : Chain :=
  ⟨⟨1522204498, 9663676416⟩, 30, [], 30⟩

theorem line1547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1522204498 9663676416 :=
  path (face J) hinv route1547 (by decide +kernel)

/-- n = 1321502 (mod 8388608): B = 1522370386 (mod 9663676416), clock 30, endpoint 61032413 + 387420489 z. -/
def route1548 : Chain :=
  ⟨⟨1522370386, 9663676416⟩, 30, [], 30⟩

theorem line1548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1522370386 9663676416 :=
  path (face J) hinv route1548 (by decide +kernel)

/-- n = 1321841 (mod 8388608): B = 1522760914 (mod 9663676416), clock 30, endpoint 183144206 + 1162261467 z. -/
def route1549 : Chain :=
  ⟨⟨1522760914, 9663676416⟩, 30, [], 30⟩

theorem line1549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1522760914 9663676416 :=
  path (face J) hinv route1549 (by decide +kernel)

/-- n = 1321939 (mod 8388608): B = 1522873810 (mod 9663676416), clock 30, endpoint 183157787 + 1162261467 z. -/
def route1550 : Chain :=
  ⟨⟨1522873810, 9663676416⟩, 30, [], 30⟩

theorem line1550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1522873810 9663676416 :=
  path (face J) hinv route1550 (by decide +kernel)

/-- n = 1321967 (mod 8388608): B = 1522906066 (mod 9663676416), clock 30, endpoint 20351297 + 129140163 z. -/
def route1551 : Chain :=
  ⟨⟨1522906066, 9663676416⟩, 30, [], 30⟩

theorem line1551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1522906066 9663676416 :=
  path (face J) hinv route1551 (by decide +kernel)

/-- n = 1322194 (mod 8388608): B = 1523167570 (mod 9663676416), clock 30, endpoint 61064372 + 387420489 z. -/
def route1552 : Chain :=
  ⟨⟨1523167570, 9663676416⟩, 30, [], 30⟩

theorem line1552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1523167570 9663676416 :=
  path (face J) hinv route1552 (by decide +kernel)

/-- n = 1322563 (mod 8388608): B = 1523592658 (mod 9663676416), clock 30, endpoint 183244241 + 1162261467 z. -/
def route1553 : Chain :=
  ⟨⟨1523592658, 9663676416⟩, 30, [], 30⟩

theorem line1553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1523592658 9663676416 :=
  path (face J) hinv route1553 (by decide +kernel)

/-- n = 1323029 (mod 8388608): B = 1524129490 (mod 9663676416), clock 30, endpoint 61102937 + 387420489 z. -/
def route1554 : Chain :=
  ⟨⟨1524129490, 9663676416⟩, 30, [], 30⟩

theorem line1554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1524129490 9663676416 :=
  path (face J) hinv route1554 (by decide +kernel)

/-- n = 1323334 (mod 8388608): B = 1524480850 (mod 9663676416), clock 30, endpoint 61117022 + 387420489 z. -/
def route1555 : Chain :=
  ⟨⟨1524480850, 9663676416⟩, 30, [], 30⟩

theorem line1555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1524480850 9663676416 :=
  path (face J) hinv route1555 (by decide +kernel)

/-- n = 1324098 (mod 8388608): B = 1525360978 (mod 9663676416), clock 30, endpoint 183456920 + 1162261467 z. -/
def route1556 : Chain :=
  ⟨⟨1525360978, 9663676416⟩, 30, [], 30⟩

theorem line1556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1525360978 9663676416 :=
  path (face J) hinv route1556 (by decide +kernel)

/-- n = 1324271 (mod 8388608): B = 1525560274 (mod 9663676416), clock 30, endpoint 20386766 + 129140163 z. -/
def route1557 : Chain :=
  ⟨⟨1525560274, 9663676416⟩, 30, [], 30⟩

theorem line1557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1525560274 9663676416 :=
  path (face J) hinv route1557 (by decide +kernel)

/-- n = 1324340 (mod 8388608): B = 1525639762 (mod 9663676416), clock 30, endpoint 20387828 + 129140163 z. -/
def route1558 : Chain :=
  ⟨⟨1525639762, 9663676416⟩, 30, [], 30⟩

theorem line1558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1525639762 9663676416 :=
  path (face J) hinv route1558 (by decide +kernel)

/-- n = 1324490 (mod 8388608): B = 1525812562 (mod 9663676416), clock 30, endpoint 4954803230 + 31381059609 z. -/
def route1559 : Chain :=
  ⟨⟨1525812562, 9663676416⟩, 30, [], 30⟩

theorem line1559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1525812562 9663676416 :=
  path (face J) hinv route1559 (by decide +kernel)

/-- n = 1325094 (mod 8388608): B = 1526508370 (mod 9663676416), clock 30, endpoint 183594917 + 1162261467 z. -/
def route1560 : Chain :=
  ⟨⟨1526508370, 9663676416⟩, 30, [], 30⟩

theorem line1560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1526508370 9663676416 :=
  path (face J) hinv route1560 (by decide +kernel)

/-- n = 1325523 (mod 8388608): B = 1527002578 (mod 9663676416), clock 30, endpoint 61218119 + 387420489 z. -/
def route1561 : Chain :=
  ⟨⟨1527002578, 9663676416⟩, 30, [], 30⟩

theorem line1561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1527002578 9663676416 :=
  path (face J) hinv route1561 (by decide +kernel)

/-- n = 1325592 (mod 8388608): B = 1527082066 (mod 9663676416), clock 30, endpoint 550991747 + 3486784401 z. -/
def route1562 : Chain :=
  ⟨⟨1527082066, 9663676416⟩, 30, [], 30⟩

theorem line1562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1527082066 9663676416 :=
  path (face J) hinv route1562 (by decide +kernel)

/-- n = 1325743 (mod 8388608): B = 1527256018 (mod 9663676416), clock 30, endpoint 20409428 + 129140163 z. -/
def route1563 : Chain :=
  ⟨⟨1527256018, 9663676416⟩, 30, [], 30⟩

theorem line1563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1527256018 9663676416 :=
  path (face J) hinv route1563 (by decide +kernel)

/-- n = 1325934 (mod 8388608): B = 1527476050 (mod 9663676416), clock 30, endpoint 551133902 + 3486784401 z. -/
def route1564 : Chain :=
  ⟨⟨1527476050, 9663676416⟩, 30, [], 30⟩

theorem line1564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1527476050 9663676416 :=
  path (face J) hinv route1564 (by decide +kernel)

/-- n = 1326328 (mod 8388608): B = 1527929938 (mod 9663676416), clock 30, endpoint 61255298 + 387420489 z. -/
def route1565 : Chain :=
  ⟨⟨1527929938, 9663676416⟩, 30, [], 30⟩

theorem line1565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1527929938 9663676416 :=
  path (face J) hinv route1565 (by decide +kernel)

/-- n = 1326390 (mod 8388608): B = 1528001362 (mod 9663676416), clock 30, endpoint 551323442 + 3486784401 z. -/
def route1566 : Chain :=
  ⟨⟨1528001362, 9663676416⟩, 30, [], 30⟩

theorem line1566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1528001362 9663676416 :=
  path (face J) hinv route1566 (by decide +kernel)

/-- n = 1326453 (mod 8388608): B = 1528073938 (mod 9663676416), clock 30, endpoint 2268929 + 14348907 z. -/
def route1567 : Chain :=
  ⟨⟨1528073938, 9663676416⟩, 30, [], 30⟩

theorem line1567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1528073938 9663676416 :=
  path (face J) hinv route1567 (by decide +kernel)

/-- n = 1326661 (mod 8388608): B = 1528313554 (mod 9663676416), clock 30, endpoint 6807854 + 43046721 z. -/
def route1568 : Chain :=
  ⟨⟨1528313554, 9663676416⟩, 30, [], 30⟩

theorem line1568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1528313554 9663676416 :=
  path (face J) hinv route1568 (by decide +kernel)

/-- n = 1326846 (mod 8388608): B = 1528526674 (mod 9663676416), clock 30, endpoint 551512982 + 3486784401 z. -/
def route1569 : Chain :=
  ⟨⟨1528526674, 9663676416⟩, 30, [], 30⟩

theorem line1569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1528526674 9663676416 :=
  path (face J) hinv route1569 (by decide +kernel)

/-- n = 1327183 (mod 8388608): B = 1528914898 (mod 9663676416), clock 30, endpoint 551653058 + 3486784401 z. -/
def route1570 : Chain :=
  ⟨⟨1528914898, 9663676416⟩, 30, [], 30⟩

theorem line1570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1528914898 9663676416 :=
  path (face J) hinv route1570 (by decide +kernel)

/-- n = 1327454 (mod 8388608): B = 1529227090 (mod 9663676416), clock 30, endpoint 551765702 + 3486784401 z. -/
def route1571 : Chain :=
  ⟨⟨1529227090, 9663676416⟩, 30, [], 30⟩

theorem line1571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1529227090 9663676416 :=
  path (face J) hinv route1571 (by decide +kernel)

/-- n = 1327651 (mod 8388608): B = 1529454034 (mod 9663676416), clock 30, endpoint 61316399 + 387420489 z. -/
def route1572 : Chain :=
  ⟨⟨1529454034, 9663676416⟩, 30, [], 30⟩

theorem line1572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1529454034 9663676416 :=
  path (face J) hinv route1572 (by decide +kernel)

/-- n = 1327729 (mod 8388608): B = 1529543890 (mod 9663676416), clock 30, endpoint 183960002 + 1162261467 z. -/
def route1573 : Chain :=
  ⟨⟨1529543890, 9663676416⟩, 30, [], 30⟩

theorem line1573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1529543890 9663676416 :=
  path (face J) hinv route1573 (by decide +kernel)

/-- n = 1328045 (mod 8388608): B = 1529907922 (mod 9663676416), clock 30, endpoint 61334597 + 387420489 z. -/
def route1574 : Chain :=
  ⟨⟨1529907922, 9663676416⟩, 30, [], 30⟩

theorem line1574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1529907922 9663676416 :=
  path (face J) hinv route1574 (by decide +kernel)

/-- n = 1328254 (mod 8388608): B = 1530148690 (mod 9663676416), clock 30, endpoint 20448083 + 129140163 z. -/
def route1575 : Chain :=
  ⟨⟨1530148690, 9663676416⟩, 30, [], 30⟩

theorem line1575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1530148690 9663676416 :=
  path (face J) hinv route1575 (by decide +kernel)

/-- n = 1328875 (mod 8388608): B = 1530864082 (mod 9663676416), clock 30, endpoint 61372928 + 387420489 z. -/
def route1576 : Chain :=
  ⟨⟨1530864082, 9663676416⟩, 30, [], 30⟩

theorem line1576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1530864082 9663676416 :=
  path (face J) hinv route1576 (by decide +kernel)

/-- n = 1328905 (mod 8388608): B = 1530898642 (mod 9663676416), clock 30, endpoint 61374314 + 387420489 z. -/
def route1577 : Chain :=
  ⟨⟨1530898642, 9663676416⟩, 30, [], 30⟩

theorem line1577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1530898642 9663676416 :=
  path (face J) hinv route1577 (by decide +kernel)

/-- n = 1329179 (mod 8388608): B = 1531214290 (mod 9663676416), clock 30, endpoint 61386968 + 387420489 z. -/
def route1578 : Chain :=
  ⟨⟨1531214290, 9663676416⟩, 30, [], 30⟩

theorem line1578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1531214290 9663676416 :=
  path (face J) hinv route1578 (by decide +kernel)

/-- n = 1329369 (mod 8388608): B = 1531433170 (mod 9663676416), clock 30, endpoint 61395743 + 387420489 z. -/
def route1579 : Chain :=
  ⟨⟨1531433170, 9663676416⟩, 30, [], 30⟩

theorem line1579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1531433170 9663676416 :=
  path (face J) hinv route1579 (by decide +kernel)

/-- n = 1329407 (mod 8388608): B = 1531476946 (mod 9663676416), clock 30, endpoint 61397498 + 387420489 z. -/
def route1580 : Chain :=
  ⟨⟨1531476946, 9663676416⟩, 30, [], 30⟩

theorem line1580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1531476946 9663676416 :=
  path (face J) hinv route1580 (by decide +kernel)

/-- n = 1329624 (mod 8388608): B = 1531726930 (mod 9663676416), clock 30, endpoint 184222559 + 1162261467 z. -/
def route1581 : Chain :=
  ⟨⟨1531726930, 9663676416⟩, 30, [], 30⟩

theorem line1581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1531726930 9663676416 :=
  path (face J) hinv route1581 (by decide +kernel)

/-- n = 1329671 (mod 8388608): B = 1531781074 (mod 9663676416), clock 30, endpoint 552687212 + 3486784401 z. -/
def route1582 : Chain :=
  ⟨⟨1531781074, 9663676416⟩, 30, [], 30⟩

theorem line1582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1531781074 9663676416 :=
  path (face J) hinv route1582 (by decide +kernel)

/-- n = 1329817 (mod 8388608): B = 1531949266 (mod 9663676416), clock 30, endpoint 61416434 + 387420489 z. -/
def route1583 : Chain :=
  ⟨⟨1531949266, 9663676416⟩, 30, [], 30⟩

theorem line1583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1531949266 9663676416 :=
  path (face J) hinv route1583 (by decide +kernel)

/-- n = 1329933 (mod 8388608): B = 1532082898 (mod 9663676416), clock 30, endpoint 20473931 + 129140163 z. -/
def route1584 : Chain :=
  ⟨⟨1532082898, 9663676416⟩, 30, [], 30⟩

theorem line1584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1532082898 9663676416 :=
  path (face J) hinv route1584 (by decide +kernel)

/-- n = 1330091 (mod 8388608): B = 1532264914 (mod 9663676416), clock 30, endpoint 61429088 + 387420489 z. -/
def route1585 : Chain :=
  ⟨⟨1532264914, 9663676416⟩, 30, [], 30⟩

theorem line1585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1532264914 9663676416 :=
  path (face J) hinv route1585 (by decide +kernel)

/-- n = 1330232 (mod 8388608): B = 1532427346 (mod 9663676416), clock 30, endpoint 184306799 + 1162261467 z. -/
def route1586 : Chain :=
  ⟨⟨1532427346, 9663676416⟩, 30, [], 30⟩

theorem line1586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1532427346 9663676416 :=
  path (face J) hinv route1586 (by decide +kernel)

/-- n = 1330418 (mod 8388608): B = 1532641618 (mod 9663676416), clock 30, endpoint 552997712 + 3486784401 z. -/
def route1587 : Chain :=
  ⟨⟨1532641618, 9663676416⟩, 30, [], 30⟩

theorem line1587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1532641618 9663676416 :=
  path (face J) hinv route1587 (by decide +kernel)

/-- n = 1330471 (mod 8388608): B = 1532702674 (mod 9663676416), clock 30, endpoint 61446638 + 387420489 z. -/
def route1588 : Chain :=
  ⟨⟨1532702674, 9663676416⟩, 30, [], 30⟩

theorem line1588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1532702674 9663676416 :=
  path (face J) hinv route1588 (by decide +kernel)

/-- n = 1330523 (mod 8388608): B = 1532762578 (mod 9663676416), clock 30, endpoint 6827672 + 43046721 z. -/
def route1589 : Chain :=
  ⟨⟨1532762578, 9663676416⟩, 30, [], 30⟩

theorem line1589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1532762578 9663676416 :=
  path (face J) hinv route1589 (by decide +kernel)

/-- n = 1330574 (mod 8388608): B = 1532821330 (mod 9663676416), clock 30, endpoint 184354184 + 1162261467 z. -/
def route1590 : Chain :=
  ⟨⟨1532821330, 9663676416⟩, 30, [], 30⟩

theorem line1590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1532821330 9663676416 :=
  path (face J) hinv route1590 (by decide +kernel)

/-- n = 1330616 (mod 8388608): B = 1532869714 (mod 9663676416), clock 30, endpoint 553080008 + 3486784401 z. -/
def route1591 : Chain :=
  ⟨⟨1532869714, 9663676416⟩, 30, [], 30⟩

theorem line1591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1532869714 9663676416 :=
  path (face J) hinv route1591 (by decide +kernel)

/-- n = 1331747 (mod 8388608): B = 1534172626 (mod 9663676416), clock 30, endpoint 184516706 + 1162261467 z. -/
def route1592 : Chain :=
  ⟨⟨1534172626, 9663676416⟩, 30, [], 30⟩

theorem line1592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1534172626 9663676416 :=
  path (face J) hinv route1592 (by decide +kernel)

/-- n = 1331953 (mod 8388608): B = 1534409938 (mod 9663676416), clock 30, endpoint 61515083 + 387420489 z. -/
def route1593 : Chain :=
  ⟨⟨1534409938, 9663676416⟩, 30, [], 30⟩

theorem line1593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1534409938 9663676416 :=
  path (face J) hinv route1593 (by decide +kernel)

/-- n = 1331971 (mod 8388608): B = 1534430674 (mod 9663676416), clock 30, endpoint 20505305 + 129140163 z. -/
def route1594 : Chain :=
  ⟨⟨1534430674, 9663676416⟩, 30, [], 30⟩

theorem line1594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1534430674 9663676416 :=
  path (face J) hinv route1594 (by decide +kernel)

/-- n = 1332611 (mod 8388608): B = 1535167954 (mod 9663676416), clock 30, endpoint 184636415 + 1162261467 z. -/
def route1595 : Chain :=
  ⟨⟨1535167954, 9663676416⟩, 30, [], 30⟩

theorem line1595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1535167954 9663676416 :=
  path (face J) hinv route1595 (by decide +kernel)

/-- n = 1332693 (mod 8388608): B = 1535262418 (mod 9663676416), clock 30, endpoint 20516420 + 129140163 z. -/
def route1596 : Chain :=
  ⟨⟨1535262418, 9663676416⟩, 30, [], 30⟩

theorem line1596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1535262418 9663676416 :=
  path (face J) hinv route1596 (by decide +kernel)

/-- n = 1332824 (mod 8388608): B = 1535413330 (mod 9663676416), clock 30, endpoint 1661993336 + 10460353203 z. -/
def route1597 : Chain :=
  ⟨⟨1535413330, 9663676416⟩, 30, [], 30⟩

theorem line1597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1535413330 9663676416 :=
  path (face J) hinv route1597 (by decide +kernel)

/-- n = 1332869 (mod 8388608): B = 1535465170 (mod 9663676416), clock 30, endpoint 184672163 + 1162261467 z. -/
def route1598 : Chain :=
  ⟨⟨1535465170, 9663676416⟩, 30, [], 30⟩

theorem line1598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1535465170 9663676416 :=
  path (face J) hinv route1598 (by decide +kernel)

/-- n = 1333361 (mod 8388608): B = 1536031954 (mod 9663676416), clock 30, endpoint 184740329 + 1162261467 z. -/
def route1599 : Chain :=
  ⟨⟨1536031954, 9663676416⟩, 30, [], 30⟩

theorem line1599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1536031954 9663676416 :=
  path (face J) hinv route1599 (by decide +kernel)

/-- n = 1333703 (mod 8388608): B = 1536425938 (mod 9663676416), clock 30, endpoint 184787714 + 1162261467 z. -/
def route1600 : Chain :=
  ⟨⟨1536425938, 9663676416⟩, 30, [], 30⟩

theorem line1600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1536425938 9663676416 :=
  path (face J) hinv route1600 (by decide +kernel)

/-- n = 1334037 (mod 8388608): B = 1536810706 (mod 9663676416), clock 30, endpoint 20537111 + 129140163 z. -/
def route1601 : Chain :=
  ⟨⟨1536810706, 9663676416⟩, 30, [], 30⟩

theorem line1601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1536810706 9663676416 :=
  path (face J) hinv route1601 (by decide +kernel)

/-- n = 1335358 (mod 8388608): B = 1538332498 (mod 9663676416), clock 30, endpoint 61672340 + 387420489 z. -/
def route1602 : Chain :=
  ⟨⟨1538332498, 9663676416⟩, 30, [], 30⟩

theorem line1602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1538332498 9663676416 :=
  path (face J) hinv route1602 (by decide +kernel)

/-- n = 1335396 (mod 8388608): B = 1538376274 (mod 9663676416), clock 30, endpoint 61674095 + 387420489 z. -/
def route1603 : Chain :=
  ⟨⟨1538376274, 9663676416⟩, 30, [], 30⟩

theorem line1603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1538376274 9663676416 :=
  path (face J) hinv route1603 (by decide +kernel)

/-- n = 1335731 (mod 8388608): B = 1538762194 (mod 9663676416), clock 30, endpoint 555206096 + 3486784401 z. -/
def route1604 : Chain :=
  ⟨⟨1538762194, 9663676416⟩, 30, [], 30⟩

theorem line1604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1538762194 9663676416 :=
  path (face J) hinv route1604 (by decide +kernel)

/-- n = 1336341 (mod 8388608): B = 1539464914 (mod 9663676416), clock 30, endpoint 20572580 + 129140163 z. -/
def route1605 : Chain :=
  ⟨⟨1539464914, 9663676416⟩, 30, [], 30⟩

theorem line1605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1539464914 9663676416 :=
  path (face J) hinv route1605 (by decide +kernel)

/-- n = 1336922 (mod 8388608): B = 1540134226 (mod 9663676416), clock 30, endpoint 555701141 + 3486784401 z. -/
def route1606 : Chain :=
  ⟨⟨1540134226, 9663676416⟩, 30, [], 30⟩

theorem line1606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1540134226 9663676416 :=
  path (face J) hinv route1606 (by decide +kernel)

/-- n = 1337158 (mod 8388608): B = 1540406098 (mod 9663676416), clock 30, endpoint 61755473 + 387420489 z. -/
def route1607 : Chain :=
  ⟨⟨1540406098, 9663676416⟩, 30, [], 30⟩

theorem line1607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1540406098 9663676416 :=
  path (face J) hinv route1607 (by decide +kernel)

/-- n = 1337232 (mod 8388608): B = 1540491346 (mod 9663676416), clock 30, endpoint 185276666 + 1162261467 z. -/
def route1608 : Chain :=
  ⟨⟨1540491346, 9663676416⟩, 30, [], 30⟩

theorem line1608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1540491346 9663676416 :=
  path (face J) hinv route1608 (by decide +kernel)

/-- n = 1337326 (mod 8388608): B = 1540599634 (mod 9663676416), clock 30, endpoint 185289689 + 1162261467 z. -/
def route1609 : Chain :=
  ⟨⟨1540599634, 9663676416⟩, 30, [], 30⟩

theorem line1609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1540599634 9663676416 :=
  path (face J) hinv route1609 (by decide +kernel)

/-- n = 1337460 (mod 8388608): B = 1540754002 (mod 9663676416), clock 30, endpoint 185308256 + 1162261467 z. -/
def route1610 : Chain :=
  ⟨⟨1540754002, 9663676416⟩, 30, [], 30⟩

theorem line1610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1540754002 9663676416 :=
  path (face J) hinv route1610 (by decide +kernel)

/-- n = 1337790 (mod 8388608): B = 1541134162 (mod 9663676416), clock 30, endpoint 61784660 + 387420489 z. -/
def route1611 : Chain :=
  ⟨⟨1541134162, 9663676416⟩, 30, [], 30⟩

theorem line1611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1541134162 9663676416 :=
  path (face J) hinv route1611 (by decide +kernel)

/-- n = 1337810 (mod 8388608): B = 1541157202 (mod 9663676416), clock 30, endpoint 1668210734 + 10460353203 z. -/
def route1612 : Chain :=
  ⟨⟨1541157202, 9663676416⟩, 30, [], 30⟩

theorem line1612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1541157202 9663676416 :=
  path (face J) hinv route1612 (by decide +kernel)

/-- n = 1337863 (mod 8388608): B = 1541218258 (mod 9663676416), clock 30, endpoint 185364092 + 1162261467 z. -/
def route1613 : Chain :=
  ⟨⟨1541218258, 9663676416⟩, 30, [], 30⟩

theorem line1613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1541218258 9663676416 :=
  path (face J) hinv route1613 (by decide +kernel)

/-- n = 1338482 (mod 8388608): B = 1541931346 (mod 9663676416), clock 30, endpoint 61816619 + 387420489 z. -/
def route1614 : Chain :=
  ⟨⟨1541931346, 9663676416⟩, 30, [], 30⟩

theorem line1614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1541931346 9663676416 :=
  path (face J) hinv route1614 (by decide +kernel)

/-- n = 1338623 (mod 8388608): B = 1542093778 (mod 9663676416), clock 30, endpoint 185469392 + 1162261467 z. -/
def route1615 : Chain :=
  ⟨⟨1542093778, 9663676416⟩, 30, [], 30⟩

theorem line1615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1542093778 9663676416 :=
  path (face J) hinv route1615 (by decide +kernel)

/-- n = 1338735 (mod 8388608): B = 1542222802 (mod 9663676416), clock 30, endpoint 20609435 + 129140163 z. -/
def route1616 : Chain :=
  ⟨⟨1542222802, 9663676416⟩, 30, [], 30⟩

theorem line1616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1542222802 9663676416 :=
  path (face J) hinv route1616 (by decide +kernel)

/-- n = 1338963 (mod 8388608): B = 1542485458 (mod 9663676416), clock 30, endpoint 20612945 + 129140163 z. -/
def route1617 : Chain :=
  ⟨⟨1542485458, 9663676416⟩, 30, [], 30⟩

theorem line1617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1542485458 9663676416 :=
  path (face J) hinv route1617 (by decide +kernel)

/-- n = 1339128 (mod 8388608): B = 1542675538 (mod 9663676416), clock 30, endpoint 61846454 + 387420489 z. -/
def route1618 : Chain :=
  ⟨⟨1542675538, 9663676416⟩, 30, [], 30⟩

theorem line1618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1542675538 9663676416 :=
  path (face J) hinv route1618 (by decide +kernel)

/-- n = 1339487 (mod 8388608): B = 1543089106 (mod 9663676416), clock 30, endpoint 185589101 + 1162261467 z. -/
def route1619 : Chain :=
  ⟨⟨1543089106, 9663676416⟩, 30, [], 30⟩

theorem line1619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1543089106 9663676416 :=
  path (face J) hinv route1619 (by decide +kernel)

/-- n = 1339492 (mod 8388608): B = 1543094866 (mod 9663676416), clock 30, endpoint 185589794 + 1162261467 z. -/
def route1620 : Chain :=
  ⟨⟨1543094866, 9663676416⟩, 30, [], 30⟩

theorem line1620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1543094866 9663676416 :=
  path (face J) hinv route1620 (by decide +kernel)

/-- n = 1339533 (mod 8388608): B = 1543142098 (mod 9663676416), clock 30, endpoint 20621720 + 129140163 z. -/
def route1621 : Chain :=
  ⟨⟨1543142098, 9663676416⟩, 30, [], 30⟩

theorem line1621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1543142098 9663676416 :=
  path (face J) hinv route1621 (by decide +kernel)

/-- n = 1339736 (mod 8388608): B = 1543375954 (mod 9663676416), clock 30, endpoint 61874534 + 387420489 z. -/
def route1622 : Chain :=
  ⟨⟨1543375954, 9663676416⟩, 30, [], 30⟩

theorem line1622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1543375954 9663676416 :=
  path (face J) hinv route1622 (by decide +kernel)

/-- n = 1339816 (mod 8388608): B = 1543468114 (mod 9663676416), clock 30, endpoint 185634686 + 1162261467 z. -/
def route1623 : Chain :=
  ⟨⟨1543468114, 9663676416⟩, 30, [], 30⟩

theorem line1623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1543468114 9663676416 :=
  path (face J) hinv route1623 (by decide +kernel)

/-- n = 1339887 (mod 8388608): B = 1543549906 (mod 9663676416), clock 30, endpoint 61881509 + 387420489 z. -/
def route1624 : Chain :=
  ⟨⟨1543549906, 9663676416⟩, 30, [], 30⟩

theorem line1624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1543549906 9663676416 :=
  path (face J) hinv route1624 (by decide +kernel)

/-- n = 1340019 (mod 8388608): B = 1543701970 (mod 9663676416), clock 30, endpoint 185662811 + 1162261467 z. -/
def route1625 : Chain :=
  ⟨⟨1543701970, 9663676416⟩, 30, [], 30⟩

theorem line1625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1543701970 9663676416 :=
  path (face J) hinv route1625 (by decide +kernel)

/-- n = 1340217 (mod 8388608): B = 1543930066 (mod 9663676416), clock 30, endpoint 20632250 + 129140163 z. -/
def route1626 : Chain :=
  ⟨⟨1543930066, 9663676416⟩, 30, [], 30⟩

theorem line1626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1543930066 9663676416 :=
  path (face J) hinv route1626 (by decide +kernel)

/-- n = 1340293 (mod 8388608): B = 1544017618 (mod 9663676416), clock 30, endpoint 20633420 + 129140163 z. -/
def route1627 : Chain :=
  ⟨⟨1544017618, 9663676416⟩, 30, [], 30⟩

theorem line1627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1544017618 9663676416 :=
  path (face J) hinv route1627 (by decide +kernel)

/-- n = 1340295 (mod 8388608): B = 1544019922 (mod 9663676416), clock 30, endpoint 185701052 + 1162261467 z. -/
def route1628 : Chain :=
  ⟨⟨1544019922, 9663676416⟩, 30, [], 30⟩

theorem line1628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1544019922 9663676416 :=
  path (face J) hinv route1628 (by decide +kernel)

/-- n = 1341198 (mod 8388608): B = 1545060178 (mod 9663676416), clock 30, endpoint 20647352 + 129140163 z. -/
def route1629 : Chain :=
  ⟨⟨1545060178, 9663676416⟩, 30, [], 30⟩

theorem line1629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1545060178 9663676416 :=
  path (face J) hinv route1629 (by decide +kernel)

/-- n = 1341203 (mod 8388608): B = 1545065938 (mod 9663676416), clock 30, endpoint 61942286 + 387420489 z. -/
def route1630 : Chain :=
  ⟨⟨1545065938, 9663676416⟩, 30, [], 30⟩

theorem line1630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1545065938 9663676416 :=
  path (face J) hinv route1630 (by decide +kernel)

/-- n = 1341416 (mod 8388608): B = 1545311314 (mod 9663676416), clock 30, endpoint 61952123 + 387420489 z. -/
def route1631 : Chain :=
  ⟨⟨1545311314, 9663676416⟩, 30, [], 30⟩

theorem line1631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1545311314 9663676416 :=
  path (face J) hinv route1631 (by decide +kernel)

/-- n = 1341880 (mod 8388608): B = 1545845842 (mod 9663676416), clock 30, endpoint 557761970 + 3486784401 z. -/
def route1632 : Chain :=
  ⟨⟨1545845842, 9663676416⟩, 30, [], 30⟩

theorem line1632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1545845842 9663676416 :=
  path (face J) hinv route1632 (by decide +kernel)

/-- n = 1342221 (mod 8388608): B = 1546238674 (mod 9663676416), clock 30, endpoint 61989302 + 387420489 z. -/
def route1633 : Chain :=
  ⟨⟨1546238674, 9663676416⟩, 30, [], 30⟩

theorem line1633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1546238674 9663676416 :=
  path (face J) hinv route1633 (by decide +kernel)

/-- n = 1342376 (mod 8388608): B = 1546417234 (mod 9663676416), clock 30, endpoint 20665487 + 129140163 z. -/
def route1634 : Chain :=
  ⟨⟨1546417234, 9663676416⟩, 30, [], 30⟩

theorem line1634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1546417234 9663676416 :=
  path (face J) hinv route1634 (by decide +kernel)

/-- n = 1342718 (mod 8388608): B = 1546811218 (mod 9663676416), clock 30, endpoint 20670752 + 129140163 z. -/
def route1635 : Chain :=
  ⟨⟨1546811218, 9663676416⟩, 30, [], 30⟩

theorem line1635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1546811218 9663676416 :=
  path (face J) hinv route1635 (by decide +kernel)

/-- n = 1342799 (mod 8388608): B = 1546904530 (mod 9663676416), clock 30, endpoint 62015996 + 387420489 z. -/
def route1636 : Chain :=
  ⟨⟨1546904530, 9663676416⟩, 30, [], 30⟩

theorem line1636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1546904530 9663676416 :=
  path (face J) hinv route1636 (by decide +kernel)

/-- n = 1343286 (mod 8388608): B = 1547465554 (mod 9663676416), clock 30, endpoint 558346385 + 3486784401 z. -/
def route1637 : Chain :=
  ⟨⟨1547465554, 9663676416⟩, 30, [], 30⟩

theorem line1637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1547465554 9663676416 :=
  path (face J) hinv route1637 (by decide +kernel)

/-- n = 1343870 (mod 8388608): B = 1548138322 (mod 9663676416), clock 30, endpoint 62065460 + 387420489 z. -/
def route1638 : Chain :=
  ⟨⟨1548138322, 9663676416⟩, 30, [], 30⟩

theorem line1638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1548138322 9663676416 :=
  path (face J) hinv route1638 (by decide +kernel)

/-- n = 1343937 (mod 8388608): B = 1548215506 (mod 9663676416), clock 30, endpoint 558616976 + 3486784401 z. -/
def route1639 : Chain :=
  ⟨⟨1548215506, 9663676416⟩, 30, [], 30⟩

theorem line1639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1548215506 9663676416 :=
  path (face J) hinv route1639 (by decide +kernel)

/-- n = 1344312 (mod 8388608): B = 1548647506 (mod 9663676416), clock 30, endpoint 558772850 + 3486784401 z. -/
def route1640 : Chain :=
  ⟨⟨1548647506, 9663676416⟩, 30, [], 30⟩

theorem line1640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1548647506 9663676416 :=
  path (face J) hinv route1640 (by decide +kernel)

/-- n = 1344518 (mod 8388608): B = 1548884818 (mod 9663676416), clock 30, endpoint 20698463 + 129140163 z. -/
def route1641 : Chain :=
  ⟨⟨1548884818, 9663676416⟩, 30, [], 30⟩

theorem line1641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1548884818 9663676416 :=
  path (face J) hinv route1641 (by decide +kernel)

/-- n = 1344965 (mod 8388608): B = 1549399762 (mod 9663676416), clock 30, endpoint 62116031 + 387420489 z. -/
def route1642 : Chain :=
  ⟨⟨1549399762, 9663676416⟩, 30, [], 30⟩

theorem line1642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1549399762 9663676416 :=
  path (face J) hinv route1642 (by decide +kernel)

/-- n = 1345125 (mod 8388608): B = 1549584082 (mod 9663676416), clock 30, endpoint 62123420 + 387420489 z. -/
def route1643 : Chain :=
  ⟨⟨1549584082, 9663676416⟩, 30, [], 30⟩

theorem line1643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1549584082 9663676416 :=
  path (face J) hinv route1643 (by decide +kernel)

/-- n = 1345418 (mod 8388608): B = 1549921618 (mod 9663676416), clock 30, endpoint 186410855 + 1162261467 z. -/
def route1644 : Chain :=
  ⟨⟨1549921618, 9663676416⟩, 30, [], 30⟩

theorem line1644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1549921618 9663676416 :=
  path (face J) hinv route1644 (by decide +kernel)

/-- n = 1345497 (mod 8388608): B = 1550012626 (mod 9663676416), clock 30, endpoint 62140601 + 387420489 z. -/
def route1645 : Chain :=
  ⟨⟨1550012626, 9663676416⟩, 30, [], 30⟩

theorem line1645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1550012626 9663676416 :=
  path (face J) hinv route1645 (by decide +kernel)

/-- n = 1345503 (mod 8388608): B = 1550019538 (mod 9663676416), clock 30, endpoint 559267895 + 3486784401 z. -/
def route1646 : Chain :=
  ⟨⟨1550019538, 9663676416⟩, 30, [], 30⟩

theorem line1646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1550019538 9663676416 :=
  path (face J) hinv route1646 (by decide +kernel)

/-- n = 1345743 (mod 8388608): B = 1550296018 (mod 9663676416), clock 30, endpoint 6905774 + 43046721 z. -/
def route1647 : Chain :=
  ⟨⟨1550296018, 9663676416⟩, 30, [], 30⟩

theorem line1647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1550296018 9663676416 :=
  path (face J) hinv route1647 (by decide +kernel)

/-- n = 1345874 (mod 8388608): B = 1550446930 (mod 9663676416), clock 30, endpoint 186474035 + 1162261467 z. -/
def route1648 : Chain :=
  ⟨⟨1550446930, 9663676416⟩, 30, [], 30⟩

theorem line1648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1550446930 9663676416 :=
  path (face J) hinv route1648 (by decide +kernel)

/-- n = 1345950 (mod 8388608): B = 1550534482 (mod 9663676416), clock 30, endpoint 186484565 + 1162261467 z. -/
def route1649 : Chain :=
  ⟨⟨1550534482, 9663676416⟩, 30, [], 30⟩

theorem line1649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1550534482 9663676416 :=
  path (face J) hinv route1649 (by decide +kernel)

/-- n = 1346520 (mod 8388608): B = 1551191122 (mod 9663676416), clock 30, endpoint 186563540 + 1162261467 z. -/
def route1650 : Chain :=
  ⟨⟨1551191122, 9663676416⟩, 30, [], 30⟩

theorem line1650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1551191122 9663676416 :=
  path (face J) hinv route1650 (by decide +kernel)

/-- n = 1346904 (mod 8388608): B = 1551633490 (mod 9663676416), clock 30, endpoint 559850231 + 3486784401 z. -/
def route1651 : Chain :=
  ⟨⟨1551633490, 9663676416⟩, 30, [], 30⟩

theorem line1651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1551633490 9663676416 :=
  path (face J) hinv route1651 (by decide +kernel)

/-- n = 1346949 (mod 8388608): B = 1551685330 (mod 9663676416), clock 30, endpoint 62207660 + 387420489 z. -/
def route1652 : Chain :=
  ⟨⟨1551685330, 9663676416⟩, 30, [], 30⟩

theorem line1652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1551685330 9663676416 :=
  path (face J) hinv route1652 (by decide +kernel)

/-- n = 1346991 (mod 8388608): B = 1551733714 (mod 9663676416), clock 30, endpoint 186628799 + 1162261467 z. -/
def route1653 : Chain :=
  ⟨⟨1551733714, 9663676416⟩, 30, [], 30⟩

theorem line1653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1551733714 9663676416 :=
  path (face J) hinv route1653 (by decide +kernel)

/-- n = 1347557 (mod 8388608): B = 1552385746 (mod 9663676416), clock 30, endpoint 62235740 + 387420489 z. -/
def route1654 : Chain :=
  ⟨⟨1552385746, 9663676416⟩, 30, [], 30⟩

theorem line1654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1552385746 9663676416 :=
  path (face J) hinv route1654 (by decide +kernel)

/-- n = 1347789 (mod 8388608): B = 1552653010 (mod 9663676416), clock 30, endpoint 186739364 + 1162261467 z. -/
def route1655 : Chain :=
  ⟨⟨1552653010, 9663676416⟩, 30, [], 30⟩

theorem line1655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1552653010 9663676416 :=
  path (face J) hinv route1655 (by decide +kernel)

/-- n = 1347815 (mod 8388608): B = 1552682962 (mod 9663676416), clock 30, endpoint 62247656 + 387420489 z. -/
def route1656 : Chain :=
  ⟨⟨1552682962, 9663676416⟩, 30, [], 30⟩

theorem line1656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1552682962 9663676416 :=
  path (face J) hinv route1656 (by decide +kernel)

/-- n = 1348195 (mod 8388608): B = 1553120722 (mod 9663676416), clock 30, endpoint 62265206 + 387420489 z. -/
def route1657 : Chain :=
  ⟨⟨1553120722, 9663676416⟩, 30, [], 30⟩

theorem line1657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1553120722 9663676416 :=
  path (face J) hinv route1657 (by decide +kernel)

/-- n = 1348526 (mod 8388608): B = 1553502034 (mod 9663676416), clock 30, endpoint 1681573277 + 10460353203 z. -/
def route1658 : Chain :=
  ⟨⟨1553502034, 9663676416⟩, 30, [], 30⟩

theorem line1658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1553502034 9663676416 :=
  path (face J) hinv route1658 (by decide +kernel)

/-- n = 1348606 (mod 8388608): B = 1553594194 (mod 9663676416), clock 30, endpoint 62284187 + 387420489 z. -/
def route1659 : Chain :=
  ⟨⟨1553594194, 9663676416⟩, 30, [], 30⟩

theorem line1659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1553594194 9663676416 :=
  path (face J) hinv route1659 (by decide +kernel)

/-- n = 1348800 (mod 8388608): B = 1553817682 (mod 9663676416), clock 30, endpoint 560638316 + 3486784401 z. -/
def route1660 : Chain :=
  ⟨⟨1553817682, 9663676416⟩, 30, [], 30⟩

theorem line1660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1553817682 9663676416 :=
  path (face J) hinv route1660 (by decide +kernel)

/-- n = 1349043 (mod 8388608): B = 1554097618 (mod 9663676416), clock 30, endpoint 186913109 + 1162261467 z. -/
def route1661 : Chain :=
  ⟨⟨1554097618, 9663676416⟩, 30, [], 30⟩

theorem line1661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1554097618 9663676416 :=
  path (face J) hinv route1661 (by decide +kernel)

/-- n = 1349061 (mod 8388608): B = 1554118354 (mod 9663676416), clock 30, endpoint 186915602 + 1162261467 z. -/
def route1662 : Chain :=
  ⟨⟨1554118354, 9663676416⟩, 30, [], 30⟩

theorem line1662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1554118354 9663676416 :=
  path (face J) hinv route1662 (by decide +kernel)

/-- n = 1349313 (mod 8388608): B = 1554408658 (mod 9663676416), clock 30, endpoint 62316839 + 387420489 z. -/
def route1663 : Chain :=
  ⟨⟨1554408658, 9663676416⟩, 30, [], 30⟩

theorem line1663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1554408658 9663676416 :=
  path (face J) hinv route1663 (by decide +kernel)

/-- n = 1349763 (mod 8388608): B = 1554927058 (mod 9663676416), clock 30, endpoint 187012865 + 1162261467 z. -/
def route1664 : Chain :=
  ⟨⟨1554927058, 9663676416⟩, 30, [], 30⟩

theorem line1664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1554927058 9663676416 :=
  path (face J) hinv route1664 (by decide +kernel)

/-- n = 1349779 (mod 8388608): B = 1554945490 (mod 9663676416), clock 30, endpoint 20779454 + 129140163 z. -/
def route1665 : Chain :=
  ⟨⟨1554945490, 9663676416⟩, 30, [], 30⟩

theorem line1665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1554945490 9663676416 :=
  path (face J) hinv route1665 (by decide +kernel)

/-- n = 1350410 (mod 8388608): B = 1555672402 (mod 9663676416), clock 30, endpoint 6929723 + 43046721 z. -/
def route1666 : Chain :=
  ⟨⟨1555672402, 9663676416⟩, 30, [], 30⟩

theorem line1666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1555672402 9663676416 :=
  path (face J) hinv route1666 (by decide +kernel)

/-- n = 1350886 (mod 8388608): B = 1556220754 (mod 9663676416), clock 30, endpoint 62389487 + 387420489 z. -/
def route1667 : Chain :=
  ⟨⟨1556220754, 9663676416⟩, 30, [], 30⟩

theorem line1667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1556220754 9663676416 :=
  path (face J) hinv route1667 (by decide +kernel)

/-- n = 1350895 (mod 8388608): B = 1556231122 (mod 9663676416), clock 30, endpoint 20796635 + 129140163 z. -/
def route1668 : Chain :=
  ⟨⟨1556231122, 9663676416⟩, 30, [], 30⟩

theorem line1668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1556231122 9663676416 :=
  path (face J) hinv route1668 (by decide +kernel)

/-- n = 1350955 (mod 8388608): B = 1556300242 (mod 9663676416), clock 30, endpoint 561534059 + 3486784401 z. -/
def route1669 : Chain :=
  ⟨⟨1556300242, 9663676416⟩, 30, [], 30⟩

theorem line1669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1556300242 9663676416 :=
  path (face J) hinv route1669 (by decide +kernel)

/-- n = 1351159 (mod 8388608): B = 1556535250 (mod 9663676416), clock 30, endpoint 62402096 + 387420489 z. -/
def route1670 : Chain :=
  ⟨⟨1556535250, 9663676416⟩, 30, [], 30⟩

theorem line1670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1556535250 9663676416 :=
  path (face J) hinv route1670 (by decide +kernel)

/-- n = 1351719 (mod 8388608): B = 1557180370 (mod 9663676416), clock 30, endpoint 1685554859 + 10460353203 z. -/
def route1671 : Chain :=
  ⟨⟨1557180370, 9663676416⟩, 30, [], 30⟩

theorem line1671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1557180370 9663676416 :=
  path (face J) hinv route1671 (by decide +kernel)

/-- n = 1352152 (mod 8388608): B = 1557679186 (mod 9663676416), clock 30, endpoint 187343867 + 1162261467 z. -/
def route1672 : Chain :=
  ⟨⟨1557679186, 9663676416⟩, 30, [], 30⟩

theorem line1672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1557679186 9663676416 :=
  path (face J) hinv route1672 (by decide +kernel)

/-- n = 1352299 (mod 8388608): B = 1557848530 (mod 9663676416), clock 30, endpoint 62454746 + 387420489 z. -/
def route1673 : Chain :=
  ⟨⟨1557848530, 9663676416⟩, 30, [], 30⟩

theorem line1673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1557848530 9663676416 :=
  path (face J) hinv route1673 (by decide +kernel)

/-- n = 1352376 (mod 8388608): B = 1557937234 (mod 9663676416), clock 30, endpoint 62458301 + 387420489 z. -/
def route1674 : Chain :=
  ⟨⟨1557937234, 9663676416⟩, 30, [], 30⟩

theorem line1674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1557937234 9663676416 :=
  path (face J) hinv route1674 (by decide +kernel)

/-- n = 1352469 (mod 8388608): B = 1558044370 (mod 9663676416), clock 30, endpoint 6940289 + 43046721 z. -/
def route1675 : Chain :=
  ⟨⟨1558044370, 9663676416⟩, 30, [], 30⟩

theorem line1675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1558044370 9663676416 :=
  path (face J) hinv route1675 (by decide +kernel)

/-- n = 1352532 (mod 8388608): B = 1558116946 (mod 9663676416), clock 30, endpoint 187396517 + 1162261467 z. -/
def route1676 : Chain :=
  ⟨⟨1558116946, 9663676416⟩, 30, [], 30⟩

theorem line1676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1558116946 9663676416 :=
  path (face J) hinv route1676 (by decide +kernel)

/-- n = 1352605 (mod 8388608): B = 1558201042 (mod 9663676416), clock 30, endpoint 20822960 + 129140163 z. -/
def route1677 : Chain :=
  ⟨⟨1558201042, 9663676416⟩, 30, [], 30⟩

theorem line1677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1558201042 9663676416 :=
  path (face J) hinv route1677 (by decide +kernel)

/-- n = 1353022 (mod 8388608): B = 1558681426 (mod 9663676416), clock 30, endpoint 62488136 + 387420489 z. -/
def route1678 : Chain :=
  ⟨⟨1558681426, 9663676416⟩, 30, [], 30⟩

theorem line1678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1558681426 9663676416 :=
  path (face J) hinv route1678 (by decide +kernel)

/-- n = 1353064 (mod 8388608): B = 1558729810 (mod 9663676416), clock 30, endpoint 187470227 + 1162261467 z. -/
def route1679 : Chain :=
  ⟨⟨1558729810, 9663676416⟩, 30, [], 30⟩

theorem line1679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1558729810 9663676416 :=
  path (face J) hinv route1679 (by decide +kernel)

/-- n = 1353272 (mod 8388608): B = 1558969426 (mod 9663676416), clock 30, endpoint 187499045 + 1162261467 z. -/
def route1680 : Chain :=
  ⟨⟨1558969426, 9663676416⟩, 30, [], 30⟩

theorem line1680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1558969426 9663676416 :=
  path (face J) hinv route1680 (by decide +kernel)

/-- n = 1353667 (mod 8388608): B = 1559424466 (mod 9663676416), clock 30, endpoint 62517926 + 387420489 z. -/
def route1681 : Chain :=
  ⟨⟨1559424466, 9663676416⟩, 30, [], 30⟩

theorem line1681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1559424466 9663676416 :=
  path (face J) hinv route1681 (by decide +kernel)

/-- n = 1353695 (mod 8388608): B = 1559456722 (mod 9663676416), clock 30, endpoint 187557653 + 1162261467 z. -/
def route1682 : Chain :=
  ⟨⟨1559456722, 9663676416⟩, 30, [], 30⟩

theorem line1682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1559456722 9663676416 :=
  path (face J) hinv route1682 (by decide +kernel)

/-- n = 1353744 (mod 8388608): B = 1559513170 (mod 9663676416), clock 30, endpoint 62521481 + 387420489 z. -/
def route1683 : Chain :=
  ⟨⟨1559513170, 9663676416⟩, 30, [], 30⟩

theorem line1683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1559513170 9663676416 :=
  path (face J) hinv route1683 (by decide +kernel)

/-- n = 1354694 (mod 8388608): B = 1560607570 (mod 9663676416), clock 30, endpoint 62565356 + 387420489 z. -/
def route1684 : Chain :=
  ⟨⟨1560607570, 9663676416⟩, 30, [], 30⟩

theorem line1684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1560607570 9663676416 :=
  path (face J) hinv route1684 (by decide +kernel)

/-- n = 1354846 (mod 8388608): B = 1560782674 (mod 9663676416), clock 30, endpoint 62572376 + 387420489 z. -/
def route1685 : Chain :=
  ⟨⟨1560782674, 9663676416⟩, 30, [], 30⟩

theorem line1685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1560782674 9663676416 :=
  path (face J) hinv route1685 (by decide +kernel)

/-- n = 1355181 (mod 8388608): B = 1561168594 (mod 9663676416), clock 30, endpoint 2318069 + 14348907 z. -/
def route1686 : Chain :=
  ⟨⟨1561168594, 9663676416⟩, 30, [], 30⟩

theorem line1686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1561168594 9663676416 :=
  path (face J) hinv route1686 (by decide +kernel)

/-- n = 1355443 (mod 8388608): B = 1561470418 (mod 9663676416), clock 30, endpoint 187799843 + 1162261467 z. -/
def route1687 : Chain :=
  ⟨⟨1561470418, 9663676416⟩, 30, [], 30⟩

theorem line1687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1561470418 9663676416 :=
  path (face J) hinv route1687 (by decide +kernel)

/-- n = 1355655 (mod 8388608): B = 1561714642 (mod 9663676416), clock 30, endpoint 187829219 + 1162261467 z. -/
def route1688 : Chain :=
  ⟨⟨1561714642, 9663676416⟩, 30, [], 30⟩

theorem line1688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1561714642 9663676416 :=
  path (face J) hinv route1688 (by decide +kernel)

/-- n = 1356232 (mod 8388608): B = 1562379346 (mod 9663676416), clock 30, endpoint 20878796 + 129140163 z. -/
def route1689 : Chain :=
  ⟨⟨1562379346, 9663676416⟩, 30, [], 30⟩

theorem line1689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1562379346 9663676416 :=
  path (face J) hinv route1689 (by decide +kernel)

/-- n = 1356786 (mod 8388608): B = 1563017554 (mod 9663676416), clock 30, endpoint 187985918 + 1162261467 z. -/
def route1690 : Chain :=
  ⟨⟨1563017554, 9663676416⟩, 30, [], 30⟩

theorem line1690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1563017554 9663676416 :=
  path (face J) hinv route1690 (by decide +kernel)

/-- n = 1356807 (mod 8388608): B = 1563041746 (mod 9663676416), clock 30, endpoint 62662943 + 387420489 z. -/
def route1691 : Chain :=
  ⟨⟨1563041746, 9663676416⟩, 30, [], 30⟩

theorem line1691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1563041746 9663676416 :=
  path (face J) hinv route1691 (by decide +kernel)

/-- n = 1357029 (mod 8388608): B = 1563297490 (mod 9663676416), clock 30, endpoint 188019587 + 1162261467 z. -/
def route1692 : Chain :=
  ⟨⟨1563297490, 9663676416⟩, 30, [], 30⟩

theorem line1692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1563297490 9663676416 :=
  path (face J) hinv route1692 (by decide +kernel)

/-- n = 1357075 (mod 8388608): B = 1563350482 (mod 9663676416), clock 30, endpoint 20891774 + 129140163 z. -/
def route1693 : Chain :=
  ⟨⟨1563350482, 9663676416⟩, 30, [], 30⟩

theorem line1693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1563350482 9663676416 :=
  path (face J) hinv route1693 (by decide +kernel)

/-- n = 1357351 (mod 8388608): B = 1563668434 (mod 9663676416), clock 30, endpoint 1692577802 + 10460353203 z. -/
def route1694 : Chain :=
  ⟨⟨1563668434, 9663676416⟩, 30, [], 30⟩

theorem line1694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1563668434 9663676416 :=
  path (face J) hinv route1694 (by decide +kernel)

/-- n = 1358168 (mod 8388608): B = 1564609618 (mod 9663676416), clock 30, endpoint 564532193 + 3486784401 z. -/
def route1695 : Chain :=
  ⟨⟨1564609618, 9663676416⟩, 30, [], 30⟩

theorem line1695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1564609618 9663676416 :=
  path (face J) hinv route1695 (by decide +kernel)

/-- n = 1358258 (mod 8388608): B = 1564713298 (mod 9663676416), clock 30, endpoint 188189867 + 1162261467 z. -/
def route1696 : Chain :=
  ⟨⟨1564713298, 9663676416⟩, 30, [], 30⟩

theorem line1696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1564713298 9663676416 :=
  path (face J) hinv route1696 (by decide +kernel)

/-- n = 1358269 (mod 8388608): B = 1564725970 (mod 9663676416), clock 30, endpoint 6970052 + 43046721 z. -/
def route1697 : Chain :=
  ⟨⟨1564725970, 9663676416⟩, 30, [], 30⟩

theorem line1697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1564725970 9663676416 :=
  path (face J) hinv route1697 (by decide +kernel)

/-- n = 1358424 (mod 8388608): B = 1564904530 (mod 9663676416), clock 30, endpoint 564638600 + 3486784401 z. -/
def route1698 : Chain :=
  ⟨⟨1564904530, 9663676416⟩, 30, [], 30⟩

theorem line1698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1564904530 9663676416 :=
  path (face J) hinv route1698 (by decide +kernel)

/-- n = 1358773 (mod 8388608): B = 1565306578 (mod 9663676416), clock 30, endpoint 62753741 + 387420489 z. -/
def route1699 : Chain :=
  ⟨⟨1565306578, 9663676416⟩, 30, [], 30⟩

theorem line1699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1565306578 9663676416 :=
  path (face J) hinv route1699 (by decide +kernel)

/-- n = 1359125 (mod 8388608): B = 1565712082 (mod 9663676416), clock 30, endpoint 564929984 + 3486784401 z. -/
def route1700 : Chain :=
  ⟨⟨1565712082, 9663676416⟩, 30, [], 30⟩

theorem line1700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1565712082 9663676416 :=
  path (face J) hinv route1700 (by decide +kernel)

/-- n = 1360341 (mod 8388608): B = 1567112914 (mod 9663676416), clock 30, endpoint 62826158 + 387420489 z. -/
def route1701 : Chain :=
  ⟨⟨1567112914, 9663676416⟩, 30, [], 30⟩

theorem line1701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1567112914 9663676416 :=
  path (face J) hinv route1701 (by decide +kernel)

/-- n = 1360647 (mod 8388608): B = 1567465426 (mod 9663676416), clock 30, endpoint 188520869 + 1162261467 z. -/
def route1702 : Chain :=
  ⟨⟨1567465426, 9663676416⟩, 30, [], 30⟩

theorem line1702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1567465426 9663676416 :=
  path (face J) hinv route1702 (by decide +kernel)

/-- n = 1360683 (mod 8388608): B = 1567506898 (mod 9663676416), clock 30, endpoint 62841953 + 387420489 z. -/
def route1703 : Chain :=
  ⟨⟨1567506898, 9663676416⟩, 30, [], 30⟩

theorem line1703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1567506898 9663676416 :=
  path (face J) hinv route1703 (by decide +kernel)

/-- n = 1360891 (mod 8388608): B = 1567746514 (mod 9663676416), clock 30, endpoint 6983507 + 43046721 z. -/
def route1704 : Chain :=
  ⟨⟨1567746514, 9663676416⟩, 30, [], 30⟩

theorem line1704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1567746514 9663676416 :=
  path (face J) hinv route1704 (by decide +kernel)

/-- n = 1361058 (mod 8388608): B = 1567938898 (mod 9663676416), clock 30, endpoint 20953091 + 129140163 z. -/
def route1705 : Chain :=
  ⟨⟨1567938898, 9663676416⟩, 30, [], 30⟩

theorem line1705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1567938898 9663676416 :=
  path (face J) hinv route1705 (by decide +kernel)

/-- n = 1361255 (mod 8388608): B = 1568165842 (mod 9663676416), clock 30, endpoint 188605109 + 1162261467 z. -/
def route1706 : Chain :=
  ⟨⟨1568165842, 9663676416⟩, 30, [], 30⟩

theorem line1706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1568165842 9663676416 :=
  path (face J) hinv route1706 (by decide +kernel)

/-- n = 1361755 (mod 8388608): B = 1568741842 (mod 9663676416), clock 30, endpoint 62891462 + 387420489 z. -/
def route1707 : Chain :=
  ⟨⟨1568741842, 9663676416⟩, 30, [], 30⟩

theorem line1707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1568741842 9663676416 :=
  path (face J) hinv route1707 (by decide +kernel)

/-- n = 1361975 (mod 8388608): B = 1568995282 (mod 9663676416), clock 30, endpoint 62901623 + 387420489 z. -/
def route1708 : Chain :=
  ⟨⟨1568995282, 9663676416⟩, 30, [], 30⟩

theorem line1708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1568995282 9663676416 :=
  path (face J) hinv route1708 (by decide +kernel)

/-- n = 1362086 (mod 8388608): B = 1569123154 (mod 9663676416), clock 30, endpoint 188720246 + 1162261467 z. -/
def route1709 : Chain :=
  ⟨⟨1569123154, 9663676416⟩, 30, [], 30⟩

theorem line1709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1569123154 9663676416 :=
  path (face J) hinv route1709 (by decide +kernel)

/-- n = 1362287 (mod 8388608): B = 1569354706 (mod 9663676416), clock 30, endpoint 62916032 + 387420489 z. -/
def route1710 : Chain :=
  ⟨⟨1569354706, 9663676416⟩, 30, [], 30⟩

theorem line1710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1569354706 9663676416 :=
  path (face J) hinv route1710 (by decide +kernel)

/-- n = 1362501 (mod 8388608): B = 1569601234 (mod 9663676416), clock 30, endpoint 6991769 + 43046721 z. -/
def route1711 : Chain :=
  ⟨⟨1569601234, 9663676416⟩, 30, [], 30⟩

theorem line1711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1569601234 9663676416 :=
  path (face J) hinv route1711 (by decide +kernel)

/-- n = 1363032 (mod 8388608): B = 1570212946 (mod 9663676416), clock 30, endpoint 62950439 + 387420489 z. -/
def route1712 : Chain :=
  ⟨⟨1570212946, 9663676416⟩, 30, [], 30⟩

theorem line1712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1570212946 9663676416 :=
  path (face J) hinv route1712 (by decide +kernel)

/-- n = 1363146 (mod 8388608): B = 1570344274 (mod 9663676416), clock 30, endpoint 62955704 + 387420489 z. -/
def route1713 : Chain :=
  ⟨⟨1570344274, 9663676416⟩, 30, [], 30⟩

theorem line1713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1570344274 9663676416 :=
  path (face J) hinv route1713 (by decide +kernel)

/-- n = 1363171 (mod 8388608): B = 1570373074 (mod 9663676416), clock 30, endpoint 6995207 + 43046721 z. -/
def route1714 : Chain :=
  ⟨⟨1570373074, 9663676416⟩, 30, [], 30⟩

theorem line1714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1570373074 9663676416 :=
  path (face J) hinv route1714 (by decide +kernel)

/-- n = 1363406 (mod 8388608): B = 1570643794 (mod 9663676416), clock 30, endpoint 188903135 + 1162261467 z. -/
def route1715 : Chain :=
  ⟨⟨1570643794, 9663676416⟩, 30, [], 30⟩

theorem line1715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1570643794 9663676416 :=
  path (face J) hinv route1715 (by decide +kernel)

/-- n = 1363753 (mod 8388608): B = 1571043538 (mod 9663676416), clock 30, endpoint 188951213 + 1162261467 z. -/
def route1716 : Chain :=
  ⟨⟨1571043538, 9663676416⟩, 30, [], 30⟩

theorem line1716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1571043538 9663676416 :=
  path (face J) hinv route1716 (by decide +kernel)

/-- n = 1363989 (mod 8388608): B = 1571315410 (mod 9663676416), clock 30, endpoint 62994638 + 387420489 z. -/
def route1717 : Chain :=
  ⟨⟨1571315410, 9663676416⟩, 30, [], 30⟩

theorem line1717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1571315410 9663676416 :=
  path (face J) hinv route1717 (by decide +kernel)

/-- n = 1364362 (mod 8388608): B = 1571745106 (mod 9663676416), clock 30, endpoint 63011864 + 387420489 z. -/
def route1718 : Chain :=
  ⟨⟨1571745106, 9663676416⟩, 30, [], 30⟩

theorem line1718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1571745106 9663676416 :=
  path (face J) hinv route1718 (by decide +kernel)

/-- n = 1364653 (mod 8388608): B = 1572080338 (mod 9663676416), clock 30, endpoint 7002812 + 43046721 z. -/
def route1719 : Chain :=
  ⟨⟨1572080338, 9663676416⟩, 30, [], 30⟩

theorem line1719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1572080338 9663676416 :=
  path (face J) hinv route1719 (by decide +kernel)

/-- n = 1365459 (mod 8388608): B = 1573008850 (mod 9663676416), clock 30, endpoint 21020843 + 129140163 z. -/
def route1720 : Chain :=
  ⟨⟨1573008850, 9663676416⟩, 30, [], 30⟩

theorem line1720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1573008850 9663676416 :=
  path (face J) hinv route1720 (by decide +kernel)

/-- n = 1365573 (mod 8388608): B = 1573140178 (mod 9663676416), clock 30, endpoint 189203384 + 1162261467 z. -/
def route1721 : Chain :=
  ⟨⟨1573140178, 9663676416⟩, 30, [], 30⟩

theorem line1721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1573140178 9663676416 :=
  path (face J) hinv route1721 (by decide +kernel)

/-- n = 1365605 (mod 8388608): B = 1573177042 (mod 9663676416), clock 30, endpoint 189207812 + 1162261467 z. -/
def route1722 : Chain :=
  ⟨⟨1573177042, 9663676416⟩, 30, [], 30⟩

theorem line1722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1573177042 9663676416 :=
  path (face J) hinv route1722 (by decide +kernel)

/-- n = 1365701 (mod 8388608): B = 1573287634 (mod 9663676416), clock 30, endpoint 21024569 + 129140163 z. -/
def route1723 : Chain :=
  ⟨⟨1573287634, 9663676416⟩, 30, [], 30⟩

theorem line1723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1573287634 9663676416 :=
  path (face J) hinv route1723 (by decide +kernel)

/-- n = 1366079 (mod 8388608): B = 1573723090 (mod 9663676416), clock 30, endpoint 63091163 + 387420489 z. -/
def route1724 : Chain :=
  ⟨⟨1573723090, 9663676416⟩, 30, [], 30⟩

theorem line1724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1573723090 9663676416 :=
  path (face J) hinv route1724 (by decide +kernel)

/-- n = 1366143 (mod 8388608): B = 1573796818 (mod 9663676416), clock 30, endpoint 21031373 + 129140163 z. -/
def route1725 : Chain :=
  ⟨⟨1573796818, 9663676416⟩, 30, [], 30⟩

theorem line1725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1573796818 9663676416 :=
  path (face J) hinv route1725 (by decide +kernel)

/-- n = 1366295 (mod 8388608): B = 1573971922 (mod 9663676416), clock 30, endpoint 21033713 + 129140163 z. -/
def route1726 : Chain :=
  ⟨⟨1573971922, 9663676416⟩, 30, [], 30⟩

theorem line1726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1573971922 9663676416 :=
  path (face J) hinv route1726 (by decide +kernel)

/-- n = 1366459 (mod 8388608): B = 1574160850 (mod 9663676416), clock 30, endpoint 63108713 + 387420489 z. -/
def route1727 : Chain :=
  ⟨⟨1574160850, 9663676416⟩, 30, [], 30⟩

theorem line1727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1574160850 9663676416 :=
  path (face J) hinv route1727 (by decide +kernel)

/-- n = 1366483 (mod 8388608): B = 1574188498 (mod 9663676416), clock 30, endpoint 567988382 + 3486784401 z. -/
def route1728 : Chain :=
  ⟨⟨1574188498, 9663676416⟩, 30, [], 30⟩

theorem line1728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1574188498 9663676416 :=
  path (face J) hinv route1728 (by decide +kernel)

/-- n = 1366979 (mod 8388608): B = 1574759890 (mod 9663676416), clock 30, endpoint 21044243 + 129140163 z. -/
def route1729 : Chain :=
  ⟨⟨1574759890, 9663676416⟩, 30, [], 30⟩

theorem line1729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1574759890 9663676416 :=
  path (face J) hinv route1729 (by decide +kernel)

/-- n = 1367045 (mod 8388608): B = 1574835922 (mod 9663676416), clock 30, endpoint 63135776 + 387420489 z. -/
def route1730 : Chain :=
  ⟨⟨1574835922, 9663676416⟩, 30, [], 30⟩

theorem line1730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1574835922 9663676416 :=
  path (face J) hinv route1730 (by decide +kernel)

/-- n = 1367447 (mod 8388608): B = 1575299026 (mod 9663676416), clock 30, endpoint 63154343 + 387420489 z. -/
def route1731 : Chain :=
  ⟨⟨1575299026, 9663676416⟩, 30, [], 30⟩

theorem line1731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1575299026 9663676416 :=
  path (face J) hinv route1731 (by decide +kernel)

/-- n = 1367663 (mod 8388608): B = 1575547858 (mod 9663676416), clock 30, endpoint 21054773 + 129140163 z. -/
def route1732 : Chain :=
  ⟨⟨1575547858, 9663676416⟩, 30, [], 30⟩

theorem line1732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1575547858 9663676416 :=
  path (face J) hinv route1732 (by decide +kernel)

/-- n = 1367828 (mod 8388608): B = 1575737938 (mod 9663676416), clock 30, endpoint 63171938 + 387420489 z. -/
def route1733 : Chain :=
  ⟨⟨1575737938, 9663676416⟩, 30, [], 30⟩

theorem line1733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1575737938 9663676416 :=
  path (face J) hinv route1733 (by decide +kernel)

/-- n = 1368005 (mod 8388608): B = 1575941842 (mod 9663676416), clock 30, endpoint 21060038 + 129140163 z. -/
def route1734 : Chain :=
  ⟨⟨1575941842, 9663676416⟩, 30, [], 30⟩

theorem line1734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1575941842 9663676416 :=
  path (face J) hinv route1734 (by decide +kernel)

/-- n = 1368050 (mod 8388608): B = 1575993682 (mod 9663676416), clock 30, endpoint 189546572 + 1162261467 z. -/
def route1735 : Chain :=
  ⟨⟨1575993682, 9663676416⟩, 30, [], 30⟩

theorem line1735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1575993682 9663676416 :=
  path (face J) hinv route1735 (by decide +kernel)

/-- n = 1368443 (mod 8388608): B = 1576446418 (mod 9663676416), clock 30, endpoint 7022261 + 43046721 z. -/
def route1736 : Chain :=
  ⟨⟨1576446418, 9663676416⟩, 30, [], 30⟩

theorem line1736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1576446418 9663676416 :=
  path (face J) hinv route1736 (by decide +kernel)

/-- n = 1368662 (mod 8388608): B = 1576698706 (mod 9663676416), clock 30, endpoint 568894097 + 3486784401 z. -/
def route1737 : Chain :=
  ⟨⟨1576698706, 9663676416⟩, 30, [], 30⟩

theorem line1737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1576698706 9663676416 :=
  path (face J) hinv route1737 (by decide +kernel)

/-- n = 1368896 (mod 8388608): B = 1576968274 (mod 9663676416), clock 30, endpoint 189663788 + 1162261467 z. -/
def route1738 : Chain :=
  ⟨⟨1576968274, 9663676416⟩, 30, [], 30⟩

theorem line1738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1576968274 9663676416 :=
  path (face J) hinv route1738 (by decide +kernel)

/-- n = 1369043 (mod 8388608): B = 1577137618 (mod 9663676416), clock 30, endpoint 63228053 + 387420489 z. -/
def route1739 : Chain :=
  ⟨⟨1577137618, 9663676416⟩, 30, [], 30⟩

theorem line1739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1577137618 9663676416 :=
  path (face J) hinv route1739 (by decide +kernel)

/-- n = 1369080 (mod 8388608): B = 1577180242 (mod 9663676416), clock 30, endpoint 569067842 + 3486784401 z. -/
def route1740 : Chain :=
  ⟨⟨1577180242, 9663676416⟩, 30, [], 30⟩

theorem line1740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1577180242 9663676416 :=
  path (face J) hinv route1740 (by decide +kernel)

/-- n = 1369093 (mod 8388608): B = 1577195218 (mod 9663676416), clock 30, endpoint 189691085 + 1162261467 z. -/
def route1741 : Chain :=
  ⟨⟨1577195218, 9663676416⟩, 30, [], 30⟩

theorem line1741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1577195218 9663676416 :=
  path (face J) hinv route1741 (by decide +kernel)

/-- n = 1369145 (mod 8388608): B = 1577255122 (mod 9663676416), clock 30, endpoint 21077588 + 129140163 z. -/
def route1742 : Chain :=
  ⟨⟨1577255122, 9663676416⟩, 30, [], 30⟩

theorem line1742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1577255122 9663676416 :=
  path (face J) hinv route1742 (by decide +kernel)

/-- n = 1369218 (mod 8388608): B = 1577339218 (mod 9663676416), clock 30, endpoint 189708401 + 1162261467 z. -/
def route1743 : Chain :=
  ⟨⟨1577339218, 9663676416⟩, 30, [], 30⟩

theorem line1743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1577339218 9663676416 :=
  path (face J) hinv route1743 (by decide +kernel)

/-- n = 1369327 (mod 8388608): B = 1577464786 (mod 9663676416), clock 30, endpoint 7026797 + 43046721 z. -/
def route1744 : Chain :=
  ⟨⟨1577464786, 9663676416⟩, 30, [], 30⟩

theorem line1744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1577464786 9663676416 :=
  path (face J) hinv route1744 (by decide +kernel)

/-- n = 1369435 (mod 8388608): B = 1577589202 (mod 9663676416), clock 30, endpoint 189738470 + 1162261467 z. -/
def route1745 : Chain :=
  ⟨⟨1577589202, 9663676416⟩, 30, [], 30⟩

theorem line1745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1577589202 9663676416 :=
  path (face J) hinv route1745 (by decide +kernel)

/-- n = 1369720 (mod 8388608): B = 1577917522 (mod 9663676416), clock 30, endpoint 63259319 + 387420489 z. -/
def route1746 : Chain :=
  ⟨⟨1577917522, 9663676416⟩, 30, [], 30⟩

theorem line1746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1577917522 9663676416 :=
  path (face J) hinv route1746 (by decide +kernel)

/-- n = 1370135 (mod 8388608): B = 1578395602 (mod 9663676416), clock 30, endpoint 189835454 + 1162261467 z. -/
def route1747 : Chain :=
  ⟨⟨1578395602, 9663676416⟩, 30, [], 30⟩

theorem line1747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1578395602 9663676416 :=
  path (face J) hinv route1747 (by decide +kernel)

/-- n = 1370212 (mod 8388608): B = 1578484306 (mod 9663676416), clock 30, endpoint 63282041 + 387420489 z. -/
def route1748 : Chain :=
  ⟨⟨1578484306, 9663676416⟩, 30, [], 30⟩

theorem line1748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1578484306 9663676416 :=
  path (face J) hinv route1748 (by decide +kernel)

/-- n = 1370274 (mod 8388608): B = 1578555730 (mod 9663676416), clock 30, endpoint 7031657 + 43046721 z. -/
def route1749 : Chain :=
  ⟨⟨1578555730, 9663676416⟩, 30, [], 30⟩

theorem line1749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1578555730 9663676416 :=
  path (face J) hinv route1749 (by decide +kernel)

/-- n = 1371380 (mod 8388608): B = 1579829842 (mod 9663676416), clock 30, endpoint 21111995 + 129140163 z. -/
def route1750 : Chain :=
  ⟨⟨1579829842, 9663676416⟩, 30, [], 30⟩

theorem line1750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1579829842 9663676416 :=
  path (face J) hinv route1750 (by decide +kernel)

/-- n = 1371431 (mod 8388608): B = 1579888594 (mod 9663676416), clock 30, endpoint 570045053 + 3486784401 z. -/
def route1751 : Chain :=
  ⟨⟨1579888594, 9663676416⟩, 30, [], 30⟩

theorem line1751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1579888594 9663676416 :=
  path (face J) hinv route1751 (by decide +kernel)

/-- n = 1371515 (mod 8388608): B = 1579985362 (mod 9663676416), clock 30, endpoint 21114074 + 129140163 z. -/
def route1752 : Chain :=
  ⟨⟨1579985362, 9663676416⟩, 30, [], 30⟩

theorem line1752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1579985362 9663676416 :=
  path (face J) hinv route1752 (by decide +kernel)

/-- n = 1371539 (mod 8388608): B = 1580013010 (mod 9663676416), clock 30, endpoint 21114443 + 129140163 z. -/
def route1753 : Chain :=
  ⟨⟨1580013010, 9663676416⟩, 30, [], 30⟩

theorem line1753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1580013010 9663676416 :=
  path (face J) hinv route1753 (by decide +kernel)

/-- n = 1371911 (mod 8388608): B = 1580441554 (mod 9663676416), clock 30, endpoint 190081523 + 1162261467 z. -/
def route1754 : Chain :=
  ⟨⟨1580441554, 9663676416⟩, 30, [], 30⟩

theorem line1754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1580441554 9663676416 :=
  path (face J) hinv route1754 (by decide +kernel)

/-- n = 1372278 (mod 8388608): B = 1580864338 (mod 9663676416), clock 30, endpoint 190132373 + 1162261467 z. -/
def route1755 : Chain :=
  ⟨⟨1580864338, 9663676416⟩, 30, [], 30⟩

theorem line1755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1580864338 9663676416 :=
  path (face J) hinv route1755 (by decide +kernel)

/-- n = 1372618 (mod 8388608): B = 1581256018 (mod 9663676416), clock 30, endpoint 190179479 + 1162261467 z. -/
def route1756 : Chain :=
  ⟨⟨1581256018, 9663676416⟩, 30, [], 30⟩

theorem line1756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1581256018 9663676416 :=
  path (face J) hinv route1756 (by decide +kernel)

/-- n = 1372906 (mod 8388608): B = 1581587794 (mod 9663676416), clock 30, endpoint 190219382 + 1162261467 z. -/
def route1757 : Chain :=
  ⟨⟨1581587794, 9663676416⟩, 30, [], 30⟩

theorem line1757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1581587794 9663676416 :=
  path (face J) hinv route1757 (by decide +kernel)

/-- n = 1372974 (mod 8388608): B = 1581666130 (mod 9663676416), clock 30, endpoint 570686411 + 3486784401 z. -/
def route1758 : Chain :=
  ⟨⟨1581666130, 9663676416⟩, 30, [], 30⟩

theorem line1758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1581666130 9663676416 :=
  path (face J) hinv route1758 (by decide +kernel)

/-- n = 1373026 (mod 8388608): B = 1581726034 (mod 9663676416), clock 30, endpoint 63412004 + 387420489 z. -/
def route1759 : Chain :=
  ⟨⟨1581726034, 9663676416⟩, 30, [], 30⟩

theorem line1759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1581726034 9663676416 :=
  path (face J) hinv route1759 (by decide +kernel)

/-- n = 1373112 (mod 8388608): B = 1581825106 (mod 9663676416), clock 30, endpoint 190247924 + 1162261467 z. -/
def route1760 : Chain :=
  ⟨⟨1581825106, 9663676416⟩, 30, [], 30⟩

theorem line1760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1581825106 9663676416 :=
  path (face J) hinv route1760 (by decide +kernel)

/-- n = 1373304 (mod 8388608): B = 1582046290 (mod 9663676416), clock 30, endpoint 190274528 + 1162261467 z. -/
def route1761 : Chain :=
  ⟨⟨1582046290, 9663676416⟩, 30, [], 30⟩

theorem line1761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1582046290 9663676416 :=
  path (face J) hinv route1761 (by decide +kernel)

/-- n = 1373432 (mod 8388608): B = 1582193746 (mod 9663676416), clock 30, endpoint 21143585 + 129140163 z. -/
def route1762 : Chain :=
  ⟨⟨1582193746, 9663676416⟩, 30, [], 30⟩

theorem line1762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1582193746 9663676416 :=
  path (face J) hinv route1762 (by decide +kernel)

/-- n = 1373550 (mod 8388608): B = 1582329682 (mod 9663676416), clock 30, endpoint 570925829 + 3486784401 z. -/
def route1763 : Chain :=
  ⟨⟨1582329682, 9663676416⟩, 30, [], 30⟩

theorem line1763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1582329682 9663676416 :=
  path (face J) hinv route1763 (by decide +kernel)

/-- n = 1373698 (mod 8388608): B = 1582500178 (mod 9663676416), clock 30, endpoint 21147680 + 129140163 z. -/
def route1764 : Chain :=
  ⟨⟨1582500178, 9663676416⟩, 30, [], 30⟩

theorem line1764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1582500178 9663676416 :=
  path (face J) hinv route1764 (by decide +kernel)

/-- n = 1374009 (mod 8388608): B = 1582858450 (mod 9663676416), clock 30, endpoint 21152468 + 129140163 z. -/
def route1765 : Chain :=
  ⟨⟨1582858450, 9663676416⟩, 30, [], 30⟩

theorem line1765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1582858450 9663676416 :=
  path (face J) hinv route1765 (by decide +kernel)

/-- n = 1374437 (mod 8388608): B = 1583351506 (mod 9663676416), clock 30, endpoint 1713883556 + 10460353203 z. -/
def route1766 : Chain :=
  ⟨⟨1583351506, 9663676416⟩, 30, [], 30⟩

theorem line1766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1583351506 9663676416 :=
  path (face J) hinv route1766 (by decide +kernel)

/-- n = 1374671 (mod 8388608): B = 1583621074 (mod 9663676416), clock 30, endpoint 7054220 + 43046721 z. -/
def route1767 : Chain :=
  ⟨⟨1583621074, 9663676416⟩, 30, [], 30⟩

theorem line1767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1583621074 9663676416 :=
  path (face J) hinv route1767 (by decide +kernel)

/-- n = 1376113 (mod 8388608): B = 1585282258 (mod 9663676416), clock 30, endpoint 571991159 + 3486784401 z. -/
def route1768 : Chain :=
  ⟨⟨1585282258, 9663676416⟩, 30, [], 30⟩

theorem line1768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1585282258 9663676416 :=
  path (face J) hinv route1768 (by decide +kernel)

/-- n = 1376211 (mod 8388608): B = 1585395154 (mod 9663676416), clock 30, endpoint 63559100 + 387420489 z. -/
def route1769 : Chain :=
  ⟨⟨1585395154, 9663676416⟩, 30, [], 30⟩

theorem line1769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1585395154 9663676416 :=
  path (face J) hinv route1769 (by decide +kernel)

/-- n = 1376515 (mod 8388608): B = 1585745362 (mod 9663676416), clock 30, endpoint 63573140 + 387420489 z. -/
def route1770 : Chain :=
  ⟨⟨1585745362, 9663676416⟩, 30, [], 30⟩

theorem line1770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1585745362 9663676416 :=
  path (face J) hinv route1770 (by decide +kernel)

/-- n = 1376873 (mod 8388608): B = 1586157778 (mod 9663676416), clock 30, endpoint 572307059 + 3486784401 z. -/
def route1771 : Chain :=
  ⟨⟨1586157778, 9663676416⟩, 30, [], 30⟩

theorem line1771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1586157778 9663676416 :=
  path (face J) hinv route1771 (by decide +kernel)

/-- n = 1376888 (mod 8388608): B = 1586175058 (mod 9663676416), clock 30, endpoint 572313296 + 3486784401 z. -/
def route1772 : Chain :=
  ⟨⟨1586175058, 9663676416⟩, 30, [], 30⟩

theorem line1772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1586175058 9663676416 :=
  path (face J) hinv route1772 (by decide +kernel)

/-- n = 1376965 (mod 8388608): B = 1586263762 (mod 9663676416), clock 30, endpoint 7065992 + 43046721 z. -/
def route1773 : Chain :=
  ⟨⟨1586263762, 9663676416⟩, 30, [], 30⟩

theorem line1773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1586263762 9663676416 :=
  path (face J) hinv route1773 (by decide +kernel)

/-- n = 1377087 (mod 8388608): B = 1586404306 (mod 9663676416), clock 30, endpoint 190798670 + 1162261467 z. -/
def route1774 : Chain :=
  ⟨⟨1586404306, 9663676416⟩, 30, [], 30⟩

theorem line1774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1586404306 9663676416 :=
  path (face J) hinv route1774 (by decide +kernel)

/-- n = 1377283 (mod 8388608): B = 1586630098 (mod 9663676416), clock 30, endpoint 63608609 + 387420489 z. -/
def route1775 : Chain :=
  ⟨⟨1586630098, 9663676416⟩, 30, [], 30⟩

theorem line1775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1586630098 9663676416 :=
  path (face J) hinv route1775 (by decide +kernel)

/-- n = 1377287 (mod 8388608): B = 1586634706 (mod 9663676416), clock 30, endpoint 190826381 + 1162261467 z. -/
def route1776 : Chain :=
  ⟨⟨1586634706, 9663676416⟩, 30, [], 30⟩

theorem line1776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1586634706 9663676416 :=
  path (face J) hinv route1776 (by decide +kernel)

/-- n = 1377439 (mod 8388608): B = 1586809810 (mod 9663676416), clock 30, endpoint 190847441 + 1162261467 z. -/
def route1777 : Chain :=
  ⟨⟨1586809810, 9663676416⟩, 30, [], 30⟩

theorem line1777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1586809810 9663676416 :=
  path (face J) hinv route1777 (by decide +kernel)

/-- n = 1377538 (mod 8388608): B = 1586923858 (mod 9663676416), clock 30, endpoint 190861157 + 1162261467 z. -/
def route1778 : Chain :=
  ⟨⟨1586923858, 9663676416⟩, 30, [], 30⟩

theorem line1778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1586923858 9663676416 :=
  path (face J) hinv route1778 (by decide +kernel)

/-- n = 1377701 (mod 8388608): B = 1587111634 (mod 9663676416), clock 30, endpoint 63627914 + 387420489 z. -/
def route1779 : Chain :=
  ⟨⟨1587111634, 9663676416⟩, 30, [], 30⟩

theorem line1779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1587111634 9663676416 :=
  path (face J) hinv route1779 (by decide +kernel)

/-- n = 1378226 (mod 8388608): B = 1587716434 (mod 9663676416), clock 30, endpoint 572869442 + 3486784401 z. -/
def route1780 : Chain :=
  ⟨⟨1587716434, 9663676416⟩, 30, [], 30⟩

theorem line1780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1587716434 9663676416 :=
  path (face J) hinv route1780 (by decide +kernel)

/-- n = 1378826 (mod 8388608): B = 1588407634 (mod 9663676416), clock 30, endpoint 63679871 + 387420489 z. -/
def route1781 : Chain :=
  ⟨⟨1588407634, 9663676416⟩, 30, [], 30⟩

theorem line1781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1588407634 9663676416 :=
  path (face J) hinv route1781 (by decide +kernel)

/-- n = 1378942 (mod 8388608): B = 1588541266 (mod 9663676416), clock 30, endpoint 21228410 + 129140163 z. -/
def route1782 : Chain :=
  ⟨⟨1588541266, 9663676416⟩, 30, [], 30⟩

theorem line1782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1588541266 9663676416 :=
  path (face J) hinv route1782 (by decide +kernel)

/-- n = 1379243 (mod 8388608): B = 1588888018 (mod 9663676416), clock 30, endpoint 191097389 + 1162261467 z. -/
def route1783 : Chain :=
  ⟨⟨1588888018, 9663676416⟩, 30, [], 30⟩

theorem line1783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1588888018 9663676416 :=
  path (face J) hinv route1783 (by decide +kernel)

/-- n = 1379466 (mod 8388608): B = 1589144914 (mod 9663676416), clock 30, endpoint 191128286 + 1162261467 z. -/
def route1784 : Chain :=
  ⟨⟨1589144914, 9663676416⟩, 30, [], 30⟩

theorem line1784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1589144914 9663676416 :=
  path (face J) hinv route1784 (by decide +kernel)

/-- n = 1379525 (mod 8388608): B = 1589212882 (mod 9663676416), clock 30, endpoint 63712154 + 387420489 z. -/
def route1785 : Chain :=
  ⟨⟨1589212882, 9663676416⟩, 30, [], 30⟩

theorem line1785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1589212882 9663676416 :=
  path (face J) hinv route1785 (by decide +kernel)

/-- n = 1379847 (mod 8388608): B = 1589583826 (mod 9663676416), clock 30, endpoint 21242342 + 129140163 z. -/
def route1786 : Chain :=
  ⟨⟨1589583826, 9663676416⟩, 30, [], 30⟩

theorem line1786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1589583826 9663676416 :=
  path (face J) hinv route1786 (by decide +kernel)

/-- n = 1380417 (mod 8388608): B = 1590240466 (mod 9663676416), clock 30, endpoint 21251117 + 129140163 z. -/
def route1787 : Chain :=
  ⟨⟨1590240466, 9663676416⟩, 30, [], 30⟩

theorem line1787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1590240466 9663676416 :=
  path (face J) hinv route1787 (by decide +kernel)

/-- n = 1380479 (mod 8388608): B = 1590311890 (mod 9663676416), clock 30, endpoint 191268641 + 1162261467 z. -/
def route1788 : Chain :=
  ⟨⟨1590311890, 9663676416⟩, 30, [], 30⟩

theorem line1788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1590311890 9663676416 :=
  path (face J) hinv route1788 (by decide +kernel)

/-- n = 1380498 (mod 8388608): B = 1590333778 (mod 9663676416), clock 30, endpoint 63757091 + 387420489 z. -/
def route1789 : Chain :=
  ⟨⟨1590333778, 9663676416⟩, 30, [], 30⟩

theorem line1789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1590333778 9663676416 :=
  path (face J) hinv route1789 (by decide +kernel)

/-- n = 1380814 (mod 8388608): B = 1590697810 (mod 9663676416), clock 30, endpoint 1721835488 + 10460353203 z. -/
def route1790 : Chain :=
  ⟨⟨1590697810, 9663676416⟩, 30, [], 30⟩

theorem line1790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1590697810 9663676416 :=
  path (face J) hinv route1790 (by decide +kernel)

/-- n = 1380963 (mod 8388608): B = 1590869458 (mod 9663676416), clock 30, endpoint 21259523 + 129140163 z. -/
def route1791 : Chain :=
  ⟨⟨1590869458, 9663676416⟩, 30, [], 30⟩

theorem line1791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1590869458 9663676416 :=
  path (face J) hinv route1791 (by decide +kernel)

/-- n = 1381427 (mod 8388608): B = 1591403986 (mod 9663676416), clock 30, endpoint 191399987 + 1162261467 z. -/
def route1792 : Chain :=
  ⟨⟨1591403986, 9663676416⟩, 30, [], 30⟩

theorem line1792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1591403986 9663676416 :=
  path (face J) hinv route1792 (by decide +kernel)

/-- n = 1381797 (mod 8388608): B = 1591830226 (mod 9663676416), clock 30, endpoint 63817085 + 387420489 z. -/
def route1793 : Chain :=
  ⟨⟨1591830226, 9663676416⟩, 30, [], 30⟩

theorem line1793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1591830226 9663676416 :=
  path (face J) hinv route1793 (by decide +kernel)

/-- n = 1382595 (mod 8388608): B = 1592749522 (mod 9663676416), clock 30, endpoint 63853940 + 387420489 z. -/
def route1794 : Chain :=
  ⟨⟨1592749522, 9663676416⟩, 30, [], 30⟩

theorem line1794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1592749522 9663676416 :=
  path (face J) hinv route1794 (by decide +kernel)

/-- n = 1382659 (mod 8388608): B = 1592823250 (mod 9663676416), clock 30, endpoint 21285632 + 129140163 z. -/
def route1795 : Chain :=
  ⟨⟨1592823250, 9663676416⟩, 30, [], 30⟩

theorem line1795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1592823250 9663676416 :=
  path (face J) hinv route1795 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow1Depth23C
