import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,1) depth 23 D: 1796 of 32315 merged classes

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

namespace CollatzConjecture.UnifiedMergedRow1Depth23D
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 1382763 (mod 8388608): B = 1592943058 (mod 9663676416), clock 30, endpoint 63861698 + 387420489 z. -/
def route0 : Chain :=
  ⟨⟨1592943058, 9663676416⟩, 30, [], 30⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1592943058 9663676416 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 1383402 (mod 8388608): B = 1593679186 (mod 9663676416), clock 30, endpoint 575020883 + 3486784401 z. -/
def route1 : Chain :=
  ⟨⟨1593679186, 9663676416⟩, 30, [], 30⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1593679186 9663676416 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 1383495 (mod 8388608): B = 1593786322 (mod 9663676416), clock 30, endpoint 21298502 + 129140163 z. -/
def route2 : Chain :=
  ⟨⟨1593786322, 9663676416⟩, 30, [], 30⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1593786322 9663676416 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 1383621 (mod 8388608): B = 1593931474 (mod 9663676416), clock 30, endpoint 63901325 + 387420489 z. -/
def route3 : Chain :=
  ⟨⟨1593931474, 9663676416⟩, 30, [], 30⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1593931474 9663676416 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 1383837 (mod 8388608): B = 1594180306 (mod 9663676416), clock 30, endpoint 21303767 + 129140163 z. -/
def route4 : Chain :=
  ⟨⟨1594180306, 9663676416⟩, 30, [], 30⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1594180306 9663676416 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1383882 (mod 8388608): B = 1594232146 (mod 9663676416), clock 30, endpoint 191740133 + 1162261467 z. -/
def route5 : Chain :=
  ⟨⟨1594232146, 9663676416⟩, 30, [], 30⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1594232146 9663676416 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1384184 (mod 8388608): B = 1594580050 (mod 9663676416), clock 30, endpoint 63927326 + 387420489 z. -/
def route6 : Chain :=
  ⟨⟨1594580050, 9663676416⟩, 30, [], 30⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1594580050 9663676416 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1384241 (mod 8388608): B = 1594645714 (mod 9663676416), clock 30, endpoint 191789876 + 1162261467 z. -/
def route7 : Chain :=
  ⟨⟨1594645714, 9663676416⟩, 30, [], 30⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1594645714 9663676416 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1384276 (mod 8388608): B = 1594686034 (mod 9663676416), clock 30, endpoint 575384168 + 3486784401 z. -/
def route8 : Chain :=
  ⟨⟨1594686034, 9663676416⟩, 30, [], 30⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1594686034 9663676416 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1384397 (mod 8388608): B = 1594825426 (mod 9663676416), clock 30, endpoint 63937163 + 387420489 z. -/
def route9 : Chain :=
  ⟨⟨1594825426, 9663676416⟩, 30, [], 30⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1594825426 9663676416 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 1384686 (mod 8388608): B = 1595158354 (mod 9663676416), clock 30, endpoint 63950510 + 387420489 z. -/
def route10 : Chain :=
  ⟨⟨1595158354, 9663676416⟩, 30, [], 30⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1595158354 9663676416 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 1384711 (mod 8388608): B = 1595187154 (mod 9663676416), clock 30, endpoint 21317222 + 129140163 z. -/
def route11 : Chain :=
  ⟨⟨1595187154, 9663676416⟩, 30, [], 30⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1595187154 9663676416 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 1384914 (mod 8388608): B = 1595421010 (mod 9663676416), clock 30, endpoint 63961040 + 387420489 z. -/
def route12 : Chain :=
  ⟨⟨1595421010, 9663676416⟩, 30, [], 30⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1595421010 9663676416 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 1385295 (mod 8388608): B = 1595859922 (mod 9663676416), clock 30, endpoint 21326213 + 129140163 z. -/
def route13 : Chain :=
  ⟨⟨1595859922, 9663676416⟩, 30, [], 30⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1595859922 9663676416 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 1385526 (mod 8388608): B = 1596126034 (mod 9663676416), clock 30, endpoint 191967914 + 1162261467 z. -/
def route14 : Chain :=
  ⟨⟨1596126034, 9663676416⟩, 30, [], 30⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1596126034 9663676416 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 1386022 (mod 8388608): B = 1596697426 (mod 9663676416), clock 30, endpoint 64012214 + 387420489 z. -/
def route15 : Chain :=
  ⟨⟨1596697426, 9663676416⟩, 30, [], 30⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1596697426 9663676416 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 1386343 (mod 8388608): B = 1597067218 (mod 9663676416), clock 30, endpoint 576243335 + 3486784401 z. -/
def route16 : Chain :=
  ⟨⟨1597067218, 9663676416⟩, 30, [], 30⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1597067218 9663676416 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 1386503 (mod 8388608): B = 1597251538 (mod 9663676416), clock 30, endpoint 576309836 + 3486784401 z. -/
def route17 : Chain :=
  ⟨⟨1597251538, 9663676416⟩, 30, [], 30⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1597251538 9663676416 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 1386639 (mod 8388608): B = 1597408210 (mod 9663676416), clock 30, endpoint 64040708 + 387420489 z. -/
def route18 : Chain :=
  ⟨⟨1597408210, 9663676416⟩, 30, [], 30⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1597408210 9663676416 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 1386662 (mod 8388608): B = 1597434706 (mod 9663676416), clock 30, endpoint 64041770 + 387420489 z. -/
def route19 : Chain :=
  ⟨⟨1597434706, 9663676416⟩, 30, [], 30⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1597434706 9663676416 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 1386884 (mod 8388608): B = 1597690450 (mod 9663676416), clock 30, endpoint 21350675 + 129140163 z. -/
def route20 : Chain :=
  ⟨⟨1597690450, 9663676416⟩, 30, [], 30⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1597690450 9663676416 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 1388385 (mod 8388608): B = 1599419602 (mod 9663676416), clock 30, endpoint 64121345 + 387420489 z. -/
def route21 : Chain :=
  ⟨⟨1599419602, 9663676416⟩, 30, [], 30⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1599419602 9663676416 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 1388840 (mod 8388608): B = 1599943762 (mod 9663676416), clock 30, endpoint 192427076 + 1162261467 z. -/
def route22 : Chain :=
  ⟨⟨1599943762, 9663676416⟩, 30, [], 30⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1599943762 9663676416 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 1388958 (mod 8388608): B = 1600079698 (mod 9663676416), clock 30, endpoint 5195972468 + 31381059609 z. -/
def route23 : Chain :=
  ⟨⟨1600079698, 9663676416⟩, 30, [], 30⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1600079698 9663676416 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 1389194 (mod 8388608): B = 1600351570 (mod 9663676416), clock 30, endpoint 192476123 + 1162261467 z. -/
def route24 : Chain :=
  ⟨⟨1600351570, 9663676416⟩, 30, [], 30⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1600351570 9663676416 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 1389458 (mod 8388608): B = 1600655698 (mod 9663676416), clock 30, endpoint 577538102 + 3486784401 z. -/
def route25 : Chain :=
  ⟨⟨1600655698, 9663676416⟩, 30, [], 30⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1600655698 9663676416 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 1390181 (mod 8388608): B = 1601488594 (mod 9663676416), clock 30, endpoint 64204292 + 387420489 z. -/
def route26 : Chain :=
  ⟨⟨1601488594, 9663676416⟩, 30, [], 30⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1601488594 9663676416 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 1390869 (mod 8388608): B = 1602281170 (mod 9663676416), clock 30, endpoint 192708200 + 1162261467 z. -/
def route27 : Chain :=
  ⟨⟨1602281170, 9663676416⟩, 30, [], 30⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1602281170 9663676416 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 1391131 (mod 8388608): B = 1602582994 (mod 9663676416), clock 30, endpoint 64248167 + 387420489 z. -/
def route28 : Chain :=
  ⟨⟨1602582994, 9663676416⟩, 30, [], 30⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1602582994 9663676416 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 1391344 (mod 8388608): B = 1602828370 (mod 9663676416), clock 30, endpoint 21419336 + 129140163 z. -/
def route29 : Chain :=
  ⟨⟨1602828370, 9663676416⟩, 30, [], 30⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1602828370 9663676416 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 1391678 (mod 8388608): B = 1603213138 (mod 9663676416), clock 30, endpoint 7141493 + 43046721 z. -/
def route30 : Chain :=
  ⟨⟨1603213138, 9663676416⟩, 30, [], 30⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1603213138 9663676416 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 1391708 (mod 8388608): B = 1603247698 (mod 9663676416), clock 30, endpoint 64274816 + 387420489 z. -/
def route31 : Chain :=
  ⟨⟨1603247698, 9663676416⟩, 30, [], 30⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1603247698 9663676416 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 1391757 (mod 8388608): B = 1603304146 (mod 9663676416), clock 30, endpoint 7141898 + 43046721 z. -/
def route32 : Chain :=
  ⟨⟨1603304146, 9663676416⟩, 30, [], 30⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1603304146 9663676416 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 1392705 (mod 8388608): B = 1604396242 (mod 9663676416), clock 30, endpoint 578887742 + 3486784401 z. -/
def route33 : Chain :=
  ⟨⟨1604396242, 9663676416⟩, 30, [], 30⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1604396242 9663676416 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 1392751 (mod 8388608): B = 1604449234 (mod 9663676416), clock 30, endpoint 192968954 + 1162261467 z. -/
def route34 : Chain :=
  ⟨⟨1604449234, 9663676416⟩, 30, [], 30⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1604449234 9663676416 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 1392950 (mod 8388608): B = 1604678482 (mod 9663676416), clock 30, endpoint 21444059 + 129140163 z. -/
def route35 : Chain :=
  ⟨⟨1604678482, 9663676416⟩, 30, [], 30⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1604678482 9663676416 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 1393001 (mod 8388608): B = 1604737234 (mod 9663676416), clock 30, endpoint 64334531 + 387420489 z. -/
def route36 : Chain :=
  ⟨⟨1604737234, 9663676416⟩, 30, [], 30⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1604737234 9663676416 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 1393031 (mod 8388608): B = 1604771794 (mod 9663676416), clock 30, endpoint 64335917 + 387420489 z. -/
def route37 : Chain :=
  ⟨⟨1604771794, 9663676416⟩, 30, [], 30⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1604771794 9663676416 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 1393161 (mod 8388608): B = 1604921554 (mod 9663676416), clock 30, endpoint 579077282 + 3486784401 z. -/
def route38 : Chain :=
  ⟨⟨1604921554, 9663676416⟩, 30, [], 30⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1604921554 9663676416 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 1393265 (mod 8388608): B = 1605041362 (mod 9663676416), clock 30, endpoint 579120509 + 3486784401 z. -/
def route39 : Chain :=
  ⟨⟨1605041362, 9663676416⟩, 30, [], 30⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1605041362 9663676416 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 1393408 (mod 8388608): B = 1605206098 (mod 9663676416), clock 30, endpoint 193059983 + 1162261467 z. -/
def route40 : Chain :=
  ⟨⟨1605206098, 9663676416⟩, 30, [], 30⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1605206098 9663676416 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 1393581 (mod 8388608): B = 1605405394 (mod 9663676416), clock 30, endpoint 7151258 + 43046721 z. -/
def route41 : Chain :=
  ⟨⟨1605405394, 9663676416⟩, 30, [], 30⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1605405394 9663676416 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 1393750 (mod 8388608): B = 1605600082 (mod 9663676416), clock 30, endpoint 193107368 + 1162261467 z. -/
def route42 : Chain :=
  ⟨⟨1605600082, 9663676416⟩, 30, [], 30⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1605600082 9663676416 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 1393799 (mod 8388608): B = 1605656530 (mod 9663676416), clock 30, endpoint 64371386 + 387420489 z. -/
def route43 : Chain :=
  ⟨⟨1605656530, 9663676416⟩, 30, [], 30⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1605656530 9663676416 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 1393864 (mod 8388608): B = 1605731410 (mod 9663676416), clock 30, endpoint 193123163 + 1162261467 z. -/
def route44 : Chain :=
  ⟨⟨1605731410, 9663676416⟩, 30, [], 30⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1605731410 9663676416 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 1394019 (mod 8388608): B = 1605909970 (mod 9663676416), clock 30, endpoint 64381547 + 387420489 z. -/
def route45 : Chain :=
  ⟨⟨1605909970, 9663676416⟩, 30, [], 30⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1605909970 9663676416 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 1394286 (mod 8388608): B = 1606217554 (mod 9663676416), clock 30, endpoint 579544895 + 3486784401 z. -/
def route46 : Chain :=
  ⟨⟨1606217554, 9663676416⟩, 30, [], 30⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1606217554 9663676416 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 1394320 (mod 8388608): B = 1606256722 (mod 9663676416), clock 30, endpoint 193186343 + 1162261467 z. -/
def route47 : Chain :=
  ⟨⟨1606256722, 9663676416⟩, 30, [], 30⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1606256722 9663676416 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 1394696 (mod 8388608): B = 1606689874 (mod 9663676416), clock 30, endpoint 64412813 + 387420489 z. -/
def route48 : Chain :=
  ⟨⟨1606689874, 9663676416⟩, 30, [], 30⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1606689874 9663676416 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 1394867 (mod 8388608): B = 1606886866 (mod 9663676416), clock 30, endpoint 193262132 + 1162261467 z. -/
def route49 : Chain :=
  ⟨⟨1606886866, 9663676416⟩, 30, [], 30⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1606886866 9663676416 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 1395270 (mod 8388608): B = 1607351122 (mod 9663676416), clock 30, endpoint 193317968 + 1162261467 z. -/
def route50 : Chain :=
  ⟨⟨1607351122, 9663676416⟩, 30, [], 30⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1607351122 9663676416 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 1395383 (mod 8388608): B = 1607481298 (mod 9663676416), clock 30, endpoint 580000871 + 3486784401 z. -/
def route51 : Chain :=
  ⟨⟨1607481298, 9663676416⟩, 30, [], 30⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1607481298 9663676416 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 1395416 (mod 8388608): B = 1607519314 (mod 9663676416), clock 30, endpoint 580014587 + 3486784401 z. -/
def route52 : Chain :=
  ⟨⟨1607519314, 9663676416⟩, 30, [], 30⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1607519314 9663676416 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 1396079 (mod 8388608): B = 1608283090 (mod 9663676416), clock 30, endpoint 64476686 + 387420489 z. -/
def route53 : Chain :=
  ⟨⟨1608283090, 9663676416⟩, 30, [], 30⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1608283090 9663676416 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 1396395 (mod 8388608): B = 1608647122 (mod 9663676416), clock 30, endpoint 193473839 + 1162261467 z. -/
def route54 : Chain :=
  ⟨⟨1608647122, 9663676416⟩, 30, [], 30⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1608647122 9663676416 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 1396703 (mod 8388608): B = 1609001938 (mod 9663676416), clock 30, endpoint 5224945844 + 31381059609 z. -/
def route55 : Chain :=
  ⟨⟨1609001938, 9663676416⟩, 30, [], 30⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1609001938 9663676416 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 1397059 (mod 8388608): B = 1609412050 (mod 9663676416), clock 30, endpoint 64521947 + 387420489 z. -/
def route56 : Chain :=
  ⟨⟨1609412050, 9663676416⟩, 30, [], 30⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1609412050 9663676416 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 1397183 (mod 8388608): B = 1609554898 (mod 9663676416), clock 30, endpoint 193583018 + 1162261467 z. -/
def route57 : Chain :=
  ⟨⟨1609554898, 9663676416⟩, 30, [], 30⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1609554898 9663676416 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 1397227 (mod 8388608): B = 1609605586 (mod 9663676416), clock 30, endpoint 64529705 + 387420489 z. -/
def route58 : Chain :=
  ⟨⟨1609605586, 9663676416⟩, 30, [], 30⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1609605586 9663676416 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 1397275 (mod 8388608): B = 1609660882 (mod 9663676416), clock 30, endpoint 21510641 + 129140163 z. -/
def route59 : Chain :=
  ⟨⟨1609660882, 9663676416⟩, 30, [], 30⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1609660882 9663676416 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 1397371 (mod 8388608): B = 1609771474 (mod 9663676416), clock 30, endpoint 7170707 + 43046721 z. -/
def route60 : Chain :=
  ⟨⟨1609771474, 9663676416⟩, 30, [], 30⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1609771474 9663676416 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 1398163 (mod 8388608): B = 1610683858 (mod 9663676416), clock 30, endpoint 21524312 + 129140163 z. -/
def route61 : Chain :=
  ⟨⟨1610683858, 9663676416⟩, 30, [], 30⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1610683858 9663676416 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 1398595 (mod 8388608): B = 1611181522 (mod 9663676416), clock 30, endpoint 64592885 + 387420489 z. -/
def route62 : Chain :=
  ⟨⟨1611181522, 9663676416⟩, 30, [], 30⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1611181522 9663676416 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 1399287 (mod 8388608): B = 1611978706 (mod 9663676416), clock 30, endpoint 581623598 + 3486784401 z. -/
def route63 : Chain :=
  ⟨⟨1611978706, 9663676416⟩, 30, [], 30⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1611978706 9663676416 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 1399394 (mod 8388608): B = 1612101970 (mod 9663676416), clock 30, endpoint 193889357 + 1162261467 z. -/
def route64 : Chain :=
  ⟨⟨1612101970, 9663676416⟩, 30, [], 30⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1612101970 9663676416 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 1399432 (mod 8388608): B = 1612145746 (mod 9663676416), clock 30, endpoint 193894622 + 1162261467 z. -/
def route65 : Chain :=
  ⟨⟨1612145746, 9663676416⟩, 30, [], 30⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1612145746 9663676416 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 1399453 (mod 8388608): B = 1612169938 (mod 9663676416), clock 30, endpoint 64632512 + 387420489 z. -/
def route66 : Chain :=
  ⟨⟨1612169938, 9663676416⟩, 30, [], 30⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1612169938 9663676416 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 1399750 (mod 8388608): B = 1612512082 (mod 9663676416), clock 30, endpoint 64646228 + 387420489 z. -/
def route67 : Chain :=
  ⟨⟨1612512082, 9663676416⟩, 30, [], 30⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1612512082 9663676416 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 1400018 (mod 8388608): B = 1612820818 (mod 9663676416), clock 30, endpoint 193975814 + 1162261467 z. -/
def route68 : Chain :=
  ⟨⟨1612820818, 9663676416⟩, 30, [], 30⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1612820818 9663676416 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 1400251 (mod 8388608): B = 1613089234 (mod 9663676416), clock 30, endpoint 64669367 + 387420489 z. -/
def route69 : Chain :=
  ⟨⟨1613089234, 9663676416⟩, 30, [], 30⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1613089234 9663676416 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 1400788 (mod 8388608): B = 1613707858 (mod 9663676416), clock 30, endpoint 194082500 + 1162261467 z. -/
def route70 : Chain :=
  ⟨⟨1613707858, 9663676416⟩, 30, [], 30⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1613707858 9663676416 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 1401118 (mod 8388608): B = 1614088018 (mod 9663676416), clock 30, endpoint 64709408 + 387420489 z. -/
def route71 : Chain :=
  ⟨⟨1614088018, 9663676416⟩, 30, [], 30⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1614088018 9663676416 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 1401480 (mod 8388608): B = 1614505042 (mod 9663676416), clock 30, endpoint 1747605395 + 10460353203 z. -/
def route72 : Chain :=
  ⟨⟨1614505042, 9663676416⟩, 30, [], 30⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1614505042 9663676416 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 1401624 (mod 8388608): B = 1614670930 (mod 9663676416), clock 30, endpoint 582594986 + 3486784401 z. -/
def route73 : Chain :=
  ⟨⟨1614670930, 9663676416⟩, 30, [], 30⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1614670930 9663676416 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 1401688 (mod 8388608): B = 1614744658 (mod 9663676416), clock 30, endpoint 64735733 + 387420489 z. -/
def route74 : Chain :=
  ⟨⟨1614744658, 9663676416⟩, 30, [], 30⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1614744658 9663676416 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 1401810 (mod 8388608): B = 1614885202 (mod 9663676416), clock 30, endpoint 64741367 + 387420489 z. -/
def route75 : Chain :=
  ⟨⟨1614885202, 9663676416⟩, 30, [], 30⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1614885202 9663676416 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 1402456 (mod 8388608): B = 1615629394 (mod 9663676416), clock 30, endpoint 64771202 + 387420489 z. -/
def route76 : Chain :=
  ⟨⟨1615629394, 9663676416⟩, 30, [], 30⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1615629394 9663676416 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 1402494 (mod 8388608): B = 1615673170 (mod 9663676416), clock 30, endpoint 64772957 + 387420489 z. -/
def route77 : Chain :=
  ⟨⟨1615673170, 9663676416⟩, 30, [], 30⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1615673170 9663676416 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 1402694 (mod 8388608): B = 1615903570 (mod 9663676416), clock 30, endpoint 7198022 + 43046721 z. -/
def route78 : Chain :=
  ⟨⟨1615903570, 9663676416⟩, 30, [], 30⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1615903570 9663676416 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 1402783 (mod 8388608): B = 1616006098 (mod 9663676416), clock 30, endpoint 64786304 + 387420489 z. -/
def route79 : Chain :=
  ⟨⟨1616006098, 9663676416⟩, 30, [], 30⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1616006098 9663676416 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 1403011 (mod 8388608): B = 1616268754 (mod 9663676416), clock 30, endpoint 64796834 + 387420489 z. -/
def route80 : Chain :=
  ⟨⟨1616268754, 9663676416⟩, 30, [], 30⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1616268754 9663676416 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 1403456 (mod 8388608): B = 1616781394 (mod 9663676416), clock 30, endpoint 194452157 + 1162261467 z. -/
def route81 : Chain :=
  ⟨⟨1616781394, 9663676416⟩, 30, [], 30⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1616781394 9663676416 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 1403714 (mod 8388608): B = 1617078610 (mod 9663676416), clock 30, endpoint 194487905 + 1162261467 z. -/
def route82 : Chain :=
  ⟨⟨1617078610, 9663676416⟩, 30, [], 30⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1617078610 9663676416 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 1403744 (mod 8388608): B = 1617113170 (mod 9663676416), clock 30, endpoint 194492060 + 1162261467 z. -/
def route83 : Chain :=
  ⟨⟨1617113170, 9663676416⟩, 30, [], 30⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1617113170 9663676416 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 1403846 (mod 8388608): B = 1617230674 (mod 9663676416), clock 30, endpoint 194506193 + 1162261467 z. -/
def route84 : Chain :=
  ⟨⟨1617230674, 9663676416⟩, 30, [], 30⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1617230674 9663676416 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 1404531 (mod 8388608): B = 1618019794 (mod 9663676416), clock 30, endpoint 64867034 + 387420489 z. -/
def route85 : Chain :=
  ⟨⟨1618019794, 9663676416⟩, 30, [], 30⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1618019794 9663676416 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 1404569 (mod 8388608): B = 1618063570 (mod 9663676416), clock 30, endpoint 583819103 + 3486784401 z. -/
def route86 : Chain :=
  ⟨⟨1618063570, 9663676416⟩, 30, [], 30⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1618063570 9663676416 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 1404722 (mod 8388608): B = 1618239826 (mod 9663676416), clock 30, endpoint 194627564 + 1162261467 z. -/
def route87 : Chain :=
  ⟨⟨1618239826, 9663676416⟩, 30, [], 30⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1618239826 9663676416 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 1404759 (mod 8388608): B = 1618282450 (mod 9663676416), clock 30, endpoint 64877564 + 387420489 z. -/
def route88 : Chain :=
  ⟨⟨1618282450, 9663676416⟩, 30, [], 30⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1618282450 9663676416 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 1404814 (mod 8388608): B = 1618345810 (mod 9663676416), clock 30, endpoint 194640311 + 1162261467 z. -/
def route89 : Chain :=
  ⟨⟨1618345810, 9663676416⟩, 30, [], 30⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1618345810 9663676416 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 1405026 (mod 8388608): B = 1618590034 (mod 9663676416), clock 30, endpoint 194669684 + 1162261467 z. -/
def route90 : Chain :=
  ⟨⟨1618590034, 9663676416⟩, 30, [], 30⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1618590034 9663676416 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 1405488 (mod 8388608): B = 1619122258 (mod 9663676416), clock 30, endpoint 64911233 + 387420489 z. -/
def route91 : Chain :=
  ⟨⟨1619122258, 9663676416⟩, 30, [], 30⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1619122258 9663676416 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 1405854 (mod 8388608): B = 1619543890 (mod 9663676416), clock 30, endpoint 584353217 + 3486784401 z. -/
def route92 : Chain :=
  ⟨⟨1619543890, 9663676416⟩, 30, [], 30⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1619543890 9663676416 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 1406046 (mod 8388608): B = 1619765074 (mod 9663676416), clock 30, endpoint 21645668 + 129140163 z. -/
def route93 : Chain :=
  ⟨⟨1619765074, 9663676416⟩, 30, [], 30⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1619765074 9663676416 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 1406666 (mod 8388608): B = 1620479314 (mod 9663676416), clock 30, endpoint 194896910 + 1162261467 z. -/
def route94 : Chain :=
  ⟨⟨1620479314, 9663676416⟩, 30, [], 30⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1620479314 9663676416 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 1406730 (mod 8388608): B = 1620553042 (mod 9663676416), clock 30, endpoint 21656198 + 129140163 z. -/
def route95 : Chain :=
  ⟨⟨1620553042, 9663676416⟩, 30, [], 30⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1620553042 9663676416 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 1407008 (mod 8388608): B = 1620873298 (mod 9663676416), clock 30, endpoint 194944295 + 1162261467 z. -/
def route96 : Chain :=
  ⟨⟨1620873298, 9663676416⟩, 30, [], 30⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1620873298 9663676416 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 1407298 (mod 8388608): B = 1621207378 (mod 9663676416), clock 30, endpoint 584953427 + 3486784401 z. -/
def route97 : Chain :=
  ⟨⟨1621207378, 9663676416⟩, 30, [], 30⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1621207378 9663676416 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 1407589 (mod 8388608): B = 1621542610 (mod 9663676416), clock 30, endpoint 7223141 + 43046721 z. -/
def route98 : Chain :=
  ⟨⟨1621542610, 9663676416⟩, 30, [], 30⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1621542610 9663676416 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 1408067 (mod 8388608): B = 1622093266 (mod 9663676416), clock 30, endpoint 21676781 + 129140163 z. -/
def route99 : Chain :=
  ⟨⟨1622093266, 9663676416⟩, 30, [], 30⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1622093266 9663676416 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 1408241 (mod 8388608): B = 1622293714 (mod 9663676416), clock 30, endpoint 195115130 + 1162261467 z. -/
def route100 : Chain :=
  ⟨⟨1622293714, 9663676416⟩, 30, [], 30⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1622293714 9663676416 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 1408647 (mod 8388608): B = 1622761426 (mod 9663676416), clock 30, endpoint 195171383 + 1162261467 z. -/
def route101 : Chain :=
  ⟨⟨1622761426, 9663676416⟩, 30, [], 30⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1622761426 9663676416 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 1408795 (mod 8388608): B = 1622931922 (mod 9663676416), clock 30, endpoint 65063963 + 387420489 z. -/
def route102 : Chain :=
  ⟨⟨1622931922, 9663676416⟩, 30, [], 30⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1622931922 9663676416 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 1408947 (mod 8388608): B = 1623107026 (mod 9663676416), clock 30, endpoint 65070983 + 387420489 z. -/
def route103 : Chain :=
  ⟨⟨1623107026, 9663676416⟩, 30, [], 30⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1623107026 9663676416 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 1409001 (mod 8388608): B = 1623169234 (mod 9663676416), clock 30, endpoint 195220430 + 1162261467 z. -/
def route104 : Chain :=
  ⟨⟨1623169234, 9663676416⟩, 30, [], 30⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1623169234 9663676416 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 1409088 (mod 8388608): B = 1623269458 (mod 9663676416), clock 30, endpoint 195232484 + 1162261467 z. -/
def route105 : Chain :=
  ⟨⟨1623269458, 9663676416⟩, 30, [], 30⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1623269458 9663676416 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 1409103 (mod 8388608): B = 1623286738 (mod 9663676416), clock 30, endpoint 195234563 + 1162261467 z. -/
def route106 : Chain :=
  ⟨⟨1623286738, 9663676416⟩, 30, [], 30⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1623286738 9663676416 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 1409175 (mod 8388608): B = 1623369682 (mod 9663676416), clock 30, endpoint 65081513 + 387420489 z. -/
def route107 : Chain :=
  ⟨⟨1623369682, 9663676416⟩, 30, [], 30⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1623369682 9663676416 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 1409354 (mod 8388608): B = 1623575890 (mod 9663676416), clock 30, endpoint 195269339 + 1162261467 z. -/
def route108 : Chain :=
  ⟨⟨1623575890, 9663676416⟩, 30, [], 30⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1623575890 9663676416 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 1410471 (mod 8388608): B = 1624862674 (mod 9663676416), clock 30, endpoint 195424103 + 1162261467 z. -/
def route109 : Chain :=
  ⟨⟨1624862674, 9663676416⟩, 30, [], 30⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1624862674 9663676416 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 1410606 (mod 8388608): B = 1625018194 (mod 9663676416), clock 30, endpoint 21715868 + 129140163 z. -/
def route110 : Chain :=
  ⟨⟨1625018194, 9663676416⟩, 30, [], 30⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1625018194 9663676416 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 1410801 (mod 8388608): B = 1625242834 (mod 9663676416), clock 30, endpoint 65156609 + 387420489 z. -/
def route111 : Chain :=
  ⟨⟨1625242834, 9663676416⟩, 30, [], 30⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1625242834 9663676416 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 1410839 (mod 8388608): B = 1625286610 (mod 9663676416), clock 30, endpoint 65158364 + 387420489 z. -/
def route112 : Chain :=
  ⟨⟨1625286610, 9663676416⟩, 30, [], 30⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1625286610 9663676416 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 1411326 (mod 8388608): B = 1625847634 (mod 9663676416), clock 30, endpoint 65180855 + 387420489 z. -/
def route113 : Chain :=
  ⟨⟨1625847634, 9663676416⟩, 30, [], 30⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1625847634 9663676416 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 1411929 (mod 8388608): B = 1626542290 (mod 9663676416), clock 30, endpoint 21736235 + 129140163 z. -/
def route114 : Chain :=
  ⟨⟨1626542290, 9663676416⟩, 30, [], 30⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1626542290 9663676416 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 1412166 (mod 8388608): B = 1626815314 (mod 9663676416), clock 30, endpoint 195658949 + 1162261467 z. -/
def route115 : Chain :=
  ⟨⟨1626815314, 9663676416⟩, 30, [], 30⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1626815314 9663676416 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 1412549 (mod 8388608): B = 1627256530 (mod 9663676416), clock 30, endpoint 65237339 + 387420489 z. -/
def route116 : Chain :=
  ⟨⟨1627256530, 9663676416⟩, 30, [], 30⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1627256530 9663676416 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 1412699 (mod 8388608): B = 1627429330 (mod 9663676416), clock 30, endpoint 65244266 + 387420489 z. -/
def route117 : Chain :=
  ⟨⟨1627429330, 9663676416⟩, 30, [], 30⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1627429330 9663676416 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 1412891 (mod 8388608): B = 1627650514 (mod 9663676416), clock 30, endpoint 65253134 + 387420489 z. -/
def route118 : Chain :=
  ⟨⟨1627650514, 9663676416⟩, 30, [], 30⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1627650514 9663676416 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 1412955 (mod 8388608): B = 1627724242 (mod 9663676416), clock 30, endpoint 21752030 + 129140163 z. -/
def route119 : Chain :=
  ⟨⟨1627724242, 9663676416⟩, 30, [], 30⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1627724242 9663676416 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 1412977 (mod 8388608): B = 1627749586 (mod 9663676416), clock 30, endpoint 195771314 + 1162261467 z. -/
def route120 : Chain :=
  ⟨⟨1627749586, 9663676416⟩, 30, [], 30⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1627749586 9663676416 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 1413599 (mod 8388608): B = 1628466130 (mod 9663676416), clock 30, endpoint 587572481 + 3486784401 z. -/
def route121 : Chain :=
  ⟨⟨1628466130, 9663676416⟩, 30, [], 30⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1628466130 9663676416 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 1414117 (mod 8388608): B = 1629062866 (mod 9663676416), clock 30, endpoint 195929264 + 1162261467 z. -/
def route122 : Chain :=
  ⟨⟨1629062866, 9663676416⟩, 30, [], 30⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1629062866 9663676416 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 1414247 (mod 8388608): B = 1629212626 (mod 9663676416), clock 30, endpoint 21771920 + 129140163 z. -/
def route123 : Chain :=
  ⟨⟨1629212626, 9663676416⟩, 30, [], 30⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1629212626 9663676416 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 1414594 (mod 8388608): B = 1629612370 (mod 9663676416), clock 30, endpoint 65331785 + 387420489 z. -/
def route124 : Chain :=
  ⟨⟨1629612370, 9663676416⟩, 30, [], 30⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1629612370 9663676416 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 1415218 (mod 8388608): B = 1630331218 (mod 9663676416), clock 30, endpoint 588245429 + 3486784401 z. -/
def route125 : Chain :=
  ⟨⟨1630331218, 9663676416⟩, 30, [], 30⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1630331218 9663676416 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 1415582 (mod 8388608): B = 1630750546 (mod 9663676416), clock 30, endpoint 65377415 + 387420489 z. -/
def route126 : Chain :=
  ⟨⟨1630750546, 9663676416⟩, 30, [], 30⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1630750546 9663676416 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 1415727 (mod 8388608): B = 1630917586 (mod 9663676416), clock 30, endpoint 588457001 + 3486784401 z. -/
def route127 : Chain :=
  ⟨⟨1630917586, 9663676416⟩, 30, [], 30⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1630917586 9663676416 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 1415957 (mod 8388608): B = 1631182546 (mod 9663676416), clock 30, endpoint 21798245 + 129140163 z. -/
def route128 : Chain :=
  ⟨⟨1631182546, 9663676416⟩, 30, [], 30⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1631182546 9663676416 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 1415986 (mod 8388608): B = 1631215954 (mod 9663676416), clock 30, endpoint 196188218 + 1162261467 z. -/
def route129 : Chain :=
  ⟨⟨1631215954, 9663676416⟩, 30, [], 30⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1631215954 9663676416 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 1416392 (mod 8388608): B = 1631683666 (mod 9663676416), clock 30, endpoint 196244471 + 1162261467 z. -/
def route130 : Chain :=
  ⟨⟨1631683666, 9663676416⟩, 30, [], 30⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1631683666 9663676416 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 1416692 (mod 8388608): B = 1632029266 (mod 9663676416), clock 30, endpoint 65428679 + 387420489 z. -/
def route131 : Chain :=
  ⟨⟨1632029266, 9663676416⟩, 30, [], 30⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1632029266 9663676416 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 1416942 (mod 8388608): B = 1632317266 (mod 9663676416), clock 30, endpoint 196320674 + 1162261467 z. -/
def route132 : Chain :=
  ⟨⟨1632317266, 9663676416⟩, 30, [], 30⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1632317266 9663676416 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 1416965 (mod 8388608): B = 1632343762 (mod 9663676416), clock 30, endpoint 7271255 + 43046721 z. -/
def route133 : Chain :=
  ⟨⟨1632343762, 9663676416⟩, 30, [], 30⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1632343762 9663676416 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 1416983 (mod 8388608): B = 1632364498 (mod 9663676416), clock 30, endpoint 21814040 + 129140163 z. -/
def route134 : Chain :=
  ⟨⟨1632364498, 9663676416⟩, 30, [], 30⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1632364498 9663676416 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 1417076 (mod 8388608): B = 1632471634 (mod 9663676416), clock 30, endpoint 196339241 + 1162261467 z. -/
def route135 : Chain :=
  ⟨⟨1632471634, 9663676416⟩, 30, [], 30⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1632471634 9663676416 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 1417528 (mod 8388608): B = 1632992338 (mod 9663676416), clock 30, endpoint 65467289 + 387420489 z. -/
def route136 : Chain :=
  ⟨⟨1632992338, 9663676416⟩, 30, [], 30⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1632992338 9663676416 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 1417832 (mod 8388608): B = 1633342546 (mod 9663676416), clock 30, endpoint 65481329 + 387420489 z. -/
def route137 : Chain :=
  ⟨⟨1633342546, 9663676416⟩, 30, [], 30⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1633342546 9663676416 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 1417976 (mod 8388608): B = 1633508434 (mod 9663676416), clock 30, endpoint 65487980 + 387420489 z. -/
def route138 : Chain :=
  ⟨⟨1633508434, 9663676416⟩, 30, [], 30⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1633508434 9663676416 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 1418022 (mod 8388608): B = 1633561426 (mod 9663676416), clock 30, endpoint 65490104 + 387420489 z. -/
def route139 : Chain :=
  ⟨⟨1633561426, 9663676416⟩, 30, [], 30⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1633561426 9663676416 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 1418391 (mod 8388608): B = 1633986514 (mod 9663676416), clock 30, endpoint 196521437 + 1162261467 z. -/
def route140 : Chain :=
  ⟨⟨1633986514, 9663676416⟩, 30, [], 30⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1633986514 9663676416 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 1418577 (mod 8388608): B = 1634200786 (mod 9663676416), clock 30, endpoint 65515736 + 387420489 z. -/
def route141 : Chain :=
  ⟨⟨1634200786, 9663676416⟩, 30, [], 30⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1634200786 9663676416 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 1419128 (mod 8388608): B = 1634835538 (mod 9663676416), clock 30, endpoint 196623551 + 1162261467 z. -/
def route142 : Chain :=
  ⟨⟨1634835538, 9663676416⟩, 30, [], 30⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1634835538 9663676416 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 1419527 (mod 8388608): B = 1635295186 (mod 9663676416), clock 30, endpoint 65559611 + 387420489 z. -/
def route143 : Chain :=
  ⟨⟨1635295186, 9663676416⟩, 30, [], 30⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1635295186 9663676416 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 1421064 (mod 8388608): B = 1637065810 (mod 9663676416), clock 30, endpoint 196891787 + 1162261467 z. -/
def route144 : Chain :=
  ⟨⟨1637065810, 9663676416⟩, 30, [], 30⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1637065810 9663676416 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 1421541 (mod 8388608): B = 1637615314 (mod 9663676416), clock 30, endpoint 65652626 + 387420489 z. -/
def route145 : Chain :=
  ⟨⟨1637615314, 9663676416⟩, 30, [], 30⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1637615314 9663676416 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 1422947 (mod 8388608): B = 1639235026 (mod 9663676416), clock 30, endpoint 65717561 + 387420489 z. -/
def route146 : Chain :=
  ⟨⟨1639235026, 9663676416⟩, 30, [], 30⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1639235026 9663676416 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 1423134 (mod 8388608): B = 1639450450 (mod 9663676416), clock 30, endpoint 1774607312 + 10460353203 z. -/
def route147 : Chain :=
  ⟨⟨1639450450, 9663676416⟩, 30, [], 30⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1639450450 9663676416 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 1423942 (mod 8388608): B = 1640381266 (mod 9663676416), clock 30, endpoint 65763515 + 387420489 z. -/
def route148 : Chain :=
  ⟨⟨1640381266, 9663676416⟩, 30, [], 30⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1640381266 9663676416 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 1424095 (mod 8388608): B = 1640557522 (mod 9663676416), clock 30, endpoint 65770580 + 387420489 z. -/
def route149 : Chain :=
  ⟨⟨1640557522, 9663676416⟩, 30, [], 30⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1640557522 9663676416 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 1424415 (mod 8388608): B = 1640926162 (mod 9663676416), clock 30, endpoint 197356076 + 1162261467 z. -/
def route150 : Chain :=
  ⟨⟨1640926162, 9663676416⟩, 30, [], 30⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1640926162 9663676416 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 1424697 (mod 8388608): B = 1641251026 (mod 9663676416), clock 30, endpoint 21932795 + 129140163 z. -/
def route151 : Chain :=
  ⟨⟨1641251026, 9663676416⟩, 30, [], 30⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1641251026 9663676416 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 1424707 (mod 8388608): B = 1641262546 (mod 9663676416), clock 30, endpoint 197396534 + 1162261467 z. -/
def route152 : Chain :=
  ⟨⟨1641262546, 9663676416⟩, 30, [], 30⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1641262546 9663676416 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 1426137 (mod 8388608): B = 1642909906 (mod 9663676416), clock 30, endpoint 65864888 + 387420489 z. -/
def route153 : Chain :=
  ⟨⟨1642909906, 9663676416⟩, 30, [], 30⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1642909906 9663676416 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 1426138 (mod 8388608): B = 1642911058 (mod 9663676416), clock 30, endpoint 1778353211 + 10460353203 z. -/
def route154 : Chain :=
  ⟨⟨1642911058, 9663676416⟩, 30, [], 30⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1642911058 9663676416 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 1426405 (mod 8388608): B = 1643218642 (mod 9663676416), clock 30, endpoint 65877266 + 387420489 z. -/
def route155 : Chain :=
  ⟨⟨1643218642, 9663676416⟩, 30, [], 30⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1643218642 9663676416 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 1427343 (mod 8388608): B = 1644299218 (mod 9663676416), clock 30, endpoint 21973529 + 129140163 z. -/
def route156 : Chain :=
  ⟨⟨1644299218, 9663676416⟩, 30, [], 30⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1644299218 9663676416 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 1428331 (mod 8388608): B = 1645437394 (mod 9663676416), clock 30, endpoint 21988739 + 129140163 z. -/
def route157 : Chain :=
  ⟨⟨1645437394, 9663676416⟩, 30, [], 30⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1645437394 9663676416 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 1429759 (mod 8388608): B = 1647082450 (mod 9663676416), clock 30, endpoint 198096500 + 1162261467 z. -/
def route158 : Chain :=
  ⟨⟨1647082450, 9663676416⟩, 30, [], 30⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1647082450 9663676416 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 1430445 (mod 8388608): B = 1647872722 (mod 9663676416), clock 30, endpoint 198191549 + 1162261467 z. -/
def route159 : Chain :=
  ⟨⟨1647872722, 9663676416⟩, 30, [], 30⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1647872722 9663676416 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 1430991 (mod 8388608): B = 1648501714 (mod 9663676416), clock 30, endpoint 22029689 + 129140163 z. -/
def route160 : Chain :=
  ⟨⟨1648501714, 9663676416⟩, 30, [], 30⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1648501714 9663676416 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 1431141 (mod 8388608): B = 1648674514 (mod 9663676416), clock 30, endpoint 594863939 + 3486784401 z. -/
def route161 : Chain :=
  ⟨⟨1648674514, 9663676416⟩, 30, [], 30⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1648674514 9663676416 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 1431438 (mod 8388608): B = 1649016658 (mod 9663676416), clock 30, endpoint 198329129 + 1162261467 z. -/
def route162 : Chain :=
  ⟨⟨1649016658, 9663676416⟩, 30, [], 30⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1649016658 9663676416 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 1431840 (mod 8388608): B = 1649479762 (mod 9663676416), clock 30, endpoint 66128276 + 387420489 z. -/
def route163 : Chain :=
  ⟨⟨1649479762, 9663676416⟩, 30, [], 30⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1649479762 9663676416 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 1432085 (mod 8388608): B = 1649762002 (mod 9663676416), clock 30, endpoint 7348844 + 43046721 z. -/
def route164 : Chain :=
  ⟨⟨1649762002, 9663676416⟩, 30, [], 30⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1649762002 9663676416 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 1432224 (mod 8388608): B = 1649922130 (mod 9663676416), clock 30, endpoint 198438032 + 1162261467 z. -/
def route165 : Chain :=
  ⟨⟨1649922130, 9663676416⟩, 30, [], 30⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1649922130 9663676416 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 1432670 (mod 8388608): B = 1650435922 (mod 9663676416), clock 30, endpoint 198499826 + 1162261467 z. -/
def route166 : Chain :=
  ⟨⟨1650435922, 9663676416⟩, 30, [], 30⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1650435922 9663676416 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 1432815 (mod 8388608): B = 1650602962 (mod 9663676416), clock 30, endpoint 22057769 + 129140163 z. -/
def route167 : Chain :=
  ⟨⟨1650602962, 9663676416⟩, 30, [], 30⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1650602962 9663676416 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 1433012 (mod 8388608): B = 1650829906 (mod 9663676416), clock 30, endpoint 22060802 + 129140163 z. -/
def route168 : Chain :=
  ⟨⟨1650829906, 9663676416⟩, 30, [], 30⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1650829906 9663676416 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 1433043 (mod 8388608): B = 1650865618 (mod 9663676416), clock 30, endpoint 22061279 + 129140163 z. -/
def route169 : Chain :=
  ⟨⟨1650865618, 9663676416⟩, 30, [], 30⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1650865618 9663676416 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 1433126 (mod 8388608): B = 1650961234 (mod 9663676416), clock 30, endpoint 22062557 + 129140163 z. -/
def route170 : Chain :=
  ⟨⟨1650961234, 9663676416⟩, 30, [], 30⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1650961234 9663676416 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 1433208 (mod 8388608): B = 1651055698 (mod 9663676416), clock 30, endpoint 66191456 + 387420489 z. -/
def route171 : Chain :=
  ⟨⟨1651055698, 9663676416⟩, 30, [], 30⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1651055698 9663676416 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 1433354 (mod 8388608): B = 1651223890 (mod 9663676416), clock 30, endpoint 22066067 + 129140163 z. -/
def route172 : Chain :=
  ⟨⟨1651223890, 9663676416⟩, 30, [], 30⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1651223890 9663676416 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 1433360 (mod 8388608): B = 1651230802 (mod 9663676416), clock 30, endpoint 66198476 + 387420489 z. -/
def route173 : Chain :=
  ⟨⟨1651230802, 9663676416⟩, 30, [], 30⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1651230802 9663676416 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 1433486 (mod 8388608): B = 1651375954 (mod 9663676416), clock 30, endpoint 1787515958 + 10460353203 z. -/
def route174 : Chain :=
  ⟨⟨1651375954, 9663676416⟩, 30, [], 30⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1651375954 9663676416 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 1433512 (mod 8388608): B = 1651405906 (mod 9663676416), clock 30, endpoint 66205496 + 387420489 z. -/
def route175 : Chain :=
  ⟨⟨1651405906, 9663676416⟩, 30, [], 30⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1651405906 9663676416 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 1433839 (mod 8388608): B = 1651782610 (mod 9663676416), clock 30, endpoint 595985384 + 3486784401 z. -/
def route176 : Chain :=
  ⟨⟨1651782610, 9663676416⟩, 30, [], 30⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1651782610 9663676416 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 1433843 (mod 8388608): B = 1651787218 (mod 9663676416), clock 30, endpoint 198662348 + 1162261467 z. -/
def route177 : Chain :=
  ⟨⟨1651787218, 9663676416⟩, 30, [], 30⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1651787218 9663676416 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 1434036 (mod 8388608): B = 1652009554 (mod 9663676416), clock 30, endpoint 66229697 + 387420489 z. -/
def route178 : Chain :=
  ⟨⟨1652009554, 9663676416⟩, 30, [], 30⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1652009554 9663676416 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 1434238 (mod 8388608): B = 1652242258 (mod 9663676416), clock 30, endpoint 198717077 + 1162261467 z. -/
def route179 : Chain :=
  ⟨⟨1652242258, 9663676416⟩, 30, [], 30⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1652242258 9663676416 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 1434381 (mod 8388608): B = 1652406994 (mod 9663676416), clock 30, endpoint 22081877 + 129140163 z. -/
def route180 : Chain :=
  ⟨⟨1652406994, 9663676416⟩, 30, [], 30⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1652406994 9663676416 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 1434580 (mod 8388608): B = 1652636242 (mod 9663676416), clock 30, endpoint 198764462 + 1162261467 z. -/
def route181 : Chain :=
  ⟨⟨1652636242, 9663676416⟩, 30, [], 30⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1652636242 9663676416 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 1435239 (mod 8388608): B = 1653395410 (mod 9663676416), clock 30, endpoint 198855767 + 1162261467 z. -/
def route182 : Chain :=
  ⟨⟨1653395410, 9663676416⟩, 30, [], 30⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1653395410 9663676416 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 1435287 (mod 8388608): B = 1653450706 (mod 9663676416), clock 30, endpoint 198862418 + 1162261467 z. -/
def route183 : Chain :=
  ⟨⟨1653450706, 9663676416⟩, 30, [], 30⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1653450706 9663676416 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 1435694 (mod 8388608): B = 1653919570 (mod 9663676416), clock 30, endpoint 5370807809 + 31381059609 z. -/
def route184 : Chain :=
  ⟨⟨1653919570, 9663676416⟩, 30, [], 30⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1653919570 9663676416 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 1436190 (mod 8388608): B = 1654490962 (mod 9663676416), clock 30, endpoint 22109726 + 129140163 z. -/
def route185 : Chain :=
  ⟨⟨1654490962, 9663676416⟩, 30, [], 30⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1654490962 9663676416 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 1436798 (mod 8388608): B = 1655191378 (mod 9663676416), clock 30, endpoint 22119086 + 129140163 z. -/
def route186 : Chain :=
  ⟨⟨1655191378, 9663676416⟩, 30, [], 30⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1655191378 9663676416 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 1437032 (mod 8388608): B = 1655460946 (mod 9663676416), clock 30, endpoint 199104191 + 1162261467 z. -/
def route187 : Chain :=
  ⟨⟨1655460946, 9663676416⟩, 30, [], 30⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1655460946 9663676416 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 1437442 (mod 8388608): B = 1655933266 (mod 9663676416), clock 30, endpoint 597482993 + 3486784401 z. -/
def route188 : Chain :=
  ⟨⟨1655933266, 9663676416⟩, 30, [], 30⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1655933266 9663676416 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 1437448 (mod 8388608): B = 1655940178 (mod 9663676416), clock 30, endpoint 597485486 + 3486784401 z. -/
def route189 : Chain :=
  ⟨⟨1655940178, 9663676416⟩, 30, [], 30⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1655940178 9663676416 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 1438815 (mod 8388608): B = 1657514962 (mod 9663676416), clock 30, endpoint 598053689 + 3486784401 z. -/
def route190 : Chain :=
  ⟨⟨1657514962, 9663676416⟩, 30, [], 30⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1657514962 9663676416 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 1438962 (mod 8388608): B = 1657684306 (mod 9663676416), clock 30, endpoint 598114793 + 3486784401 z. -/
def route191 : Chain :=
  ⟨⟨1657684306, 9663676416⟩, 30, [], 30⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1657684306 9663676416 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 1439574 (mod 8388608): B = 1658389330 (mod 9663676416), clock 30, endpoint 199456391 + 1162261467 z. -/
def route192 : Chain :=
  ⟨⟨1658389330, 9663676416⟩, 30, [], 30⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1658389330 9663676416 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 1439957 (mod 8388608): B = 1658830546 (mod 9663676416), clock 30, endpoint 66503153 + 387420489 z. -/
def route193 : Chain :=
  ⟨⟨1658830546, 9663676416⟩, 30, [], 30⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1658830546 9663676416 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 1440497 (mod 8388608): B = 1659452626 (mod 9663676416), clock 30, endpoint 66528092 + 387420489 z. -/
def route194 : Chain :=
  ⟨⟨1659452626, 9663676416⟩, 30, [], 30⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1659452626 9663676416 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 1440904 (mod 8388608): B = 1659921490 (mod 9663676416), clock 30, endpoint 199640666 + 1162261467 z. -/
def route195 : Chain :=
  ⟨⟨1659921490, 9663676416⟩, 30, [], 30⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1659921490 9663676416 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 1440914 (mod 8388608): B = 1659933010 (mod 9663676416), clock 30, endpoint 66547352 + 387420489 z. -/
def route196 : Chain :=
  ⟨⟨1659933010, 9663676416⟩, 30, [], 30⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1659933010 9663676416 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 1441208 (mod 8388608): B = 1660271698 (mod 9663676416), clock 30, endpoint 199682786 + 1162261467 z. -/
def route197 : Chain :=
  ⟨⟨1660271698, 9663676416⟩, 30, [], 30⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1660271698 9663676416 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 1441223 (mod 8388608): B = 1660288978 (mod 9663676416), clock 30, endpoint 199684865 + 1162261467 z. -/
def route198 : Chain :=
  ⟨⟨1660288978, 9663676416⟩, 30, [], 30⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1660288978 9663676416 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 1441439 (mod 8388608): B = 1660537810 (mod 9663676416), clock 30, endpoint 66571598 + 387420489 z. -/
def route199 : Chain :=
  ⟨⟨1660537810, 9663676416⟩, 30, [], 30⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1660537810 9663676416 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 1441451 (mod 8388608): B = 1660551634 (mod 9663676416), clock 30, endpoint 199716455 + 1162261467 z. -/
def route200 : Chain :=
  ⟨⟨1660551634, 9663676416⟩, 30, [], 30⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1660551634 9663676416 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 1441702 (mod 8388608): B = 1660840786 (mod 9663676416), clock 30, endpoint 199751231 + 1162261467 z. -/
def route201 : Chain :=
  ⟨⟨1660840786, 9663676416⟩, 30, [], 30⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1660840786 9663676416 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 1442612 (mod 8388608): B = 1661889106 (mod 9663676416), clock 30, endpoint 22208591 + 129140163 z. -/
def route202 : Chain :=
  ⟨⟨1661889106, 9663676416⟩, 30, [], 30⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1661889106 9663676416 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 1442631 (mod 8388608): B = 1661910994 (mod 9663676416), clock 30, endpoint 66626651 + 387420489 z. -/
def route203 : Chain :=
  ⟨⟨1661910994, 9663676416⟩, 30, [], 30⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1661910994 9663676416 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 1442787 (mod 8388608): B = 1662090706 (mod 9663676416), clock 30, endpoint 7403762 + 43046721 z. -/
def route204 : Chain :=
  ⟨⟨1662090706, 9663676416⟩, 30, [], 30⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1662090706 9663676416 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 1442807 (mod 8388608): B = 1662113746 (mod 9663676416), clock 30, endpoint 66634778 + 387420489 z. -/
def route205 : Chain :=
  ⟨⟨1662113746, 9663676416⟩, 30, [], 30⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1662113746 9663676416 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 1443047 (mod 8388608): B = 1662390226 (mod 9663676416), clock 30, endpoint 199937585 + 1162261467 z. -/
def route206 : Chain :=
  ⟨⟨1662390226, 9663676416⟩, 30, [], 30⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1662390226 9663676416 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 1443593 (mod 8388608): B = 1663019218 (mod 9663676416), clock 30, endpoint 22223693 + 129140163 z. -/
def route207 : Chain :=
  ⟨⟨1663019218, 9663676416⟩, 30, [], 30⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1663019218 9663676416 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 1443754 (mod 8388608): B = 1663204690 (mod 9663676416), clock 30, endpoint 600106619 + 3486784401 z. -/
def route208 : Chain :=
  ⟨⟨1663204690, 9663676416⟩, 30, [], 30⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1663204690 9663676416 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 1444053 (mod 8388608): B = 1663549138 (mod 9663676416), clock 30, endpoint 200076968 + 1162261467 z. -/
def route209 : Chain :=
  ⟨⟨1663549138, 9663676416⟩, 30, [], 30⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1663549138 9663676416 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 1444201 (mod 8388608): B = 1663719634 (mod 9663676416), clock 30, endpoint 22233053 + 129140163 z. -/
def route210 : Chain :=
  ⟨⟨1663719634, 9663676416⟩, 30, [], 30⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1663719634 9663676416 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 1444505 (mod 8388608): B = 1664069842 (mod 9663676416), clock 30, endpoint 22237733 + 129140163 z. -/
def route211 : Chain :=
  ⟨⟨1664069842, 9663676416⟩, 30, [], 30⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1664069842 9663676416 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 1444522 (mod 8388608): B = 1664089426 (mod 9663676416), clock 30, endpoint 200141948 + 1162261467 z. -/
def route212 : Chain :=
  ⟨⟨1664089426, 9663676416⟩, 30, [], 30⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1664089426 9663676416 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 1444771 (mod 8388608): B = 1664376274 (mod 9663676416), clock 30, endpoint 22241828 + 129140163 z. -/
def route213 : Chain :=
  ⟨⟨1664376274, 9663676416⟩, 30, [], 30⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1664376274 9663676416 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 1444902 (mod 8388608): B = 1664527186 (mod 9663676416), clock 30, endpoint 1801751384 + 10460353203 z. -/
def route214 : Chain :=
  ⟨⟨1664527186, 9663676416⟩, 30, [], 30⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1664527186 9663676416 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 1445119 (mod 8388608): B = 1664777170 (mod 9663676416), clock 30, endpoint 200224664 + 1162261467 z. -/
def route215 : Chain :=
  ⟨⟨1664777170, 9663676416⟩, 30, [], 30⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1664777170 9663676416 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 1445317 (mod 8388608): B = 1665005266 (mod 9663676416), clock 30, endpoint 22250234 + 129140163 z. -/
def route216 : Chain :=
  ⟨⟨1665005266, 9663676416⟩, 30, [], 30⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1665005266 9663676416 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 1445485 (mod 8388608): B = 1665198802 (mod 9663676416), clock 30, endpoint 2472536 + 14348907 z. -/
def route217 : Chain :=
  ⟨⟨1665198802, 9663676416⟩, 30, [], 30⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1665198802 9663676416 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 1445744 (mod 8388608): B = 1665497170 (mod 9663676416), clock 30, endpoint 7418936 + 43046721 z. -/
def route218 : Chain :=
  ⟨⟨1665497170, 9663676416⟩, 30, [], 30⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1665497170 9663676416 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 1446086 (mod 8388608): B = 1665891154 (mod 9663676416), clock 30, endpoint 7420691 + 43046721 z. -/
def route219 : Chain :=
  ⟨⟨1665891154, 9663676416⟩, 30, [], 30⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1665891154 9663676416 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 1446091 (mod 8388608): B = 1665896914 (mod 9663676416), clock 30, endpoint 66786446 + 387420489 z. -/
def route220 : Chain :=
  ⟨⟨1665896914, 9663676416⟩, 30, [], 30⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1665896914 9663676416 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 1446151 (mod 8388608): B = 1665966034 (mod 9663676416), clock 30, endpoint 66789218 + 387420489 z. -/
def route221 : Chain :=
  ⟨⟨1665966034, 9663676416⟩, 30, [], 30⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1665966034 9663676416 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 1446531 (mod 8388608): B = 1666403794 (mod 9663676416), clock 30, endpoint 200420300 + 1162261467 z. -/
def route222 : Chain :=
  ⟨⟨1666403794, 9663676416⟩, 30, [], 30⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1666403794 9663676416 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 1446567 (mod 8388608): B = 1666445266 (mod 9663676416), clock 30, endpoint 601275863 + 3486784401 z. -/
def route223 : Chain :=
  ⟨⟨1666445266, 9663676416⟩, 30, [], 30⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1666445266 9663676416 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 1447210 (mod 8388608): B = 1667186002 (mod 9663676416), clock 30, endpoint 200514377 + 1162261467 z. -/
def route224 : Chain :=
  ⟨⟨1667186002, 9663676416⟩, 30, [], 30⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1667186002 9663676416 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 1447764 (mod 8388608): B = 1667824210 (mod 9663676416), clock 30, endpoint 200591135 + 1162261467 z. -/
def route225 : Chain :=
  ⟨⟨1667824210, 9663676416⟩, 30, [], 30⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1667824210 9663676416 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 1448039 (mod 8388608): B = 1668141010 (mod 9663676416), clock 30, endpoint 22292138 + 129140163 z. -/
def route226 : Chain :=
  ⟨⟨1668141010, 9663676416⟩, 30, [], 30⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1668141010 9663676416 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 1448077 (mod 8388608): B = 1668184786 (mod 9663676416), clock 30, endpoint 22292723 + 129140163 z. -/
def route227 : Chain :=
  ⟨⟨1668184786, 9663676416⟩, 30, [], 30⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1668184786 9663676416 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 1448302 (mod 8388608): B = 1668443986 (mod 9663676416), clock 30, endpoint 200665676 + 1162261467 z. -/
def route228 : Chain :=
  ⟨⟨1668443986, 9663676416⟩, 30, [], 30⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1668443986 9663676416 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 1448419 (mod 8388608): B = 1668578770 (mod 9663676416), clock 30, endpoint 22297988 + 129140163 z. -/
def route229 : Chain :=
  ⟨⟨1668578770, 9663676416⟩, 30, [], 30⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1668578770 9663676416 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 1448584 (mod 8388608): B = 1668768850 (mod 9663676416), clock 30, endpoint 66901583 + 387420489 z. -/
def route230 : Chain :=
  ⟨⟨1668768850, 9663676416⟩, 30, [], 30⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1668768850 9663676416 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 1449078 (mod 8388608): B = 1669337938 (mod 9663676416), clock 30, endpoint 66924398 + 387420489 z. -/
def route231 : Chain :=
  ⟨⟨1669337938, 9663676416⟩, 30, [], 30⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1669337938 9663676416 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 1449192 (mod 8388608): B = 1669469266 (mod 9663676416), clock 30, endpoint 66929663 + 387420489 z. -/
def route232 : Chain :=
  ⟨⟨1669469266, 9663676416⟩, 30, [], 30⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1669469266 9663676416 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 1449860 (mod 8388608): B = 1670238802 (mod 9663676416), clock 30, endpoint 200881541 + 1162261467 z. -/
def route233 : Chain :=
  ⟨⟨1670238802, 9663676416⟩, 30, [], 30⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1670238802 9663676416 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 1450005 (mod 8388608): B = 1670405842 (mod 9663676416), clock 30, endpoint 22322405 + 129140163 z. -/
def route234 : Chain :=
  ⟨⟨1670405842, 9663676416⟩, 30, [], 30⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1670405842 9663676416 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 1450294 (mod 8388608): B = 1670738770 (mod 9663676416), clock 30, endpoint 66980558 + 387420489 z. -/
def route235 : Chain :=
  ⟨⟨1670738770, 9663676416⟩, 30, [], 30⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1670738770 9663676416 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 1450711 (mod 8388608): B = 1671219154 (mod 9663676416), clock 30, endpoint 66999818 + 387420489 z. -/
def route236 : Chain :=
  ⟨⟨1671219154, 9663676416⟩, 30, [], 30⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1671219154 9663676416 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 1450967 (mod 8388608): B = 1671514066 (mod 9663676416), clock 30, endpoint 201034919 + 1162261467 z. -/
def route237 : Chain :=
  ⟨⟨1671514066, 9663676416⟩, 30, [], 30⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1671514066 9663676416 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 1451210 (mod 8388608): B = 1671794002 (mod 9663676416), clock 30, endpoint 201068588 + 1162261467 z. -/
def route238 : Chain :=
  ⟨⟨1671794002, 9663676416⟩, 30, [], 30⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1671794002 9663676416 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 1451223 (mod 8388608): B = 1671808978 (mod 9663676416), clock 30, endpoint 201070388 + 1162261467 z. -/
def route239 : Chain :=
  ⟨⟨1671808978, 9663676416⟩, 30, [], 30⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1671808978 9663676416 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 1451558 (mod 8388608): B = 1672194898 (mod 9663676416), clock 30, endpoint 7448771 + 43046721 z. -/
def route240 : Chain :=
  ⟨⟨1672194898, 9663676416⟩, 30, [], 30⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1672194898 9663676416 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 1451679 (mod 8388608): B = 1672334290 (mod 9663676416), clock 30, endpoint 201133568 + 1162261467 z. -/
def route241 : Chain :=
  ⟨⟨1672334290, 9663676416⟩, 30, [], 30⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1672334290 9663676416 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 1452234 (mod 8388608): B = 1672973650 (mod 9663676416), clock 30, endpoint 201210464 + 1162261467 z. -/
def route242 : Chain :=
  ⟨⟨1672973650, 9663676416⟩, 30, [], 30⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1672973650 9663676416 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 1452690 (mod 8388608): B = 1673498962 (mod 9663676416), clock 30, endpoint 201273644 + 1162261467 z. -/
def route243 : Chain :=
  ⟨⟨1673498962, 9663676416⟩, 30, [], 30⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1673498962 9663676416 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 1452864 (mod 8388608): B = 1673699410 (mod 9663676416), clock 30, endpoint 201297752 + 1162261467 z. -/
def route244 : Chain :=
  ⟨⟨1673699410, 9663676416⟩, 30, [], 30⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1673699410 9663676416 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 1453108 (mod 8388608): B = 1673980498 (mod 9663676416), clock 30, endpoint 201331559 + 1162261467 z. -/
def route245 : Chain :=
  ⟨⟨1673980498, 9663676416⟩, 30, [], 30⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1673980498 9663676416 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 1453435 (mod 8388608): B = 1674357202 (mod 9663676416), clock 30, endpoint 22375208 + 129140163 z. -/
def route246 : Chain :=
  ⟨⟨1674357202, 9663676416⟩, 30, [], 30⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1674357202 9663676416 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 1453910 (mod 8388608): B = 1674904402 (mod 9663676416), clock 30, endpoint 604328033 + 3486784401 z. -/
def route247 : Chain :=
  ⟨⟨1674904402, 9663676416⟩, 30, [], 30⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1674904402 9663676416 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 1454174 (mod 8388608): B = 1675208530 (mod 9663676416), clock 30, endpoint 201479258 + 1162261467 z. -/
def route248 : Chain :=
  ⟨⟨1675208530, 9663676416⟩, 30, [], 30⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1675208530 9663676416 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 1454376 (mod 8388608): B = 1675441234 (mod 9663676416), clock 30, endpoint 604521731 + 3486784401 z. -/
def route249 : Chain :=
  ⟨⟨1675441234, 9663676416⟩, 30, [], 30⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1675441234 9663676416 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 1454763 (mod 8388608): B = 1675887058 (mod 9663676416), clock 30, endpoint 67186955 + 387420489 z. -/
def route250 : Chain :=
  ⟨⟨1675887058, 9663676416⟩, 30, [], 30⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1675887058 9663676416 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 1454910 (mod 8388608): B = 1676056402 (mod 9663676416), clock 30, endpoint 22397915 + 129140163 z. -/
def route251 : Chain :=
  ⟨⟨1676056402, 9663676416⟩, 30, [], 30⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1676056402 9663676416 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 1456111 (mod 8388608): B = 1677439954 (mod 9663676416), clock 30, endpoint 7472135 + 43046721 z. -/
def route252 : Chain :=
  ⟨⟨1677439954, 9663676416⟩, 30, [], 30⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1677439954 9663676416 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 1456193 (mod 8388608): B = 1677534418 (mod 9663676416), clock 30, endpoint 201758993 + 1162261467 z. -/
def route253 : Chain :=
  ⟨⟨1677534418, 9663676416⟩, 30, [], 30⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1677534418 9663676416 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 1456291 (mod 8388608): B = 1677647314 (mod 9663676416), clock 30, endpoint 67257524 + 387420489 z. -/
def route254 : Chain :=
  ⟨⟨1677647314, 9663676416⟩, 30, [], 30⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1677647314 9663676416 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 1456489 (mod 8388608): B = 1677875410 (mod 9663676416), clock 30, endpoint 605400014 + 3486784401 z. -/
def route255 : Chain :=
  ⟨⟨1677875410, 9663676416⟩, 30, [], 30⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1677875410 9663676416 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 1456671 (mod 8388608): B = 1678085074 (mod 9663676416), clock 30, endpoint 67275074 + 387420489 z. -/
def route256 : Chain :=
  ⟨⟨1678085074, 9663676416⟩, 30, [], 30⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1678085074 9663676416 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 1457154 (mod 8388608): B = 1678641490 (mod 9663676416), clock 30, endpoint 201892142 + 1162261467 z. -/
def route257 : Chain :=
  ⟨⟨1678641490, 9663676416⟩, 30, [], 30⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1678641490 9663676416 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 1457268 (mod 8388608): B = 1678772818 (mod 9663676416), clock 30, endpoint 201907937 + 1162261467 z. -/
def route258 : Chain :=
  ⟨⟨1678772818, 9663676416⟩, 30, [], 30⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1678772818 9663676416 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 1457496 (mod 8388608): B = 1679035474 (mod 9663676416), clock 30, endpoint 201939527 + 1162261467 z. -/
def route259 : Chain :=
  ⟨⟨1679035474, 9663676416⟩, 30, [], 30⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1679035474 9663676416 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 1457511 (mod 8388608): B = 1679052754 (mod 9663676416), clock 30, endpoint 201941606 + 1162261467 z. -/
def route260 : Chain :=
  ⟨⟨1679052754, 9663676416⟩, 30, [], 30⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1679052754 9663676416 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 1457615 (mod 8388608): B = 1679172562 (mod 9663676416), clock 30, endpoint 22439558 + 129140163 z. -/
def route261 : Chain :=
  ⟨⟨1679172562, 9663676416⟩, 30, [], 30⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1679172562 9663676416 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 1457771 (mod 8388608): B = 1679352274 (mod 9663676416), clock 30, endpoint 22441961 + 129140163 z. -/
def route262 : Chain :=
  ⟨⟨1679352274, 9663676416⟩, 30, [], 30⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1679352274 9663676416 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 1458115 (mod 8388608): B = 1679748562 (mod 9663676416), clock 30, endpoint 67341764 + 387420489 z. -/
def route263 : Chain :=
  ⟨⟨1679748562, 9663676416⟩, 30, [], 30⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1679748562 9663676416 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 1458309 (mod 8388608): B = 1679972050 (mod 9663676416), clock 30, endpoint 202052171 + 1162261467 z. -/
def route264 : Chain :=
  ⟨⟨1679972050, 9663676416⟩, 30, [], 30⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1679972050 9663676416 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 1458373 (mod 8388608): B = 1680045778 (mod 9663676416), clock 30, endpoint 67353680 + 387420489 z. -/
def route265 : Chain :=
  ⟨⟨1680045778, 9663676416⟩, 30, [], 30⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1680045778 9663676416 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 1458419 (mod 8388608): B = 1680098770 (mod 9663676416), clock 30, endpoint 67355804 + 387420489 z. -/
def route266 : Chain :=
  ⟨⟨1680098770, 9663676416⟩, 30, [], 30⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1680098770 9663676416 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 1458474 (mod 8388608): B = 1680162130 (mod 9663676416), clock 30, endpoint 202075031 + 1162261467 z. -/
def route267 : Chain :=
  ⟨⟨1680162130, 9663676416⟩, 30, [], 30⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1680162130 9663676416 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 1458518 (mod 8388608): B = 1680212818 (mod 9663676416), clock 30, endpoint 67360376 + 387420489 z. -/
def route268 : Chain :=
  ⟨⟨1680212818, 9663676416⟩, 30, [], 30⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1680212818 9663676416 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 1458533 (mod 8388608): B = 1680230098 (mod 9663676416), clock 30, endpoint 67361069 + 387420489 z. -/
def route269 : Chain :=
  ⟨⟨1680230098, 9663676416⟩, 30, [], 30⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1680230098 9663676416 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 1458637 (mod 8388608): B = 1680349906 (mod 9663676416), clock 30, endpoint 67365872 + 387420489 z. -/
def route270 : Chain :=
  ⟨⟨1680349906, 9663676416⟩, 30, [], 30⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1680349906 9663676416 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 1458858 (mod 8388608): B = 1680604498 (mod 9663676416), clock 30, endpoint 606384704 + 3486784401 z. -/
def route271 : Chain :=
  ⟨⟨1680604498, 9663676416⟩, 30, [], 30⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1680604498 9663676416 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 1459439 (mod 8388608): B = 1681273810 (mod 9663676416), clock 30, endpoint 22467638 + 129140163 z. -/
def route272 : Chain :=
  ⟨⟨1681273810, 9663676416⟩, 30, [], 30⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1681273810 9663676416 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 1460033 (mod 8388608): B = 1681958098 (mod 9663676416), clock 30, endpoint 22476782 + 129140163 z. -/
def route273 : Chain :=
  ⟨⟨1681958098, 9663676416⟩, 30, [], 30⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1681958098 9663676416 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 1460707 (mod 8388608): B = 1682734546 (mod 9663676416), clock 30, endpoint 22487159 + 129140163 z. -/
def route274 : Chain :=
  ⟨⟨1682734546, 9663676416⟩, 30, [], 30⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1682734546 9663676416 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 1461049 (mod 8388608): B = 1683128530 (mod 9663676416), clock 30, endpoint 22492424 + 129140163 z. -/
def route275 : Chain :=
  ⟨⟨1683128530, 9663676416⟩, 30, [], 30⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1683128530 9663676416 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 1461413 (mod 8388608): B = 1683547858 (mod 9663676416), clock 30, endpoint 67494080 + 387420489 z. -/
def route276 : Chain :=
  ⟨⟨1683547858, 9663676416⟩, 30, [], 30⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1683547858 9663676416 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 1461570 (mod 8388608): B = 1683728722 (mod 9663676416), clock 30, endpoint 1822535903 + 10460353203 z. -/
def route277 : Chain :=
  ⟨⟨1683728722, 9663676416⟩, 30, [], 30⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1683728722 9663676416 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 1462280 (mod 8388608): B = 1684546642 (mod 9663676416), clock 30, endpoint 67534121 + 387420489 z. -/
def route278 : Chain :=
  ⟨⟨1684546642, 9663676416⟩, 30, [], 30⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1684546642 9663676416 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 1462501 (mod 8388608): B = 1684801234 (mod 9663676416), clock 30, endpoint 607898945 + 3486784401 z. -/
def route279 : Chain :=
  ⟨⟨1684801234, 9663676416⟩, 30, [], 30⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1684801234 9663676416 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 1462503 (mod 8388608): B = 1684803538 (mod 9663676416), clock 30, endpoint 22514807 + 129140163 z. -/
def route280 : Chain :=
  ⟨⟨1684803538, 9663676416⟩, 30, [], 30⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1684803538 9663676416 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 1462719 (mod 8388608): B = 1685052370 (mod 9663676416), clock 30, endpoint 607989557 + 3486784401 z. -/
def route281 : Chain :=
  ⟨⟨1685052370, 9663676416⟩, 30, [], 30⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1685052370 9663676416 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 1462997 (mod 8388608): B = 1685372626 (mod 9663676416), clock 30, endpoint 22522412 + 129140163 z. -/
def route282 : Chain :=
  ⟨⟨1685372626, 9663676416⟩, 30, [], 30⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1685372626 9663676416 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 1463078 (mod 8388608): B = 1685465938 (mod 9663676416), clock 30, endpoint 67570976 + 387420489 z. -/
def route283 : Chain :=
  ⟨⟨1685465938, 9663676416⟩, 30, [], 30⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1685465938 9663676416 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 1463123 (mod 8388608): B = 1685517778 (mod 9663676416), clock 30, endpoint 67573055 + 387420489 z. -/
def route284 : Chain :=
  ⟨⟨1685517778, 9663676416⟩, 30, [], 30⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1685517778 9663676416 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 1463246 (mod 8388608): B = 1685659474 (mod 9663676416), clock 30, endpoint 608208608 + 3486784401 z. -/
def route285 : Chain :=
  ⟨⟨1685659474, 9663676416⟩, 30, [], 30⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1685659474 9663676416 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 1463384 (mod 8388608): B = 1685818450 (mod 9663676416), clock 30, endpoint 202755323 + 1162261467 z. -/
def route286 : Chain :=
  ⟨⟨1685818450, 9663676416⟩, 30, [], 30⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1685818450 9663676416 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 1463444 (mod 8388608): B = 1685887570 (mod 9663676416), clock 30, endpoint 202763636 + 1162261467 z. -/
def route287 : Chain :=
  ⟨⟨1685887570, 9663676416⟩, 30, [], 30⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1685887570 9663676416 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 1463617 (mod 8388608): B = 1686086866 (mod 9663676416), clock 30, endpoint 202787606 + 1162261467 z. -/
def route288 : Chain :=
  ⟨⟨1686086866, 9663676416⟩, 30, [], 30⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1686086866 9663676416 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 1463762 (mod 8388608): B = 1686253906 (mod 9663676416), clock 30, endpoint 67602566 + 387420489 z. -/
def route289 : Chain :=
  ⟨⟨1686253906, 9663676416⟩, 30, [], 30⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1686253906 9663676416 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 1464040 (mod 8388608): B = 1686574162 (mod 9663676416), clock 30, endpoint 202846214 + 1162261467 z. -/
def route290 : Chain :=
  ⟨⟨1686574162, 9663676416⟩, 30, [], 30⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1686574162 9663676416 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 1464166 (mod 8388608): B = 1686719314 (mod 9663676416), clock 30, endpoint 202863671 + 1162261467 z. -/
def route291 : Chain :=
  ⟨⟨1686719314, 9663676416⟩, 30, [], 30⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1686719314 9663676416 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 1464427 (mod 8388608): B = 1687019986 (mod 9663676416), clock 30, endpoint 202899836 + 1162261467 z. -/
def route292 : Chain :=
  ⟨⟨1687019986, 9663676416⟩, 30, [], 30⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1687019986 9663676416 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 1464446 (mod 8388608): B = 1687041874 (mod 9663676416), clock 30, endpoint 67634156 + 387420489 z. -/
def route293 : Chain :=
  ⟨⟨1687041874, 9663676416⟩, 30, [], 30⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1687041874 9663676416 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 1464922 (mod 8388608): B = 1687590226 (mod 9663676416), clock 30, endpoint 1826715746 + 10460353203 z. -/
def route294 : Chain :=
  ⟨⟨1687590226, 9663676416⟩, 30, [], 30⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1687590226 9663676416 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 1465111 (mod 8388608): B = 1687807954 (mod 9663676416), clock 30, endpoint 202994606 + 1162261467 z. -/
def route295 : Chain :=
  ⟨⟨1687807954, 9663676416⟩, 30, [], 30⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1687807954 9663676416 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 1465204 (mod 8388608): B = 1687915090 (mod 9663676416), clock 30, endpoint 67669163 + 387420489 z. -/
def route296 : Chain :=
  ⟨⟨1687915090, 9663676416⟩, 30, [], 30⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1687915090 9663676416 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 1465391 (mod 8388608): B = 1688130514 (mod 9663676416), clock 30, endpoint 22559267 + 129140163 z. -/
def route297 : Chain :=
  ⟨⟨1688130514, 9663676416⟩, 30, [], 30⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1688130514 9663676416 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 1465733 (mod 8388608): B = 1688524498 (mod 9663676416), clock 30, endpoint 22564532 + 129140163 z. -/
def route298 : Chain :=
  ⟨⟨1688524498, 9663676416⟩, 30, [], 30⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1688524498 9663676416 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 1465902 (mod 8388608): B = 1688719186 (mod 9663676416), clock 30, endpoint 203104199 + 1162261467 z. -/
def route299 : Chain :=
  ⟨⟨1688719186, 9663676416⟩, 30, [], 30⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1688719186 9663676416 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 1466506 (mod 8388608): B = 1689414994 (mod 9663676416), clock 30, endpoint 67729295 + 387420489 z. -/
def route300 : Chain :=
  ⟨⟨1689414994, 9663676416⟩, 30, [], 30⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1689414994 9663676416 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 1466799 (mod 8388608): B = 1689752530 (mod 9663676416), clock 30, endpoint 203228480 + 1162261467 z. -/
def route301 : Chain :=
  ⟨⟨1689752530, 9663676416⟩, 30, [], 30⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1689752530 9663676416 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 1466863 (mod 8388608): B = 1689826258 (mod 9663676416), clock 30, endpoint 22581929 + 129140163 z. -/
def route302 : Chain :=
  ⟨⟨1689826258, 9663676416⟩, 30, [], 30⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1689826258 9663676416 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 1467174 (mod 8388608): B = 1690184530 (mod 9663676416), clock 30, endpoint 203280437 + 1162261467 z. -/
def route303 : Chain :=
  ⟨⟨1690184530, 9663676416⟩, 30, [], 30⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1690184530 9663676416 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 1467760 (mod 8388608): B = 1690859602 (mod 9663676416), clock 30, endpoint 7531913 + 43046721 z. -/
def route304 : Chain :=
  ⟨⟨1690859602, 9663676416⟩, 30, [], 30⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1690859602 9663676416 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 1468370 (mod 8388608): B = 1691562322 (mod 9663676416), clock 30, endpoint 203446145 + 1162261467 z. -/
def route305 : Chain :=
  ⟨⟨1691562322, 9663676416⟩, 30, [], 30⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1691562322 9663676416 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 1468657 (mod 8388608): B = 1691892946 (mod 9663676416), clock 30, endpoint 67828637 + 387420489 z. -/
def route306 : Chain :=
  ⟨⟨1691892946, 9663676416⟩, 30, [], 30⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1691892946 9663676416 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 1468674 (mod 8388608): B = 1691912530 (mod 9663676416), clock 30, endpoint 203488265 + 1162261467 z. -/
def route307 : Chain :=
  ⟨⟨1691912530, 9663676416⟩, 30, [], 30⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1691912530 9663676416 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 1469074 (mod 8388608): B = 1692373330 (mod 9663676416), clock 30, endpoint 610631057 + 3486784401 z. -/
def route308 : Chain :=
  ⟨⟨1692373330, 9663676416⟩, 30, [], 30⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1692373330 9663676416 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 1469625 (mod 8388608): B = 1693008082 (mod 9663676416), clock 30, endpoint 2513828 + 14348907 z. -/
def route309 : Chain :=
  ⟨⟨1693008082, 9663676416⟩, 30, [], 30⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1693008082 9663676416 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 1469671 (mod 8388608): B = 1693061074 (mod 9663676416), clock 30, endpoint 610879205 + 3486784401 z. -/
def route310 : Chain :=
  ⟨⟨1693061074, 9663676416⟩, 30, [], 30⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1693061074 9663676416 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 1469790 (mod 8388608): B = 1693198162 (mod 9663676416), clock 30, endpoint 610928669 + 3486784401 z. -/
def route311 : Chain :=
  ⟨⟨1693198162, 9663676416⟩, 30, [], 30⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1693198162 9663676416 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 1469967 (mod 8388608): B = 1693402066 (mod 9663676416), clock 30, endpoint 2514413 + 14348907 z. -/
def route312 : Chain :=
  ⟨⟨1693402066, 9663676416⟩, 30, [], 30⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1693402066 9663676416 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 1469999 (mod 8388608): B = 1693438930 (mod 9663676416), clock 30, endpoint 1833046625 + 10460353203 z. -/
def route313 : Chain :=
  ⟨⟨1693438930, 9663676416⟩, 30, [], 30⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1693438930 9663676416 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 1470367 (mod 8388608): B = 1693862866 (mod 9663676416), clock 30, endpoint 67907612 + 387420489 z. -/
def route314 : Chain :=
  ⟨⟨1693862866, 9663676416⟩, 30, [], 30⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1693862866 9663676416 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 1470590 (mod 8388608): B = 1694119762 (mod 9663676416), clock 30, endpoint 22639304 + 129140163 z. -/
def route315 : Chain :=
  ⟨⟨1694119762, 9663676416⟩, 30, [], 30⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1694119762 9663676416 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 1471857 (mod 8388608): B = 1695579346 (mod 9663676416), clock 30, endpoint 67976426 + 387420489 z. -/
def route316 : Chain :=
  ⟨⟨1695579346, 9663676416⟩, 30, [], 30⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1695579346 9663676416 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 1471858 (mod 8388608): B = 1695580498 (mod 9663676416), clock 30, endpoint 22658825 + 129140163 z. -/
def route317 : Chain :=
  ⟨⟨1695580498, 9663676416⟩, 30, [], 30⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1695580498 9663676416 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 1472009 (mod 8388608): B = 1695754450 (mod 9663676416), clock 30, endpoint 67983446 + 387420489 z. -/
def route318 : Chain :=
  ⟨⟨1695754450, 9663676416⟩, 30, [], 30⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1695754450 9663676416 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 1472019 (mod 8388608): B = 1695765970 (mod 9663676416), clock 30, endpoint 2517923 + 14348907 z. -/
def route319 : Chain :=
  ⟨⟨1695765970, 9663676416⟩, 30, [], 30⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1695765970 9663676416 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 1472153 (mod 8388608): B = 1695920338 (mod 9663676416), clock 30, endpoint 67990097 + 387420489 z. -/
def route320 : Chain :=
  ⟨⟨1695920338, 9663676416⟩, 30, [], 30⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1695920338 9663676416 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 1472579 (mod 8388608): B = 1696411090 (mod 9663676416), clock 30, endpoint 68009771 + 387420489 z. -/
def route321 : Chain :=
  ⟨⟨1696411090, 9663676416⟩, 30, [], 30⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1696411090 9663676416 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 1472617 (mod 8388608): B = 1696454866 (mod 9663676416), clock 30, endpoint 68011526 + 387420489 z. -/
def route322 : Chain :=
  ⟨⟨1696454866, 9663676416⟩, 30, [], 30⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1696454866 9663676416 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 1473255 (mod 8388608): B = 1697189842 (mod 9663676416), clock 30, endpoint 68040992 + 387420489 z. -/
def route323 : Chain :=
  ⟨⟨1697189842, 9663676416⟩, 30, [], 30⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1697189842 9663676416 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 1473366 (mod 8388608): B = 1697317714 (mod 9663676416), clock 30, endpoint 204138353 + 1162261467 z. -/
def route324 : Chain :=
  ⟨⟨1697317714, 9663676416⟩, 30, [], 30⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1697317714 9663676416 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 1473559 (mod 8388608): B = 1697540050 (mod 9663676416), clock 30, endpoint 68055032 + 387420489 z. -/
def route325 : Chain :=
  ⟨⟨1697540050, 9663676416⟩, 30, [], 30⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1697540050 9663676416 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 1473746 (mod 8388608): B = 1697755474 (mod 9663676416), clock 30, endpoint 204191003 + 1162261467 z. -/
def route326 : Chain :=
  ⟨⟨1697755474, 9663676416⟩, 30, [], 30⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1697755474 9663676416 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 1473799 (mod 8388608): B = 1697816530 (mod 9663676416), clock 30, endpoint 204198347 + 1162261467 z. -/
def route327 : Chain :=
  ⟨⟨1697816530, 9663676416⟩, 30, [], 30⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1697816530 9663676416 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 1473902 (mod 8388608): B = 1697935186 (mod 9663676416), clock 30, endpoint 612637850 + 3486784401 z. -/
def route328 : Chain :=
  ⟨⟨1697935186, 9663676416⟩, 30, [], 30⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1697935186 9663676416 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 1474122 (mod 8388608): B = 1698188626 (mod 9663676416), clock 30, endpoint 68081033 + 387420489 z. -/
def route329 : Chain :=
  ⟨⟨1698188626, 9663676416⟩, 30, [], 30⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1698188626 9663676416 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 1474206 (mod 8388608): B = 1698285394 (mod 9663676416), clock 30, endpoint 612764210 + 3486784401 z. -/
def route330 : Chain :=
  ⟨⟨1698285394, 9663676416⟩, 30, [], 30⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1698285394 9663676416 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 1474473 (mod 8388608): B = 1698592978 (mod 9663676416), clock 30, endpoint 22699082 + 129140163 z. -/
def route331 : Chain :=
  ⟨⟨1698592978, 9663676416⟩, 30, [], 30⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1698592978 9663676416 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 1475110 (mod 8388608): B = 1699326802 (mod 9663676416), clock 30, endpoint 68126663 + 387420489 z. -/
def route332 : Chain :=
  ⟨⟨1699326802, 9663676416⟩, 30, [], 30⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1699326802 9663676416 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 1475961 (mod 8388608): B = 1700307154 (mod 9663676416), clock 30, endpoint 841556 + 4782969 z. -/
def route333 : Chain :=
  ⟨⟨1700307154, 9663676416⟩, 30, [], 30⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1700307154 9663676416 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 1475974 (mod 8388608): B = 1700322130 (mod 9663676416), clock 30, endpoint 68166566 + 387420489 z. -/
def route334 : Chain :=
  ⟨⟨1700322130, 9663676416⟩, 30, [], 30⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1700322130 9663676416 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 1476212 (mod 8388608): B = 1700596306 (mod 9663676416), clock 30, endpoint 68177558 + 387420489 z. -/
def route335 : Chain :=
  ⟨⟨1700596306, 9663676416⟩, 30, [], 30⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1700596306 9663676416 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 1477255 (mod 8388608): B = 1701797842 (mod 9663676416), clock 30, endpoint 204677183 + 1162261467 z. -/
def route336 : Chain :=
  ⟨⟨1701797842, 9663676416⟩, 30, [], 30⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1701797842 9663676416 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 1477991 (mod 8388608): B = 1702645714 (mod 9663676416), clock 30, endpoint 614337473 + 3486784401 z. -/
def route337 : Chain :=
  ⟨⟨1702645714, 9663676416⟩, 30, [], 30⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1702645714 9663676416 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 1478677 (mod 8388608): B = 1703435986 (mod 9663676416), clock 30, endpoint 22763801 + 129140163 z. -/
def route338 : Chain :=
  ⟨⟨1703435986, 9663676416⟩, 30, [], 30⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1703435986 9663676416 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 1478829 (mod 8388608): B = 1703611090 (mod 9663676416), clock 30, endpoint 22766141 + 129140163 z. -/
def route339 : Chain :=
  ⟨⟨1703611090, 9663676416⟩, 30, [], 30⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1703611090 9663676416 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 1478895 (mod 8388608): B = 1703687122 (mod 9663676416), clock 30, endpoint 68301470 + 387420489 z. -/
def route340 : Chain :=
  ⟨⟨1703687122, 9663676416⟩, 30, [], 30⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1703687122 9663676416 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 1479064 (mod 8388608): B = 1703881810 (mod 9663676416), clock 30, endpoint 204927824 + 1162261467 z. -/
def route341 : Chain :=
  ⟨⟨1703881810, 9663676416⟩, 30, [], 30⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1703881810 9663676416 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 1479581 (mod 8388608): B = 1704477394 (mod 9663676416), clock 30, endpoint 7592573 + 43046721 z. -/
def route342 : Chain :=
  ⟨⟨1704477394, 9663676416⟩, 30, [], 30⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1704477394 9663676416 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 1479855 (mod 8388608): B = 1704793042 (mod 9663676416), clock 30, endpoint 22781936 + 129140163 z. -/
def route343 : Chain :=
  ⟨⟨1704793042, 9663676416⟩, 30, [], 30⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1704793042 9663676416 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 1479906 (mod 8388608): B = 1704851794 (mod 9663676416), clock 30, endpoint 68348162 + 387420489 z. -/
def route344 : Chain :=
  ⟨⟨1704851794, 9663676416⟩, 30, [], 30⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1704851794 9663676416 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 1480290 (mod 8388608): B = 1705294162 (mod 9663676416), clock 30, endpoint 205097690 + 1162261467 z. -/
def route345 : Chain :=
  ⟨⟨1705294162, 9663676416⟩, 30, [], 30⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1705294162 9663676416 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 1480346 (mod 8388608): B = 1705358674 (mod 9663676416), clock 30, endpoint 205105448 + 1162261467 z. -/
def route346 : Chain :=
  ⟨⟨1705358674, 9663676416⟩, 30, [], 30⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1705358674 9663676416 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 1480498 (mod 8388608): B = 1705533778 (mod 9663676416), clock 30, endpoint 205126508 + 1162261467 z. -/
def route347 : Chain :=
  ⟨⟨1705533778, 9663676416⟩, 30, [], 30⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1705533778 9663676416 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 1480590 (mod 8388608): B = 1705639762 (mod 9663676416), clock 30, endpoint 68379752 + 387420489 z. -/
def route348 : Chain :=
  ⟨⟨1705639762, 9663676416⟩, 30, [], 30⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1705639762 9663676416 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 1480943 (mod 8388608): B = 1706046418 (mod 9663676416), clock 30, endpoint 205188167 + 1162261467 z. -/
def route349 : Chain :=
  ⟨⟨1706046418, 9663676416⟩, 30, [], 30⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1706046418 9663676416 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 1481122 (mod 8388608): B = 1706252626 (mod 9663676416), clock 30, endpoint 68404322 + 387420489 z. -/
def route350 : Chain :=
  ⟨⟨1706252626, 9663676416⟩, 30, [], 30⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1706252626 9663676416 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 1481349 (mod 8388608): B = 1706514130 (mod 9663676416), clock 30, endpoint 68414807 + 387420489 z. -/
def route351 : Chain :=
  ⟨⟨1706514130, 9663676416⟩, 30, [], 30⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1706514130 9663676416 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 1481456 (mod 8388608): B = 1706637394 (mod 9663676416), clock 30, endpoint 615777734 + 3486784401 z. -/
def route352 : Chain :=
  ⟨⟨1706637394, 9663676416⟩, 30, [], 30⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1706637394 9663676416 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 1481502 (mod 8388608): B = 1706690386 (mod 9663676416), clock 30, endpoint 68421872 + 387420489 z. -/
def route353 : Chain :=
  ⟨⟨1706690386, 9663676416⟩, 30, [], 30⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1706690386 9663676416 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 1481534 (mod 8388608): B = 1706727250 (mod 9663676416), clock 30, endpoint 22807784 + 129140163 z. -/
def route354 : Chain :=
  ⟨⟨1706727250, 9663676416⟩, 30, [], 30⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1706727250 9663676416 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 1481638 (mod 8388608): B = 1706847058 (mod 9663676416), clock 30, endpoint 205284458 + 1162261467 z. -/
def route355 : Chain :=
  ⟨⟨1706847058, 9663676416⟩, 30, [], 30⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1706847058 9663676416 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 1481874 (mod 8388608): B = 1707118930 (mod 9663676416), clock 30, endpoint 68439053 + 387420489 z. -/
def route356 : Chain :=
  ⟨⟨1707118930, 9663676416⟩, 30, [], 30⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1707118930 9663676416 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 1482175 (mod 8388608): B = 1707465682 (mod 9663676416), clock 30, endpoint 205358861 + 1162261467 z. -/
def route357 : Chain :=
  ⟨⟨1707465682, 9663676416⟩, 30, [], 30⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1707465682 9663676416 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 1482559 (mod 8388608): B = 1707908050 (mod 9663676416), clock 30, endpoint 616236194 + 3486784401 z. -/
def route358 : Chain :=
  ⟨⟨1707908050, 9663676416⟩, 30, [], 30⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1707908050 9663676416 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 1482664 (mod 8388608): B = 1708029010 (mod 9663676416), clock 30, endpoint 205426613 + 1162261467 z. -/
def route359 : Chain :=
  ⟨⟨1708029010, 9663676416⟩, 30, [], 30⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1708029010 9663676416 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 1483121 (mod 8388608): B = 1708555474 (mod 9663676416), clock 30, endpoint 68496644 + 387420489 z. -/
def route360 : Chain :=
  ⟨⟨1708555474, 9663676416⟩, 30, [], 30⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1708555474 9663676416 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 1483390 (mod 8388608): B = 1708865362 (mod 9663676416), clock 30, endpoint 616581605 + 3486784401 z. -/
def route361 : Chain :=
  ⟨⟨1708865362, 9663676416⟩, 30, [], 30⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1708865362 9663676416 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 1484098 (mod 8388608): B = 1709680978 (mod 9663676416), clock 30, endpoint 205625297 + 1162261467 z. -/
def route362 : Chain :=
  ⟨⟨1709680978, 9663676416⟩, 30, [], 30⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1709680978 9663676416 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 1484224 (mod 8388608): B = 1709826130 (mod 9663676416), clock 30, endpoint 205642754 + 1162261467 z. -/
def route363 : Chain :=
  ⟨⟨1709826130, 9663676416⟩, 30, [], 30⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1709826130 9663676416 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 1484397 (mod 8388608): B = 1710025426 (mod 9663676416), clock 30, endpoint 7617287 + 43046721 z. -/
def route364 : Chain :=
  ⟨⟨1710025426, 9663676416⟩, 30, [], 30⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1710025426 9663676416 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 1484588 (mod 8388608): B = 1710245458 (mod 9663676416), clock 30, endpoint 68564396 + 387420489 z. -/
def route365 : Chain :=
  ⟨⟨1710245458, 9663676416⟩, 30, [], 30⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1710245458 9663676416 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 1484754 (mod 8388608): B = 1710436690 (mod 9663676416), clock 30, endpoint 617148560 + 3486784401 z. -/
def route366 : Chain :=
  ⟨⟨1710436690, 9663676416⟩, 30, [], 30⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1710436690 9663676416 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 1484756 (mod 8388608): B = 1710438994 (mod 9663676416), clock 30, endpoint 205716464 + 1162261467 z. -/
def route367 : Chain :=
  ⟨⟨1710438994, 9663676416⟩, 30, [], 30⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1710438994 9663676416 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 1485394 (mod 8388608): B = 1711173970 (mod 9663676416), clock 30, endpoint 617414582 + 3486784401 z. -/
def route368 : Chain :=
  ⟨⟨1711173970, 9663676416⟩, 30, [], 30⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1711173970 9663676416 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 1485498 (mod 8388608): B = 1711293778 (mod 9663676416), clock 30, endpoint 617457809 + 3486784401 z. -/
def route369 : Chain :=
  ⟨⟨1711293778, 9663676416⟩, 30, [], 30⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1711293778 9663676416 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 1485584 (mod 8388608): B = 1711392850 (mod 9663676416), clock 30, endpoint 617493557 + 3486784401 z. -/
def route370 : Chain :=
  ⟨⟨1711392850, 9663676416⟩, 30, [], 30⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1711392850 9663676416 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 1485622 (mod 8388608): B = 1711436626 (mod 9663676416), clock 30, endpoint 617509352 + 3486784401 z. -/
def route371 : Chain :=
  ⟨⟨1711436626, 9663676416⟩, 30, [], 30⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1711436626 9663676416 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 1485638 (mod 8388608): B = 1711455058 (mod 9663676416), clock 30, endpoint 22870964 + 129140163 z. -/
def route372 : Chain :=
  ⟨⟨1711455058, 9663676416⟩, 30, [], 30⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1711455058 9663676416 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 1486648 (mod 8388608): B = 1712618578 (mod 9663676416), clock 30, endpoint 617935817 + 3486784401 z. -/
def route373 : Chain :=
  ⟨⟨1712618578, 9663676416⟩, 30, [], 30⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1712618578 9663676416 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 1487737 (mod 8388608): B = 1713873106 (mod 9663676416), clock 30, endpoint 848270 + 4782969 z. -/
def route374 : Chain :=
  ⟨⟨1713873106, 9663676416⟩, 30, [], 30⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1713873106 9663676416 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 1488023 (mod 8388608): B = 1714202578 (mod 9663676416), clock 30, endpoint 68723039 + 387420489 z. -/
def route375 : Chain :=
  ⟨⟨1714202578, 9663676416⟩, 30, [], 30⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1714202578 9663676416 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 1488626 (mod 8388608): B = 1714897234 (mod 9663676416), clock 30, endpoint 22916963 + 129140163 z. -/
def route376 : Chain :=
  ⟨⟨1714897234, 9663676416⟩, 30, [], 30⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1714897234 9663676416 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 1489175 (mod 8388608): B = 1715529682 (mod 9663676416), clock 30, endpoint 206328728 + 1162261467 z. -/
def route377 : Chain :=
  ⟨⟨1715529682, 9663676416⟩, 30, [], 30⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1715529682 9663676416 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 1489247 (mod 8388608): B = 1715612626 (mod 9663676416), clock 30, endpoint 68779568 + 387420489 z. -/
def route378 : Chain :=
  ⟨⟨1715612626, 9663676416⟩, 30, [], 30⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1715612626 9663676416 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 1489464 (mod 8388608): B = 1715862610 (mod 9663676416), clock 30, endpoint 206368769 + 1162261467 z. -/
def route379 : Chain :=
  ⟨⟨1715862610, 9663676416⟩, 30, [], 30⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1715862610 9663676416 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 1489513 (mod 8388608): B = 1715919058 (mod 9663676416), clock 30, endpoint 68791853 + 387420489 z. -/
def route380 : Chain :=
  ⟨⟨1715919058, 9663676416⟩, 30, [], 30⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1715919058 9663676416 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 1489745 (mod 8388608): B = 1716186322 (mod 9663676416), clock 30, endpoint 619223105 + 3486784401 z. -/
def route381 : Chain :=
  ⟨⟨1716186322, 9663676416⟩, 30, [], 30⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1716186322 9663676416 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 1489827 (mod 8388608): B = 1716280786 (mod 9663676416), clock 30, endpoint 7645151 + 43046721 z. -/
def route382 : Chain :=
  ⟨⟨1716280786, 9663676416⟩, 30, [], 30⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1716280786 9663676416 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 1490387 (mod 8388608): B = 1716925906 (mod 9663676416), clock 30, endpoint 68832218 + 387420489 z. -/
def route383 : Chain :=
  ⟨⟨1716925906, 9663676416⟩, 30, [], 30⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1716925906 9663676416 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 1490398 (mod 8388608): B = 1716938578 (mod 9663676416), clock 30, endpoint 206498180 + 1162261467 z. -/
def route384 : Chain :=
  ⟨⟨1716938578, 9663676416⟩, 30, [], 30⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1716938578 9663676416 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 1490618 (mod 8388608): B = 1717192018 (mod 9663676416), clock 30, endpoint 619585973 + 3486784401 z. -/
def route385 : Chain :=
  ⟨⟨1717192018, 9663676416⟩, 30, [], 30⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1717192018 9663676416 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 1490740 (mod 8388608): B = 1717332562 (mod 9663676416), clock 30, endpoint 206545565 + 1162261467 z. -/
def route386 : Chain :=
  ⟨⟨1717332562, 9663676416⟩, 30, [], 30⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1717332562 9663676416 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 1490785 (mod 8388608): B = 1717384402 (mod 9663676416), clock 30, endpoint 22950200 + 129140163 z. -/
def route387 : Chain :=
  ⟨⟨1717384402, 9663676416⟩, 30, [], 30⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1717384402 9663676416 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 1490936 (mod 8388608): B = 1717558354 (mod 9663676416), clock 30, endpoint 206572718 + 1162261467 z. -/
def route388 : Chain :=
  ⟨⟨1717558354, 9663676416⟩, 30, [], 30⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1717558354 9663676416 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 1490942 (mod 8388608): B = 1717565266 (mod 9663676416), clock 30, endpoint 68857850 + 387420489 z. -/
def route389 : Chain :=
  ⟨⟨1717565266, 9663676416⟩, 30, [], 30⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1717565266 9663676416 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 1491474 (mod 8388608): B = 1718178130 (mod 9663676416), clock 30, endpoint 68882420 + 387420489 z. -/
def route390 : Chain :=
  ⟨⟨1718178130, 9663676416⟩, 30, [], 30⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1718178130 9663676416 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 1491717 (mod 8388608): B = 1718458066 (mod 9663676416), clock 30, endpoint 68893643 + 387420489 z. -/
def route391 : Chain :=
  ⟨⟨1718458066, 9663676416⟩, 30, [], 30⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1718458066 9663676416 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 1492039 (mod 8388608): B = 1718829010 (mod 9663676416), clock 30, endpoint 22969505 + 129140163 z. -/
def route392 : Chain :=
  ⟨⟨1718829010, 9663676416⟩, 30, [], 30⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1718829010 9663676416 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 1492051 (mod 8388608): B = 1718842834 (mod 9663676416), clock 30, endpoint 68909069 + 387420489 z. -/
def route393 : Chain :=
  ⟨⟨1718842834, 9663676416⟩, 30, [], 30⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1718842834 9663676416 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 1492056 (mod 8388608): B = 1718848594 (mod 9663676416), clock 30, endpoint 1860551066 + 10460353203 z. -/
def route394 : Chain :=
  ⟨⟨1718848594, 9663676416⟩, 30, [], 30⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1718848594 9663676416 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 1492325 (mod 8388608): B = 1719158482 (mod 9663676416), clock 30, endpoint 68921723 + 387420489 z. -/
def route395 : Chain :=
  ⟨⟨1719158482, 9663676416⟩, 30, [], 30⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1719158482 9663676416 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 1492527 (mod 8388608): B = 1719391186 (mod 9663676416), clock 30, endpoint 206793155 + 1162261467 z. -/
def route396 : Chain :=
  ⟨⟨1719391186, 9663676416⟩, 30, [], 30⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1719391186 9663676416 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 1492561 (mod 8388608): B = 1719430354 (mod 9663676416), clock 30, endpoint 68932622 + 387420489 z. -/
def route397 : Chain :=
  ⟨⟨1719430354, 9663676416⟩, 30, [], 30⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1719430354 9663676416 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 1493234 (mod 8388608): B = 1720205650 (mod 9663676416), clock 30, endpoint 1862020001 + 10460353203 z. -/
def route398 : Chain :=
  ⟨⟨1720205650, 9663676416⟩, 30, [], 30⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1720205650 9663676416 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 1493383 (mod 8388608): B = 1720377298 (mod 9663676416), clock 30, endpoint 22990196 + 129140163 z. -/
def route399 : Chain :=
  ⟨⟨1720377298, 9663676416⟩, 30, [], 30⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1720377298 9663676416 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 1494170 (mod 8388608): B = 1721283922 (mod 9663676416), clock 30, endpoint 621062387 + 3486784401 z. -/
def route400 : Chain :=
  ⟨⟨1721283922, 9663676416⟩, 30, [], 30⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1721283922 9663676416 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 1494614 (mod 8388608): B = 1721795410 (mod 9663676416), clock 30, endpoint 207082313 + 1162261467 z. -/
def route401 : Chain :=
  ⟨⟨1721795410, 9663676416⟩, 30, [], 30⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1721795410 9663676416 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 1494661 (mod 8388608): B = 1721849554 (mod 9663676416), clock 30, endpoint 23009870 + 129140163 z. -/
def route402 : Chain :=
  ⟨⟨1721849554, 9663676416⟩, 30, [], 30⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1721849554 9663676416 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 1494666 (mod 8388608): B = 1721855314 (mod 9663676416), clock 30, endpoint 69029840 + 387420489 z. -/
def route403 : Chain :=
  ⟨⟨1721855314, 9663676416⟩, 30, [], 30⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1721855314 9663676416 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 1494794 (mod 8388608): B = 1722002770 (mod 9663676416), clock 30, endpoint 69035753 + 387420489 z. -/
def route404 : Chain :=
  ⟨⟨1722002770, 9663676416⟩, 30, [], 30⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1722002770 9663676416 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 1495168 (mod 8388608): B = 1722433618 (mod 9663676416), clock 30, endpoint 69053024 + 387420489 z. -/
def route405 : Chain :=
  ⟨⟨1722433618, 9663676416⟩, 30, [], 30⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1722433618 9663676416 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 1495252 (mod 8388608): B = 1722530386 (mod 9663676416), clock 30, endpoint 621512129 + 3486784401 z. -/
def route406 : Chain :=
  ⟨⟨1722530386, 9663676416⟩, 30, [], 30⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1722530386 9663676416 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 1495699 (mod 8388608): B = 1723045330 (mod 9663676416), clock 30, endpoint 69077549 + 387420489 z. -/
def route407 : Chain :=
  ⟨⟨1723045330, 9663676416⟩, 30, [], 30⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1723045330 9663676416 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 1496422 (mod 8388608): B = 1723878226 (mod 9663676416), clock 30, endpoint 69110939 + 387420489 z. -/
def route408 : Chain :=
  ⟨⟨1723878226, 9663676416⟩, 30, [], 30⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1723878226 9663676416 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 1496536 (mod 8388608): B = 1724009554 (mod 9663676416), clock 30, endpoint 69116204 + 387420489 z. -/
def route409 : Chain :=
  ⟨⟨1724009554, 9663676416⟩, 30, [], 30⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1724009554 9663676416 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 1496578 (mod 8388608): B = 1724057938 (mod 9663676416), clock 30, endpoint 207354431 + 1162261467 z. -/
def route410 : Chain :=
  ⟨⟨1724057938, 9663676416⟩, 30, [], 30⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1724057938 9663676416 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 1496839 (mod 8388608): B = 1724358610 (mod 9663676416), clock 30, endpoint 69130199 + 387420489 z. -/
def route411 : Chain :=
  ⟨⟨1724358610, 9663676416⟩, 30, [], 30⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1724358610 9663676416 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 1497072 (mod 8388608): B = 1724627026 (mod 9663676416), clock 30, endpoint 207422876 + 1162261467 z. -/
def route412 : Chain :=
  ⟨⟨1724627026, 9663676416⟩, 30, [], 30⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1724627026 9663676416 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 1497095 (mod 8388608): B = 1724653522 (mod 9663676416), clock 30, endpoint 207426062 + 1162261467 z. -/
def route413 : Chain :=
  ⟨⟨1724653522, 9663676416⟩, 30, [], 30⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1724653522 9663676416 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 1497167 (mod 8388608): B = 1724736466 (mod 9663676416), clock 30, endpoint 622308116 + 3486784401 z. -/
def route414 : Chain :=
  ⟨⟨1724736466, 9663676416⟩, 30, [], 30⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1724736466 9663676416 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 1497486 (mod 8388608): B = 1725103954 (mod 9663676416), clock 30, endpoint 69160079 + 387420489 z. -/
def route415 : Chain :=
  ⟨⟨1725103954, 9663676416⟩, 30, [], 30⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1725103954 9663676416 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 1497855 (mod 8388608): B = 1725529042 (mod 9663676416), clock 30, endpoint 207531362 + 1162261467 z. -/
def route416 : Chain :=
  ⟨⟨1725529042, 9663676416⟩, 30, [], 30⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1725529042 9663676416 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 1498163 (mod 8388608): B = 1725883858 (mod 9663676416), clock 30, endpoint 622722107 + 3486784401 z. -/
def route417 : Chain :=
  ⟨⟨1725883858, 9663676416⟩, 30, [], 30⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1725883858 9663676416 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 1498230 (mod 8388608): B = 1725961042 (mod 9663676416), clock 30, endpoint 207583319 + 1162261467 z. -/
def route418 : Chain :=
  ⟨⟨1725961042, 9663676416⟩, 30, [], 30⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1725961042 9663676416 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 1498491 (mod 8388608): B = 1726261714 (mod 9663676416), clock 30, endpoint 7689611 + 43046721 z. -/
def route419 : Chain :=
  ⟨⟨1726261714, 9663676416⟩, 30, [], 30⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1726261714 9663676416 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 1498622 (mod 8388608): B = 1726412626 (mod 9663676416), clock 30, endpoint 207637631 + 1162261467 z. -/
def route420 : Chain :=
  ⟨⟨1726412626, 9663676416⟩, 30, [], 30⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1726412626 9663676416 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 1498687 (mod 8388608): B = 1726487506 (mod 9663676416), clock 30, endpoint 69215546 + 387420489 z. -/
def route421 : Chain :=
  ⟨⟨1726487506, 9663676416⟩, 30, [], 30⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1726487506 9663676416 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 1498869 (mod 8388608): B = 1726697170 (mod 9663676416), clock 30, endpoint 23074652 + 129140163 z. -/
def route422 : Chain :=
  ⟨⟨1726697170, 9663676416⟩, 30, [], 30⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1726697170 9663676416 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 1498919 (mod 8388608): B = 1726754770 (mod 9663676416), clock 30, endpoint 207678782 + 1162261467 z. -/
def route423 : Chain :=
  ⟨⟨1726754770, 9663676416⟩, 30, [], 30⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1726754770 9663676416 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 1499062 (mod 8388608): B = 1726919506 (mod 9663676416), clock 30, endpoint 23077622 + 129140163 z. -/
def route424 : Chain :=
  ⟨⟨1726919506, 9663676416⟩, 30, [], 30⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1726919506 9663676416 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 1499390 (mod 8388608): B = 1727297362 (mod 9663676416), clock 30, endpoint 207744041 + 1162261467 z. -/
def route425 : Chain :=
  ⟨⟨1727297362, 9663676416⟩, 30, [], 30⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1727297362 9663676416 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 1499702 (mod 8388608): B = 1727656786 (mod 9663676416), clock 30, endpoint 207787268 + 1162261467 z. -/
def route426 : Chain :=
  ⟨⟨1727656786, 9663676416⟩, 30, [], 30⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1727656786 9663676416 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 1499730 (mod 8388608): B = 1727689042 (mod 9663676416), clock 30, endpoint 207791147 + 1162261467 z. -/
def route427 : Chain :=
  ⟨⟨1727689042, 9663676416⟩, 30, [], 30⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1727689042 9663676416 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 1499960 (mod 8388608): B = 1727954002 (mod 9663676416), clock 30, endpoint 207823016 + 1162261467 z. -/
def route428 : Chain :=
  ⟨⟨1727954002, 9663676416⟩, 30, [], 30⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1727954002 9663676416 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 1500055 (mod 8388608): B = 1728063442 (mod 9663676416), clock 30, endpoint 69278726 + 387420489 z. -/
def route429 : Chain :=
  ⟨⟨1728063442, 9663676416⟩, 30, [], 30⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1728063442 9663676416 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 1500110 (mod 8388608): B = 1728126802 (mod 9663676416), clock 30, endpoint 207843797 + 1162261467 z. -/
def route430 : Chain :=
  ⟨⟨1728126802, 9663676416⟩, 30, [], 30⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1728126802 9663676416 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 1500246 (mod 8388608): B = 1728283474 (mod 9663676416), clock 30, endpoint 207862640 + 1162261467 z. -/
def route431 : Chain :=
  ⟨⟨1728283474, 9663676416⟩, 30, [], 30⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1728283474 9663676416 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 1500338 (mod 8388608): B = 1728389458 (mod 9663676416), clock 30, endpoint 207875387 + 1162261467 z. -/
def route432 : Chain :=
  ⟨⟨1728389458, 9663676416⟩, 30, [], 30⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1728389458 9663676416 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 1500360 (mod 8388608): B = 1728414802 (mod 9663676416), clock 30, endpoint 207878435 + 1162261467 z. -/
def route433 : Chain :=
  ⟨⟨1728414802, 9663676416⟩, 30, [], 30⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1728414802 9663676416 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 1500376 (mod 8388608): B = 1728433234 (mod 9663676416), clock 30, endpoint 207880652 + 1162261467 z. -/
def route434 : Chain :=
  ⟨⟨1728433234, 9663676416⟩, 30, [], 30⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1728433234 9663676416 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 1500586 (mod 8388608): B = 1728675154 (mod 9663676416), clock 30, endpoint 623729243 + 3486784401 z. -/
def route435 : Chain :=
  ⟨⟨1728675154, 9663676416⟩, 30, [], 30⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1728675154 9663676416 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 1500648 (mod 8388608): B = 1728746578 (mod 9663676416), clock 30, endpoint 69306113 + 387420489 z. -/
def route436 : Chain :=
  ⟨⟨1728746578, 9663676416⟩, 30, [], 30⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1728746578 9663676416 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 1501112 (mod 8388608): B = 1729281106 (mod 9663676416), clock 30, endpoint 623947880 + 3486784401 z. -/
def route437 : Chain :=
  ⟨⟨1729281106, 9663676416⟩, 30, [], 30⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1729281106 9663676416 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 1501226 (mod 8388608): B = 1729412434 (mod 9663676416), clock 30, endpoint 623995265 + 3486784401 z. -/
def route438 : Chain :=
  ⟨⟨1729412434, 9663676416⟩, 30, [], 30⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1729412434 9663676416 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 1501335 (mod 8388608): B = 1729538002 (mod 9663676416), clock 30, endpoint 624040571 + 3486784401 z. -/
def route439 : Chain :=
  ⟨⟨1729538002, 9663676416⟩, 30, [], 30⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1729538002 9663676416 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 1502242 (mod 8388608): B = 1730582866 (mod 9663676416), clock 30, endpoint 624417572 + 3486784401 z. -/
def route440 : Chain :=
  ⟨⟨1730582866, 9663676416⟩, 30, [], 30⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1730582866 9663676416 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 1502362 (mod 8388608): B = 1730721106 (mod 9663676416), clock 30, endpoint 624467450 + 3486784401 z. -/
def route441 : Chain :=
  ⟨⟨1730721106, 9663676416⟩, 30, [], 30⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1730721106 9663676416 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 1502715 (mod 8388608): B = 1731127762 (mod 9663676416), clock 30, endpoint 69401576 + 387420489 z. -/
def route442 : Chain :=
  ⟨⟨1731127762, 9663676416⟩, 30, [], 30⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1731127762 9663676416 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 1502862 (mod 8388608): B = 1731297106 (mod 9663676416), clock 30, endpoint 23136122 + 129140163 z. -/
def route443 : Chain :=
  ⟨⟨1731297106, 9663676416⟩, 30, [], 30⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1731297106 9663676416 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 1502974 (mod 8388608): B = 1731426130 (mod 9663676416), clock 30, endpoint 624721835 + 3486784401 z. -/
def route444 : Chain :=
  ⟨⟨1731426130, 9663676416⟩, 30, [], 30⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1731426130 9663676416 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 1503171 (mod 8388608): B = 1731653074 (mod 9663676416), clock 30, endpoint 69422636 + 387420489 z. -/
def route445 : Chain :=
  ⟨⟨1731653074, 9663676416⟩, 30, [], 30⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1731653074 9663676416 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 1503216 (mod 8388608): B = 1731704914 (mod 9663676416), clock 30, endpoint 69424715 + 387420489 z. -/
def route446 : Chain :=
  ⟨⟨1731704914, 9663676416⟩, 30, [], 30⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1731704914 9663676416 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 1503607 (mod 8388608): B = 1732155346 (mod 9663676416), clock 30, endpoint 7715864 + 43046721 z. -/
def route447 : Chain :=
  ⟨⟨1732155346, 9663676416⟩, 30, [], 30⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1732155346 9663676416 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 1503639 (mod 8388608): B = 1732192210 (mod 9663676416), clock 30, endpoint 208332749 + 1162261467 z. -/
def route448 : Chain :=
  ⟨⟨1732192210, 9663676416⟩, 30, [], 30⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1732192210 9663676416 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 1503743 (mod 8388608): B = 1732312018 (mod 9663676416), clock 30, endpoint 23149685 + 129140163 z. -/
def route449 : Chain :=
  ⟨⟨1732312018, 9663676416⟩, 30, [], 30⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1732312018 9663676416 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 1503855 (mod 8388608): B = 1732441042 (mod 9663676416), clock 30, endpoint 69454226 + 387420489 z. -/
def route450 : Chain :=
  ⟨⟨1732441042, 9663676416⟩, 30, [], 30⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1732441042 9663676416 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 1504167 (mod 8388608): B = 1732800466 (mod 9663676416), clock 30, endpoint 69468635 + 387420489 z. -/
def route451 : Chain :=
  ⟨⟨1732800466, 9663676416⟩, 30, [], 30⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1732800466 9663676416 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 1504323 (mod 8388608): B = 1732980178 (mod 9663676416), clock 30, endpoint 208427519 + 1162261467 z. -/
def route452 : Chain :=
  ⟨⟨1732980178, 9663676416⟩, 30, [], 30⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1732980178 9663676416 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 1504547 (mod 8388608): B = 1733238226 (mod 9663676416), clock 30, endpoint 69486185 + 387420489 z. -/
def route453 : Chain :=
  ⟨⟨1733238226, 9663676416⟩, 30, [], 30⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1733238226 9663676416 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 1505007 (mod 8388608): B = 1733768146 (mod 9663676416), clock 30, endpoint 208522289 + 1162261467 z. -/
def route454 : Chain :=
  ⟨⟨1733768146, 9663676416⟩, 30, [], 30⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1733768146 9663676416 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 1505109 (mod 8388608): B = 1733885650 (mod 9663676416), clock 30, endpoint 69512141 + 387420489 z. -/
def route455 : Chain :=
  ⟨⟨1733885650, 9663676416⟩, 30, [], 30⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1733885650 9663676416 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 1505111 (mod 8388608): B = 1733887954 (mod 9663676416), clock 30, endpoint 23170745 + 129140163 z. -/
def route456 : Chain :=
  ⟨⟨1733887954, 9663676416⟩, 30, [], 30⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1733887954 9663676416 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 1505235 (mod 8388608): B = 1734030802 (mod 9663676416), clock 30, endpoint 208553879 + 1162261467 z. -/
def route457 : Chain :=
  ⟨⟨1734030802, 9663676416⟩, 30, [], 30⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1734030802 9663676416 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 1505919 (mod 8388608): B = 1734818770 (mod 9663676416), clock 30, endpoint 208648649 + 1162261467 z. -/
def route458 : Chain :=
  ⟨⟨1734818770, 9663676416⟩, 30, [], 30⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1734818770 9663676416 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 1506133 (mod 8388608): B = 1735065298 (mod 9663676416), clock 30, endpoint 69559433 + 387420489 z. -/
def route459 : Chain :=
  ⟨⟨1735065298, 9663676416⟩, 30, [], 30⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1735065298 9663676416 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 1506322 (mod 8388608): B = 1735283026 (mod 9663676416), clock 30, endpoint 208704485 + 1162261467 z. -/
def route460 : Chain :=
  ⟨⟨1735283026, 9663676416⟩, 30, [], 30⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1735283026 9663676416 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 1506477 (mod 8388608): B = 1735461586 (mod 9663676416), clock 30, endpoint 69575321 + 387420489 z. -/
def route461 : Chain :=
  ⟨⟨1735461586, 9663676416⟩, 30, [], 30⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1735461586 9663676416 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 1506920 (mod 8388608): B = 1735971922 (mod 9663676416), clock 30, endpoint 208787339 + 1162261467 z. -/
def route462 : Chain :=
  ⟨⟨1735971922, 9663676416⟩, 30, [], 30⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1735971922 9663676416 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 1507138 (mod 8388608): B = 1736223058 (mod 9663676416), clock 30, endpoint 208817543 + 1162261467 z. -/
def route463 : Chain :=
  ⟨⟨1736223058, 9663676416⟩, 30, [], 30⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1736223058 9663676416 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 1507141 (mod 8388608): B = 1736226514 (mod 9663676416), clock 30, endpoint 7733999 + 43046721 z. -/
def route464 : Chain :=
  ⟨⟨1736226514, 9663676416⟩, 30, [], 30⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1736226514 9663676416 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 1507267 (mod 8388608): B = 1736371666 (mod 9663676416), clock 30, endpoint 208835417 + 1162261467 z. -/
def route465 : Chain :=
  ⟨⟨1736371666, 9663676416⟩, 30, [], 30⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1736371666 9663676416 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 1507347 (mod 8388608): B = 1736463826 (mod 9663676416), clock 30, endpoint 626539502 + 3486784401 z. -/
def route466 : Chain :=
  ⟨⟨1736463826, 9663676416⟩, 30, [], 30⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1736463826 9663676416 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 1507393 (mod 8388608): B = 1736516818 (mod 9663676416), clock 30, endpoint 208852874 + 1162261467 z. -/
def route467 : Chain :=
  ⟨⟨1736516818, 9663676416⟩, 30, [], 30⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1736516818 9663676416 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 1507541 (mod 8388608): B = 1736687314 (mod 9663676416), clock 30, endpoint 69624461 + 387420489 z. -/
def route468 : Chain :=
  ⟨⟨1736687314, 9663676416⟩, 30, [], 30⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1736687314 9663676416 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 1507871 (mod 8388608): B = 1737067474 (mod 9663676416), clock 30, endpoint 23213234 + 129140163 z. -/
def route469 : Chain :=
  ⟨⟨1737067474, 9663676416⟩, 30, [], 30⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1737067474 9663676416 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 1508167 (mod 8388608): B = 1737408466 (mod 9663676416), clock 30, endpoint 7739264 + 43046721 z. -/
def route470 : Chain :=
  ⟨⟨1737408466, 9663676416⟩, 30, [], 30⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1737408466 9663676416 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 1508203 (mod 8388608): B = 1737449938 (mod 9663676416), clock 30, endpoint 23218346 + 129140163 z. -/
def route471 : Chain :=
  ⟨⟨1737449938, 9663676416⟩, 30, [], 30⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1737449938 9663676416 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 1509125 (mod 8388608): B = 1738512082 (mod 9663676416), clock 30, endpoint 23232539 + 129140163 z. -/
def route472 : Chain :=
  ⟨⟨1738512082, 9663676416⟩, 30, [], 30⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1738512082 9663676416 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 1509674 (mod 8388608): B = 1739144530 (mod 9663676416), clock 30, endpoint 209168912 + 1162261467 z. -/
def route473 : Chain :=
  ⟨⟨1739144530, 9663676416⟩, 30, [], 30⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1739144530 9663676416 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 1509935 (mod 8388608): B = 1739445202 (mod 9663676416), clock 30, endpoint 69735026 + 387420489 z. -/
def route474 : Chain :=
  ⟨⟨1739445202, 9663676416⟩, 30, [], 30⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1739445202 9663676416 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 1510063 (mod 8388608): B = 1739592658 (mod 9663676416), clock 30, endpoint 69740939 + 387420489 z. -/
def route475 : Chain :=
  ⟨⟨1739592658, 9663676416⟩, 30, [], 30⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1739592658 9663676416 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 1510847 (mod 8388608): B = 1740495826 (mod 9663676416), clock 30, endpoint 69777146 + 387420489 z. -/
def route476 : Chain :=
  ⟨⟨1740495826, 9663676416⟩, 30, [], 30⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1740495826 9663676416 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 1511030 (mod 8388608): B = 1740706642 (mod 9663676416), clock 30, endpoint 69785597 + 387420489 z. -/
def route477 : Chain :=
  ⟨⟨1740706642, 9663676416⟩, 30, [], 30⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1740706642 9663676416 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 1511039 (mod 8388608): B = 1740717010 (mod 9663676416), clock 30, endpoint 23262005 + 129140163 z. -/
def route478 : Chain :=
  ⟨⟨1740717010, 9663676416⟩, 30, [], 30⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1740717010 9663676416 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 1511076 (mod 8388608): B = 1740759634 (mod 9663676416), clock 30, endpoint 69787721 + 387420489 z. -/
def route479 : Chain :=
  ⟨⟨1740759634, 9663676416⟩, 30, [], 30⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1740759634 9663676416 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 1511384 (mod 8388608): B = 1741114450 (mod 9663676416), clock 30, endpoint 209405837 + 1162261467 z. -/
def route480 : Chain :=
  ⟨⟨1741114450, 9663676416⟩, 30, [], 30⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1741114450 9663676416 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 1511434 (mod 8388608): B = 1741172050 (mod 9663676416), clock 30, endpoint 209412764 + 1162261467 z. -/
def route481 : Chain :=
  ⟨⟨1741172050, 9663676416⟩, 30, [], 30⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1741172050 9663676416 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 1511662 (mod 8388608): B = 1741434706 (mod 9663676416), clock 30, endpoint 209444354 + 1162261467 z. -/
def route482 : Chain :=
  ⟨⟨1741434706, 9663676416⟩, 30, [], 30⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1741434706 9663676416 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 1511760 (mod 8388608): B = 1741547602 (mod 9663676416), clock 30, endpoint 69819311 + 387420489 z. -/
def route483 : Chain :=
  ⟨⟨1741547602, 9663676416⟩, 30, [], 30⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1741547602 9663676416 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 1511779 (mod 8388608): B = 1741569490 (mod 9663676416), clock 30, endpoint 209460566 + 1162261467 z. -/
def route484 : Chain :=
  ⟨⟨1741569490, 9663676416⟩, 30, [], 30⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1741569490 9663676416 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 1511815 (mod 8388608): B = 1741610962 (mod 9663676416), clock 30, endpoint 7757984 + 43046721 z. -/
def route485 : Chain :=
  ⟨⟨1741610962, 9663676416⟩, 30, [], 30⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1741610962 9663676416 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 1511951 (mod 8388608): B = 1741767634 (mod 9663676416), clock 30, endpoint 23276045 + 129140163 z. -/
def route486 : Chain :=
  ⟨⟨1741767634, 9663676416⟩, 30, [], 30⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1741767634 9663676416 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 1511988 (mod 8388608): B = 1741810258 (mod 9663676416), clock 30, endpoint 69829841 + 387420489 z. -/
def route487 : Chain :=
  ⟨⟨1741810258, 9663676416⟩, 30, [], 30⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1741810258 9663676416 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 1512087 (mod 8388608): B = 1741924306 (mod 9663676416), clock 30, endpoint 628509719 + 3486784401 z. -/
def route488 : Chain :=
  ⟨⟨1741924306, 9663676416⟩, 30, [], 30⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1741924306 9663676416 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 1512094 (mod 8388608): B = 1741932370 (mod 9663676416), clock 30, endpoint 69834737 + 387420489 z. -/
def route489 : Chain :=
  ⟨⟨1741932370, 9663676416⟩, 30, [], 30⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1741932370 9663676416 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 1512271 (mod 8388608): B = 1742136274 (mod 9663676416), clock 30, endpoint 7760324 + 43046721 z. -/
def route490 : Chain :=
  ⟨⟨1742136274, 9663676416⟩, 30, [], 30⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1742136274 9663676416 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 1512296 (mod 8388608): B = 1742165074 (mod 9663676416), clock 30, endpoint 209532197 + 1162261467 z. -/
def route491 : Chain :=
  ⟨⟨1742165074, 9663676416⟩, 30, [], 30⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1742165074 9663676416 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 1512368 (mod 8388608): B = 1742248018 (mod 9663676416), clock 30, endpoint 69847391 + 387420489 z. -/
def route492 : Chain :=
  ⟨⟨1742248018, 9663676416⟩, 30, [], 30⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1742248018 9663676416 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 1512773 (mod 8388608): B = 1742714578 (mod 9663676416), clock 30, endpoint 23288699 + 129140163 z. -/
def route493 : Chain :=
  ⟨⟨1742714578, 9663676416⟩, 30, [], 30⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1742714578 9663676416 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 1513208 (mod 8388608): B = 1743215698 (mod 9663676416), clock 30, endpoint 209658557 + 1162261467 z. -/
def route494 : Chain :=
  ⟨⟨1743215698, 9663676416⟩, 30, [], 30⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1743215698 9663676416 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 1513318 (mod 8388608): B = 1743342418 (mod 9663676416), clock 30, endpoint 69891266 + 387420489 z. -/
def route495 : Chain :=
  ⟨⟨1743342418, 9663676416⟩, 30, [], 30⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1743342418 9663676416 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 1513926 (mod 8388608): B = 1744042834 (mod 9663676416), clock 30, endpoint 69919346 + 387420489 z. -/
def route496 : Chain :=
  ⟨⟨1744042834, 9663676416⟩, 30, [], 30⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1744042834 9663676416 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 1515534 (mod 8388608): B = 1745895250 (mod 9663676416), clock 30, endpoint 209980829 + 1162261467 z. -/
def route497 : Chain :=
  ⟨⟨1745895250, 9663676416⟩, 30, [], 30⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1745895250 9663676416 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 1515562 (mod 8388608): B = 1745927506 (mod 9663676416), clock 30, endpoint 209984708 + 1162261467 z. -/
def route498 : Chain :=
  ⟨⟨1745927506, 9663676416⟩, 30, [], 30⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1745927506 9663676416 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 1515563 (mod 8388608): B = 1745928658 (mod 9663676416), clock 30, endpoint 629954540 + 3486784401 z. -/
def route499 : Chain :=
  ⟨⟨1745928658, 9663676416⟩, 30, [], 30⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1745928658 9663676416 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 1515590 (mod 8388608): B = 1745959762 (mod 9663676416), clock 30, endpoint 69996197 + 387420489 z. -/
def route500 : Chain :=
  ⟨⟨1745959762, 9663676416⟩, 30, [], 30⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1745959762 9663676416 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 1515690 (mod 8388608): B = 1746074962 (mod 9663676416), clock 30, endpoint 630007328 + 3486784401 z. -/
def route501 : Chain :=
  ⟨⟨1746074962, 9663676416⟩, 30, [], 30⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1746074962 9663676416 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 1515725 (mod 8388608): B = 1746115282 (mod 9663676416), clock 30, endpoint 70002431 + 387420489 z. -/
def route502 : Chain :=
  ⟨⟨1746115282, 9663676416⟩, 30, [], 30⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1746115282 9663676416 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 1515762 (mod 8388608): B = 1746157906 (mod 9663676416), clock 30, endpoint 210012419 + 1162261467 z. -/
def route503 : Chain :=
  ⟨⟨1746157906, 9663676416⟩, 30, [], 30⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1746157906 9663676416 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 1515958 (mod 8388608): B = 1746383698 (mod 9663676416), clock 30, endpoint 23337731 + 129140163 z. -/
def route504 : Chain :=
  ⟨⟨1746383698, 9663676416⟩, 30, [], 30⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1746383698 9663676416 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 1516376 (mod 8388608): B = 1746865234 (mod 9663676416), clock 30, endpoint 23344166 + 129140163 z. -/
def route505 : Chain :=
  ⟨⟨1746865234, 9663676416⟩, 30, [], 30⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1746865234 9663676416 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 1516421 (mod 8388608): B = 1746917074 (mod 9663676416), clock 30, endpoint 23344859 + 129140163 z. -/
def route506 : Chain :=
  ⟨⟨1746917074, 9663676416⟩, 30, [], 30⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1746917074 9663676416 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 1516722 (mod 8388608): B = 1747263826 (mod 9663676416), clock 30, endpoint 630436286 + 3486784401 z. -/
def route507 : Chain :=
  ⟨⟨1747263826, 9663676416⟩, 30, [], 30⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1747263826 9663676416 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 1517172 (mod 8388608): B = 1747782226 (mod 9663676416), clock 30, endpoint 630623333 + 3486784401 z. -/
def route508 : Chain :=
  ⟨⟨1747782226, 9663676416⟩, 30, [], 30⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1747782226 9663676416 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 1517400 (mod 8388608): B = 1748044882 (mod 9663676416), clock 30, endpoint 630718103 + 3486784401 z. -/
def route509 : Chain :=
  ⟨⟨1748044882, 9663676416⟩, 30, [], 30⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1748044882 9663676416 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 1517770 (mod 8388608): B = 1748471122 (mod 9663676416), clock 30, endpoint 630871895 + 3486784401 z. -/
def route510 : Chain :=
  ⟨⟨1748471122, 9663676416⟩, 30, [], 30⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1748471122 9663676416 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 1518029 (mod 8388608): B = 1748769490 (mod 9663676416), clock 30, endpoint 70108841 + 387420489 z. -/
def route511 : Chain :=
  ⟨⟨1748769490, 9663676416⟩, 30, [], 30⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1748769490 9663676416 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 1518431 (mod 8388608): B = 1749232594 (mod 9663676416), clock 30, endpoint 631146644 + 3486784401 z. -/
def route512 : Chain :=
  ⟨⟨1749232594, 9663676416⟩, 30, [], 30⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1749232594 9663676416 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 1518644 (mod 8388608): B = 1749477970 (mod 9663676416), clock 30, endpoint 631235180 + 3486784401 z. -/
def route513 : Chain :=
  ⟨⟨1749477970, 9663676416⟩, 30, [], 30⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1749477970 9663676416 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 1519000 (mod 8388608): B = 1749888082 (mod 9663676416), clock 30, endpoint 210461051 + 1162261467 z. -/
def route514 : Chain :=
  ⟨⟨1749888082, 9663676416⟩, 30, [], 30⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1749888082 9663676416 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 1519439 (mod 8388608): B = 1750393810 (mod 9663676416), clock 30, endpoint 7797107 + 43046721 z. -/
def route515 : Chain :=
  ⟨⟨1750393810, 9663676416⟩, 30, [], 30⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1750393810 9663676416 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 1519575 (mod 8388608): B = 1750550482 (mod 9663676416), clock 30, endpoint 210540719 + 1162261467 z. -/
def route516 : Chain :=
  ⟨⟨1750550482, 9663676416⟩, 30, [], 30⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1750550482 9663676416 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 1519649 (mod 8388608): B = 1750635730 (mod 9663676416), clock 30, endpoint 70183658 + 387420489 z. -/
def route517 : Chain :=
  ⟨⟨1750635730, 9663676416⟩, 30, [], 30⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1750635730 9663676416 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 1519789 (mod 8388608): B = 1750797010 (mod 9663676416), clock 30, endpoint 210570374 + 1162261467 z. -/
def route518 : Chain :=
  ⟨⟨1750797010, 9663676416⟩, 30, [], 30⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1750797010 9663676416 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 1520237 (mod 8388608): B = 1751313106 (mod 9663676416), clock 30, endpoint 7801202 + 43046721 z. -/
def route519 : Chain :=
  ⟨⟨1751313106, 9663676416⟩, 30, [], 30⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1751313106 9663676416 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 1520601 (mod 8388608): B = 1751732434 (mod 9663676416), clock 30, endpoint 23409209 + 129140163 z. -/
def route520 : Chain :=
  ⟨⟨1751732434, 9663676416⟩, 30, [], 30⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1751732434 9663676416 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 1520607 (mod 8388608): B = 1751739346 (mod 9663676416), clock 30, endpoint 70227902 + 387420489 z. -/
def route521 : Chain :=
  ⟨⟨1751739346, 9663676416⟩, 30, [], 30⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1751739346 9663676416 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 1520786 (mod 8388608): B = 1751945554 (mod 9663676416), clock 30, endpoint 210708506 + 1162261467 z. -/
def route522 : Chain :=
  ⟨⟨1751945554, 9663676416⟩, 30, [], 30⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1751945554 9663676416 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 1521042 (mod 8388608): B = 1752240466 (mod 9663676416), clock 30, endpoint 210743975 + 1162261467 z. -/
def route523 : Chain :=
  ⟨⟨1752240466, 9663676416⟩, 30, [], 30⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1752240466 9663676416 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 1521090 (mod 8388608): B = 1752295762 (mod 9663676416), clock 30, endpoint 210750626 + 1162261467 z. -/
def route524 : Chain :=
  ⟨⟨1752295762, 9663676416⟩, 30, [], 30⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1752295762 9663676416 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 1521101 (mod 8388608): B = 1752308434 (mod 9663676416), clock 30, endpoint 70250717 + 387420489 z. -/
def route525 : Chain :=
  ⟨⟨1752308434, 9663676416⟩, 30, [], 30⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1752308434 9663676416 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 1521519 (mod 8388608): B = 1752789970 (mod 9663676416), clock 30, endpoint 70270022 + 387420489 z. -/
def route526 : Chain :=
  ⟨⟨1752789970, 9663676416⟩, 30, [], 30⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1752789970 9663676416 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 1521628 (mod 8388608): B = 1752915538 (mod 9663676416), clock 30, endpoint 23425019 + 129140163 z. -/
def route527 : Chain :=
  ⟨⟨1752915538, 9663676416⟩, 30, [], 30⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1752915538 9663676416 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 1521637 (mod 8388608): B = 1752925906 (mod 9663676416), clock 30, endpoint 210826415 + 1162261467 z. -/
def route528 : Chain :=
  ⟨⟨1752925906, 9663676416⟩, 30, [], 30⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1752925906 9663676416 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 1522036 (mod 8388608): B = 1753385554 (mod 9663676416), clock 30, endpoint 70293899 + 387420489 z. -/
def route529 : Chain :=
  ⟨⟨1753385554, 9663676416⟩, 30, [], 30⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1753385554 9663676416 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 1522279 (mod 8388608): B = 1753665490 (mod 9663676416), clock 30, endpoint 70305122 + 387420489 z. -/
def route530 : Chain :=
  ⟨⟨1753665490, 9663676416⟩, 30, [], 30⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1753665490 9663676416 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 1522431 (mod 8388608): B = 1753840594 (mod 9663676416), clock 30, endpoint 70312142 + 387420489 z. -/
def route531 : Chain :=
  ⟨⟨1753840594, 9663676416⟩, 30, [], 30⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1753840594 9663676416 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 1522690 (mod 8388608): B = 1754138962 (mod 9663676416), clock 30, endpoint 632916929 + 3486784401 z. -/
def route532 : Chain :=
  ⟨⟨1754138962, 9663676416⟩, 30, [], 30⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1754138962 9663676416 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 1522735 (mod 8388608): B = 1754190802 (mod 9663676416), clock 30, endpoint 70326182 + 387420489 z. -/
def route533 : Chain :=
  ⟨⟨1754190802, 9663676416⟩, 30, [], 30⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1754190802 9663676416 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 1522767 (mod 8388608): B = 1754227666 (mod 9663676416), clock 30, endpoint 23442554 + 129140163 z. -/
def route534 : Chain :=
  ⟨⟨1754227666, 9663676416⟩, 30, [], 30⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1754227666 9663676416 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 1523099 (mod 8388608): B = 1754610130 (mod 9663676416), clock 30, endpoint 211028978 + 1162261467 z. -/
def route535 : Chain :=
  ⟨⟨1754610130, 9663676416⟩, 30, [], 30⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1754610130 9663676416 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 1523305 (mod 8388608): B = 1754847442 (mod 9663676416), clock 30, endpoint 70352507 + 387420489 z. -/
def route536 : Chain :=
  ⟨⟨1754847442, 9663676416⟩, 30, [], 30⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1754847442 9663676416 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 1525061 (mod 8388608): B = 1756870354 (mod 9663676416), clock 30, endpoint 23477870 + 129140163 z. -/
def route537 : Chain :=
  ⟨⟨1756870354, 9663676416⟩, 30, [], 30⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1756870354 9663676416 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 1525107 (mod 8388608): B = 1756923346 (mod 9663676416), clock 30, endpoint 633921572 + 3486784401 z. -/
def route538 : Chain :=
  ⟨⟨1756923346, 9663676416⟩, 30, [], 30⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1756923346 9663676416 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 1525489 (mod 8388608): B = 1757363410 (mod 9663676416), clock 30, endpoint 23484458 + 129140163 z. -/
def route539 : Chain :=
  ⟨⟨1757363410, 9663676416⟩, 30, [], 30⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1757363410 9663676416 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 1526408 (mod 8388608): B = 1758422098 (mod 9663676416), clock 30, endpoint 211487447 + 1162261467 z. -/
def route540 : Chain :=
  ⟨⟨1758422098, 9663676416⟩, 30, [], 30⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1758422098 9663676416 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 1526623 (mod 8388608): B = 1758669778 (mod 9663676416), clock 30, endpoint 634551707 + 3486784401 z. -/
def route541 : Chain :=
  ⟨⟨1758669778, 9663676416⟩, 30, [], 30⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1758669778 9663676416 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 1527554 (mod 8388608): B = 1759742290 (mod 9663676416), clock 30, endpoint 70548743 + 387420489 z. -/
def route542 : Chain :=
  ⟨⟨1759742290, 9663676416⟩, 30, [], 30⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1759742290 9663676416 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 1528116 (mod 8388608): B = 1760389714 (mod 9663676416), clock 30, endpoint 70574699 + 387420489 z. -/
def route543 : Chain :=
  ⟨⟨1760389714, 9663676416⟩, 30, [], 30⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1760389714 9663676416 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 1528128 (mod 8388608): B = 1760403538 (mod 9663676416), clock 30, endpoint 211725758 + 1162261467 z. -/
def route544 : Chain :=
  ⟨⟨1760403538, 9663676416⟩, 30, [], 30⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1760403538 9663676416 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 1528815 (mod 8388608): B = 1761194962 (mod 9663676416), clock 30, endpoint 7845221 + 43046721 z. -/
def route545 : Chain :=
  ⟨⟨1761194962, 9663676416⟩, 30, [], 30⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1761194962 9663676416 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 1528831 (mod 8388608): B = 1761213394 (mod 9663676416), clock 30, endpoint 635469482 + 3486784401 z. -/
def route546 : Chain :=
  ⟨⟨1761213394, 9663676416⟩, 30, [], 30⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1761213394 9663676416 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 1529030 (mod 8388608): B = 1761442642 (mod 9663676416), clock 30, endpoint 23538971 + 129140163 z. -/
def route547 : Chain :=
  ⟨⟨1761442642, 9663676416⟩, 30, [], 30⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1761442642 9663676416 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 1529061 (mod 8388608): B = 1761478354 (mod 9663676416), clock 30, endpoint 23539448 + 129140163 z. -/
def route548 : Chain :=
  ⟨⟨1761478354, 9663676416⟩, 30, [], 30⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1761478354 9663676416 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 1529139 (mod 8388608): B = 1761568210 (mod 9663676416), clock 30, endpoint 211865834 + 1162261467 z. -/
def route549 : Chain :=
  ⟨⟨1761568210, 9663676416⟩, 30, [], 30⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1761568210 9663676416 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 1529454 (mod 8388608): B = 1761931090 (mod 9663676416), clock 30, endpoint 70636493 + 387420489 z. -/
def route550 : Chain :=
  ⟨⟨1761931090, 9663676416⟩, 30, [], 30⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1761931090 9663676416 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 1529471 (mod 8388608): B = 1761950674 (mod 9663676416), clock 30, endpoint 7848587 + 43046721 z. -/
def route551 : Chain :=
  ⟨⟨1761950674, 9663676416⟩, 30, [], 30⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1761950674 9663676416 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 1529507 (mod 8388608): B = 1761992146 (mod 9663676416), clock 30, endpoint 23546315 + 129140163 z. -/
def route552 : Chain :=
  ⟨⟨1761992146, 9663676416⟩, 30, [], 30⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1761992146 9663676416 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 1529517 (mod 8388608): B = 1762003666 (mod 9663676416), clock 30, endpoint 23546468 + 129140163 z. -/
def route553 : Chain :=
  ⟨⟨1762003666, 9663676416⟩, 30, [], 30⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1762003666 9663676416 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 1529807 (mod 8388608): B = 1762337746 (mod 9663676416), clock 30, endpoint 211958390 + 1162261467 z. -/
def route554 : Chain :=
  ⟨⟨1762337746, 9663676416⟩, 30, [], 30⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1762337746 9663676416 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 1529871 (mod 8388608): B = 1762411474 (mod 9663676416), clock 30, endpoint 70655753 + 387420489 z. -/
def route555 : Chain :=
  ⟨⟨1762411474, 9663676416⟩, 30, [], 30⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1762411474 9663676416 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 1530058 (mod 8388608): B = 1762626898 (mod 9663676416), clock 30, endpoint 211993163 + 1162261467 z. -/
def route556 : Chain :=
  ⟨⟨1762626898, 9663676416⟩, 30, [], 30⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1762626898 9663676416 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 1530663 (mod 8388608): B = 1763323858 (mod 9663676416), clock 30, endpoint 636230963 + 3486784401 z. -/
def route557 : Chain :=
  ⟨⟨1763323858, 9663676416⟩, 30, [], 30⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1763323858 9663676416 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 1530839 (mod 8388608): B = 1763526610 (mod 9663676416), clock 30, endpoint 212101373 + 1162261467 z. -/
def route558 : Chain :=
  ⟨⟨1763526610, 9663676416⟩, 30, [], 30⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1763526610 9663676416 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 1531871 (mod 8388608): B = 1764715474 (mod 9663676416), clock 30, endpoint 70748120 + 387420489 z. -/
def route559 : Chain :=
  ⟨⟨1764715474, 9663676416⟩, 30, [], 30⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1764715474 9663676416 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 1532222 (mod 8388608): B = 1765119826 (mod 9663676416), clock 30, endpoint 23588111 + 129140163 z. -/
def route560 : Chain :=
  ⟨⟨1765119826, 9663676416⟩, 30, [], 30⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1765119826 9663676416 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 1532251 (mod 8388608): B = 1765153234 (mod 9663676416), clock 30, endpoint 636891032 + 3486784401 z. -/
def route561 : Chain :=
  ⟨⟨1765153234, 9663676416⟩, 30, [], 30⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1765153234 9663676416 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 1532344 (mod 8388608): B = 1765260370 (mod 9663676416), clock 30, endpoint 212309894 + 1162261467 z. -/
def route562 : Chain :=
  ⟨⟨1765260370, 9663676416⟩, 30, [], 30⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1765260370 9663676416 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 1532372 (mod 8388608): B = 1765292626 (mod 9663676416), clock 30, endpoint 70771259 + 387420489 z. -/
def route563 : Chain :=
  ⟨⟨1765292626, 9663676416⟩, 30, [], 30⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1765292626 9663676416 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 1532425 (mod 8388608): B = 1765353682 (mod 9663676416), clock 30, endpoint 212321117 + 1162261467 z. -/
def route564 : Chain :=
  ⟨⟨1765353682, 9663676416⟩, 30, [], 30⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1765353682 9663676416 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 1532426 (mod 8388608): B = 1765354834 (mod 9663676416), clock 30, endpoint 70773752 + 387420489 z. -/
def route565 : Chain :=
  ⟨⟨1765354834, 9663676416⟩, 30, [], 30⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1765354834 9663676416 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 1532782 (mod 8388608): B = 1765764946 (mod 9663676416), clock 30, endpoint 637111739 + 3486784401 z. -/
def route566 : Chain :=
  ⟨⟨1765764946, 9663676416⟩, 30, [], 30⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1765764946 9663676416 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 1533170 (mod 8388608): B = 1766211922 (mod 9663676416), clock 30, endpoint 70808114 + 387420489 z. -/
def route567 : Chain :=
  ⟨⟨1766211922, 9663676416⟩, 30, [], 30⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1766211922 9663676416 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 1533336 (mod 8388608): B = 1766403154 (mod 9663676416), clock 30, endpoint 637342013 + 3486784401 z. -/
def route568 : Chain :=
  ⟨⟨1766403154, 9663676416⟩, 30, [], 30⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1766403154 9663676416 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 1533688 (mod 8388608): B = 1766808658 (mod 9663676416), clock 30, endpoint 637488326 + 3486784401 z. -/
def route569 : Chain :=
  ⟨⟨1766808658, 9663676416⟩, 30, [], 30⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1766808658 9663676416 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 1533695 (mod 8388608): B = 1766816722 (mod 9663676416), clock 30, endpoint 70832360 + 387420489 z. -/
def route570 : Chain :=
  ⟨⟨1766816722, 9663676416⟩, 30, [], 30⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1766816722 9663676416 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 1534070 (mod 8388608): B = 1767248722 (mod 9663676416), clock 30, endpoint 23616560 + 129140163 z. -/
def route571 : Chain :=
  ⟨⟨1767248722, 9663676416⟩, 30, [], 30⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1767248722 9663676416 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 1534254 (mod 8388608): B = 1767460690 (mod 9663676416), clock 30, endpoint 637723586 + 3486784401 z. -/
def route572 : Chain :=
  ⟨⟨1767460690, 9663676416⟩, 30, [], 30⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1767460690 9663676416 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 1534260 (mod 8388608): B = 1767467602 (mod 9663676416), clock 30, endpoint 23619485 + 129140163 z. -/
def route573 : Chain :=
  ⟨⟨1767467602, 9663676416⟩, 30, [], 30⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1767467602 9663676416 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 1534296 (mod 8388608): B = 1767509074 (mod 9663676416), clock 30, endpoint 637741046 + 3486784401 z. -/
def route574 : Chain :=
  ⟨⟨1767509074, 9663676416⟩, 30, [], 30⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1767509074 9663676416 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 1534531 (mod 8388608): B = 1767779794 (mod 9663676416), clock 30, endpoint 70870970 + 387420489 z. -/
def route575 : Chain :=
  ⟨⟨1767779794, 9663676416⟩, 30, [], 30⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1767779794 9663676416 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 1534637 (mod 8388608): B = 1767901906 (mod 9663676416), clock 30, endpoint 23625290 + 129140163 z. -/
def route576 : Chain :=
  ⟨⟨1767901906, 9663676416⟩, 30, [], 30⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1767901906 9663676416 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 1535096 (mod 8388608): B = 1768430674 (mod 9663676416), clock 30, endpoint 23632355 + 129140163 z. -/
def route577 : Chain :=
  ⟨⟨1768430674, 9663676416⟩, 30, [], 30⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1768430674 9663676416 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 1535345 (mod 8388608): B = 1768717522 (mod 9663676416), clock 30, endpoint 638177069 + 3486784401 z. -/
def route578 : Chain :=
  ⟨⟨1768717522, 9663676416⟩, 30, [], 30⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1768717522 9663676416 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 1535569 (mod 8388608): B = 1768975570 (mod 9663676416), clock 30, endpoint 212756726 + 1162261467 z. -/
def route579 : Chain :=
  ⟨⟨1768975570, 9663676416⟩, 30, [], 30⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1768975570 9663676416 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 1535571 (mod 8388608): B = 1768977874 (mod 9663676416), clock 30, endpoint 70919003 + 387420489 z. -/
def route580 : Chain :=
  ⟨⟨1768977874, 9663676416⟩, 30, [], 30⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1768977874 9663676416 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 1535793 (mod 8388608): B = 1769233618 (mod 9663676416), clock 30, endpoint 70929254 + 387420489 z. -/
def route581 : Chain :=
  ⟨⟨1769233618, 9663676416⟩, 30, [], 30⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1769233618 9663676416 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 1535923 (mod 8388608): B = 1769383378 (mod 9663676416), clock 30, endpoint 212805773 + 1162261467 z. -/
def route582 : Chain :=
  ⟨⟨1769383378, 9663676416⟩, 30, [], 30⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1769383378 9663676416 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 1536101 (mod 8388608): B = 1769588434 (mod 9663676416), clock 30, endpoint 212830436 + 1162261467 z. -/
def route583 : Chain :=
  ⟨⟨1769588434, 9663676416⟩, 30, [], 30⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1769588434 9663676416 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 1536350 (mod 8388608): B = 1769875282 (mod 9663676416), clock 30, endpoint 638594804 + 3486784401 z. -/
def route584 : Chain :=
  ⟨⟨1769875282, 9663676416⟩, 30, [], 30⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1769875282 9663676416 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 1536431 (mod 8388608): B = 1769968594 (mod 9663676416), clock 30, endpoint 70958720 + 387420489 z. -/
def route585 : Chain :=
  ⟨⟨1769968594, 9663676416⟩, 30, [], 30⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1769968594 9663676416 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 1536671 (mod 8388608): B = 1770245074 (mod 9663676416), clock 30, endpoint 212909411 + 1162261467 z. -/
def route586 : Chain :=
  ⟨⟨1770245074, 9663676416⟩, 30, [], 30⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1770245074 9663676416 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 1536933 (mod 8388608): B = 1770546898 (mod 9663676416), clock 30, endpoint 70981904 + 387420489 z. -/
def route587 : Chain :=
  ⟨⟨1770546898, 9663676416⟩, 30, [], 30⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1770546898 9663676416 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 1537009 (mod 8388608): B = 1770634450 (mod 9663676416), clock 30, endpoint 70985414 + 387420489 z. -/
def route588 : Chain :=
  ⟨⟨1770634450, 9663676416⟩, 30, [], 30⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1770634450 9663676416 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 1537074 (mod 8388608): B = 1770709330 (mod 9663676416), clock 30, endpoint 212965247 + 1162261467 z. -/
def route589 : Chain :=
  ⟨⟨1770709330, 9663676416⟩, 30, [], 30⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1770709330 9663676416 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 1537351 (mod 8388608): B = 1771028434 (mod 9663676416), clock 30, endpoint 71001209 + 387420489 z. -/
def route590 : Chain :=
  ⟨⟨1771028434, 9663676416⟩, 30, [], 30⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1771028434 9663676416 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 1537799 (mod 8388608): B = 1771544530 (mod 9663676416), clock 30, endpoint 71021900 + 387420489 z. -/
def route591 : Chain :=
  ⟨⟨1771544530, 9663676416⟩, 30, [], 30⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1771544530 9663676416 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 1537800 (mod 8388608): B = 1771545682 (mod 9663676416), clock 30, endpoint 639197507 + 3486784401 z. -/
def route592 : Chain :=
  ⟨⟨1771545682, 9663676416⟩, 30, [], 30⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1771545682 9663676416 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 1538590 (mod 8388608): B = 1772455762 (mod 9663676416), clock 30, endpoint 71058431 + 387420489 z. -/
def route593 : Chain :=
  ⟨⟨1772455762, 9663676416⟩, 30, [], 30⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1772455762 9663676416 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 1539666 (mod 8388608): B = 1773695314 (mod 9663676416), clock 30, endpoint 1919919368 + 10460353203 z. -/
def route594 : Chain :=
  ⟨⟨1773695314, 9663676416⟩, 30, [], 30⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1773695314 9663676416 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 1539742 (mod 8388608): B = 1773782866 (mod 9663676416), clock 30, endpoint 1920014138 + 10460353203 z. -/
def route595 : Chain :=
  ⟨⟨1773782866, 9663676416⟩, 30, [], 30⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1773782866 9663676416 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 1540309 (mod 8388608): B = 1774436050 (mod 9663676416), clock 30, endpoint 23712608 + 129140163 z. -/
def route596 : Chain :=
  ⟨⟨1774436050, 9663676416⟩, 30, [], 30⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1774436050 9663676416 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 1540447 (mod 8388608): B = 1774595026 (mod 9663676416), clock 30, endpoint 23714732 + 129140163 z. -/
def route597 : Chain :=
  ⟨⟨1774595026, 9663676416⟩, 30, [], 30⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1774595026 9663676416 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 1541267 (mod 8388608): B = 1775539666 (mod 9663676416), clock 30, endpoint 213546197 + 1162261467 z. -/
def route598 : Chain :=
  ⟨⟨1775539666, 9663676416⟩, 30, [], 30⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1775539666 9663676416 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 1541883 (mod 8388608): B = 1776249298 (mod 9663676416), clock 30, endpoint 7912280 + 43046721 z. -/
def route599 : Chain :=
  ⟨⟨1776249298, 9663676416⟩, 30, [], 30⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1776249298 9663676416 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 1542321 (mod 8388608): B = 1776753874 (mod 9663676416), clock 30, endpoint 213692231 + 1162261467 z. -/
def route600 : Chain :=
  ⟨⟨1776753874, 9663676416⟩, 30, [], 30⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1776753874 9663676416 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 1542466 (mod 8388608): B = 1776920914 (mod 9663676416), clock 30, endpoint 71237441 + 387420489 z. -/
def route601 : Chain :=
  ⟨⟨1776920914, 9663676416⟩, 30, [], 30⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1776920914 9663676416 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 1542922 (mod 8388608): B = 1777446226 (mod 9663676416), clock 30, endpoint 71258501 + 387420489 z. -/
def route602 : Chain :=
  ⟨⟨1777446226, 9663676416⟩, 30, [], 30⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1777446226 9663676416 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 1542974 (mod 8388608): B = 1777506130 (mod 9663676416), clock 30, endpoint 71260904 + 387420489 z. -/
def route603 : Chain :=
  ⟨⟨1777506130, 9663676416⟩, 30, [], 30⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1777506130 9663676416 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 1543077 (mod 8388608): B = 1777624786 (mod 9663676416), clock 30, endpoint 641390930 + 3486784401 z. -/
def route604 : Chain :=
  ⟨⟨1777624786, 9663676416⟩, 30, [], 30⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1777624786 9663676416 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 1543183 (mod 8388608): B = 1777746898 (mod 9663676416), clock 30, endpoint 23756852 + 129140163 z. -/
def route605 : Chain :=
  ⟨⟨1777746898, 9663676416⟩, 30, [], 30⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1777746898 9663676416 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 1543614 (mod 8388608): B = 1778243410 (mod 9663676416), clock 30, endpoint 71290460 + 387420489 z. -/
def route606 : Chain :=
  ⟨⟨1778243410, 9663676416⟩, 30, [], 30⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1778243410 9663676416 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 1543668 (mod 8388608): B = 1778305618 (mod 9663676416), clock 30, endpoint 213878861 + 1162261467 z. -/
def route607 : Chain :=
  ⟨⟨1778305618, 9663676416⟩, 30, [], 30⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1778305618 9663676416 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 1544176 (mod 8388608): B = 1778890834 (mod 9663676416), clock 30, endpoint 71316416 + 387420489 z. -/
def route608 : Chain :=
  ⟨⟨1778890834, 9663676416⟩, 30, [], 30⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1778890834 9663676416 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 1544518 (mod 8388608): B = 1779284818 (mod 9663676416), clock 30, endpoint 71332211 + 387420489 z. -/
def route609 : Chain :=
  ⟨⟨1779284818, 9663676416⟩, 30, [], 30⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1779284818 9663676416 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 1544743 (mod 8388608): B = 1779544018 (mod 9663676416), clock 30, endpoint 214027805 + 1162261467 z. -/
def route610 : Chain :=
  ⟨⟨1779544018, 9663676416⟩, 30, [], 30⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1779544018 9663676416 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 1545176 (mod 8388608): B = 1780042834 (mod 9663676416), clock 30, endpoint 214087799 + 1162261467 z. -/
def route611 : Chain :=
  ⟨⟨1780042834, 9663676416⟩, 30, [], 30⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1780042834 9663676416 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 1545351 (mod 8388608): B = 1780244434 (mod 9663676416), clock 30, endpoint 214112045 + 1162261467 z. -/
def route612 : Chain :=
  ⟨⟨1780244434, 9663676416⟩, 30, [], 30⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1780244434 9663676416 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 1545970 (mod 8388608): B = 1780957522 (mod 9663676416), clock 30, endpoint 71399270 + 387420489 z. -/
def route613 : Chain :=
  ⟨⟨1780957522, 9663676416⟩, 30, [], 30⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1780957522 9663676416 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 1546088 (mod 8388608): B = 1781093458 (mod 9663676416), clock 30, endpoint 214214159 + 1162261467 z. -/
def route614 : Chain :=
  ⟨⟨1781093458, 9663676416⟩, 30, [], 30⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1781093458 9663676416 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 1546335 (mod 8388608): B = 1781378002 (mod 9663676416), clock 30, endpoint 71416127 + 387420489 z. -/
def route615 : Chain :=
  ⟨⟨1781378002, 9663676416⟩, 30, [], 30⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1781378002 9663676416 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 1546658 (mod 8388608): B = 1781750098 (mod 9663676416), clock 30, endpoint 214293134 + 1162261467 z. -/
def route616 : Chain :=
  ⟨⟨1781750098, 9663676416⟩, 30, [], 30⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1781750098 9663676416 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 1546867 (mod 8388608): B = 1781990866 (mod 9663676416), clock 30, endpoint 71440697 + 387420489 z. -/
def route617 : Chain :=
  ⟨⟨1781990866, 9663676416⟩, 30, [], 30⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1781990866 9663676416 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 1547135 (mod 8388608): B = 1782299602 (mod 9663676416), clock 30, endpoint 23817692 + 129140163 z. -/
def route618 : Chain :=
  ⟨⟨1782299602, 9663676416⟩, 30, [], 30⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1782299602 9663676416 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 1547622 (mod 8388608): B = 1782860626 (mod 9663676416), clock 30, endpoint 23825189 + 129140163 z. -/
def route619 : Chain :=
  ⟨⟨1782860626, 9663676416⟩, 30, [], 30⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1782860626 9663676416 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 1547738 (mod 8388608): B = 1782994258 (mod 9663676416), clock 30, endpoint 643328306 + 3486784401 z. -/
def route620 : Chain :=
  ⟨⟨1782994258, 9663676416⟩, 30, [], 30⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1782994258 9663676416 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 1548095 (mod 8388608): B = 1783405522 (mod 9663676416), clock 30, endpoint 1930430090 + 10460353203 z. -/
def route621 : Chain :=
  ⟨⟨1783405522, 9663676416⟩, 30, [], 30⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1783405522 9663676416 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 1548198 (mod 8388608): B = 1783524178 (mod 9663676416), clock 30, endpoint 214506503 + 1162261467 z. -/
def route622 : Chain :=
  ⟨⟨1783524178, 9663676416⟩, 30, [], 30⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1783524178 9663676416 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 1548290 (mod 8388608): B = 1783630162 (mod 9663676416), clock 30, endpoint 214519250 + 1162261467 z. -/
def route623 : Chain :=
  ⟨⟨1783630162, 9663676416⟩, 30, [], 30⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1783630162 9663676416 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 1548463 (mod 8388608): B = 1783829458 (mod 9663676416), clock 30, endpoint 71514407 + 387420489 z. -/
def route624 : Chain :=
  ⟨⟨1783829458, 9663676416⟩, 30, [], 30⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1783829458 9663676416 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 1548722 (mod 8388608): B = 1784127826 (mod 9663676416), clock 30, endpoint 643737314 + 3486784401 z. -/
def route625 : Chain :=
  ⟨⟨1784127826, 9663676416⟩, 30, [], 30⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1784127826 9663676416 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 1549064 (mod 8388608): B = 1784521810 (mod 9663676416), clock 30, endpoint 643879469 + 3486784401 z. -/
def route626 : Chain :=
  ⟨⟨1784521810, 9663676416⟩, 30, [], 30⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1784521810 9663676416 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 1549507 (mod 8388608): B = 1785032146 (mod 9663676416), clock 30, endpoint 7951403 + 43046721 z. -/
def route627 : Chain :=
  ⟨⟨1785032146, 9663676416⟩, 30, [], 30⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1785032146 9663676416 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 1549560 (mod 8388608): B = 1785093202 (mod 9663676416), clock 30, endpoint 23855024 + 129140163 z. -/
def route628 : Chain :=
  ⟨⟨1785093202, 9663676416⟩, 30, [], 30⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1785093202 9663676416 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 1550591 (mod 8388608): B = 1786280914 (mod 9663676416), clock 30, endpoint 71612687 + 387420489 z. -/
def route629 : Chain :=
  ⟨⟨1786280914, 9663676416⟩, 30, [], 30⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1786280914 9663676416 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 1550705 (mod 8388608): B = 1786412242 (mod 9663676416), clock 30, endpoint 71617952 + 387420489 z. -/
def route630 : Chain :=
  ⟨⟨1786412242, 9663676416⟩, 30, [], 30⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1786412242 9663676416 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 1550712 (mod 8388608): B = 1786420306 (mod 9663676416), clock 30, endpoint 71618276 + 387420489 z. -/
def route631 : Chain :=
  ⟨⟨1786420306, 9663676416⟩, 30, [], 30⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1786420306 9663676416 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 1552030 (mod 8388608): B = 1787938642 (mod 9663676416), clock 30, endpoint 645112307 + 3486784401 z. -/
def route632 : Chain :=
  ⟨⟨1787938642, 9663676416⟩, 30, [], 30⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1787938642 9663676416 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 1552182 (mod 8388608): B = 1788113746 (mod 9663676416), clock 30, endpoint 645175487 + 3486784401 z. -/
def route633 : Chain :=
  ⟨⟨1788113746, 9663676416⟩, 30, [], 30⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1788113746 9663676416 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 1552554 (mod 8388608): B = 1788542290 (mod 9663676416), clock 30, endpoint 215110037 + 1162261467 z. -/
def route634 : Chain :=
  ⟨⟨1788542290, 9663676416⟩, 30, [], 30⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1788542290 9663676416 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 1552813 (mod 8388608): B = 1788840658 (mod 9663676416), clock 30, endpoint 7968368 + 43046721 z. -/
def route635 : Chain :=
  ⟨⟨1788840658, 9663676416⟩, 30, [], 30⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1788840658 9663676416 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 1552939 (mod 8388608): B = 1788985810 (mod 9663676416), clock 30, endpoint 215163380 + 1162261467 z. -/
def route636 : Chain :=
  ⟨⟨1788985810, 9663676416⟩, 30, [], 30⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1788985810 9663676416 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 1552997 (mod 8388608): B = 1789052626 (mod 9663676416), clock 30, endpoint 215171417 + 1162261467 z. -/
def route637 : Chain :=
  ⟨⟨1789052626, 9663676416⟩, 30, [], 30⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1789052626 9663676416 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 1553031 (mod 8388608): B = 1789091794 (mod 9663676416), clock 30, endpoint 71725376 + 387420489 z. -/
def route638 : Chain :=
  ⟨⟨1789091794, 9663676416⟩, 30, [], 30⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1789091794 9663676416 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 1553134 (mod 8388608): B = 1789210450 (mod 9663676416), clock 30, endpoint 215190398 + 1162261467 z. -/
def route639 : Chain :=
  ⟨⟨1789210450, 9663676416⟩, 30, [], 30⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1789210450 9663676416 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 1553362 (mod 8388608): B = 1789473106 (mod 9663676416), clock 30, endpoint 215221988 + 1162261467 z. -/
def route640 : Chain :=
  ⟨⟨1789473106, 9663676416⟩, 30, [], 30⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1789473106 9663676416 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 1553699 (mod 8388608): B = 1789861330 (mod 9663676416), clock 30, endpoint 215268680 + 1162261467 z. -/
def route641 : Chain :=
  ⟨⟨1789861330, 9663676416⟩, 30, [], 30⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1789861330 9663676416 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 1553797 (mod 8388608): B = 1789974226 (mod 9663676416), clock 30, endpoint 71760755 + 387420489 z. -/
def route642 : Chain :=
  ⟨⟨1789974226, 9663676416⟩, 30, [], 30⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1789974226 9663676416 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 1554046 (mod 8388608): B = 1790261074 (mod 9663676416), clock 30, endpoint 215316758 + 1162261467 z. -/
def route643 : Chain :=
  ⟨⟨1790261074, 9663676416⟩, 30, [], 30⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1790261074 9663676416 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 1554155 (mod 8388608): B = 1790386642 (mod 9663676416), clock 30, endpoint 215331860 + 1162261467 z. -/
def route644 : Chain :=
  ⟨⟨1790386642, 9663676416⟩, 30, [], 30⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1790386642 9663676416 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 1554181 (mod 8388608): B = 1790416594 (mod 9663676416), clock 30, endpoint 7975388 + 43046721 z. -/
def route645 : Chain :=
  ⟨⟨1790416594, 9663676416⟩, 30, [], 30⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1790416594 9663676416 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 1554536 (mod 8388608): B = 1790825554 (mod 9663676416), clock 30, endpoint 71794883 + 387420489 z. -/
def route646 : Chain :=
  ⟨⟨1790825554, 9663676416⟩, 30, [], 30⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1790825554 9663676416 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 1554654 (mod 8388608): B = 1790961490 (mod 9663676416), clock 30, endpoint 215400998 + 1162261467 z. -/
def route647 : Chain :=
  ⟨⟨1790961490, 9663676416⟩, 30, [], 30⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1790961490 9663676416 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 1554878 (mod 8388608): B = 1791219538 (mod 9663676416), clock 30, endpoint 71810678 + 387420489 z. -/
def route648 : Chain :=
  ⟨⟨1791219538, 9663676416⟩, 30, [], 30⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1791219538 9663676416 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 1555315 (mod 8388608): B = 1791722962 (mod 9663676416), clock 30, endpoint 215492582 + 1162261467 z. -/
def route649 : Chain :=
  ⟨⟨1791722962, 9663676416⟩, 30, [], 30⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1791722962 9663676416 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 1555349 (mod 8388608): B = 1791762130 (mod 9663676416), clock 30, endpoint 7981382 + 43046721 z. -/
def route650 : Chain :=
  ⟨⟨1791762130, 9663676416⟩, 30, [], 30⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1791762130 9663676416 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 1555443 (mod 8388608): B = 1791870418 (mod 9663676416), clock 30, endpoint 23945591 + 129140163 z. -/
def route651 : Chain :=
  ⟨⟨1791870418, 9663676416⟩, 30, [], 30⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1791870418 9663676416 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 1555448 (mod 8388608): B = 1791876178 (mod 9663676416), clock 30, endpoint 71837003 + 387420489 z. -/
def route652 : Chain :=
  ⟨⟨1791876178, 9663676416⟩, 30, [], 30⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1791876178 9663676416 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 1555498 (mod 8388608): B = 1791933778 (mod 9663676416), clock 30, endpoint 1939661417 + 10460353203 z. -/
def route653 : Chain :=
  ⟨⟨1791933778, 9663676416⟩, 30, [], 30⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1791933778 9663676416 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 1556127 (mod 8388608): B = 1792658386 (mod 9663676416), clock 30, endpoint 23956121 + 129140163 z. -/
def route654 : Chain :=
  ⟨⟨1792658386, 9663676416⟩, 30, [], 30⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1792658386 9663676416 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 1556197 (mod 8388608): B = 1792739026 (mod 9663676416), clock 30, endpoint 215614784 + 1162261467 z. -/
def route655 : Chain :=
  ⟨⟨1792739026, 9663676416⟩, 30, [], 30⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1792739026 9663676416 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 1556529 (mod 8388608): B = 1793121490 (mod 9663676416), clock 30, endpoint 215660783 + 1162261467 z. -/
def route656 : Chain :=
  ⟨⟨1793121490, 9663676416⟩, 30, [], 30⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1793121490 9663676416 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 1557039 (mod 8388608): B = 1793709010 (mod 9663676416), clock 30, endpoint 23970161 + 129140163 z. -/
def route657 : Chain :=
  ⟨⟨1793709010, 9663676416⟩, 30, [], 30⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1793709010 9663676416 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 1557044 (mod 8388608): B = 1793714770 (mod 9663676416), clock 30, endpoint 71910713 + 387420489 z. -/
def route658 : Chain :=
  ⟨⟨1793714770, 9663676416⟩, 30, [], 30⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1793714770 9663676416 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 1557253 (mod 8388608): B = 1793955538 (mod 9663676416), clock 30, endpoint 215761097 + 1162261467 z. -/
def route659 : Chain :=
  ⟨⟨1793955538, 9663676416⟩, 30, [], 30⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1793955538 9663676416 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 1557495 (mod 8388608): B = 1794234322 (mod 9663676416), clock 30, endpoint 23977181 + 129140163 z. -/
def route660 : Chain :=
  ⟨⟨1794234322, 9663676416⟩, 30, [], 30⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1794234322 9663676416 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 1557913 (mod 8388608): B = 1794715858 (mod 9663676416), clock 30, endpoint 23983616 + 129140163 z. -/
def route661 : Chain :=
  ⟨⟨1794715858, 9663676416⟩, 30, [], 30⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1794715858 9663676416 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 1558314 (mod 8388608): B = 1795177810 (mod 9663676416), clock 30, endpoint 647724296 + 3486784401 z. -/
def route662 : Chain :=
  ⟨⟨1795177810, 9663676416⟩, 30, [], 30⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1795177810 9663676416 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 1558363 (mod 8388608): B = 1795234258 (mod 9663676416), clock 30, endpoint 215914889 + 1162261467 z. -/
def route663 : Chain :=
  ⟨⟨1795234258, 9663676416⟩, 30, [], 30⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1795234258 9663676416 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 1558739 (mod 8388608): B = 1795667410 (mod 9663676416), clock 30, endpoint 71988995 + 387420489 z. -/
def route664 : Chain :=
  ⟨⟨1795667410, 9663676416⟩, 30, [], 30⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1795667410 9663676416 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 1558982 (mod 8388608): B = 1795947346 (mod 9663676416), clock 30, endpoint 72000218 + 387420489 z. -/
def route665 : Chain :=
  ⟨⟨1795947346, 9663676416⟩, 30, [], 30⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1795947346 9663676416 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 1559015 (mod 8388608): B = 1795985362 (mod 9663676416), clock 30, endpoint 24000581 + 129140163 z. -/
def route666 : Chain :=
  ⟨⟨1795985362, 9663676416⟩, 30, [], 30⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1795985362 9663676416 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 1559141 (mod 8388608): B = 1796130514 (mod 9663676416), clock 30, endpoint 72007562 + 387420489 z. -/
def route667 : Chain :=
  ⟨⟨1796130514, 9663676416⟩, 30, [], 30⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1796130514 9663676416 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 1559640 (mod 8388608): B = 1796705362 (mod 9663676416), clock 30, endpoint 216091820 + 1162261467 z. -/
def route668 : Chain :=
  ⟨⟨1796705362, 9663676416⟩, 30, [], 30⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1796705362 9663676416 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 1559666 (mod 8388608): B = 1796735314 (mod 9663676416), clock 30, endpoint 72031808 + 387420489 z. -/
def route669 : Chain :=
  ⟨⟨1796735314, 9663676416⟩, 30, [], 30⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1796735314 9663676416 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 1559754 (mod 8388608): B = 1796836690 (mod 9663676416), clock 30, endpoint 216107615 + 1162261467 z. -/
def route670 : Chain :=
  ⟨⟨1796836690, 9663676416⟩, 30, [], 30⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1796836690 9663676416 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 1559864 (mod 8388608): B = 1796963410 (mod 9663676416), clock 30, endpoint 72040952 + 387420489 z. -/
def route671 : Chain :=
  ⟨⟨1796963410, 9663676416⟩, 30, [], 30⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1796963410 9663676416 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 1559910 (mod 8388608): B = 1797016402 (mod 9663676416), clock 30, endpoint 648387686 + 3486784401 z. -/
def route672 : Chain :=
  ⟨⟨1797016402, 9663676416⟩, 30, [], 30⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1797016402 9663676416 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 1559938 (mod 8388608): B = 1797048658 (mod 9663676416), clock 30, endpoint 648399323 + 3486784401 z. -/
def route673 : Chain :=
  ⟨⟨1797048658, 9663676416⟩, 30, [], 30⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1797048658 9663676416 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 1560000 (mod 8388608): B = 1797120082 (mod 9663676416), clock 30, endpoint 216141698 + 1162261467 z. -/
def route674 : Chain :=
  ⟨⟨1797120082, 9663676416⟩, 30, [], 30⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1797120082 9663676416 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 1560114 (mod 8388608): B = 1797251410 (mod 9663676416), clock 30, endpoint 216157493 + 1162261467 z. -/
def route675 : Chain :=
  ⟨⟨1797251410, 9663676416⟩, 30, [], 30⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1797251410 9663676416 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 1560155 (mod 8388608): B = 1797298642 (mod 9663676416), clock 30, endpoint 24018131 + 129140163 z. -/
def route676 : Chain :=
  ⟨⟨1797298642, 9663676416⟩, 30, [], 30⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1797298642 9663676416 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 1560206 (mod 8388608): B = 1797357394 (mod 9663676416), clock 30, endpoint 72056747 + 387420489 z. -/
def route677 : Chain :=
  ⟨⟨1797357394, 9663676416⟩, 30, [], 30⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1797357394 9663676416 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 1560212 (mod 8388608): B = 1797364306 (mod 9663676416), clock 30, endpoint 216171071 + 1162261467 z. -/
def route678 : Chain :=
  ⟨⟨1797364306, 9663676416⟩, 30, [], 30⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1797364306 9663676416 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 1560330 (mod 8388608): B = 1797500242 (mod 9663676416), clock 30, endpoint 8006942 + 43046721 z. -/
def route679 : Chain :=
  ⟨⟨1797500242, 9663676416⟩, 30, [], 30⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1797500242 9663676416 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 1560689 (mod 8388608): B = 1797913810 (mod 9663676416), clock 30, endpoint 216237161 + 1162261467 z. -/
def route680 : Chain :=
  ⟨⟨1797913810, 9663676416⟩, 30, [], 30⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1797913810 9663676416 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 1560692 (mod 8388608): B = 1797917266 (mod 9663676416), clock 30, endpoint 72079193 + 387420489 z. -/
def route681 : Chain :=
  ⟨⟨1797917266, 9663676416⟩, 30, [], 30⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1797917266 9663676416 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 1560694 (mod 8388608): B = 1797919570 (mod 9663676416), clock 30, endpoint 24026429 + 129140163 z. -/
def route682 : Chain :=
  ⟨⟨1797919570, 9663676416⟩, 30, [], 30⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1797919570 9663676416 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 1560839 (mod 8388608): B = 1798086610 (mod 9663676416), clock 30, endpoint 24028661 + 129140163 z. -/
def route683 : Chain :=
  ⟨⟨1798086610, 9663676416⟩, 30, [], 30⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1798086610 9663676416 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 1561031 (mod 8388608): B = 1798307794 (mod 9663676416), clock 30, endpoint 216284546 + 1162261467 z. -/
def route684 : Chain :=
  ⟨⟨1798307794, 9663676416⟩, 30, [], 30⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1798307794 9663676416 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 1561042 (mod 8388608): B = 1798320466 (mod 9663676416), clock 30, endpoint 72095357 + 387420489 z. -/
def route685 : Chain :=
  ⟨⟨1798320466, 9663676416⟩, 30, [], 30⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1798320466 9663676416 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 1561254 (mod 8388608): B = 1798564690 (mod 9663676416), clock 30, endpoint 216315443 + 1162261467 z. -/
def route686 : Chain :=
  ⟨⟨1798564690, 9663676416⟩, 30, [], 30⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1798564690 9663676416 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 1561920 (mod 8388608): B = 1799331922 (mod 9663676416), clock 30, endpoint 216407720 + 1162261467 z. -/
def route687 : Chain :=
  ⟨⟨1799331922, 9663676416⟩, 30, [], 30⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1799331922 9663676416 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 1562390 (mod 8388608): B = 1799873362 (mod 9663676416), clock 30, endpoint 24052538 + 129140163 z. -/
def route688 : Chain :=
  ⟨⟨1799873362, 9663676416⟩, 30, [], 30⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1799873362 9663676416 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 1562630 (mod 8388608): B = 1800149842 (mod 9663676416), clock 30, endpoint 72168698 + 387420489 z. -/
def route689 : Chain :=
  ⟨⟨1800149842, 9663676416⟩, 30, [], 30⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1800149842 9663676416 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 1562946 (mod 8388608): B = 1800513874 (mod 9663676416), clock 30, endpoint 216549875 + 1162261467 z. -/
def route690 : Chain :=
  ⟨⟨1800513874, 9663676416⟩, 30, [], 30⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1800513874 9663676416 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 1563818 (mod 8388608): B = 1801518418 (mod 9663676416), clock 30, endpoint 216670691 + 1162261467 z. -/
def route691 : Chain :=
  ⟨⟨1801518418, 9663676416⟩, 30, [], 30⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1801518418 9663676416 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 1563840 (mod 8388608): B = 1801543762 (mod 9663676416), clock 30, endpoint 216673739 + 1162261467 z. -/
def route692 : Chain :=
  ⟨⟨1801543762, 9663676416⟩, 30, [], 30⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1801543762 9663676416 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 1563886 (mod 8388608): B = 1801596754 (mod 9663676416), clock 30, endpoint 24075569 + 129140163 z. -/
def route693 : Chain :=
  ⟨⟨1801596754, 9663676416⟩, 30, [], 30⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1801596754 9663676416 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 1564046 (mod 8388608): B = 1801781074 (mod 9663676416), clock 30, endpoint 216702281 + 1162261467 z. -/
def route694 : Chain :=
  ⟨⟨1801781074, 9663676416⟩, 30, [], 30⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1801781074 9663676416 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 1564372 (mod 8388608): B = 1802156626 (mod 9663676416), clock 30, endpoint 216747449 + 1162261467 z. -/
def route695 : Chain :=
  ⟨⟨1802156626, 9663676416⟩, 30, [], 30⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1802156626 9663676416 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 1564554 (mod 8388608): B = 1802366290 (mod 9663676416), clock 30, endpoint 650317997 + 3486784401 z. -/
def route696 : Chain :=
  ⟨⟨1802366290, 9663676416⟩, 30, [], 30⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1802366290 9663676416 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 1564656 (mod 8388608): B = 1802483794 (mod 9663676416), clock 30, endpoint 216786800 + 1162261467 z. -/
def route697 : Chain :=
  ⟨⟨1802483794, 9663676416⟩, 30, [], 30⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1802483794 9663676416 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 1564991 (mod 8388608): B = 1802869714 (mod 9663676416), clock 30, endpoint 1951498919 + 10460353203 z. -/
def route698 : Chain :=
  ⟨⟨1802869714, 9663676416⟩, 30, [], 30⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1802869714 9663676416 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 1564998 (mod 8388608): B = 1802877778 (mod 9663676416), clock 30, endpoint 216834185 + 1162261467 z. -/
def route699 : Chain :=
  ⟨⟨1802877778, 9663676416⟩, 30, [], 30⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1802877778 9663676416 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 1565266 (mod 8388608): B = 1803186514 (mod 9663676416), clock 30, endpoint 650613944 + 3486784401 z. -/
def route700 : Chain :=
  ⟨⟨1803186514, 9663676416⟩, 30, [], 30⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1803186514 9663676416 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 1565923 (mod 8388608): B = 1803943378 (mod 9663676416), clock 30, endpoint 8035643 + 43046721 z. -/
def route701 : Chain :=
  ⟨⟨1803943378, 9663676416⟩, 30, [], 30⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1803943378 9663676416 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 1566137 (mod 8388608): B = 1804189906 (mod 9663676416), clock 30, endpoint 8036741 + 43046721 z. -/
def route702 : Chain :=
  ⟨⟨1804189906, 9663676416⟩, 30, [], 30⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1804189906 9663676416 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 1566309 (mod 8388608): B = 1804388050 (mod 9663676416), clock 30, endpoint 72338609 + 387420489 z. -/
def route703 : Chain :=
  ⟨⟨1804388050, 9663676416⟩, 30, [], 30⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1804388050 9663676416 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 1566342 (mod 8388608): B = 1804426066 (mod 9663676416), clock 30, endpoint 24113378 + 129140163 z. -/
def route704 : Chain :=
  ⟨⟨1804426066, 9663676416⟩, 30, [], 30⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1804426066 9663676416 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 1566430 (mod 8388608): B = 1804527442 (mod 9663676416), clock 30, endpoint 72344198 + 387420489 z. -/
def route705 : Chain :=
  ⟨⟨1804527442, 9663676416⟩, 30, [], 30⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1804527442 9663676416 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 1566914 (mod 8388608): B = 1805085010 (mod 9663676416), clock 30, endpoint 217099649 + 1162261467 z. -/
def route706 : Chain :=
  ⟨⟨1805085010, 9663676416⟩, 30, [], 30⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1805085010 9663676416 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 1566955 (mod 8388608): B = 1805132242 (mod 9663676416), clock 30, endpoint 72368444 + 387420489 z. -/
def route707 : Chain :=
  ⟨⟨1805132242, 9663676416⟩, 30, [], 30⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1805132242 9663676416 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 1567038 (mod 8388608): B = 1805227858 (mod 9663676416), clock 30, endpoint 217116830 + 1162261467 z. -/
def route708 : Chain :=
  ⟨⟨1805227858, 9663676416⟩, 30, [], 30⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1805227858 9663676416 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 1567198 (mod 8388608): B = 1805412178 (mod 9663676416), clock 30, endpoint 8042186 + 43046721 z. -/
def route709 : Chain :=
  ⟨⟨1805412178, 9663676416⟩, 30, [], 30⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1805412178 9663676416 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 1567525 (mod 8388608): B = 1805788882 (mod 9663676416), clock 30, endpoint 72394769 + 387420489 z. -/
def route710 : Chain :=
  ⟨⟨1805788882, 9663676416⟩, 30, [], 30⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1805788882 9663676416 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 1567791 (mod 8388608): B = 1806095314 (mod 9663676416), clock 30, endpoint 72407054 + 387420489 z. -/
def route711 : Chain :=
  ⟨⟨1806095314, 9663676416⟩, 30, [], 30⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1806095314 9663676416 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 1568095 (mod 8388608): B = 1806445522 (mod 9663676416), clock 30, endpoint 72421094 + 387420489 z. -/
def route712 : Chain :=
  ⟨⟨1806445522, 9663676416⟩, 30, [], 30⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1806445522 9663676416 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 1568133 (mod 8388608): B = 1806489298 (mod 9663676416), clock 30, endpoint 72422849 + 387420489 z. -/
def route713 : Chain :=
  ⟨⟨1806489298, 9663676416⟩, 30, [], 30⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1806489298 9663676416 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 1568247 (mod 8388608): B = 1806620626 (mod 9663676416), clock 30, endpoint 72428114 + 387420489 z. -/
def route714 : Chain :=
  ⟨⟨1806620626, 9663676416⟩, 30, [], 30⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1806620626 9663676416 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 1568597 (mod 8388608): B = 1807023826 (mod 9663676416), clock 30, endpoint 72444278 + 387420489 z. -/
def route715 : Chain :=
  ⟨⟨1807023826, 9663676416⟩, 30, [], 30⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1807023826 9663676416 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 1568677 (mod 8388608): B = 1807115986 (mod 9663676416), clock 30, endpoint 217343918 + 1162261467 z. -/
def route716 : Chain :=
  ⟨⟨1807115986, 9663676416⟩, 30, [], 30⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1807115986 9663676416 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 1568967 (mod 8388608): B = 1807450066 (mod 9663676416), clock 30, endpoint 72461366 + 387420489 z. -/
def route717 : Chain :=
  ⟨⟨1807450066, 9663676416⟩, 30, [], 30⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1807450066 9663676416 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 1569187 (mod 8388608): B = 1807703506 (mod 9663676416), clock 30, endpoint 72471530 + 387420489 z. -/
def route718 : Chain :=
  ⟨⟨1807703506, 9663676416⟩, 30, [], 30⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1807703506 9663676416 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 1569242 (mod 8388608): B = 1807766866 (mod 9663676416), clock 30, endpoint 652266596 + 3486784401 z. -/
def route719 : Chain :=
  ⟨⟨1807766866, 9663676416⟩, 30, [], 30⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1807766866 9663676416 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 1569422 (mod 8388608): B = 1807974226 (mod 9663676416), clock 30, endpoint 217447139 + 1162261467 z. -/
def route720 : Chain :=
  ⟨⟨1807974226, 9663676416⟩, 30, [], 30⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1807974226 9663676416 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 1569509 (mod 8388608): B = 1808074450 (mod 9663676416), clock 30, endpoint 72486398 + 387420489 z. -/
def route721 : Chain :=
  ⟨⟨1808074450, 9663676416⟩, 30, [], 30⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1808074450 9663676416 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 1569874 (mod 8388608): B = 1808494930 (mod 9663676416), clock 30, endpoint 72503255 + 387420489 z. -/
def route722 : Chain :=
  ⟨⟨1808494930, 9663676416⟩, 30, [], 30⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1808494930 9663676416 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 1569927 (mod 8388608): B = 1808555986 (mod 9663676416), clock 30, endpoint 72505703 + 387420489 z. -/
def route723 : Chain :=
  ⟨⟨1808555986, 9663676416⟩, 30, [], 30⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1808555986 9663676416 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 1570102 (mod 8388608): B = 1808757586 (mod 9663676416), clock 30, endpoint 72513785 + 387420489 z. -/
def route724 : Chain :=
  ⟨⟨1808757586, 9663676416⟩, 30, [], 30⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1808757586 9663676416 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 1570231 (mod 8388608): B = 1808906194 (mod 9663676416), clock 30, endpoint 72519743 + 387420489 z. -/
def route725 : Chain :=
  ⟨⟨1808906194, 9663676416⟩, 30, [], 30⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1808906194 9663676416 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 1570831 (mod 8388608): B = 1809597394 (mod 9663676416), clock 30, endpoint 72547454 + 387420489 z. -/
def route726 : Chain :=
  ⟨⟨1809597394, 9663676416⟩, 30, [], 30⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1809597394 9663676416 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 1570932 (mod 8388608): B = 1809713746 (mod 9663676416), clock 30, endpoint 217656353 + 1162261467 z. -/
def route727 : Chain :=
  ⟨⟨1809713746, 9663676416⟩, 30, [], 30⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1809713746 9663676416 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 1571166 (mod 8388608): B = 1809983314 (mod 9663676416), clock 30, endpoint 72562925 + 387420489 z. -/
def route728 : Chain :=
  ⟨⟨1809983314, 9663676416⟩, 30, [], 30⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1809983314 9663676416 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 1571177 (mod 8388608): B = 1809995986 (mod 9663676416), clock 30, endpoint 217690298 + 1162261467 z. -/
def route729 : Chain :=
  ⟨⟨1809995986, 9663676416⟩, 30, [], 30⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1809995986 9663676416 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 1571398 (mod 8388608): B = 1810250578 (mod 9663676416), clock 30, endpoint 217720919 + 1162261467 z. -/
def route730 : Chain :=
  ⟨⟨1810250578, 9663676416⟩, 30, [], 30⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1810250578 9663676416 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 1572209 (mod 8388608): B = 1811184850 (mod 9663676416), clock 30, endpoint 217833284 + 1162261467 z. -/
def route731 : Chain :=
  ⟨⟨1811184850, 9663676416⟩, 30, [], 30⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1811184850 9663676416 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 1572421 (mod 8388608): B = 1811429074 (mod 9663676416), clock 30, endpoint 8068988 + 43046721 z. -/
def route732 : Chain :=
  ⟨⟨1811429074, 9663676416⟩, 30, [], 30⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1811429074 9663676416 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 1572921 (mod 8388608): B = 1812005074 (mod 9663676416), clock 30, endpoint 72643979 + 387420489 z. -/
def route733 : Chain :=
  ⟨⟨1812005074, 9663676416⟩, 30, [], 30⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1812005074 9663676416 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 1573750 (mod 8388608): B = 1812960082 (mod 9663676416), clock 30, endpoint 72682265 + 387420489 z. -/
def route734 : Chain :=
  ⟨⟨1812960082, 9663676416⟩, 30, [], 30⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1812960082 9663676416 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 1573887 (mod 8388608): B = 1813117906 (mod 9663676416), clock 30, endpoint 72688592 + 387420489 z. -/
def route735 : Chain :=
  ⟨⟨1813117906, 9663676416⟩, 30, [], 30⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1813117906 9663676416 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 1574047 (mod 8388608): B = 1813302226 (mod 9663676416), clock 30, endpoint 654263831 + 3486784401 z. -/
def route736 : Chain :=
  ⟨⟨1813302226, 9663676416⟩, 30, [], 30⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1813302226 9663676416 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 1574579 (mod 8388608): B = 1813915090 (mod 9663676416), clock 30, endpoint 654484961 + 3486784401 z. -/
def route737 : Chain :=
  ⟨⟨1813915090, 9663676416⟩, 30, [], 30⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1813915090 9663676416 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 1574777 (mod 8388608): B = 1814143186 (mod 9663676416), clock 30, endpoint 2693693 + 14348907 z. -/
def route738 : Chain :=
  ⟨⟨1814143186, 9663676416⟩, 30, [], 30⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1814143186 9663676416 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 1575303 (mod 8388608): B = 1814749138 (mod 9663676416), clock 30, endpoint 24251330 + 129140163 z. -/
def route739 : Chain :=
  ⟨⟨1814749138, 9663676416⟩, 30, [], 30⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1814749138 9663676416 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 1575327 (mod 8388608): B = 1814776786 (mod 9663676416), clock 30, endpoint 218265290 + 1162261467 z. -/
def route740 : Chain :=
  ⟨⟨1814776786, 9663676416⟩, 30, [], 30⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1814776786 9663676416 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 1575599 (mod 8388608): B = 1815090130 (mod 9663676416), clock 30, endpoint 8085296 + 43046721 z. -/
def route741 : Chain :=
  ⟨⟨1815090130, 9663676416⟩, 30, [], 30⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1815090130 9663676416 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 1575832 (mod 8388608): B = 1815358546 (mod 9663676416), clock 30, endpoint 218335259 + 1162261467 z. -/
def route742 : Chain :=
  ⟨⟨1815358546, 9663676416⟩, 30, [], 30⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1815358546 9663676416 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 1575922 (mod 8388608): B = 1815462226 (mod 9663676416), clock 30, endpoint 655043186 + 3486784401 z. -/
def route743 : Chain :=
  ⟨⟨1815462226, 9663676416⟩, 30, [], 30⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1815462226 9663676416 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 1575935 (mod 8388608): B = 1815477202 (mod 9663676416), clock 30, endpoint 218349533 + 1162261467 z. -/
def route744 : Chain :=
  ⟨⟨1815477202, 9663676416⟩, 30, [], 30⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1815477202 9663676416 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 1576133 (mod 8388608): B = 1815705298 (mod 9663676416), clock 30, endpoint 218376965 + 1162261467 z. -/
def route745 : Chain :=
  ⟨⟨1815705298, 9663676416⟩, 30, [], 30⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1815705298 9663676416 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 1576402 (mod 8388608): B = 1816015186 (mod 9663676416), clock 30, endpoint 218414234 + 1162261467 z. -/
def route746 : Chain :=
  ⟨⟨1816015186, 9663676416⟩, 30, [], 30⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1816015186 9663676416 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 1576407 (mod 8388608): B = 1816020946 (mod 9663676416), clock 30, endpoint 218414927 + 1162261467 z. -/
def route747 : Chain :=
  ⟨⟨1816020946, 9663676416⟩, 30, [], 30⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1816020946 9663676416 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 1576536 (mod 8388608): B = 1816169554 (mod 9663676416), clock 30, endpoint 218432801 + 1162261467 z. -/
def route748 : Chain :=
  ⟨⟨1816169554, 9663676416⟩, 30, [], 30⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1816169554 9663676416 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 1576623 (mod 8388608): B = 1816269778 (mod 9663676416), clock 30, endpoint 72814952 + 387420489 z. -/
def route749 : Chain :=
  ⟨⟨1816269778, 9663676416⟩, 30, [], 30⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1816269778 9663676416 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 1576711 (mod 8388608): B = 1816371154 (mod 9663676416), clock 30, endpoint 218457047 + 1162261467 z. -/
def route750 : Chain :=
  ⟨⟨1816371154, 9663676416⟩, 30, [], 30⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1816371154 9663676416 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 1577106 (mod 8388608): B = 1816826194 (mod 9663676416), clock 30, endpoint 218511776 + 1162261467 z. -/
def route751 : Chain :=
  ⟨⟨1816826194, 9663676416⟩, 30, [], 30⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1816826194 9663676416 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 1577303 (mod 8388608): B = 1817053138 (mod 9663676416), clock 30, endpoint 218539073 + 1162261467 z. -/
def route752 : Chain :=
  ⟨⟨1817053138, 9663676416⟩, 30, [], 30⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1817053138 9663676416 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 1577319 (mod 8388608): B = 1817071570 (mod 9663676416), clock 30, endpoint 218541287 + 1162261467 z. -/
def route753 : Chain :=
  ⟨⟨1817071570, 9663676416⟩, 30, [], 30⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1817071570 9663676416 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 1577955 (mod 8388608): B = 1817804242 (mod 9663676416), clock 30, endpoint 2699129 + 14348907 z. -/
def route754 : Chain :=
  ⟨⟨1817804242, 9663676416⟩, 30, [], 30⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1817804242 9663676416 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 1578007 (mod 8388608): B = 1817864146 (mod 9663676416), clock 30, endpoint 655909832 + 3486784401 z. -/
def route755 : Chain :=
  ⟨⟨1817864146, 9663676416⟩, 30, [], 30⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1817864146 9663676416 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 1578281 (mod 8388608): B = 1818179794 (mod 9663676416), clock 30, endpoint 218674574 + 1162261467 z. -/
def route756 : Chain :=
  ⟨⟨1818179794, 9663676416⟩, 30, [], 30⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1818179794 9663676416 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 1578335 (mod 8388608): B = 1818242002 (mod 9663676416), clock 30, endpoint 218682056 + 1162261467 z. -/
def route757 : Chain :=
  ⟨⟨1818242002, 9663676416⟩, 30, [], 30⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1818242002 9663676416 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 1579462 (mod 8388608): B = 1819540306 (mod 9663676416), clock 30, endpoint 218838206 + 1162261467 z. -/
def route758 : Chain :=
  ⟨⟨1819540306, 9663676416⟩, 30, [], 30⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1819540306 9663676416 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 1579862 (mod 8388608): B = 1820001106 (mod 9663676416), clock 30, endpoint 218893625 + 1162261467 z. -/
def route759 : Chain :=
  ⟨⟨1820001106, 9663676416⟩, 30, [], 30⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1820001106 9663676416 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 1579954 (mod 8388608): B = 1820107090 (mod 9663676416), clock 30, endpoint 218906372 + 1162261467 z. -/
def route760 : Chain :=
  ⟨⟨1820107090, 9663676416⟩, 30, [], 30⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1820107090 9663676416 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 1579992 (mod 8388608): B = 1820150866 (mod 9663676416), clock 30, endpoint 218911637 + 1162261467 z. -/
def route761 : Chain :=
  ⟨⟨1820150866, 9663676416⟩, 30, [], 30⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1820150866 9663676416 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 1580051 (mod 8388608): B = 1820218834 (mod 9663676416), clock 30, endpoint 72973271 + 387420489 z. -/
def route762 : Chain :=
  ⟨⟨1820218834, 9663676416⟩, 30, [], 30⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1820218834 9663676416 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 1580202 (mod 8388608): B = 1820392786 (mod 9663676416), clock 30, endpoint 656822198 + 3486784401 z. -/
def route763 : Chain :=
  ⟨⟨1820392786, 9663676416⟩, 30, [], 30⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1820392786 9663676416 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 1580274 (mod 8388608): B = 1820475730 (mod 9663676416), clock 30, endpoint 24327857 + 129140163 z. -/
def route764 : Chain :=
  ⟨⟨1820475730, 9663676416⟩, 30, [], 30⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1820475730 9663676416 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 1580430 (mod 8388608): B = 1820655442 (mod 9663676416), clock 30, endpoint 656916968 + 3486784401 z. -/
def route765 : Chain :=
  ⟨⟨1820655442, 9663676416⟩, 30, [], 30⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1820655442 9663676416 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 1580654 (mod 8388608): B = 1820913490 (mod 9663676416), clock 30, endpoint 24333707 + 129140163 z. -/
def route766 : Chain :=
  ⟨⟨1820913490, 9663676416⟩, 30, [], 30⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1820913490 9663676416 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 1581098 (mod 8388608): B = 1821424978 (mod 9663676416), clock 30, endpoint 657194627 + 3486784401 z. -/
def route767 : Chain :=
  ⟨⟨1821424978, 9663676416⟩, 30, [], 30⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1821424978 9663676416 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 1581250 (mod 8388608): B = 1821600082 (mod 9663676416), clock 30, endpoint 657257807 + 3486784401 z. -/
def route768 : Chain :=
  ⟨⟨1821600082, 9663676416⟩, 30, [], 30⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1821600082 9663676416 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 1581678 (mod 8388608): B = 1822093138 (mod 9663676416), clock 30, endpoint 657435710 + 3486784401 z. -/
def route769 : Chain :=
  ⟨⟨1822093138, 9663676416⟩, 30, [], 30⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1822093138 9663676416 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 1581799 (mod 8388608): B = 1822232530 (mod 9663676416), clock 30, endpoint 657486011 + 3486784401 z. -/
def route770 : Chain :=
  ⟨⟨1822232530, 9663676416⟩, 30, [], 30⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1822232530 9663676416 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 1581817 (mod 8388608): B = 1822253266 (mod 9663676416), clock 30, endpoint 2705735 + 14348907 z. -/
def route771 : Chain :=
  ⟨⟨1822253266, 9663676416⟩, 30, [], 30⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1822253266 9663676416 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 1582134 (mod 8388608): B = 1822618450 (mod 9663676416), clock 30, endpoint 657625250 + 3486784401 z. -/
def route772 : Chain :=
  ⟨⟨1822618450, 9663676416⟩, 30, [], 30⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1822618450 9663676416 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 1582670 (mod 8388608): B = 1823235922 (mod 9663676416), clock 30, endpoint 219282680 + 1162261467 z. -/
def route773 : Chain :=
  ⟨⟨1823235922, 9663676416⟩, 30, [], 30⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1823235922 9663676416 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 1583255 (mod 8388608): B = 1823909842 (mod 9663676416), clock 30, endpoint 219363734 + 1162261467 z. -/
def route774 : Chain :=
  ⟨⟨1823909842, 9663676416⟩, 30, [], 30⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1823909842 9663676416 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 1583441 (mod 8388608): B = 1824124114 (mod 9663676416), clock 30, endpoint 73129835 + 387420489 z. -/
def route775 : Chain :=
  ⟨⟨1824124114, 9663676416⟩, 30, [], 30⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1824124114 9663676416 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 1583511 (mod 8388608): B = 1824204754 (mod 9663676416), clock 30, endpoint 219399203 + 1162261467 z. -/
def route776 : Chain :=
  ⟨⟨1824204754, 9663676416⟩, 30, [], 30⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1824204754 9663676416 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 1583565 (mod 8388608): B = 1824266962 (mod 9663676416), clock 30, endpoint 8126174 + 43046721 z. -/
def route777 : Chain :=
  ⟨⟨1824266962, 9663676416⟩, 30, [], 30⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1824266962 9663676416 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 1583635 (mod 8388608): B = 1824347602 (mod 9663676416), clock 30, endpoint 219416384 + 1162261467 z. -/
def route778 : Chain :=
  ⟨⟨1824347602, 9663676416⟩, 30, [], 30⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1824347602 9663676416 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 1583960 (mod 8388608): B = 1824722002 (mod 9663676416), clock 30, endpoint 24384602 + 129140163 z. -/
def route779 : Chain :=
  ⟨⟨1824722002, 9663676416⟩, 30, [], 30⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1824722002 9663676416 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 1584307 (mod 8388608): B = 1825121746 (mod 9663676416), clock 30, endpoint 73169831 + 387420489 z. -/
def route780 : Chain :=
  ⟨⟨1825121746, 9663676416⟩, 30, [], 30⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1825121746 9663676416 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 1584467 (mod 8388608): B = 1825306066 (mod 9663676416), clock 30, endpoint 73177220 + 387420489 z. -/
def route781 : Chain :=
  ⟨⟨1825306066, 9663676416⟩, 30, [], 30⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1825306066 9663676416 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 1584494 (mod 8388608): B = 1825337170 (mod 9663676416), clock 30, endpoint 219535400 + 1162261467 z. -/
def route782 : Chain :=
  ⟨⟨1825337170, 9663676416⟩, 30, [], 30⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1825337170 9663676416 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 1584874 (mod 8388608): B = 1825774930 (mod 9663676416), clock 30, endpoint 219588050 + 1162261467 z. -/
def route783 : Chain :=
  ⟨⟨1825774930, 9663676416⟩, 30, [], 30⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1825774930 9663676416 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 1585303 (mod 8388608): B = 1826269138 (mod 9663676416), clock 30, endpoint 73215830 + 387420489 z. -/
def route784 : Chain :=
  ⟨⟨1826269138, 9663676416⟩, 30, [], 30⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1826269138 9663676416 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 1585410 (mod 8388608): B = 1826392402 (mod 9663676416), clock 30, endpoint 658986941 + 3486784401 z. -/
def route785 : Chain :=
  ⟨⟨1826392402, 9663676416⟩, 30, [], 30⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1826392402 9663676416 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 1585706 (mod 8388608): B = 1826733394 (mod 9663676416), clock 30, endpoint 73234442 + 387420489 z. -/
def route786 : Chain :=
  ⟨⟨1826733394, 9663676416⟩, 30, [], 30⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1826733394 9663676416 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 1585710 (mod 8388608): B = 1826738002 (mod 9663676416), clock 30, endpoint 219703880 + 1162261467 z. -/
def route787 : Chain :=
  ⟨⟨1826738002, 9663676416⟩, 30, [], 30⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1826738002 9663676416 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 1585763 (mod 8388608): B = 1826799058 (mod 9663676416), clock 30, endpoint 219711224 + 1162261467 z. -/
def route788 : Chain :=
  ⟨⟨1826799058, 9663676416⟩, 30, [], 30⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1826799058 9663676416 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 1585784 (mod 8388608): B = 1826823250 (mod 9663676416), clock 30, endpoint 24412682 + 129140163 z. -/
def route789 : Chain :=
  ⟨⟨1826823250, 9663676416⟩, 30, [], 30⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1826823250 9663676416 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 1585797 (mod 8388608): B = 1826838226 (mod 9663676416), clock 30, endpoint 73238645 + 387420489 z. -/
def route790 : Chain :=
  ⟨⟨1826838226, 9663676416⟩, 30, [], 30⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1826838226 9663676416 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 1585858 (mod 8388608): B = 1826908498 (mod 9663676416), clock 30, endpoint 73241462 + 387420489 z. -/
def route791 : Chain :=
  ⟨⟨1826908498, 9663676416⟩, 30, [], 30⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1826908498 9663676416 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 1586298 (mod 8388608): B = 1827415378 (mod 9663676416), clock 30, endpoint 219785348 + 1162261467 z. -/
def route792 : Chain :=
  ⟨⟨1827415378, 9663676416⟩, 30, [], 30⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1827415378 9663676416 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 1586318 (mod 8388608): B = 1827438418 (mod 9663676416), clock 30, endpoint 219788120 + 1162261467 z. -/
def route793 : Chain :=
  ⟨⟨1827438418, 9663676416⟩, 30, [], 30⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1827438418 9663676416 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 1586405 (mod 8388608): B = 1827538642 (mod 9663676416), clock 30, endpoint 73266725 + 387420489 z. -/
def route794 : Chain :=
  ⟨⟨1827538642, 9663676416⟩, 30, [], 30⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1827538642 9663676416 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 1586583 (mod 8388608): B = 1827743698 (mod 9663676416), clock 30, endpoint 659474507 + 3486784401 z. -/
def route795 : Chain :=
  ⟨⟨1827743698, 9663676416⟩, 30, [], 30⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1827743698 9663676416 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 1586624 (mod 8388608): B = 1827790930 (mod 9663676416), clock 30, endpoint 219830516 + 1162261467 z. -/
def route796 : Chain :=
  ⟨⟨1827790930, 9663676416⟩, 30, [], 30⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1827790930 9663676416 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 1587025 (mod 8388608): B = 1828252882 (mod 9663676416), clock 30, endpoint 219886076 + 1162261467 z. -/
def route797 : Chain :=
  ⟨⟨1828252882, 9663676416⟩, 30, [], 30⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1828252882 9663676416 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 1587349 (mod 8388608): B = 1828626130 (mod 9663676416), clock 30, endpoint 24436775 + 129140163 z. -/
def route798 : Chain :=
  ⟨⟨1828626130, 9663676416⟩, 30, [], 30⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1828626130 9663676416 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 1587519 (mod 8388608): B = 1828821970 (mod 9663676416), clock 30, endpoint 219954521 + 1162261467 z. -/
def route799 : Chain :=
  ⟨⟨1828821970, 9663676416⟩, 30, [], 30⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1828821970 9663676416 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 1588147 (mod 8388608): B = 1829545426 (mod 9663676416), clock 30, endpoint 24449060 + 129140163 z. -/
def route800 : Chain :=
  ⟨⟨1829545426, 9663676416⟩, 30, [], 30⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1829545426 9663676416 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 1588575 (mod 8388608): B = 1830038482 (mod 9663676416), clock 30, endpoint 220100834 + 1162261467 z. -/
def route801 : Chain :=
  ⟨⟨1830038482, 9663676416⟩, 30, [], 30⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1830038482 9663676416 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 1589043 (mod 8388608): B = 1830577618 (mod 9663676416), clock 30, endpoint 660497024 + 3486784401 z. -/
def route802 : Chain :=
  ⟨⟨1830577618, 9663676416⟩, 30, [], 30⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1830577618 9663676416 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 1589846 (mod 8388608): B = 1831502674 (mod 9663676416), clock 30, endpoint 660830795 + 3486784401 z. -/
def route803 : Chain :=
  ⟨⟨1831502674, 9663676416⟩, 30, [], 30⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1831502674 9663676416 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 1590121 (mod 8388608): B = 1831819474 (mod 9663676416), clock 30, endpoint 220315034 + 1162261467 z. -/
def route804 : Chain :=
  ⟨⟨1831819474, 9663676416⟩, 30, [], 30⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1831819474 9663676416 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 1590470 (mod 8388608): B = 1832221522 (mod 9663676416), clock 30, endpoint 73454465 + 387420489 z. -/
def route805 : Chain :=
  ⟨⟨1832221522, 9663676416⟩, 30, [], 30⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1832221522 9663676416 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 1590532 (mod 8388608): B = 1832292946 (mod 9663676416), clock 30, endpoint 73457327 + 387420489 z. -/
def route806 : Chain :=
  ⟨⟨1832292946, 9663676416⟩, 30, [], 30⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1832292946 9663676416 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 1590784 (mod 8388608): B = 1832583250 (mod 9663676416), clock 30, endpoint 220406894 + 1162261467 z. -/
def route807 : Chain :=
  ⟨⟨1832583250, 9663676416⟩, 30, [], 30⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1832583250 9663676416 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 1590907 (mod 8388608): B = 1832724946 (mod 9663676416), clock 30, endpoint 24491549 + 129140163 z. -/
def route808 : Chain :=
  ⟨⟨1832724946, 9663676416⟩, 30, [], 30⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1832724946 9663676416 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 1591026 (mod 8388608): B = 1832862034 (mod 9663676416), clock 30, endpoint 73480142 + 387420489 z. -/
def route809 : Chain :=
  ⟨⟨1832862034, 9663676416⟩, 30, [], 30⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1832862034 9663676416 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 1591224 (mod 8388608): B = 1833090130 (mod 9663676416), clock 30, endpoint 73489286 + 387420489 z. -/
def route810 : Chain :=
  ⟨⟨1833090130, 9663676416⟩, 30, [], 30⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1833090130 9663676416 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 1591294 (mod 8388608): B = 1833170770 (mod 9663676416), clock 30, endpoint 220477556 + 1162261467 z. -/
def route811 : Chain :=
  ⟨⟨1833170770, 9663676416⟩, 30, [], 30⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1833170770 9663676416 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 1591641 (mod 8388608): B = 1833570514 (mod 9663676416), clock 30, endpoint 220525634 + 1162261467 z. -/
def route812 : Chain :=
  ⟨⟨1833570514, 9663676416⟩, 30, [], 30⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1833570514 9663676416 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 1591710 (mod 8388608): B = 1833650002 (mod 9663676416), clock 30, endpoint 73511732 + 387420489 z. -/
def route813 : Chain :=
  ⟨⟨1833650002, 9663676416⟩, 30, [], 30⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1833650002 9663676416 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 1591717 (mod 8388608): B = 1833658066 (mod 9663676416), clock 30, endpoint 73512056 + 387420489 z. -/
def route814 : Chain :=
  ⟨⟨1833658066, 9663676416⟩, 30, [], 30⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1833658066 9663676416 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 1591754 (mod 8388608): B = 1833700690 (mod 9663676416), clock 30, endpoint 661623869 + 3486784401 z. -/
def route815 : Chain :=
  ⟨⟨1833700690, 9663676416⟩, 30, [], 30⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1833700690 9663676416 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 1591902 (mod 8388608): B = 1833871186 (mod 9663676416), clock 30, endpoint 220561796 + 1162261467 z. -/
def route816 : Chain :=
  ⟨⟨1833871186, 9663676416⟩, 30, [], 30⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1833871186 9663676416 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 1592254 (mod 8388608): B = 1834276690 (mod 9663676416), clock 30, endpoint 220610567 + 1162261467 z. -/
def route817 : Chain :=
  ⟨⟨1834276690, 9663676416⟩, 30, [], 30⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1834276690 9663676416 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 1592325 (mod 8388608): B = 1834358482 (mod 9663676416), clock 30, endpoint 220620404 + 1162261467 z. -/
def route818 : Chain :=
  ⟨⟨1834358482, 9663676416⟩, 30, [], 30⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1834358482 9663676416 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 1592782 (mod 8388608): B = 1834884946 (mod 9663676416), clock 30, endpoint 73561241 + 387420489 z. -/
def route819 : Chain :=
  ⟨⟨1834884946, 9663676416⟩, 30, [], 30⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1834884946 9663676416 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 1593073 (mod 8388608): B = 1835220178 (mod 9663676416), clock 30, endpoint 24524894 + 129140163 z. -/
def route820 : Chain :=
  ⟨⟨1835220178, 9663676416⟩, 30, [], 30⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1835220178 9663676416 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 1593135 (mod 8388608): B = 1835291602 (mod 9663676416), clock 30, endpoint 220732634 + 1162261467 z. -/
def route821 : Chain :=
  ⟨⟨1835291602, 9663676416⟩, 30, [], 30⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1835291602 9663676416 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 1593694 (mod 8388608): B = 1835935570 (mod 9663676416), clock 30, endpoint 73603361 + 387420489 z. -/
def route822 : Chain :=
  ⟨⟨1835935570, 9663676416⟩, 30, [], 30⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1835935570 9663676416 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 1593726 (mod 8388608): B = 1835972434 (mod 9663676416), clock 30, endpoint 24534947 + 129140163 z. -/
def route823 : Chain :=
  ⟨⟨1835972434, 9663676416⟩, 30, [], 30⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1835972434 9663676416 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 1594328 (mod 8388608): B = 1836665938 (mod 9663676416), clock 30, endpoint 662693771 + 3486784401 z. -/
def route824 : Chain :=
  ⟨⟨1836665938, 9663676416⟩, 30, [], 30⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1836665938 9663676416 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 1594466 (mod 8388608): B = 1836824914 (mod 9663676416), clock 30, endpoint 220917044 + 1162261467 z. -/
def route825 : Chain :=
  ⟨⟨1836824914, 9663676416⟩, 30, [], 30⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1836824914 9663676416 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 1595178 (mod 8388608): B = 1837645138 (mod 9663676416), clock 30, endpoint 221015693 + 1162261467 z. -/
def route826 : Chain :=
  ⟨⟨1837645138, 9663676416⟩, 30, [], 30⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1837645138 9663676416 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 1595786 (mod 8388608): B = 1838345554 (mod 9663676416), clock 30, endpoint 221099933 + 1162261467 z. -/
def route827 : Chain :=
  ⟨⟨1838345554, 9663676416⟩, 30, [], 30⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1838345554 9663676416 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 1595808 (mod 8388608): B = 1838370898 (mod 9663676416), clock 30, endpoint 221102981 + 1162261467 z. -/
def route828 : Chain :=
  ⟨⟨1838370898, 9663676416⟩, 30, [], 30⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1838370898 9663676416 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 1596199 (mod 8388608): B = 1838821330 (mod 9663676416), clock 30, endpoint 1990414397 + 10460353203 z. -/
def route829 : Chain :=
  ⟨⟨1838821330, 9663676416⟩, 30, [], 30⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1838821330 9663676416 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 1596372 (mod 8388608): B = 1839020626 (mod 9663676416), clock 30, endpoint 24575681 + 129140163 z. -/
def route830 : Chain :=
  ⟨⟨1839020626, 9663676416⟩, 30, [], 30⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1839020626 9663676416 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 1596562 (mod 8388608): B = 1839239506 (mod 9663676416), clock 30, endpoint 24578606 + 129140163 z. -/
def route831 : Chain :=
  ⟨⟨1839239506, 9663676416⟩, 30, [], 30⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1839239506 9663676416 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 1596903 (mod 8388608): B = 1839632338 (mod 9663676416), clock 30, endpoint 8194619 + 43046721 z. -/
def route832 : Chain :=
  ⟨⟨1839632338, 9663676416⟩, 30, [], 30⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1839632338 9663676416 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 1597006 (mod 8388608): B = 1839750994 (mod 9663676416), clock 30, endpoint 663806900 + 3486784401 z. -/
def route833 : Chain :=
  ⟨⟨1839750994, 9663676416⟩, 30, [], 30⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1839750994 9663676416 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 1597016 (mod 8388608): B = 1839762514 (mod 9663676416), clock 30, endpoint 663811058 + 3486784401 z. -/
def route834 : Chain :=
  ⟨⟨1839762514, 9663676416⟩, 30, [], 30⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1839762514 9663676416 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 1598046 (mod 8388608): B = 1840949074 (mod 9663676416), clock 30, endpoint 1992717551 + 10460353203 z. -/
def route835 : Chain :=
  ⟨⟨1840949074, 9663676416⟩, 30, [], 30⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1840949074 9663676416 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 1598559 (mod 8388608): B = 1841540050 (mod 9663676416), clock 30, endpoint 664452416 + 3486784401 z. -/
def route836 : Chain :=
  ⟨⟨1841540050, 9663676416⟩, 30, [], 30⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1841540050 9663676416 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 1598619 (mod 8388608): B = 1841609170 (mod 9663676416), clock 30, endpoint 73830818 + 387420489 z. -/
def route837 : Chain :=
  ⟨⟨1841609170, 9663676416⟩, 30, [], 30⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1841609170 9663676416 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 1598834 (mod 8388608): B = 1841856850 (mod 9663676416), clock 30, endpoint 8204528 + 43046721 z. -/
def route838 : Chain :=
  ⟨⟨1841856850, 9663676416⟩, 30, [], 30⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1841856850 9663676416 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 1598885 (mod 8388608): B = 1841915602 (mod 9663676416), clock 30, endpoint 73843103 + 387420489 z. -/
def route839 : Chain :=
  ⟨⟨1841915602, 9663676416⟩, 30, [], 30⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1841915602 9663676416 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 1598938 (mod 8388608): B = 1841976658 (mod 9663676416), clock 30, endpoint 664609949 + 3486784401 z. -/
def route840 : Chain :=
  ⟨⟨1841976658, 9663676416⟩, 30, [], 30⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1841976658 9663676416 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 1599086 (mod 8388608): B = 1842147154 (mod 9663676416), clock 30, endpoint 664671467 + 3486784401 z. -/
def route841 : Chain :=
  ⟨⟨1842147154, 9663676416⟩, 30, [], 30⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1842147154 9663676416 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 1599303 (mod 8388608): B = 1842397138 (mod 9663676416), clock 30, endpoint 73862408 + 387420489 z. -/
def route842 : Chain :=
  ⟨⟨1842397138, 9663676416⟩, 30, [], 30⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1842397138 9663676416 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 1599318 (mod 8388608): B = 1842414418 (mod 9663676416), clock 30, endpoint 664767899 + 3486784401 z. -/
def route843 : Chain :=
  ⟨⟨1842414418, 9663676416⟩, 30, [], 30⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1842414418 9663676416 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 1599555 (mod 8388608): B = 1842687442 (mod 9663676416), clock 30, endpoint 221622137 + 1162261467 z. -/
def route844 : Chain :=
  ⟨⟨1842687442, 9663676416⟩, 30, [], 30⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1842687442 9663676416 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 1599593 (mod 8388608): B = 1842731218 (mod 9663676416), clock 30, endpoint 221627402 + 1162261467 z. -/
def route845 : Chain :=
  ⟨⟨1842731218, 9663676416⟩, 30, [], 30⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1842731218 9663676416 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 1599835 (mod 8388608): B = 1843010002 (mod 9663676416), clock 30, endpoint 73886978 + 387420489 z. -/
def route846 : Chain :=
  ⟨⟨1843010002, 9663676416⟩, 30, [], 30⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1843010002 9663676416 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 1599903 (mod 8388608): B = 1843088338 (mod 9663676416), clock 30, endpoint 221670353 + 1162261467 z. -/
def route847 : Chain :=
  ⟨⟨1843088338, 9663676416⟩, 30, [], 30⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1843088338 9663676416 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 1599999 (mod 8388608): B = 1843198930 (mod 9663676416), clock 30, endpoint 221683655 + 1162261467 z. -/
def route848 : Chain :=
  ⟨⟨1843198930, 9663676416⟩, 30, [], 30⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1843198930 9663676416 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 1600098 (mod 8388608): B = 1843312978 (mod 9663676416), clock 30, endpoint 221697371 + 1162261467 z. -/
def route849 : Chain :=
  ⟨⟨1843312978, 9663676416⟩, 30, [], 30⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1843312978 9663676416 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 1600101 (mod 8388608): B = 1843316434 (mod 9663676416), clock 30, endpoint 73899263 + 387420489 z. -/
def route850 : Chain :=
  ⟨⟨1843316434, 9663676416⟩, 30, [], 30⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1843316434 9663676416 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 1600215 (mod 8388608): B = 1843447762 (mod 9663676416), clock 30, endpoint 73904528 + 387420489 z. -/
def route851 : Chain :=
  ⟨⟨1843447762, 9663676416⟩, 30, [], 30⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1843447762 9663676416 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 1600250 (mod 8388608): B = 1843488082 (mod 9663676416), clock 30, endpoint 221718431 + 1162261467 z. -/
def route852 : Chain :=
  ⟨⟨1843488082, 9663676416⟩, 30, [], 30⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1843488082 9663676416 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 1600663 (mod 8388608): B = 1843963858 (mod 9663676416), clock 30, endpoint 221775653 + 1162261467 z. -/
def route853 : Chain :=
  ⟨⟨1843963858, 9663676416⟩, 30, [], 30⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1843963858 9663676416 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 1600706 (mod 8388608): B = 1844013394 (mod 9663676416), clock 30, endpoint 221781611 + 1162261467 z. -/
def route854 : Chain :=
  ⟨⟨1844013394, 9663676416⟩, 30, [], 30⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1844013394 9663676416 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 1600869 (mod 8388608): B = 1844201170 (mod 9663676416), clock 30, endpoint 73934732 + 387420489 z. -/
def route855 : Chain :=
  ⟨⟨1844201170, 9663676416⟩, 30, [], 30⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1844201170 9663676416 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 1601162 (mod 8388608): B = 1844538706 (mod 9663676416), clock 30, endpoint 221844791 + 1162261467 z. -/
def route856 : Chain :=
  ⟨⟨1844538706, 9663676416⟩, 30, [], 30⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1844538706 9663676416 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 1601195 (mod 8388608): B = 1844576722 (mod 9663676416), clock 30, endpoint 221849363 + 1162261467 z. -/
def route857 : Chain :=
  ⟨⟨1844576722, 9663676416⟩, 30, [], 30⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1844576722 9663676416 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 1601242 (mod 8388608): B = 1844630866 (mod 9663676416), clock 30, endpoint 665567624 + 3486784401 z. -/
def route858 : Chain :=
  ⟨⟨1844630866, 9663676416⟩, 30, [], 30⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1844630866 9663676416 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 1601253 (mod 8388608): B = 1844643538 (mod 9663676416), clock 30, endpoint 221857400 + 1162261467 z. -/
def route859 : Chain :=
  ⟨⟨1844643538, 9663676416⟩, 30, [], 30⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1844643538 9663676416 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 1601315 (mod 8388608): B = 1844714962 (mod 9663676416), clock 30, endpoint 73955330 + 387420489 z. -/
def route860 : Chain :=
  ⟨⟨1844714962, 9663676416⟩, 30, [], 30⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1844714962 9663676416 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 1601367 (mod 8388608): B = 1844774866 (mod 9663676416), clock 30, endpoint 221873195 + 1162261467 z. -/
def route861 : Chain :=
  ⟨⟨1844774866, 9663676416⟩, 30, [], 30⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1844774866 9663676416 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 1601583 (mod 8388608): B = 1845023698 (mod 9663676416), clock 30, endpoint 73967708 + 387420489 z. -/
def route862 : Chain :=
  ⟨⟨1845023698, 9663676416⟩, 30, [], 30⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1845023698 9663676416 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 1601591 (mod 8388608): B = 1845032914 (mod 9663676416), clock 30, endpoint 73968077 + 387420489 z. -/
def route863 : Chain :=
  ⟨⟨1845032914, 9663676416⟩, 30, [], 30⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1845032914 9663676416 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 1601694 (mod 8388608): B = 1845151570 (mod 9663676416), clock 30, endpoint 221918501 + 1162261467 z. -/
def route864 : Chain :=
  ⟨⟨1845151570, 9663676416⟩, 30, [], 30⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1845151570 9663676416 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 1601927 (mod 8388608): B = 1845419986 (mod 9663676416), clock 30, endpoint 24661199 + 129140163 z. -/
def route865 : Chain :=
  ⟨⟨1845419986, 9663676416⟩, 30, [], 30⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1845419986 9663676416 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 1602126 (mod 8388608): B = 1845649234 (mod 9663676416), clock 30, endpoint 665935064 + 3486784401 z. -/
def route866 : Chain :=
  ⟨⟨1845649234, 9663676416⟩, 30, [], 30⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1845649234 9663676416 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 1602258 (mod 8388608): B = 1845801298 (mod 9663676416), clock 30, endpoint 665989931 + 3486784401 z. -/
def route867 : Chain :=
  ⟨⟨1845801298, 9663676416⟩, 30, [], 30⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1845801298 9663676416 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 1602385 (mod 8388608): B = 1845947602 (mod 9663676416), clock 30, endpoint 222014240 + 1162261467 z. -/
def route868 : Chain :=
  ⟨⟨1845947602, 9663676416⟩, 30, [], 30⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1845947602 9663676416 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 1602837 (mod 8388608): B = 1846468306 (mod 9663676416), clock 30, endpoint 74025623 + 387420489 z. -/
def route869 : Chain :=
  ⟨⟨1846468306, 9663676416⟩, 30, [], 30⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1846468306 9663676416 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 1603195 (mod 8388608): B = 1846880722 (mod 9663676416), clock 30, endpoint 24680720 + 129140163 z. -/
def route870 : Chain :=
  ⟨⟨1846880722, 9663676416⟩, 30, [], 30⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1846880722 9663676416 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 1603742 (mod 8388608): B = 1847510866 (mod 9663676416), clock 30, endpoint 74067419 + 387420489 z. -/
def route871 : Chain :=
  ⟨⟨1847510866, 9663676416⟩, 30, [], 30⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1847510866 9663676416 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 1604459 (mod 8388608): B = 1848336850 (mod 9663676416), clock 30, endpoint 24700178 + 129140163 z. -/
def route872 : Chain :=
  ⟨⟨1848336850, 9663676416⟩, 30, [], 30⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1848336850 9663676416 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 1605499 (mod 8388608): B = 1849534930 (mod 9663676416), clock 30, endpoint 2746244 + 14348907 z. -/
def route873 : Chain :=
  ⟨⟨1849534930, 9663676416⟩, 30, [], 30⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1849534930 9663676416 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 1605763 (mod 8388608): B = 1849839058 (mod 9663676416), clock 30, endpoint 222482270 + 1162261467 z. -/
def route874 : Chain :=
  ⟨⟨1849839058, 9663676416⟩, 30, [], 30⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1849839058 9663676416 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 1606022 (mod 8388608): B = 1850137426 (mod 9663676416), clock 30, endpoint 74172719 + 387420489 z. -/
def route875 : Chain :=
  ⟨⟨1850137426, 9663676416⟩, 30, [], 30⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1850137426 9663676416 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 1606760 (mod 8388608): B = 1850987602 (mod 9663676416), clock 30, endpoint 667861220 + 3486784401 z. -/
def route876 : Chain :=
  ⟨⟨1850987602, 9663676416⟩, 30, [], 30⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1850987602 9663676416 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 1606967 (mod 8388608): B = 1851226066 (mod 9663676416), clock 30, endpoint 24738788 + 129140163 z. -/
def route877 : Chain :=
  ⟨⟨1851226066, 9663676416⟩, 30, [], 30⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1851226066 9663676416 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 1607079 (mod 8388608): B = 1851355090 (mod 9663676416), clock 30, endpoint 667993817 + 3486784401 z. -/
def route878 : Chain :=
  ⟨⟨1851355090, 9663676416⟩, 30, [], 30⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1851355090 9663676416 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 1607102 (mod 8388608): B = 1851381586 (mod 9663676416), clock 30, endpoint 668003375 + 3486784401 z. -/
def route879 : Chain :=
  ⟨⟨1851381586, 9663676416⟩, 30, [], 30⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1851381586 9663676416 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 1607402 (mod 8388608): B = 1851727186 (mod 9663676416), clock 30, endpoint 222709358 + 1162261467 z. -/
def route880 : Chain :=
  ⟨⟨1851727186, 9663676416⟩, 30, [], 30⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1851727186 9663676416 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 1607664 (mod 8388608): B = 1852029010 (mod 9663676416), clock 30, endpoint 74248553 + 387420489 z. -/
def route881 : Chain :=
  ⟨⟨1852029010, 9663676416⟩, 30, [], 30⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1852029010 9663676416 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 1607702 (mod 8388608): B = 1852072786 (mod 9663676416), clock 30, endpoint 74250308 + 387420489 z. -/
def route882 : Chain :=
  ⟨⟨1852072786, 9663676416⟩, 30, [], 30⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1852072786 9663676416 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 1607934 (mod 8388608): B = 1852340050 (mod 9663676416), clock 30, endpoint 222783068 + 1162261467 z. -/
def route883 : Chain :=
  ⟨⟨1852340050, 9663676416⟩, 30, [], 30⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1852340050 9663676416 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 1608006 (mod 8388608): B = 1852422994 (mod 9663676416), clock 30, endpoint 74264348 + 387420489 z. -/
def route884 : Chain :=
  ⟨⟨1852422994, 9663676416⟩, 30, [], 30⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1852422994 9663676416 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 1608322 (mod 8388608): B = 1852787026 (mod 9663676416), clock 30, endpoint 2005531427 + 10460353203 z. -/
def route885 : Chain :=
  ⟨⟨1852787026, 9663676416⟩, 30, [], 30⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1852787026 9663676416 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 1608510 (mod 8388608): B = 1853003602 (mod 9663676416), clock 30, endpoint 8254181 + 43046721 z. -/
def route886 : Chain :=
  ⟨⟨1853003602, 9663676416⟩, 30, [], 30⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1853003602 9663676416 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 1608530 (mod 8388608): B = 1853026642 (mod 9663676416), clock 30, endpoint 74288549 + 387420489 z. -/
def route887 : Chain :=
  ⟨⟨1853026642, 9663676416⟩, 30, [], 30⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1853026642 9663676416 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 1608755 (mod 8388608): B = 1853285842 (mod 9663676416), clock 30, endpoint 222896819 + 1162261467 z. -/
def route888 : Chain :=
  ⟨⟨1853285842, 9663676416⟩, 30, [], 30⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1853285842 9663676416 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 1608842 (mod 8388608): B = 1853386066 (mod 9663676416), clock 30, endpoint 74302958 + 387420489 z. -/
def route889 : Chain :=
  ⟨⟨1853386066, 9663676416⟩, 30, [], 30⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1853386066 9663676416 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 1608983 (mod 8388608): B = 1853548498 (mod 9663676416), clock 30, endpoint 222928409 + 1162261467 z. -/
def route890 : Chain :=
  ⟨⟨1853548498, 9663676416⟩, 30, [], 30⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1853548498 9663676416 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 1609336 (mod 8388608): B = 1853955154 (mod 9663676416), clock 30, endpoint 74325773 + 387420489 z. -/
def route891 : Chain :=
  ⟨⟨1853955154, 9663676416⟩, 30, [], 30⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1853955154 9663676416 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 1609670 (mod 8388608): B = 1854339922 (mod 9663676416), clock 30, endpoint 74341199 + 387420489 z. -/
def route892 : Chain :=
  ⟨⟨1854339922, 9663676416⟩, 30, [], 30⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1854339922 9663676416 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 1609747 (mod 8388608): B = 1854428626 (mod 9663676416), clock 30, endpoint 669102788 + 3486784401 z. -/
def route893 : Chain :=
  ⟨⟨1854428626, 9663676416⟩, 30, [], 30⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1854428626 9663676416 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 1610195 (mod 8388608): B = 1854944722 (mod 9663676416), clock 30, endpoint 74365445 + 387420489 z. -/
def route894 : Chain :=
  ⟨⟨1854944722, 9663676416⟩, 30, [], 30⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1854944722 9663676416 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 1610279 (mod 8388608): B = 1855041490 (mod 9663676416), clock 30, endpoint 669323918 + 3486784401 z. -/
def route895 : Chain :=
  ⟨⟨1855041490, 9663676416⟩, 30, [], 30⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1855041490 9663676416 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 1610822 (mod 8388608): B = 1855667026 (mod 9663676416), clock 30, endpoint 223183208 + 1162261467 z. -/
def route896 : Chain :=
  ⟨⟨1855667026, 9663676416⟩, 30, [], 30⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1855667026 9663676416 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 1611922 (mod 8388608): B = 1856934226 (mod 9663676416), clock 30, endpoint 223335614 + 1162261467 z. -/
def route897 : Chain :=
  ⟨⟨1856934226, 9663676416⟩, 30, [], 30⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1856934226 9663676416 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 1611943 (mod 8388608): B = 1856958418 (mod 9663676416), clock 30, endpoint 74446175 + 387420489 z. -/
def route898 : Chain :=
  ⟨⟨1856958418, 9663676416⟩, 30, [], 30⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1856958418 9663676416 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 1612558 (mod 8388608): B = 1857666898 (mod 9663676416), clock 30, endpoint 74474579 + 387420489 z. -/
def route899 : Chain :=
  ⟨⟨1857666898, 9663676416⟩, 30, [], 30⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1857666898 9663676416 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 1613405 (mod 8388608): B = 1858642642 (mod 9663676416), clock 30, endpoint 8279300 + 43046721 z. -/
def route900 : Chain :=
  ⟨⟨1858642642, 9663676416⟩, 30, [], 30⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1858642642 9663676416 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 1613689 (mod 8388608): B = 1858969810 (mod 9663676416), clock 30, endpoint 8280758 + 43046721 z. -/
def route901 : Chain :=
  ⟨⟨1858969810, 9663676416⟩, 30, [], 30⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1858969810 9663676416 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 1615287 (mod 8388608): B = 1860810706 (mod 9663676416), clock 30, endpoint 74600615 + 387420489 z. -/
def route902 : Chain :=
  ⟨⟨1860810706, 9663676416⟩, 30, [], 30⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1860810706 9663676416 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 1615409 (mod 8388608): B = 1860951250 (mod 9663676416), clock 30, endpoint 74606249 + 387420489 z. -/
def route903 : Chain :=
  ⟨⟨1860951250, 9663676416⟩, 30, [], 30⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1860951250 9663676416 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 1615531 (mod 8388608): B = 1861091794 (mod 9663676416), clock 30, endpoint 671506949 + 3486784401 z. -/
def route904 : Chain :=
  ⟨⟨1861091794, 9663676416⟩, 30, [], 30⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1861091794 9663676416 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 1615624 (mod 8388608): B = 1861198930 (mod 9663676416), clock 30, endpoint 24872060 + 129140163 z. -/
def route905 : Chain :=
  ⟨⟨1861198930, 9663676416⟩, 30, [], 30⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1861198930 9663676416 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 1615705 (mod 8388608): B = 1861292242 (mod 9663676416), clock 30, endpoint 74619920 + 387420489 z. -/
def route906 : Chain :=
  ⟨⟨1861292242, 9663676416⟩, 30, [], 30⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1861292242 9663676416 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 1615814 (mod 8388608): B = 1861417810 (mod 9663676416), clock 30, endpoint 24874985 + 129140163 z. -/
def route907 : Chain :=
  ⟨⟨1861417810, 9663676416⟩, 30, [], 30⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1861417810 9663676416 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 1616034 (mod 8388608): B = 1861671250 (mod 9663676416), clock 30, endpoint 8292791 + 43046721 z. -/
def route908 : Chain :=
  ⟨⟨1861671250, 9663676416⟩, 30, [], 30⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1861671250 9663676416 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 1616131 (mod 8388608): B = 1861782994 (mod 9663676416), clock 30, endpoint 74639594 + 387420489 z. -/
def route909 : Chain :=
  ⟨⟨1861782994, 9663676416⟩, 30, [], 30⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1861782994 9663676416 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 1616277 (mod 8388608): B = 1861951186 (mod 9663676416), clock 30, endpoint 24882113 + 129140163 z. -/
def route910 : Chain :=
  ⟨⟨1861951186, 9663676416⟩, 30, [], 30⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1861951186 9663676416 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 1616386 (mod 8388608): B = 1862076754 (mod 9663676416), clock 30, endpoint 223954112 + 1162261467 z. -/
def route911 : Chain :=
  ⟨⟨1862076754, 9663676416⟩, 30, [], 30⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1862076754 9663676416 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 1616576 (mod 8388608): B = 1862295634 (mod 9663676416), clock 30, endpoint 223980437 + 1162261467 z. -/
def route912 : Chain :=
  ⟨⟨1862295634, 9663676416⟩, 30, [], 30⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1862295634 9663676416 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 1616625 (mod 8388608): B = 1862352082 (mod 9663676416), clock 30, endpoint 74662409 + 387420489 z. -/
def route913 : Chain :=
  ⟨⟨1862352082, 9663676416⟩, 30, [], 30⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1862352082 9663676416 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 1617054 (mod 8388608): B = 1862846290 (mod 9663676416), clock 30, endpoint 224046668 + 1162261467 z. -/
def route914 : Chain :=
  ⟨⟨1862846290, 9663676416⟩, 30, [], 30⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1862846290 9663676416 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 1617125 (mod 8388608): B = 1862928082 (mod 9663676416), clock 30, endpoint 74685503 + 387420489 z. -/
def route915 : Chain :=
  ⟨⟨1862928082, 9663676416⟩, 30, [], 30⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1862928082 9663676416 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 1617167 (mod 8388608): B = 1862976466 (mod 9663676416), clock 30, endpoint 8298605 + 43046721 z. -/
def route916 : Chain :=
  ⟨⟨1862976466, 9663676416⟩, 30, [], 30⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1862976466 9663676416 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 1617347 (mod 8388608): B = 1863183826 (mod 9663676416), clock 30, endpoint 74695754 + 387420489 z. -/
def route917 : Chain :=
  ⟨⟨1863183826, 9663676416⟩, 30, [], 30⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1863183826 9663676416 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 1617446 (mod 8388608): B = 1863297874 (mod 9663676416), clock 30, endpoint 672302936 + 3486784401 z. -/
def route918 : Chain :=
  ⟨⟨1863297874, 9663676416⟩, 30, [], 30⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1863297874 9663676416 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 1617727 (mod 8388608): B = 1863621586 (mod 9663676416), clock 30, endpoint 74713304 + 387420489 z. -/
def route919 : Chain :=
  ⟨⟨1863621586, 9663676416⟩, 30, [], 30⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1863621586 9663676416 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 1618090 (mod 8388608): B = 1864039762 (mod 9663676416), clock 30, endpoint 672570614 + 3486784401 z. -/
def route920 : Chain :=
  ⟨⟨1864039762, 9663676416⟩, 30, [], 30⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1864039762 9663676416 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 1618168 (mod 8388608): B = 1864129618 (mod 9663676416), clock 30, endpoint 74733671 + 387420489 z. -/
def route921 : Chain :=
  ⟨⟨1864129618, 9663676416⟩, 30, [], 30⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1864129618 9663676416 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 1618369 (mod 8388608): B = 1864361170 (mod 9663676416), clock 30, endpoint 224228861 + 1162261467 z. -/
def route922 : Chain :=
  ⟨⟨1864361170, 9663676416⟩, 30, [], 30⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1864361170 9663676416 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 1618373 (mod 8388608): B = 1864365778 (mod 9663676416), clock 30, endpoint 74743139 + 387420489 z. -/
def route923 : Chain :=
  ⟨⟨1864365778, 9663676416⟩, 30, [], 30⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1864365778 9663676416 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 1619023 (mod 8388608): B = 1865114578 (mod 9663676416), clock 30, endpoint 224319476 + 1162261467 z. -/
def route924 : Chain :=
  ⟨⟨1865114578, 9663676416⟩, 30, [], 30⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1865114578 9663676416 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 1619333 (mod 8388608): B = 1865471698 (mod 9663676416), clock 30, endpoint 8309720 + 43046721 z. -/
def route925 : Chain :=
  ⟨⟨1865471698, 9663676416⟩, 30, [], 30⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1865471698 9663676416 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 1619541 (mod 8388608): B = 1865711314 (mod 9663676416), clock 30, endpoint 74797082 + 387420489 z. -/
def route926 : Chain :=
  ⟨⟨1865711314, 9663676416⟩, 30, [], 30⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1865711314 9663676416 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 1619797 (mod 8388608): B = 1866006226 (mod 9663676416), clock 30, endpoint 24936302 + 129140163 z. -/
def route927 : Chain :=
  ⟨⟨1866006226, 9663676416⟩, 30, [], 30⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1866006226 9663676416 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 1620039 (mod 8388608): B = 1866285010 (mod 9663676416), clock 30, endpoint 24940028 + 129140163 z. -/
def route928 : Chain :=
  ⟨⟨1866285010, 9663676416⟩, 30, [], 30⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1866285010 9663676416 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 1620398 (mod 8388608): B = 1866698578 (mod 9663676416), clock 30, endpoint 673529951 + 3486784401 z. -/
def route929 : Chain :=
  ⟨⟨1866698578, 9663676416⟩, 30, [], 30⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1866698578 9663676416 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 1620695 (mod 8388608): B = 1867040722 (mod 9663676416), clock 30, endpoint 224551136 + 1162261467 z. -/
def route930 : Chain :=
  ⟨⟨1867040722, 9663676416⟩, 30, [], 30⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1867040722 9663676416 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 1620975 (mod 8388608): B = 1867363282 (mod 9663676416), clock 30, endpoint 24954437 + 129140163 z. -/
def route931 : Chain :=
  ⟨⟨1867363282, 9663676416⟩, 30, [], 30⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1867363282 9663676416 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 1621165 (mod 8388608): B = 1867582162 (mod 9663676416), clock 30, endpoint 24957362 + 129140163 z. -/
def route932 : Chain :=
  ⟨⟨1867582162, 9663676416⟩, 30, [], 30⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1867582162 9663676416 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 1621937 (mod 8388608): B = 1868471506 (mod 9663676416), clock 30, endpoint 224723216 + 1162261467 z. -/
def route933 : Chain :=
  ⟨⟨1868471506, 9663676416⟩, 30, [], 30⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1868471506 9663676416 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 1622065 (mod 8388608): B = 1868618962 (mod 9663676416), clock 30, endpoint 674222852 + 3486784401 z. -/
def route934 : Chain :=
  ⟨⟨1868618962, 9663676416⟩, 30, [], 30⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1868618962 9663676416 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 1622120 (mod 8388608): B = 1868682322 (mod 9663676416), clock 30, endpoint 74916191 + 387420489 z. -/
def route935 : Chain :=
  ⟨⟨1868682322, 9663676416⟩, 30, [], 30⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1868682322 9663676416 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 1622134 (mod 8388608): B = 1868698450 (mod 9663676416), clock 30, endpoint 74916839 + 387420489 z. -/
def route936 : Chain :=
  ⟨⟨1868698450, 9663676416⟩, 30, [], 30⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1868698450 9663676416 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 1622267 (mod 8388608): B = 1868851666 (mod 9663676416), clock 30, endpoint 24974327 + 129140163 z. -/
def route937 : Chain :=
  ⟨⟨1868851666, 9663676416⟩, 30, [], 30⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1868851666 9663676416 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 1622343 (mod 8388608): B = 1868939218 (mod 9663676416), clock 30, endpoint 24975497 + 129140163 z. -/
def route938 : Chain :=
  ⟨⟨1868939218, 9663676416⟩, 30, [], 30⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1868939218 9663676416 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 1622462 (mod 8388608): B = 1869076306 (mod 9663676416), clock 30, endpoint 74931986 + 387420489 z. -/
def route939 : Chain :=
  ⟨⟨1869076306, 9663676416⟩, 30, [], 30⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1869076306 9663676416 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 1622592 (mod 8388608): B = 1869226066 (mod 9663676416), clock 30, endpoint 674441903 + 3486784401 z. -/
def route940 : Chain :=
  ⟨⟨1869226066, 9663676416⟩, 30, [], 30⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1869226066 9663676416 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 1622616 (mod 8388608): B = 1869253714 (mod 9663676416), clock 30, endpoint 224817293 + 1162261467 z. -/
def route941 : Chain :=
  ⟨⟨1869253714, 9663676416⟩, 30, [], 30⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1869253714 9663676416 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 1622639 (mod 8388608): B = 1869280210 (mod 9663676416), clock 30, endpoint 8326685 + 43046721 z. -/
def route942 : Chain :=
  ⟨⟨1869280210, 9663676416⟩, 30, [], 30⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1869280210 9663676416 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 1623711 (mod 8388608): B = 1870515154 (mod 9663676416), clock 30, endpoint 24996557 + 129140163 z. -/
def route943 : Chain :=
  ⟨⟨1870515154, 9663676416⟩, 30, [], 30⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1870515154 9663676416 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 1623801 (mod 8388608): B = 1870618834 (mod 9663676416), clock 30, endpoint 24997943 + 129140163 z. -/
def route944 : Chain :=
  ⟨⟨1870618834, 9663676416⟩, 30, [], 30⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1870618834 9663676416 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 1623952 (mod 8388608): B = 1870792786 (mod 9663676416), clock 30, endpoint 75000800 + 387420489 z. -/
def route945 : Chain :=
  ⟨⟨1870792786, 9663676416⟩, 30, [], 30⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1870792786 9663676416 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 1624511 (mod 8388608): B = 1871436754 (mod 9663676416), clock 30, endpoint 225079850 + 1162261467 z. -/
def route946 : Chain :=
  ⟨⟨1871436754, 9663676416⟩, 30, [], 30⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1871436754 9663676416 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 1624818 (mod 8388608): B = 1871790418 (mod 9663676416), clock 30, endpoint 75040796 + 387420489 z. -/
def route947 : Chain :=
  ⟨⟨1871790418, 9663676416⟩, 30, [], 30⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1871790418 9663676416 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 1624851 (mod 8388608): B = 1871828434 (mod 9663676416), clock 30, endpoint 25014107 + 129140163 z. -/
def route948 : Chain :=
  ⟨⟨1871828434, 9663676416⟩, 30, [], 30⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1871828434 9663676416 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 1625066 (mod 8388608): B = 1872076114 (mod 9663676416), clock 30, endpoint 225156746 + 1162261467 z. -/
def route949 : Chain :=
  ⟨⟨1872076114, 9663676416⟩, 30, [], 30⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1872076114 9663676416 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 1625347 (mod 8388608): B = 1872399826 (mod 9663676416), clock 30, endpoint 225195680 + 1162261467 z. -/
def route950 : Chain :=
  ⟨⟨1872399826, 9663676416⟩, 30, [], 30⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1872399826 9663676416 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 1625423 (mod 8388608): B = 1872487378 (mod 9663676416), clock 30, endpoint 225206210 + 1162261467 z. -/
def route951 : Chain :=
  ⟨⟨1872487378, 9663676416⟩, 30, [], 30⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1872487378 9663676416 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 1625951 (mod 8388608): B = 1873095634 (mod 9663676416), clock 30, endpoint 75093122 + 387420489 z. -/
def route952 : Chain :=
  ⟨⟨1873095634, 9663676416⟩, 30, [], 30⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1873095634 9663676416 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 1626472 (mod 8388608): B = 1873695826 (mod 9663676416), clock 30, endpoint 225351551 + 1162261467 z. -/
def route953 : Chain :=
  ⟨⟨1873695826, 9663676416⟩, 30, [], 30⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1873695826 9663676416 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 1627906 (mod 8388608): B = 1875347794 (mod 9663676416), clock 30, endpoint 225550235 + 1162261467 z. -/
def route954 : Chain :=
  ⟨⟨1875347794, 9663676416⟩, 30, [], 30⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1875347794 9663676416 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 1628538 (mod 8388608): B = 1876075858 (mod 9663676416), clock 30, endpoint 676913399 + 3486784401 z. -/
def route955 : Chain :=
  ⟨⟨1876075858, 9663676416⟩, 30, [], 30⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1876075858 9663676416 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 1628566 (mod 8388608): B = 1876108114 (mod 9663676416), clock 30, endpoint 676925039 + 3486784401 z. -/
def route956 : Chain :=
  ⟨⟨1876108114, 9663676416⟩, 30, [], 30⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1876108114 9663676416 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 1628746 (mod 8388608): B = 1876315474 (mod 9663676416), clock 30, endpoint 676999856 + 3486784401 z. -/
def route957 : Chain :=
  ⟨⟨1876315474, 9663676416⟩, 30, [], 30⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1876315474 9663676416 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 1629470 (mod 8388608): B = 1877149522 (mod 9663676416), clock 30, endpoint 75255644 + 387420489 z. -/
def route958 : Chain :=
  ⟨⟨1877149522, 9663676416⟩, 30, [], 30⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1877149522 9663676416 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 1629626 (mod 8388608): B = 1877329234 (mod 9663676416), clock 30, endpoint 677365634 + 3486784401 z. -/
def route959 : Chain :=
  ⟨⟨1877329234, 9663676416⟩, 30, [], 30⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1877329234 9663676416 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 1630150 (mod 8388608): B = 1877932882 (mod 9663676416), clock 30, endpoint 225861149 + 1162261467 z. -/
def route960 : Chain :=
  ⟨⟨1877932882, 9663676416⟩, 30, [], 30⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1877932882 9663676416 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 1630278 (mod 8388608): B = 1878080338 (mod 9663676416), clock 30, endpoint 25097654 + 129140163 z. -/
def route961 : Chain :=
  ⟨⟨1878080338, 9663676416⟩, 30, [], 30⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1878080338 9663676416 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 1630595 (mod 8388608): B = 1878445522 (mod 9663676416), clock 30, endpoint 75307601 + 387420489 z. -/
def route962 : Chain :=
  ⟨⟨1878445522, 9663676416⟩, 30, [], 30⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1878445522 9663676416 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 1630785 (mod 8388608): B = 1878664402 (mod 9663676416), clock 30, endpoint 75316376 + 387420489 z. -/
def route963 : Chain :=
  ⟨⟨1878664402, 9663676416⟩, 30, [], 30⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1878664402 9663676416 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 1630853 (mod 8388608): B = 1878742738 (mod 9663676416), clock 30, endpoint 75319517 + 387420489 z. -/
def route964 : Chain :=
  ⟨⟨1878742738, 9663676416⟩, 30, [], 30⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1878742738 9663676416 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 1631547 (mod 8388608): B = 1879542226 (mod 9663676416), clock 30, endpoint 25117190 + 129140163 z. -/
def route965 : Chain :=
  ⟨⟨1879542226, 9663676416⟩, 30, [], 30⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1879542226 9663676416 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 1631575 (mod 8388608): B = 1879574482 (mod 9663676416), clock 30, endpoint 75352862 + 387420489 z. -/
def route966 : Chain :=
  ⟨⟨1879574482, 9663676416⟩, 30, [], 30⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1879574482 9663676416 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 1632142 (mod 8388608): B = 1880227666 (mod 9663676416), clock 30, endpoint 226137143 + 1162261467 z. -/
def route967 : Chain :=
  ⟨⟨1880227666, 9663676416⟩, 30, [], 30⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1880227666 9663676416 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 1632170 (mod 8388608): B = 1880259922 (mod 9663676416), clock 30, endpoint 226141022 + 1162261467 z. -/
def route968 : Chain :=
  ⟨⟨1880259922, 9663676416⟩, 30, [], 30⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1880259922 9663676416 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 1632389 (mod 8388608): B = 1880512210 (mod 9663676416), clock 30, endpoint 678514097 + 3486784401 z. -/
def route969 : Chain :=
  ⟨⟨1880512210, 9663676416⟩, 30, [], 30⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1880512210 9663676416 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 1632408 (mod 8388608): B = 1880534098 (mod 9663676416), clock 30, endpoint 226173998 + 1162261467 z. -/
def route970 : Chain :=
  ⟨⟨1880534098, 9663676416⟩, 30, [], 30⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1880534098 9663676416 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 1632451 (mod 8388608): B = 1880583634 (mod 9663676416), clock 30, endpoint 25131107 + 129140163 z. -/
def route971 : Chain :=
  ⟨⟨1880583634, 9663676416⟩, 30, [], 30⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1880583634 9663676416 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 1632791 (mod 8388608): B = 1880975314 (mod 9663676416), clock 30, endpoint 75409022 + 387420489 z. -/
def route972 : Chain :=
  ⟨⟨1880975314, 9663676416⟩, 30, [], 30⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1880975314 9663676416 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 1633011 (mod 8388608): B = 1881228754 (mod 9663676416), clock 30, endpoint 226257545 + 1162261467 z. -/
def route973 : Chain :=
  ⟨⟨1881228754, 9663676416⟩, 30, [], 30⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1881228754 9663676416 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 1633027 (mod 8388608): B = 1881247186 (mod 9663676416), clock 30, endpoint 75419921 + 387420489 z. -/
def route974 : Chain :=
  ⟨⟨1881247186, 9663676416⟩, 30, [], 30⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1881247186 9663676416 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 1633107 (mod 8388608): B = 1881339346 (mod 9663676416), clock 30, endpoint 2036437625 + 10460353203 z. -/
def route975 : Chain :=
  ⟨⟨1881339346, 9663676416⟩, 30, [], 30⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1881339346 9663676416 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 1633134 (mod 8388608): B = 1881370450 (mod 9663676416), clock 30, endpoint 678823760 + 3486784401 z. -/
def route976 : Chain :=
  ⟨⟨1881370450, 9663676416⟩, 30, [], 30⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1881370450 9663676416 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 1633171 (mod 8388608): B = 1881413074 (mod 9663676416), clock 30, endpoint 75426572 + 387420489 z. -/
def route977 : Chain :=
  ⟨⟨1881413074, 9663676416⟩, 30, [], 30⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1881413074 9663676416 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 1633544 (mod 8388608): B = 1881842770 (mod 9663676416), clock 30, endpoint 75443798 + 387420489 z. -/
def route978 : Chain :=
  ⟨⟨1881842770, 9663676416⟩, 30, [], 30⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1881842770 9663676416 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 1633582 (mod 8388608): B = 1881886546 (mod 9663676416), clock 30, endpoint 75445553 + 387420489 z. -/
def route979 : Chain :=
  ⟨⟨1881886546, 9663676416⟩, 30, [], 30⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1881886546 9663676416 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 1634539 (mod 8388608): B = 1882989010 (mod 9663676416), clock 30, endpoint 75489752 + 387420489 z. -/
def route980 : Chain :=
  ⟨⟨1882989010, 9663676416⟩, 30, [], 30⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1882989010 9663676416 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 1634723 (mod 8388608): B = 1883200978 (mod 9663676416), clock 30, endpoint 8388695 + 43046721 z. -/
def route981 : Chain :=
  ⟨⟨1883200978, 9663676416⟩, 30, [], 30⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1883200978 9663676416 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 1634949 (mod 8388608): B = 1883461330 (mod 9663676416), clock 30, endpoint 226526060 + 1162261467 z. -/
def route982 : Chain :=
  ⟨⟨1883461330, 9663676416⟩, 30, [], 30⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1883461330 9663676416 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 1635045 (mod 8388608): B = 1883571922 (mod 9663676416), clock 30, endpoint 226539362 + 1162261467 z. -/
def route983 : Chain :=
  ⟨⟨1883571922, 9663676416⟩, 30, [], 30⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1883571922 9663676416 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 1635444 (mod 8388608): B = 1884031570 (mod 9663676416), clock 30, endpoint 75531548 + 387420489 z. -/
def route984 : Chain :=
  ⟨⟨1884031570, 9663676416⟩, 30, [], 30⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1884031570 9663676416 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 1635825 (mod 8388608): B = 1884470482 (mod 9663676416), clock 30, endpoint 226647431 + 1162261467 z. -/
def route985 : Chain :=
  ⟨⟨1884470482, 9663676416⟩, 30, [], 30⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1884470482 9663676416 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 1635879 (mod 8388608): B = 1884532690 (mod 9663676416), clock 30, endpoint 226654913 + 1162261467 z. -/
def route986 : Chain :=
  ⟨⟨1884532690, 9663676416⟩, 30, [], 30⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1884532690 9663676416 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 1635950 (mod 8388608): B = 1884614482 (mod 9663676416), clock 30, endpoint 2039982752 + 10460353203 z. -/
def route987 : Chain :=
  ⟨⟨1884614482, 9663676416⟩, 30, [], 30⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1884614482 9663676416 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 1636009 (mod 8388608): B = 1884682450 (mod 9663676416), clock 30, endpoint 25185881 + 129140163 z. -/
def route988 : Chain :=
  ⟨⟨1884682450, 9663676416⟩, 30, [], 30⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1884682450 9663676416 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 1636057 (mod 8388608): B = 1884737746 (mod 9663676416), clock 30, endpoint 75559859 + 387420489 z. -/
def route989 : Chain :=
  ⟨⟨1884737746, 9663676416⟩, 30, [], 30⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1884737746 9663676416 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 1636075 (mod 8388608): B = 1884758482 (mod 9663676416), clock 30, endpoint 75560690 + 387420489 z. -/
def route990 : Chain :=
  ⟨⟨1884758482, 9663676416⟩, 30, [], 30⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1884758482 9663676416 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 1636199 (mod 8388608): B = 1884901330 (mod 9663676416), clock 30, endpoint 25188806 + 129140163 z. -/
def route991 : Chain :=
  ⟨⟨1884901330, 9663676416⟩, 30, [], 30⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1884901330 9663676416 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 1636527 (mod 8388608): B = 1885279186 (mod 9663676416), clock 30, endpoint 226744697 + 1162261467 z. -/
def route992 : Chain :=
  ⟨⟨1885279186, 9663676416⟩, 30, [], 30⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1885279186 9663676416 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 1636919 (mod 8388608): B = 1885730770 (mod 9663676416), clock 30, endpoint 6123573209 + 31381059609 z. -/
def route993 : Chain :=
  ⟨⟨1885730770, 9663676416⟩, 30, [], 30⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1885730770 9663676416 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 1637253 (mod 8388608): B = 1886115538 (mod 9663676416), clock 30, endpoint 25205033 + 129140163 z. -/
def route994 : Chain :=
  ⟨⟨1886115538, 9663676416⟩, 30, [], 30⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1886115538 9663676416 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 1637446 (mod 8388608): B = 1886337874 (mod 9663676416), clock 30, endpoint 680616074 + 3486784401 z. -/
def route995 : Chain :=
  ⟨⟨1886337874, 9663676416⟩, 30, [], 30⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1886337874 9663676416 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 1638059 (mod 8388608): B = 1887044050 (mod 9663676416), clock 30, endpoint 680870873 + 3486784401 z. -/
def route996 : Chain :=
  ⟨⟨1887044050, 9663676416⟩, 30, [], 30⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1887044050 9663676416 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 1638061 (mod 8388608): B = 1887046354 (mod 9663676416), clock 30, endpoint 25217471 + 129140163 z. -/
def route997 : Chain :=
  ⟨⟨1887046354, 9663676416⟩, 30, [], 30⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1887046354 9663676416 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 1638106 (mod 8388608): B = 1887098194 (mod 9663676416), clock 30, endpoint 226963469 + 1162261467 z. -/
def route998 : Chain :=
  ⟨⟨1887098194, 9663676416⟩, 30, [], 30⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1887098194 9663676416 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 1638279 (mod 8388608): B = 1887297490 (mod 9663676416), clock 30, endpoint 25220828 + 129140163 z. -/
def route999 : Chain :=
  ⟨⟨1887297490, 9663676416⟩, 30, [], 30⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1887297490 9663676416 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 1638834 (mod 8388608): B = 1887936850 (mod 9663676416), clock 30, endpoint 75688112 + 387420489 z. -/
def route1000 : Chain :=
  ⟨⟨1887936850, 9663676416⟩, 30, [], 30⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1887936850 9663676416 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 1638927 (mod 8388608): B = 1888043986 (mod 9663676416), clock 30, endpoint 8410268 + 43046721 z. -/
def route1001 : Chain :=
  ⟨⟨1888043986, 9663676416⟩, 30, [], 30⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1888043986 9663676416 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 1639282 (mod 8388608): B = 1888452946 (mod 9663676416), clock 30, endpoint 75708803 + 387420489 z. -/
def route1002 : Chain :=
  ⟨⟨1888452946, 9663676416⟩, 30, [], 30⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1888452946 9663676416 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 1639556 (mod 8388608): B = 1888768594 (mod 9663676416), clock 30, endpoint 75721457 + 387420489 z. -/
def route1003 : Chain :=
  ⟨⟨1888768594, 9663676416⟩, 30, [], 30⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1888768594 9663676416 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 1639655 (mod 8388608): B = 1888882642 (mod 9663676416), clock 30, endpoint 681534263 + 3486784401 z. -/
def route1004 : Chain :=
  ⟨⟨1888882642, 9663676416⟩, 30, [], 30⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1888882642 9663676416 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 1639657 (mod 8388608): B = 1888884946 (mod 9663676416), clock 30, endpoint 25242041 + 129140163 z. -/
def route1005 : Chain :=
  ⟨⟨1888884946, 9663676416⟩, 30, [], 30⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1888884946 9663676416 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 1639890 (mod 8388608): B = 1889153362 (mod 9663676416), clock 30, endpoint 75736883 + 387420489 z. -/
def route1006 : Chain :=
  ⟨⟨1889153362, 9663676416⟩, 30, [], 30⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1889153362 9663676416 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 1639934 (mod 8388608): B = 1889204050 (mod 9663676416), clock 30, endpoint 681650228 + 3486784401 z. -/
def route1007 : Chain :=
  ⟨⟨1889204050, 9663676416⟩, 30, [], 30⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1889204050 9663676416 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 1640239 (mod 8388608): B = 1889555410 (mod 9663676416), clock 30, endpoint 75753002 + 387420489 z. -/
def route1008 : Chain :=
  ⟨⟨1889555410, 9663676416⟩, 30, [], 30⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1889555410 9663676416 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 1640305 (mod 8388608): B = 1889631442 (mod 9663676416), clock 30, endpoint 227268146 + 1162261467 z. -/
def route1009 : Chain :=
  ⟨⟨1889631442, 9663676416⟩, 30, [], 30⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1889631442 9663676416 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 1640354 (mod 8388608): B = 1889687890 (mod 9663676416), clock 30, endpoint 75758312 + 387420489 z. -/
def route1010 : Chain :=
  ⟨⟨1889687890, 9663676416⟩, 30, [], 30⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1889687890 9663676416 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 1640681 (mod 8388608): B = 1890064594 (mod 9663676416), clock 30, endpoint 681960728 + 3486784401 z. -/
def route1011 : Chain :=
  ⟨⟨1890064594, 9663676416⟩, 30, [], 30⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1890064594 9663676416 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 1640695 (mod 8388608): B = 1890080722 (mod 9663676416), clock 30, endpoint 75774062 + 387420489 z. -/
def route1012 : Chain :=
  ⟨⟨1890080722, 9663676416⟩, 30, [], 30⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1890080722 9663676416 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 1640734 (mod 8388608): B = 1890125650 (mod 9663676416), clock 30, endpoint 75775862 + 387420489 z. -/
def route1013 : Chain :=
  ⟨⟨1890125650, 9663676416⟩, 30, [], 30⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1890125650 9663676416 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 1640799 (mod 8388608): B = 1890200530 (mod 9663676416), clock 30, endpoint 227336591 + 1162261467 z. -/
def route1014 : Chain :=
  ⟨⟨1890200530, 9663676416⟩, 30, [], 30⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1890200530 9663676416 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 1641065 (mod 8388608): B = 1890506962 (mod 9663676416), clock 30, endpoint 227373446 + 1162261467 z. -/
def route1015 : Chain :=
  ⟨⟨1890506962, 9663676416⟩, 30, [], 30⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1890506962 9663676416 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 1641080 (mod 8388608): B = 1890524242 (mod 9663676416), clock 30, endpoint 227375525 + 1162261467 z. -/
def route1016 : Chain :=
  ⟨⟨1890524242, 9663676416⟩, 30, [], 30⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1890524242 9663676416 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 1641157 (mod 8388608): B = 1890612946 (mod 9663676416), clock 30, endpoint 25265135 + 129140163 z. -/
def route1017 : Chain :=
  ⟨⟨1890612946, 9663676416⟩, 30, [], 30⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1890612946 9663676416 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 1641200 (mod 8388608): B = 1890662482 (mod 9663676416), clock 30, endpoint 8421932 + 43046721 z. -/
def route1018 : Chain :=
  ⟨⟨1890662482, 9663676416⟩, 30, [], 30⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1890662482 9663676416 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 1641445 (mod 8388608): B = 1890944722 (mod 9663676416), clock 30, endpoint 227426096 + 1162261467 z. -/
def route1019 : Chain :=
  ⟨⟨1890944722, 9663676416⟩, 30, [], 30⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1890944722 9663676416 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 1641631 (mod 8388608): B = 1891158994 (mod 9663676416), clock 30, endpoint 75817289 + 387420489 z. -/
def route1020 : Chain :=
  ⟨⟨1891158994, 9663676416⟩, 30, [], 30⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1891158994 9663676416 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 1641639 (mod 8388608): B = 1891168210 (mod 9663676416), clock 30, endpoint 682358924 + 3486784401 z. -/
def route1021 : Chain :=
  ⟨⟨1891168210, 9663676416⟩, 30, [], 30⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1891168210 9663676416 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 1641943 (mod 8388608): B = 1891518418 (mod 9663676416), clock 30, endpoint 682485284 + 3486784401 z. -/
def route1022 : Chain :=
  ⟨⟨1891518418, 9663676416⟩, 30, [], 30⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1891518418 9663676416 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 1642304 (mod 8388608): B = 1891934290 (mod 9663676416), clock 30, endpoint 227545112 + 1162261467 z. -/
def route1023 : Chain :=
  ⟨⟨1891934290, 9663676416⟩, 30, [], 30⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1891934290 9663676416 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 1642309 (mod 8388608): B = 1891940050 (mod 9663676416), clock 30, endpoint 2809208 + 14348907 z. -/
def route1024 : Chain :=
  ⟨⟨1891940050, 9663676416⟩, 30, [], 30⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1891940050 9663676416 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 1642503 (mod 8388608): B = 1892163538 (mod 9663676416), clock 30, endpoint 682718051 + 3486784401 z. -/
def route1025 : Chain :=
  ⟨⟨1892163538, 9663676416⟩, 30, [], 30⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1892163538 9663676416 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 1642722 (mod 8388608): B = 1892415826 (mod 9663676416), clock 30, endpoint 227603027 + 1162261467 z. -/
def route1026 : Chain :=
  ⟨⟨1892415826, 9663676416⟩, 30, [], 30⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1892415826 9663676416 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 1642945 (mod 8388608): B = 1892672722 (mod 9663676416), clock 30, endpoint 227633924 + 1162261467 z. -/
def route1027 : Chain :=
  ⟨⟨1892672722, 9663676416⟩, 30, [], 30⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1892672722 9663676416 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 1643624 (mod 8388608): B = 1893454930 (mod 9663676416), clock 30, endpoint 227728001 + 1162261467 z. -/
def route1028 : Chain :=
  ⟨⟨1893454930, 9663676416⟩, 30, [], 30⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1893454930 9663676416 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 1643640 (mod 8388608): B = 1893473362 (mod 9663676416), clock 30, endpoint 25303358 + 129140163 z. -/
def route1029 : Chain :=
  ⟨⟨1893473362, 9663676416⟩, 30, [], 30⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1893473362 9663676416 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 1643966 (mod 8388608): B = 1893848914 (mod 9663676416), clock 30, endpoint 227775386 + 1162261467 z. -/
def route1030 : Chain :=
  ⟨⟨1893848914, 9663676416⟩, 30, [], 30⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1893848914 9663676416 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 1644290 (mod 8388608): B = 1894222162 (mod 9663676416), clock 30, endpoint 683460830 + 3486784401 z. -/
def route1031 : Chain :=
  ⟨⟨1894222162, 9663676416⟩, 30, [], 30⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1894222162 9663676416 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 1644398 (mod 8388608): B = 1894346578 (mod 9663676416), clock 30, endpoint 683505722 + 3486784401 z. -/
def route1032 : Chain :=
  ⟨⟨1894346578, 9663676416⟩, 30, [], 30⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1894346578 9663676416 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 1645678 (mod 8388608): B = 1895821138 (mod 9663676416), clock 30, endpoint 2052113285 + 10460353203 z. -/
def route1033 : Chain :=
  ⟨⟨1895821138, 9663676416⟩, 30, [], 30⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1895821138 9663676416 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 1645773 (mod 8388608): B = 1895930578 (mod 9663676416), clock 30, endpoint 76008584 + 387420489 z. -/
def route1034 : Chain :=
  ⟨⟨1895930578, 9663676416⟩, 30, [], 30⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1895930578 9663676416 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 1646769 (mod 8388608): B = 1897077970 (mod 9663676416), clock 30, endpoint 76054583 + 387420489 z. -/
def route1035 : Chain :=
  ⟨⟨1897077970, 9663676416⟩, 30, [], 30⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1897077970 9663676416 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 1646815 (mod 8388608): B = 1897130962 (mod 9663676416), clock 30, endpoint 684510365 + 3486784401 z. -/
def route1036 : Chain :=
  ⟨⟨1897130962, 9663676416⟩, 30, [], 30⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1897130962 9663676416 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 1646951 (mod 8388608): B = 1897287634 (mod 9663676416), clock 30, endpoint 76062989 + 387420489 z. -/
def route1037 : Chain :=
  ⟨⟨1897287634, 9663676416⟩, 30, [], 30⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1897287634 9663676416 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 1647219 (mod 8388608): B = 1897596370 (mod 9663676416), clock 30, endpoint 228226097 + 1162261467 z. -/
def route1038 : Chain :=
  ⟨⟨1897596370, 9663676416⟩, 30, [], 30⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1897596370 9663676416 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 1647369 (mod 8388608): B = 1897769170 (mod 9663676416), clock 30, endpoint 76082294 + 387420489 z. -/
def route1039 : Chain :=
  ⟨⟨1897769170, 9663676416⟩, 30, [], 30⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1897769170 9663676416 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 1647371 (mod 8388608): B = 1897771474 (mod 9663676416), clock 30, endpoint 25360796 + 129140163 z. -/
def route1040 : Chain :=
  ⟨⟨1897771474, 9663676416⟩, 30, [], 30⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1897771474 9663676416 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 1647635 (mod 8388608): B = 1898075602 (mod 9663676416), clock 30, endpoint 76094579 + 387420489 z. -/
def route1041 : Chain :=
  ⟨⟨1898075602, 9663676416⟩, 30, [], 30⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1898075602 9663676416 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 1647681 (mod 8388608): B = 1898128594 (mod 9663676416), clock 30, endpoint 76096703 + 387420489 z. -/
def route1042 : Chain :=
  ⟨⟨1898128594, 9663676416⟩, 30, [], 30⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1898128594 9663676416 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 1648126 (mod 8388608): B = 1898641234 (mod 9663676416), clock 30, endpoint 228351764 + 1162261467 z. -/
def route1043 : Chain :=
  ⟨⟨1898641234, 9663676416⟩, 30, [], 30⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1898641234 9663676416 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 1648147 (mod 8388608): B = 1898665426 (mod 9663676416), clock 30, endpoint 8457581 + 43046721 z. -/
def route1044 : Chain :=
  ⟨⟨1898665426, 9663676416⟩, 30, [], 30⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1898665426 9663676416 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 1648811 (mod 8388608): B = 1899430354 (mod 9663676416), clock 30, endpoint 76148891 + 387420489 z. -/
def route1045 : Chain :=
  ⟨⟨1899430354, 9663676416⟩, 30, [], 30⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1899430354 9663676416 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 1649012 (mod 8388608): B = 1899661906 (mod 9663676416), clock 30, endpoint 228474521 + 1162261467 z. -/
def route1046 : Chain :=
  ⟨⟨1899661906, 9663676416⟩, 30, [], 30⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1899661906 9663676416 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 1649038 (mod 8388608): B = 1899691858 (mod 9663676416), clock 30, endpoint 228478124 + 1162261467 z. -/
def route1047 : Chain :=
  ⟨⟨1899691858, 9663676416⟩, 30, [], 30⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1899691858 9663676416 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 1649039 (mod 8388608): B = 1899693010 (mod 9663676416), clock 30, endpoint 76159421 + 387420489 z. -/
def route1048 : Chain :=
  ⟨⟨1899693010, 9663676416⟩, 30, [], 30⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1899693010 9663676416 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 1649080 (mod 8388608): B = 1899740242 (mod 9663676416), clock 30, endpoint 685451828 + 3486784401 z. -/
def route1049 : Chain :=
  ⟨⟨1899740242, 9663676416⟩, 30, [], 30⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1899740242 9663676416 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 1649173 (mod 8388608): B = 1899847378 (mod 9663676416), clock 30, endpoint 8462846 + 43046721 z. -/
def route1050 : Chain :=
  ⟨⟨1899847378, 9663676416⟩, 30, [], 30⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1899847378 9663676416 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 1649304 (mod 8388608): B = 1899998290 (mod 9663676416), clock 30, endpoint 228514979 + 1162261467 z. -/
def route1051 : Chain :=
  ⟨⟨1899998290, 9663676416⟩, 30, [], 30⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1899998290 9663676416 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 1649305 (mod 8388608): B = 1899999442 (mod 9663676416), clock 30, endpoint 76171706 + 387420489 z. -/
def route1052 : Chain :=
  ⟨⟨1899999442, 9663676416⟩, 30, [], 30⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1899999442 9663676416 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 1649870 (mod 8388608): B = 1900650322 (mod 9663676416), clock 30, endpoint 76197800 + 387420489 z. -/
def route1053 : Chain :=
  ⟨⟨1900650322, 9663676416⟩, 30, [], 30⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1900650322 9663676416 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 1650117 (mod 8388608): B = 1900934866 (mod 9663676416), clock 30, endpoint 228627623 + 1162261467 z. -/
def route1054 : Chain :=
  ⟨⟨1900934866, 9663676416⟩, 30, [], 30⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1900934866 9663676416 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 1650417 (mod 8388608): B = 1901280466 (mod 9663676416), clock 30, endpoint 76223063 + 387420489 z. -/
def route1055 : Chain :=
  ⟨⟨1901280466, 9663676416⟩, 30, [], 30⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1901280466 9663676416 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 1650558 (mod 8388608): B = 1901442898 (mod 9663676416), clock 30, endpoint 228688724 + 1162261467 z. -/
def route1056 : Chain :=
  ⟨⟨1901442898, 9663676416⟩, 30, [], 30⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1901442898 9663676416 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 1651383 (mod 8388608): B = 1902393298 (mod 9663676416), clock 30, endpoint 6177681776 + 31381059609 z. -/
def route1057 : Chain :=
  ⟨⟨1902393298, 9663676416⟩, 30, [], 30⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1902393298 9663676416 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 1652059 (mod 8388608): B = 1903172050 (mod 9663676416), clock 30, endpoint 25432967 + 129140163 z. -/
def route1058 : Chain :=
  ⟨⟨1903172050, 9663676416⟩, 30, [], 30⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1903172050 9663676416 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 1652293 (mod 8388608): B = 1903441618 (mod 9663676416), clock 30, endpoint 8478857 + 43046721 z. -/
def route1059 : Chain :=
  ⟨⟨1903441618, 9663676416⟩, 30, [], 30⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1903441618 9663676416 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 1652359 (mod 8388608): B = 1903517650 (mod 9663676416), clock 30, endpoint 228938258 + 1162261467 z. -/
def route1060 : Chain :=
  ⟨⟨1903517650, 9663676416⟩, 30, [], 30⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1903517650 9663676416 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 1652487 (mod 8388608): B = 1903665106 (mod 9663676416), clock 30, endpoint 25439555 + 129140163 z. -/
def route1061 : Chain :=
  ⟨⟨1903665106, 9663676416⟩, 30, [], 30⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1903665106 9663676416 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 1652525 (mod 8388608): B = 1903708882 (mod 9663676416), clock 30, endpoint 25440140 + 129140163 z. -/
def route1062 : Chain :=
  ⟨⟨1903708882, 9663676416⟩, 30, [], 30⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1903708882 9663676416 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 1652651 (mod 8388608): B = 1903854034 (mod 9663676416), clock 30, endpoint 76326239 + 387420489 z. -/
def route1063 : Chain :=
  ⟨⟨1903854034, 9663676416⟩, 30, [], 30⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1903854034 9663676416 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 1652899 (mod 8388608): B = 1904139730 (mod 9663676416), clock 30, endpoint 229013075 + 1162261467 z. -/
def route1064 : Chain :=
  ⟨⟨1904139730, 9663676416⟩, 30, [], 30⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1904139730 9663676416 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 1652965 (mod 8388608): B = 1904215762 (mod 9663676416), clock 30, endpoint 229022219 + 1162261467 z. -/
def route1065 : Chain :=
  ⟨⟨1904215762, 9663676416⟩, 30, [], 30⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1904215762 9663676416 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 1653062 (mod 8388608): B = 1904327506 (mod 9663676416), clock 30, endpoint 76345220 + 387420489 z. -/
def route1066 : Chain :=
  ⟨⟨1904327506, 9663676416⟩, 30, [], 30⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1904327506 9663676416 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 1654007 (mod 8388608): B = 1905416146 (mod 9663676416), clock 30, endpoint 25462955 + 129140163 z. -/
def route1067 : Chain :=
  ⟨⟨1905416146, 9663676416⟩, 30, [], 30⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1905416146 9663676416 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 1654379 (mod 8388608): B = 1905844690 (mod 9663676416), clock 30, endpoint 2829854 + 14348907 z. -/
def route1068 : Chain :=
  ⟨⟨1905844690, 9663676416⟩, 30, [], 30⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1905844690 9663676416 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 1654490 (mod 8388608): B = 1905972562 (mod 9663676416), clock 30, endpoint 687700532 + 3486784401 z. -/
def route1069 : Chain :=
  ⟨⟨1905972562, 9663676416⟩, 30, [], 30⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1905972562 9663676416 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 1654670 (mod 8388608): B = 1906179922 (mod 9663676416), clock 30, endpoint 229258451 + 1162261467 z. -/
def route1070 : Chain :=
  ⟨⟨1906179922, 9663676416⟩, 30, [], 30⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1906179922 9663676416 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 1654917 (mod 8388608): B = 1906464466 (mod 9663676416), clock 30, endpoint 687878021 + 3486784401 z. -/
def route1071 : Chain :=
  ⟨⟨1906464466, 9663676416⟩, 30, [], 30⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1906464466 9663676416 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 1655050 (mod 8388608): B = 1906617682 (mod 9663676416), clock 30, endpoint 229311101 + 1162261467 z. -/
def route1072 : Chain :=
  ⟨⟨1906617682, 9663676416⟩, 30, [], 30⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1906617682 9663676416 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 1655126 (mod 8388608): B = 1906705234 (mod 9663676416), clock 30, endpoint 229321631 + 1162261467 z. -/
def route1073 : Chain :=
  ⟨⟨1906705234, 9663676416⟩, 30, [], 30⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1906705234 9663676416 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 1655375 (mod 8388608): B = 1906992082 (mod 9663676416), clock 30, endpoint 25484015 + 129140163 z. -/
def route1074 : Chain :=
  ⟨⟨1906992082, 9663676416⟩, 30, [], 30⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1906992082 9663676416 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 1655426 (mod 8388608): B = 1907050834 (mod 9663676416), clock 30, endpoint 76454399 + 387420489 z. -/
def route1075 : Chain :=
  ⟨⟨1907050834, 9663676416⟩, 30, [], 30⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1907050834 9663676416 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 1655502 (mod 8388608): B = 1907138386 (mod 9663676416), clock 30, endpoint 76457909 + 387420489 z. -/
def route1076 : Chain :=
  ⟨⟨1907138386, 9663676416⟩, 30, [], 30⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1907138386 9663676416 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 1655766 (mod 8388608): B = 1907442514 (mod 9663676416), clock 30, endpoint 688230911 + 3486784401 z. -/
def route1077 : Chain :=
  ⟨⟨1907442514, 9663676416⟩, 30, [], 30⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1907442514 9663676416 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 1656006 (mod 8388608): B = 1907718994 (mod 9663676416), clock 30, endpoint 8497910 + 43046721 z. -/
def route1078 : Chain :=
  ⟨⟨1907718994, 9663676416⟩, 30, [], 30⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1907718994 9663676416 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 1656847 (mod 8388608): B = 1908687826 (mod 9663676416), clock 30, endpoint 25506677 + 129140163 z. -/
def route1079 : Chain :=
  ⟨⟨1908687826, 9663676416⟩, 30, [], 30⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1908687826 9663676416 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 1657087 (mod 8388608): B = 1908964306 (mod 9663676416), clock 30, endpoint 229593332 + 1162261467 z. -/
def route1080 : Chain :=
  ⟨⟨1908964306, 9663676416⟩, 30, [], 30⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1908964306 9663676416 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 1657191 (mod 8388608): B = 1909084114 (mod 9663676416), clock 30, endpoint 229607741 + 1162261467 z. -/
def route1081 : Chain :=
  ⟨⟨1909084114, 9663676416⟩, 30, [], 30⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1909084114 9663676416 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 1657439 (mod 8388608): B = 1909369810 (mod 9663676416), clock 30, endpoint 688926305 + 3486784401 z. -/
def route1082 : Chain :=
  ⟨⟨1909369810, 9663676416⟩, 30, [], 30⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1909369810 9663676416 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 1658078 (mod 8388608): B = 1910105938 (mod 9663676416), clock 30, endpoint 76576880 + 387420489 z. -/
def route1083 : Chain :=
  ⟨⟨1910105938, 9663676416⟩, 30, [], 30⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1910105938 9663676416 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 1658082 (mod 8388608): B = 1910110546 (mod 9663676416), clock 30, endpoint 229731191 + 1162261467 z. -/
def route1084 : Chain :=
  ⟨⟨1910110546, 9663676416⟩, 30, [], 30⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1910110546 9663676416 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 1658151 (mod 8388608): B = 1910190034 (mod 9663676416), clock 30, endpoint 229740752 + 1162261467 z. -/
def route1085 : Chain :=
  ⟨⟨1910190034, 9663676416⟩, 30, [], 30⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1910190034 9663676416 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 1658256 (mod 8388608): B = 1910310994 (mod 9663676416), clock 30, endpoint 25528367 + 129140163 z. -/
def route1086 : Chain :=
  ⟨⟨1910310994, 9663676416⟩, 30, [], 30⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1910310994 9663676416 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 1658303 (mod 8388608): B = 1910365138 (mod 9663676416), clock 30, endpoint 229761812 + 1162261467 z. -/
def route1087 : Chain :=
  ⟨⟨1910365138, 9663676416⟩, 30, [], 30⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1910365138 9663676416 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 1658330 (mod 8388608): B = 1910396242 (mod 9663676416), clock 30, endpoint 6203669897 + 31381059609 z. -/
def route1088 : Chain :=
  ⟨⟨1910396242, 9663676416⟩, 30, [], 30⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1910396242 9663676416 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 1658335 (mod 8388608): B = 1910402002 (mod 9663676416), clock 30, endpoint 689298734 + 3486784401 z. -/
def route1089 : Chain :=
  ⟨⟨1910402002, 9663676416⟩, 30, [], 30⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1910402002 9663676416 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 1658864 (mod 8388608): B = 1911011410 (mod 9663676416), clock 30, endpoint 25537727 + 129140163 z. -/
def route1090 : Chain :=
  ⟨⟨1911011410, 9663676416⟩, 30, [], 30⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1911011410 9663676416 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 1659266 (mod 8388608): B = 1911474514 (mod 9663676416), clock 30, endpoint 229895237 + 1162261467 z. -/
def route1091 : Chain :=
  ⟨⟨1911474514, 9663676416⟩, 30, [], 30⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1911474514 9663676416 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 1659342 (mod 8388608): B = 1911562066 (mod 9663676416), clock 30, endpoint 229905767 + 1162261467 z. -/
def route1092 : Chain :=
  ⟨⟨1911562066, 9663676416⟩, 30, [], 30⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1911562066 9663676416 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 1660465 (mod 8388608): B = 1912855762 (mod 9663676416), clock 30, endpoint 76687121 + 387420489 z. -/
def route1093 : Chain :=
  ⟨⟨1912855762, 9663676416⟩, 30, [], 30⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1912855762 9663676416 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 1660714 (mod 8388608): B = 1913142610 (mod 9663676416), clock 30, endpoint 690287582 + 3486784401 z. -/
def route1094 : Chain :=
  ⟨⟨1913142610, 9663676416⟩, 30, [], 30⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1913142610 9663676416 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 1661129 (mod 8388608): B = 1913620690 (mod 9663676416), clock 30, endpoint 8524199 + 43046721 z. -/
def route1095 : Chain :=
  ⟨⟨1913620690, 9663676416⟩, 30, [], 30⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1913620690 9663676416 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 1661339 (mod 8388608): B = 1913862610 (mod 9663676416), clock 30, endpoint 76727486 + 387420489 z. -/
def route1096 : Chain :=
  ⟨⟨1913862610, 9663676416⟩, 30, [], 30⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1913862610 9663676416 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 1661643 (mod 8388608): B = 1914212818 (mod 9663676416), clock 30, endpoint 76741526 + 387420489 z. -/
def route1097 : Chain :=
  ⟨⟨1914212818, 9663676416⟩, 30, [], 30⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1914212818 9663676416 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 1661982 (mod 8388608): B = 1914603346 (mod 9663676416), clock 30, endpoint 2072443907 + 10460353203 z. -/
def route1098 : Chain :=
  ⟨⟨1914603346, 9663676416⟩, 30, [], 30⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1914603346 9663676416 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 1662403 (mod 8388608): B = 1915088338 (mod 9663676416), clock 30, endpoint 76776626 + 387420489 z. -/
def route1099 : Chain :=
  ⟨⟨1915088338, 9663676416⟩, 30, [], 30⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1915088338 9663676416 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 1662719 (mod 8388608): B = 1915452370 (mod 9663676416), clock 30, endpoint 2073362933 + 10460353203 z. -/
def route1100 : Chain :=
  ⟨⟨1915452370, 9663676416⟩, 30, [], 30⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1915452370 9663676416 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 1663031 (mod 8388608): B = 1915811794 (mod 9663676416), clock 30, endpoint 691250660 + 3486784401 z. -/
def route1101 : Chain :=
  ⟨⟨1915811794, 9663676416⟩, 30, [], 30⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1915811794 9663676416 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 1663067 (mod 8388608): B = 1915853266 (mod 9663676416), clock 30, endpoint 8534144 + 43046721 z. -/
def route1102 : Chain :=
  ⟨⟨1915853266, 9663676416⟩, 30, [], 30⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1915853266 9663676416 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 1663127 (mod 8388608): B = 1915922386 (mod 9663676416), clock 30, endpoint 230430188 + 1162261467 z. -/
def route1103 : Chain :=
  ⟨⟨1915922386, 9663676416⟩, 30, [], 30⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1915922386 9663676416 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 1663361 (mod 8388608): B = 1916191954 (mod 9663676416), clock 30, endpoint 76820870 + 387420489 z. -/
def route1104 : Chain :=
  ⟨⟨1916191954, 9663676416⟩, 30, [], 30⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1916191954 9663676416 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 1663429 (mod 8388608): B = 1916270290 (mod 9663676416), clock 30, endpoint 76824011 + 387420489 z. -/
def route1105 : Chain :=
  ⟨⟨1916270290, 9663676416⟩, 30, [], 30⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1916270290 9663676416 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 1663543 (mod 8388608): B = 1916401618 (mod 9663676416), clock 30, endpoint 76829276 + 387420489 z. -/
def route1106 : Chain :=
  ⟨⟨1916401618, 9663676416⟩, 30, [], 30⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1916401618 9663676416 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 1663882 (mod 8388608): B = 1916792146 (mod 9663676416), clock 30, endpoint 230534795 + 1162261467 z. -/
def route1107 : Chain :=
  ⟨⟨1916792146, 9663676416⟩, 30, [], 30⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1916792146 9663676416 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 1663958 (mod 8388608): B = 1916879698 (mod 9663676416), clock 30, endpoint 230545325 + 1162261467 z. -/
def route1108 : Chain :=
  ⟨⟨1916879698, 9663676416⟩, 30, [], 30⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1916879698 9663676416 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 1664034 (mod 8388608): B = 1916967250 (mod 9663676416), clock 30, endpoint 230555855 + 1162261467 z. -/
def route1109 : Chain :=
  ⟨⟨1916967250, 9663676416⟩, 30, [], 30⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1916967250 9663676416 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 1664455 (mod 8388608): B = 1917452242 (mod 9663676416), clock 30, endpoint 76871396 + 387420489 z. -/
def route1110 : Chain :=
  ⟨⟨1917452242, 9663676416⟩, 30, [], 30⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1917452242 9663676416 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 1664467 (mod 8388608): B = 1917466066 (mod 9663676416), clock 30, endpoint 230615849 + 1162261467 z. -/
def route1111 : Chain :=
  ⟨⟨1917466066, 9663676416⟩, 30, [], 30⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1917466066 9663676416 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 1664763 (mod 8388608): B = 1917807058 (mod 9663676416), clock 30, endpoint 76885625 + 387420489 z. -/
def route1112 : Chain :=
  ⟨⟨1917807058, 9663676416⟩, 30, [], 30⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1917807058 9663676416 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 1664847 (mod 8388608): B = 1917903826 (mod 9663676416), clock 30, endpoint 230668499 + 1162261467 z. -/
def route1113 : Chain :=
  ⟨⟨1917903826, 9663676416⟩, 30, [], 30⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1917903826 9663676416 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 1664889 (mod 8388608): B = 1917952210 (mod 9663676416), clock 30, endpoint 8543495 + 43046721 z. -/
def route1114 : Chain :=
  ⟨⟨1917952210, 9663676416⟩, 30, [], 30⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1917952210 9663676416 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 1665151 (mod 8388608): B = 1918254034 (mod 9663676416), clock 30, endpoint 230710619 + 1162261467 z. -/
def route1115 : Chain :=
  ⟨⟨1918254034, 9663676416⟩, 30, [], 30⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1918254034 9663676416 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 1665550 (mod 8388608): B = 1918713682 (mod 9663676416), clock 30, endpoint 76921967 + 387420489 z. -/
def route1116 : Chain :=
  ⟨⟨1918713682, 9663676416⟩, 30, [], 30⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1918713682 9663676416 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 1665582 (mod 8388608): B = 1918750546 (mod 9663676416), clock 30, endpoint 230770334 + 1162261467 z. -/
def route1117 : Chain :=
  ⟨⟨1918750546, 9663676416⟩, 30, [], 30⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1918750546 9663676416 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 1665918 (mod 8388608): B = 1919137618 (mod 9663676416), clock 30, endpoint 230816891 + 1162261467 z. -/
def route1118 : Chain :=
  ⟨⟨1919137618, 9663676416⟩, 30, [], 30⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1919137618 9663676416 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 1666031 (mod 8388608): B = 1919267794 (mod 9663676416), clock 30, endpoint 8549354 + 43046721 z. -/
def route1119 : Chain :=
  ⟨⟨1919267794, 9663676416⟩, 30, [], 30⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1919267794 9663676416 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 1666152 (mod 8388608): B = 1919407186 (mod 9663676416), clock 30, endpoint 230849309 + 1162261467 z. -/
def route1120 : Chain :=
  ⟨⟨1919407186, 9663676416⟩, 30, [], 30⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1919407186 9663676416 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 1666757 (mod 8388608): B = 1920104146 (mod 9663676416), clock 30, endpoint 8553080 + 43046721 z. -/
def route1121 : Chain :=
  ⟨⟨1920104146, 9663676416⟩, 30, [], 30⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1920104146 9663676416 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 1666778 (mod 8388608): B = 1920128338 (mod 9663676416), clock 30, endpoint 2078424380 + 10460353203 z. -/
def route1122 : Chain :=
  ⟨⟨1920128338, 9663676416⟩, 30, [], 30⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1920128338 9663676416 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 1667070 (mod 8388608): B = 1920464722 (mod 9663676416), clock 30, endpoint 76992167 + 387420489 z. -/
def route1123 : Chain :=
  ⟨⟨1920464722, 9663676416⟩, 30, [], 30⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1920464722 9663676416 :=
  path (face J) hinv route1123 (by decide +kernel)

/-- n = 1667307 (mod 8388608): B = 1920737746 (mod 9663676416), clock 30, endpoint 25667705 + 129140163 z. -/
def route1124 : Chain :=
  ⟨⟨1920737746, 9663676416⟩, 30, [], 30⟩

theorem line1124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1920737746 9663676416 :=
  path (face J) hinv route1124 (by decide +kernel)

/-- n = 1667393 (mod 8388608): B = 1920836818 (mod 9663676416), clock 30, endpoint 231021254 + 1162261467 z. -/
def route1125 : Chain :=
  ⟨⟨1920836818, 9663676416⟩, 30, [], 30⟩

theorem line1125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1920836818 9663676416 :=
  path (face J) hinv route1125 (by decide +kernel)

/-- n = 1667614 (mod 8388608): B = 1921091410 (mod 9663676416), clock 30, endpoint 2079466850 + 10460353203 z. -/
def route1126 : Chain :=
  ⟨⟨1921091410, 9663676416⟩, 30, [], 30⟩

theorem line1126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1921091410 9663676416 :=
  path (face J) hinv route1126 (by decide +kernel)

/-- n = 1667735 (mod 8388608): B = 1921230802 (mod 9663676416), clock 30, endpoint 231068639 + 1162261467 z. -/
def route1127 : Chain :=
  ⟨⟨1921230802, 9663676416⟩, 30, [], 30⟩

theorem line1127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1921230802 9663676416 :=
  path (face J) hinv route1127 (by decide +kernel)

/-- n = 1668255 (mod 8388608): B = 1921829842 (mod 9663676416), clock 30, endpoint 77046896 + 387420489 z. -/
def route1128 : Chain :=
  ⟨⟨1921829842, 9663676416⟩, 30, [], 30⟩

theorem line1128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1921829842 9663676416 :=
  path (face J) hinv route1128 (by decide +kernel)

/-- n = 1668659 (mod 8388608): B = 1922295250 (mod 9663676416), clock 30, endpoint 693589979 + 3486784401 z. -/
def route1129 : Chain :=
  ⟨⟨1922295250, 9663676416⟩, 30, [], 30⟩

theorem line1129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1922295250 9663676416 :=
  path (face J) hinv route1129 (by decide +kernel)

/-- n = 1669509 (mod 8388608): B = 1923274450 (mod 9663676416), clock 30, endpoint 77104811 + 387420489 z. -/
def route1130 : Chain :=
  ⟨⟨1923274450, 9663676416⟩, 30, [], 30⟩

theorem line1130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1923274450 9663676416 :=
  path (face J) hinv route1130 (by decide +kernel)

/-- n = 1670407 (mod 8388608): B = 1924308946 (mod 9663676416), clock 30, endpoint 694316549 + 3486784401 z. -/
def route1131 : Chain :=
  ⟨⟨1924308946, 9663676416⟩, 30, [], 30⟩

theorem line1131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1924308946 9663676416 :=
  path (face J) hinv route1131 (by decide +kernel)

/-- n = 1670910 (mod 8388608): B = 1924888402 (mod 9663676416), clock 30, endpoint 231508541 + 1162261467 z. -/
def route1132 : Chain :=
  ⟨⟨1924888402, 9663676416⟩, 30, [], 30⟩

theorem line1132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1924888402 9663676416 :=
  path (face J) hinv route1132 (by decide +kernel)

/-- n = 1670991 (mod 8388608): B = 1924981714 (mod 9663676416), clock 30, endpoint 77173256 + 387420489 z. -/
def route1133 : Chain :=
  ⟨⟨1924981714, 9663676416⟩, 30, [], 30⟩

theorem line1133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1924981714 9663676416 :=
  path (face J) hinv route1133 (by decide +kernel)

/-- n = 1671220 (mod 8388608): B = 1925245522 (mod 9663676416), clock 30, endpoint 77183831 + 387420489 z. -/
def route1134 : Chain :=
  ⟨⟨1925245522, 9663676416⟩, 30, [], 30⟩

theorem line1134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1925245522 9663676416 :=
  path (face J) hinv route1134 (by decide +kernel)

/-- n = 1671288 (mod 8388608): B = 1925323858 (mod 9663676416), clock 30, endpoint 77186972 + 387420489 z. -/
def route1135 : Chain :=
  ⟨⟨1925323858, 9663676416⟩, 30, [], 30⟩

theorem line1135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1925323858 9663676416 :=
  path (face J) hinv route1135 (by decide +kernel)

/-- n = 1671334 (mod 8388608): B = 1925376850 (mod 9663676416), clock 30, endpoint 77189096 + 387420489 z. -/
def route1136 : Chain :=
  ⟨⟨1925376850, 9663676416⟩, 30, [], 30⟩

theorem line1136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1925376850 9663676416 :=
  path (face J) hinv route1136 (by decide +kernel)

/-- n = 1671351 (mod 8388608): B = 1925396434 (mod 9663676416), clock 30, endpoint 2084126780 + 10460353203 z. -/
def route1137 : Chain :=
  ⟨⟨1925396434, 9663676416⟩, 30, [], 30⟩

theorem line1137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1925396434 9663676416 :=
  path (face J) hinv route1137 (by decide +kernel)

/-- n = 1671432 (mod 8388608): B = 1925489746 (mod 9663676416), clock 30, endpoint 231580865 + 1162261467 z. -/
def route1138 : Chain :=
  ⟨⟨1925489746, 9663676416⟩, 30, [], 30⟩

theorem line1138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1925489746 9663676416 :=
  path (face J) hinv route1138 (by decide +kernel)

/-- n = 1671435 (mod 8388608): B = 1925493202 (mod 9663676416), clock 30, endpoint 25731254 + 129140163 z. -/
def route1139 : Chain :=
  ⟨⟨1925493202, 9663676416⟩, 30, [], 30⟩

theorem line1139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1925493202 9663676416 :=
  path (face J) hinv route1139 (by decide +kernel)

/-- n = 1671518 (mod 8388608): B = 1925588818 (mod 9663676416), clock 30, endpoint 231592781 + 1162261467 z. -/
def route1140 : Chain :=
  ⟨⟨1925588818, 9663676416⟩, 30, [], 30⟩

theorem line1140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1925588818 9663676416 :=
  path (face J) hinv route1140 (by decide +kernel)

/-- n = 1671736 (mod 8388608): B = 1925839954 (mod 9663676416), clock 30, endpoint 231622985 + 1162261467 z. -/
def route1141 : Chain :=
  ⟨⟨1925839954, 9663676416⟩, 30, [], 30⟩

theorem line1141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1925839954 9663676416 :=
  path (face J) hinv route1141 (by decide +kernel)

/-- n = 1672402 (mod 8388608): B = 1926607186 (mod 9663676416), clock 30, endpoint 231715262 + 1162261467 z. -/
def route1142 : Chain :=
  ⟨⟨1926607186, 9663676416⟩, 30, [], 30⟩

theorem line1142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1926607186 9663676416 :=
  path (face J) hinv route1142 (by decide +kernel)

/-- n = 1672968 (mod 8388608): B = 1927259218 (mod 9663676416), clock 30, endpoint 77264561 + 387420489 z. -/
def route1143 : Chain :=
  ⟨⟨1927259218, 9663676416⟩, 30, [], 30⟩

theorem line1143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1927259218 9663676416 :=
  path (face J) hinv route1143 (by decide +kernel)

/-- n = 1673071 (mod 8388608): B = 1927377874 (mod 9663676416), clock 30, endpoint 231807953 + 1162261467 z. -/
def route1144 : Chain :=
  ⟨⟨1927377874, 9663676416⟩, 30, [], 30⟩

theorem line1144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1927377874 9663676416 :=
  path (face J) hinv route1144 (by decide +kernel)

/-- n = 1673234 (mod 8388608): B = 1927565650 (mod 9663676416), clock 30, endpoint 77276846 + 387420489 z. -/
def route1145 : Chain :=
  ⟨⟨1927565650, 9663676416⟩, 30, [], 30⟩

theorem line1145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1927565650 9663676416 :=
  path (face J) hinv route1145 (by decide +kernel)

/-- n = 1674598 (mod 8388608): B = 1929136978 (mod 9663676416), clock 30, endpoint 232019522 + 1162261467 z. -/
def route1146 : Chain :=
  ⟨⟨1929136978, 9663676416⟩, 30, [], 30⟩

theorem line1146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1929136978 9663676416 :=
  path (face J) hinv route1146 (by decide +kernel)

/-- n = 1674629 (mod 8388608): B = 1929172690 (mod 9663676416), clock 30, endpoint 232023818 + 1162261467 z. -/
def route1147 : Chain :=
  ⟨⟨1929172690, 9663676416⟩, 30, [], 30⟩

theorem line1147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1929172690 9663676416 :=
  path (face J) hinv route1147 (by decide +kernel)

/-- n = 1674695 (mod 8388608): B = 1929248722 (mod 9663676416), clock 30, endpoint 232032962 + 1162261467 z. -/
def route1148 : Chain :=
  ⟨⟨1929248722, 9663676416⟩, 30, [], 30⟩

theorem line1148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1929248722 9663676416 :=
  path (face J) hinv route1148 (by decide +kernel)

/-- n = 1674723 (mod 8388608): B = 1929280978 (mod 9663676416), clock 30, endpoint 8593958 + 43046721 z. -/
def route1149 : Chain :=
  ⟨⟨1929280978, 9663676416⟩, 30, [], 30⟩

theorem line1149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1929280978 9663676416 :=
  path (face J) hinv route1149 (by decide +kernel)

/-- n = 1675380 (mod 8388608): B = 1930037842 (mod 9663676416), clock 30, endpoint 25791986 + 129140163 z. -/
def route1150 : Chain :=
  ⟨⟨1930037842, 9663676416⟩, 30, [], 30⟩

theorem line1150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1930037842 9663676416 :=
  path (face J) hinv route1150 (by decide +kernel)

/-- n = 1675668 (mod 8388608): B = 1930369618 (mod 9663676416), clock 30, endpoint 232167773 + 1162261467 z. -/
def route1151 : Chain :=
  ⟨⟨1930369618, 9663676416⟩, 30, [], 30⟩

theorem line1151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1930369618 9663676416 :=
  path (face J) hinv route1151 (by decide +kernel)

/-- n = 1676342 (mod 8388608): B = 1931146066 (mod 9663676416), clock 30, endpoint 77420387 + 387420489 z. -/
def route1152 : Chain :=
  ⟨⟨1931146066, 9663676416⟩, 30, [], 30⟩

theorem line1152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1931146066 9663676416 :=
  path (face J) hinv route1152 (by decide +kernel)

/-- n = 1676404 (mod 8388608): B = 1931217490 (mod 9663676416), clock 30, endpoint 696809243 + 3486784401 z. -/
def route1153 : Chain :=
  ⟨⟨1931217490, 9663676416⟩, 30, [], 30⟩

theorem line1153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1931217490 9663676416 :=
  path (face J) hinv route1153 (by decide +kernel)

/-- n = 1676727 (mod 8388608): B = 1931589586 (mod 9663676416), clock 30, endpoint 2090830502 + 10460353203 z. -/
def route1154 : Chain :=
  ⟨⟨1931589586, 9663676416⟩, 30, [], 30⟩

theorem line1154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1931589586 9663676416 :=
  path (face J) hinv route1154 (by decide +kernel)

/-- n = 1676867 (mod 8388608): B = 1931750866 (mod 9663676416), clock 30, endpoint 77444633 + 387420489 z. -/
def route1155 : Chain :=
  ⟨⟨1931750866, 9663676416⟩, 30, [], 30⟩

theorem line1155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1931750866 9663676416 :=
  path (face J) hinv route1155 (by decide +kernel)

/-- n = 1676966 (mod 8388608): B = 1931864914 (mod 9663676416), clock 30, endpoint 77449205 + 387420489 z. -/
def route1156 : Chain :=
  ⟨⟨1931864914, 9663676416⟩, 30, [], 30⟩

theorem line1156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1931864914 9663676416 :=
  path (face J) hinv route1156 (by decide +kernel)

/-- n = 1677432 (mod 8388608): B = 1932401746 (mod 9663676416), clock 30, endpoint 25823576 + 129140163 z. -/
def route1157 : Chain :=
  ⟨⟨1932401746, 9663676416⟩, 30, [], 30⟩

theorem line1157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1932401746 9663676416 :=
  path (face J) hinv route1157 (by decide +kernel)

/-- n = 1678121 (mod 8388608): B = 1933195474 (mod 9663676416), clock 30, endpoint 77502548 + 387420489 z. -/
def route1158 : Chain :=
  ⟨⟨1933195474, 9663676416⟩, 30, [], 30⟩

theorem line1158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1933195474 9663676416 :=
  path (face J) hinv route1158 (by decide +kernel)

/-- n = 1678554 (mod 8388608): B = 1933694290 (mod 9663676416), clock 30, endpoint 697702904 + 3486784401 z. -/
def route1159 : Chain :=
  ⟨⟨1933694290, 9663676416⟩, 30, [], 30⟩

theorem line1159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1933694290 9663676416 :=
  path (face J) hinv route1159 (by decide +kernel)

/-- n = 1678623 (mod 8388608): B = 1933773778 (mod 9663676416), clock 30, endpoint 77525732 + 387420489 z. -/
def route1160 : Chain :=
  ⟨⟨1933773778, 9663676416⟩, 30, [], 30⟩

theorem line1160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1933773778 9663676416 :=
  path (face J) hinv route1160 (by decide +kernel)

/-- n = 1678655 (mod 8388608): B = 1933810642 (mod 9663676416), clock 30, endpoint 232581629 + 1162261467 z. -/
def route1161 : Chain :=
  ⟨⟨1933810642, 9663676416⟩, 30, [], 30⟩

theorem line1161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1933810642 9663676416 :=
  path (face J) hinv route1161 (by decide +kernel)

/-- n = 1678672 (mod 8388608): B = 1933830226 (mod 9663676416), clock 30, endpoint 232583987 + 1162261467 z. -/
def route1162 : Chain :=
  ⟨⟨1933830226, 9663676416⟩, 30, [], 30⟩

theorem line1162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1933830226 9663676416 :=
  path (face J) hinv route1162 (by decide +kernel)

/-- n = 1678699 (mod 8388608): B = 1933861330 (mod 9663676416), clock 30, endpoint 77529242 + 387420489 z. -/
def route1163 : Chain :=
  ⟨⟨1933861330, 9663676416⟩, 30, [], 30⟩

theorem line1163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1933861330 9663676416 :=
  path (face J) hinv route1163 (by decide +kernel)

/-- n = 1679209 (mod 8388608): B = 1934448850 (mod 9663676416), clock 30, endpoint 232658387 + 1162261467 z. -/
def route1164 : Chain :=
  ⟨⟨1934448850, 9663676416⟩, 30, [], 30⟩

theorem line1164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1934448850 9663676416 :=
  path (face J) hinv route1164 (by decide +kernel)

/-- n = 1679415 (mod 8388608): B = 1934686162 (mod 9663676416), clock 30, endpoint 232686929 + 1162261467 z. -/
def route1165 : Chain :=
  ⟨⟨1934686162, 9663676416⟩, 30, [], 30⟩

theorem line1165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1934686162 9663676416 :=
  path (face J) hinv route1165 (by decide +kernel)

/-- n = 1679615 (mod 8388608): B = 1934916562 (mod 9663676416), clock 30, endpoint 232714640 + 1162261467 z. -/
def route1166 : Chain :=
  ⟨⟨1934916562, 9663676416⟩, 30, [], 30⟩

theorem line1166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1934916562 9663676416 :=
  path (face J) hinv route1166 (by decide +kernel)

/-- n = 1679729 (mod 8388608): B = 1935047890 (mod 9663676416), clock 30, endpoint 232730435 + 1162261467 z. -/
def route1167 : Chain :=
  ⟨⟨1935047890, 9663676416⟩, 30, [], 30⟩

theorem line1167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1935047890 9663676416 :=
  path (face J) hinv route1167 (by decide +kernel)

/-- n = 1679748 (mod 8388608): B = 1935069778 (mod 9663676416), clock 30, endpoint 698199203 + 3486784401 z. -/
def route1168 : Chain :=
  ⟨⟨1935069778, 9663676416⟩, 30, [], 30⟩

theorem line1168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1935069778 9663676416 :=
  path (face J) hinv route1168 (by decide +kernel)

/-- n = 1679790 (mod 8388608): B = 1935118162 (mod 9663676416), clock 30, endpoint 232738886 + 1162261467 z. -/
def route1169 : Chain :=
  ⟨⟨1935118162, 9663676416⟩, 30, [], 30⟩

theorem line1169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1935118162 9663676416 :=
  path (face J) hinv route1169 (by decide +kernel)

/-- n = 1680056 (mod 8388608): B = 1935424594 (mod 9663676416), clock 30, endpoint 232775741 + 1162261467 z. -/
def route1170 : Chain :=
  ⟨⟨1935424594, 9663676416⟩, 30, [], 30⟩

theorem line1170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1935424594 9663676416 :=
  path (face J) hinv route1170 (by decide +kernel)

/-- n = 1680295 (mod 8388608): B = 1935699922 (mod 9663676416), clock 30, endpoint 77602952 + 387420489 z. -/
def route1171 : Chain :=
  ⟨⟨1935699922, 9663676416⟩, 30, [], 30⟩

theorem line1171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1935699922 9663676416 :=
  path (face J) hinv route1171 (by decide +kernel)

/-- n = 1680436 (mod 8388608): B = 1935862354 (mod 9663676416), clock 30, endpoint 232828391 + 1162261467 z. -/
def route1172 : Chain :=
  ⟨⟨1935862354, 9663676416⟩, 30, [], 30⟩

theorem line1172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1935862354 9663676416 :=
  path (face J) hinv route1172 (by decide +kernel)

/-- n = 1680550 (mod 8388608): B = 1935993682 (mod 9663676416), clock 30, endpoint 232844186 + 1162261467 z. -/
def route1173 : Chain :=
  ⟨⟨1935993682, 9663676416⟩, 30, [], 30⟩

theorem line1173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1935993682 9663676416 :=
  path (face J) hinv route1173 (by decide +kernel)

/-- n = 1680599 (mod 8388608): B = 1936050130 (mod 9663676416), clock 30, endpoint 77616992 + 387420489 z. -/
def route1174 : Chain :=
  ⟨⟨1936050130, 9663676416⟩, 30, [], 30⟩

theorem line1174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1936050130 9663676416 :=
  path (face J) hinv route1174 (by decide +kernel)

/-- n = 1680743 (mod 8388608): B = 1936216018 (mod 9663676416), clock 30, endpoint 77623643 + 387420489 z. -/
def route1175 : Chain :=
  ⟨⟨1936216018, 9663676416⟩, 30, [], 30⟩

theorem line1175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1936216018 9663676416 :=
  path (face J) hinv route1175 (by decide +kernel)

/-- n = 1681055 (mod 8388608): B = 1936575442 (mod 9663676416), clock 30, endpoint 77638052 + 387420489 z. -/
def route1176 : Chain :=
  ⟨⟨1936575442, 9663676416⟩, 30, [], 30⟩

theorem line1176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1936575442 9663676416 :=
  path (face J) hinv route1176 (by decide +kernel)

/-- n = 1681074 (mod 8388608): B = 1936597330 (mod 9663676416), clock 30, endpoint 698750360 + 3486784401 z. -/
def route1177 : Chain :=
  ⟨⟨1936597330, 9663676416⟩, 30, [], 30⟩

theorem line1177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1936597330 9663676416 :=
  path (face J) hinv route1177 (by decide +kernel)

/-- n = 1681359 (mod 8388608): B = 1936925650 (mod 9663676416), clock 30, endpoint 77652092 + 387420489 z. -/
def route1178 : Chain :=
  ⟨⟨1936925650, 9663676416⟩, 30, [], 30⟩

theorem line1178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1936925650 9663676416 :=
  path (face J) hinv route1178 (by decide +kernel)

/-- n = 1681429 (mod 8388608): B = 1937006290 (mod 9663676416), clock 30, endpoint 25885109 + 129140163 z. -/
def route1179 : Chain :=
  ⟨⟨1937006290, 9663676416⟩, 30, [], 30⟩

theorem line1179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1937006290 9663676416 :=
  path (face J) hinv route1179 (by decide +kernel)

/-- n = 1681496 (mod 8388608): B = 1937083474 (mod 9663676416), clock 30, endpoint 77658419 + 387420489 z. -/
def route1180 : Chain :=
  ⟨⟨1937083474, 9663676416⟩, 30, [], 30⟩

theorem line1180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1937083474 9663676416 :=
  path (face J) hinv route1180 (by decide +kernel)

/-- n = 1681657 (mod 8388608): B = 1937268946 (mod 9663676416), clock 30, endpoint 25888619 + 129140163 z. -/
def route1181 : Chain :=
  ⟨⟨1937268946, 9663676416⟩, 30, [], 30⟩

theorem line1181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1937268946 9663676416 :=
  path (face J) hinv route1181 (by decide +kernel)

/-- n = 1681694 (mod 8388608): B = 1937311570 (mod 9663676416), clock 30, endpoint 699008069 + 3486784401 z. -/
def route1182 : Chain :=
  ⟨⟨1937311570, 9663676416⟩, 30, [], 30⟩

theorem line1182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1937311570 9663676416 :=
  path (face J) hinv route1182 (by decide +kernel)

/-- n = 1682174 (mod 8388608): B = 1937864530 (mod 9663676416), clock 30, endpoint 233069195 + 1162261467 z. -/
def route1183 : Chain :=
  ⟨⟨1937864530, 9663676416⟩, 30, [], 30⟩

theorem line1183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1937864530 9663676416 :=
  path (face J) hinv route1183 (by decide +kernel)

/-- n = 1682351 (mod 8388608): B = 1938068434 (mod 9663676416), clock 30, endpoint 233093720 + 1162261467 z. -/
def route1184 : Chain :=
  ⟨⟨1938068434, 9663676416⟩, 30, [], 30⟩

theorem line1184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1938068434 9663676416 :=
  path (face J) hinv route1184 (by decide +kernel)

/-- n = 1682661 (mod 8388608): B = 1938425554 (mod 9663676416), clock 30, endpoint 8634692 + 43046721 z. -/
def route1185 : Chain :=
  ⟨⟨1938425554, 9663676416⟩, 30, [], 30⟩

theorem line1185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1938425554 9663676416 :=
  path (face J) hinv route1185 (by decide +kernel)

/-- n = 1682883 (mod 8388608): B = 1938681298 (mod 9663676416), clock 30, endpoint 233167430 + 1162261467 z. -/
def route1186 : Chain :=
  ⟨⟨1938681298, 9663676416⟩, 30, [], 30⟩

theorem line1186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1938681298 9663676416 :=
  path (face J) hinv route1186 (by decide +kernel)

/-- n = 1683543 (mod 8388608): B = 1939441618 (mod 9663676416), clock 30, endpoint 25917653 + 129140163 z. -/
def route1187 : Chain :=
  ⟨⟨1939441618, 9663676416⟩, 30, [], 30⟩

theorem line1187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1939441618 9663676416 :=
  path (face J) hinv route1187 (by decide +kernel)

/-- n = 1683695 (mod 8388608): B = 1939616722 (mod 9663676416), clock 30, endpoint 25919993 + 129140163 z. -/
def route1188 : Chain :=
  ⟨⟨1939616722, 9663676416⟩, 30, [], 30⟩

theorem line1188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1939616722 9663676416 :=
  path (face J) hinv route1188 (by decide +kernel)

/-- n = 1683848 (mod 8388608): B = 1939792978 (mod 9663676416), clock 30, endpoint 233301131 + 1162261467 z. -/
def route1189 : Chain :=
  ⟨⟨1939792978, 9663676416⟩, 30, [], 30⟩

theorem line1189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1939792978 9663676416 :=
  path (face J) hinv route1189 (by decide +kernel)

/-- n = 1683909 (mod 8388608): B = 1939863250 (mod 9663676416), clock 30, endpoint 233309585 + 1162261467 z. -/
def route1190 : Chain :=
  ⟨⟨1939863250, 9663676416⟩, 30, [], 30⟩

theorem line1190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1939863250 9663676416 :=
  path (face J) hinv route1190 (by decide +kernel)

/-- n = 1684023 (mod 8388608): B = 1939994578 (mod 9663676416), clock 30, endpoint 233325380 + 1162261467 z. -/
def route1191 : Chain :=
  ⟨⟨1939994578, 9663676416⟩, 30, [], 30⟩

theorem line1191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1939994578 9663676416 :=
  path (face J) hinv route1191 (by decide +kernel)

/-- n = 1684315 (mod 8388608): B = 1940330962 (mod 9663676416), clock 30, endpoint 77788613 + 387420489 z. -/
def route1192 : Chain :=
  ⟨⟨1940330962, 9663676416⟩, 30, [], 30⟩

theorem line1192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1940330962 9663676416 :=
  path (face J) hinv route1192 (by decide +kernel)

/-- n = 1684934 (mod 8388608): B = 1941044050 (mod 9663676416), clock 30, endpoint 8646356 + 43046721 z. -/
def route1193 : Chain :=
  ⟨⟨1941044050, 9663676416⟩, 30, [], 30⟩

theorem line1193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1941044050 9663676416 :=
  path (face J) hinv route1193 (by decide +kernel)

/-- n = 1685519 (mod 8388608): B = 1941717970 (mod 9663676416), clock 30, endpoint 25948073 + 129140163 z. -/
def route1194 : Chain :=
  ⟨⟨1941717970, 9663676416⟩, 30, [], 30⟩

theorem line1194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1941717970 9663676416 :=
  path (face J) hinv route1194 (by decide +kernel)

/-- n = 1685650 (mod 8388608): B = 1941868882 (mod 9663676416), clock 30, endpoint 233550803 + 1162261467 z. -/
def route1195 : Chain :=
  ⟨⟨1941868882, 9663676416⟩, 30, [], 30⟩

theorem line1195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1941868882 9663676416 :=
  path (face J) hinv route1195 (by decide +kernel)

/-- n = 1685737 (mod 8388608): B = 1941969106 (mod 9663676416), clock 30, endpoint 77854286 + 387420489 z. -/
def route1196 : Chain :=
  ⟨⟨1941969106, 9663676416⟩, 30, [], 30⟩

theorem line1196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1941969106 9663676416 :=
  path (face J) hinv route1196 (by decide +kernel)

/-- n = 1686355 (mod 8388608): B = 1942681042 (mod 9663676416), clock 30, endpoint 25960943 + 129140163 z. -/
def route1197 : Chain :=
  ⟨⟨1942681042, 9663676416⟩, 30, [], 30⟩

theorem line1197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1942681042 9663676416 :=
  path (face J) hinv route1197 (by decide +kernel)

/-- n = 1686840 (mod 8388608): B = 1943239762 (mod 9663676416), clock 30, endpoint 233715680 + 1162261467 z. -/
def route1198 : Chain :=
  ⟨⟨1943239762, 9663676416⟩, 30, [], 30⟩

theorem line1198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1943239762 9663676416 :=
  path (face J) hinv route1198 (by decide +kernel)

/-- n = 1686930 (mod 8388608): B = 1943343442 (mod 9663676416), clock 30, endpoint 77909384 + 387420489 z. -/
def route1199 : Chain :=
  ⟨⟨1943343442, 9663676416⟩, 30, [], 30⟩

theorem line1199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1943343442 9663676416 :=
  path (face J) hinv route1199 (by decide +kernel)

/-- n = 1687182 (mod 8388608): B = 1943633746 (mod 9663676416), clock 30, endpoint 233763065 + 1162261467 z. -/
def route1200 : Chain :=
  ⟨⟨1943633746, 9663676416⟩, 30, [], 30⟩

theorem line1200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1943633746 9663676416 :=
  path (face J) hinv route1200 (by decide +kernel)

/-- n = 1687204 (mod 8388608): B = 1943659090 (mod 9663676416), clock 30, endpoint 77922038 + 387420489 z. -/
def route1201 : Chain :=
  ⟨⟨1943659090, 9663676416⟩, 30, [], 30⟩

theorem line1201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1943659090 9663676416 :=
  path (face J) hinv route1201 (by decide +kernel)

/-- n = 1687350 (mod 8388608): B = 1943827282 (mod 9663676416), clock 30, endpoint 233786342 + 1162261467 z. -/
def route1202 : Chain :=
  ⟨⟨1943827282, 9663676416⟩, 30, [], 30⟩

theorem line1202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1943827282 9663676416 :=
  path (face J) hinv route1202 (by decide +kernel)

/-- n = 1687432 (mod 8388608): B = 1943921746 (mod 9663676416), clock 30, endpoint 77932568 + 387420489 z. -/
def route1203 : Chain :=
  ⟨⟨1943921746, 9663676416⟩, 30, [], 30⟩

theorem line1203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1943921746 9663676416 :=
  path (face J) hinv route1203 (by decide +kernel)

/-- n = 1687550 (mod 8388608): B = 1944057682 (mod 9663676416), clock 30, endpoint 233814053 + 1162261467 z. -/
def route1204 : Chain :=
  ⟨⟨1944057682, 9663676416⟩, 30, [], 30⟩

theorem line1204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1944057682 9663676416 :=
  path (face J) hinv route1204 (by decide +kernel)

/-- n = 1687552 (mod 8388608): B = 1944059986 (mod 9663676416), clock 30, endpoint 233814329 + 1162261467 z. -/
def route1205 : Chain :=
  ⟨⟨1944059986, 9663676416⟩, 30, [], 30⟩

theorem line1205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1944059986 9663676416 :=
  path (face J) hinv route1205 (by decide +kernel)

/-- n = 1687670 (mod 8388608): B = 1944195922 (mod 9663676416), clock 30, endpoint 8660396 + 43046721 z. -/
def route1206 : Chain :=
  ⟨⟨1944195922, 9663676416⟩, 30, [], 30⟩

theorem line1206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1944195922 9663676416 :=
  path (face J) hinv route1206 (by decide +kernel)

/-- n = 1687690 (mod 8388608): B = 1944218962 (mod 9663676416), clock 30, endpoint 77944484 + 387420489 z. -/
def route1207 : Chain :=
  ⟨⟨1944218962, 9663676416⟩, 30, [], 30⟩

theorem line1207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1944218962 9663676416 :=
  path (face J) hinv route1207 (by decide +kernel)

/-- n = 1687827 (mod 8388608): B = 1944376786 (mod 9663676416), clock 30, endpoint 25983605 + 129140163 z. -/
def route1208 : Chain :=
  ⟨⟨1944376786, 9663676416⟩, 30, [], 30⟩

theorem line1208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1944376786 9663676416 :=
  path (face J) hinv route1208 (by decide +kernel)

/-- n = 1688014 (mod 8388608): B = 1944592210 (mod 9663676416), clock 30, endpoint 2104905062 + 10460353203 z. -/
def route1209 : Chain :=
  ⟨⟨1944592210, 9663676416⟩, 30, [], 30⟩

theorem line1209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1944592210 9663676416 :=
  path (face J) hinv route1209 (by decide +kernel)

/-- n = 1688191 (mod 8388608): B = 1944796114 (mod 9663676416), clock 30, endpoint 77967623 + 387420489 z. -/
def route1210 : Chain :=
  ⟨⟨1944796114, 9663676416⟩, 30, [], 30⟩

theorem line1210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1944796114 9663676416 :=
  path (face J) hinv route1210 (by decide +kernel)

/-- n = 1688214 (mod 8388608): B = 1944822610 (mod 9663676416), clock 30, endpoint 233906051 + 1162261467 z. -/
def route1211 : Chain :=
  ⟨⟨1944822610, 9663676416⟩, 30, [], 30⟩

theorem line1211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1944822610 9663676416 :=
  path (face J) hinv route1211 (by decide +kernel)

/-- n = 1688561 (mod 8388608): B = 1945222354 (mod 9663676416), clock 30, endpoint 233954129 + 1162261467 z. -/
def route1212 : Chain :=
  ⟨⟨1945222354, 9663676416⟩, 30, [], 30⟩

theorem line1212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1945222354 9663676416 :=
  path (face J) hinv route1212 (by decide +kernel)

/-- n = 1688599 (mod 8388608): B = 1945266130 (mod 9663676416), clock 30, endpoint 233959394 + 1162261467 z. -/
def route1213 : Chain :=
  ⟨⟨1945266130, 9663676416⟩, 30, [], 30⟩

theorem line1213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1945266130 9663676416 :=
  path (face J) hinv route1213 (by decide +kernel)

/-- n = 1689506 (mod 8388608): B = 1946310994 (mod 9663676416), clock 30, endpoint 234085061 + 1162261467 z. -/
def route1214 : Chain :=
  ⟨⟨1946310994, 9663676416⟩, 30, [], 30⟩

theorem line1214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1946310994 9663676416 :=
  path (face J) hinv route1214 (by decide +kernel)

/-- n = 1690110 (mod 8388608): B = 1947006802 (mod 9663676416), clock 30, endpoint 26018750 + 129140163 z. -/
def route1215 : Chain :=
  ⟨⟨1947006802, 9663676416⟩, 30, [], 30⟩

theorem line1215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1947006802 9663676416 :=
  path (face J) hinv route1215 (by decide +kernel)

/-- n = 1690232 (mod 8388608): B = 1947147346 (mod 9663676416), clock 30, endpoint 702556949 + 3486784401 z. -/
def route1216 : Chain :=
  ⟨⟨1947147346, 9663676416⟩, 30, [], 30⟩

theorem line1216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1947147346 9663676416 :=
  path (face J) hinv route1216 (by decide +kernel)

/-- n = 1691370 (mod 8388608): B = 1948458322 (mod 9663676416), clock 30, endpoint 234343322 + 1162261467 z. -/
def route1217 : Chain :=
  ⟨⟨1948458322, 9663676416⟩, 30, [], 30⟩

theorem line1217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1948458322 9663676416 :=
  path (face J) hinv route1217 (by decide +kernel)

/-- n = 1691576 (mod 8388608): B = 1948695634 (mod 9663676416), clock 30, endpoint 234371864 + 1162261467 z. -/
def route1218 : Chain :=
  ⟨⟨1948695634, 9663676416⟩, 30, [], 30⟩

theorem line1218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1948695634 9663676416 :=
  path (face J) hinv route1218 (by decide +kernel)

/-- n = 1691781 (mod 8388608): B = 1948931794 (mod 9663676416), clock 30, endpoint 234400268 + 1162261467 z. -/
def route1219 : Chain :=
  ⟨⟨1948931794, 9663676416⟩, 30, [], 30⟩

theorem line1219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1948931794 9663676416 :=
  path (face J) hinv route1219 (by decide +kernel)

/-- n = 1692015 (mod 8388608): B = 1949201362 (mod 9663676416), clock 30, endpoint 78144230 + 387420489 z. -/
def route1220 : Chain :=
  ⟨⟨1949201362, 9663676416⟩, 30, [], 30⟩

theorem line1220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1949201362 9663676416 :=
  path (face J) hinv route1220 (by decide +kernel)

/-- n = 1692052 (mod 8388608): B = 1949243986 (mod 9663676416), clock 30, endpoint 703313444 + 3486784401 z. -/
def route1221 : Chain :=
  ⟨⟨1949243986, 9663676416⟩, 30, [], 30⟩

theorem line1221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1949243986 9663676416 :=
  path (face J) hinv route1221 (by decide +kernel)

/-- n = 1693383 (mod 8388608): B = 1950777298 (mod 9663676416), clock 30, endpoint 78207410 + 387420489 z. -/
def route1222 : Chain :=
  ⟨⟨1950777298, 9663676416⟩, 30, [], 30⟩

theorem line1222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1950777298 9663676416 :=
  path (face J) hinv route1222 (by decide +kernel)

/-- n = 1693486 (mod 8388608): B = 1950895954 (mod 9663676416), clock 30, endpoint 703909496 + 3486784401 z. -/
def route1223 : Chain :=
  ⟨⟨1950895954, 9663676416⟩, 30, [], 30⟩

theorem line1223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1950895954 9663676416 :=
  path (face J) hinv route1223 (by decide +kernel)

/-- n = 1693667 (mod 8388608): B = 1951104466 (mod 9663676416), clock 30, endpoint 2897057 + 14348907 z. -/
def route1224 : Chain :=
  ⟨⟨1951104466, 9663676416⟩, 30, [], 30⟩

theorem line1224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1951104466 9663676416 :=
  path (face J) hinv route1224 (by decide +kernel)

/-- n = 1693758 (mod 8388608): B = 1951209298 (mod 9663676416), clock 30, endpoint 26074910 + 129140163 z. -/
def route1225 : Chain :=
  ⟨⟨1951209298, 9663676416⟩, 30, [], 30⟩

theorem line1225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1951209298 9663676416 :=
  path (face J) hinv route1225 (by decide +kernel)

/-- n = 1693891 (mod 8388608): B = 1951362514 (mod 9663676416), clock 30, endpoint 78230873 + 387420489 z. -/
def route1226 : Chain :=
  ⟨⟨1951362514, 9663676416⟩, 30, [], 30⟩

theorem line1226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1951362514 9663676416 :=
  path (face J) hinv route1226 (by decide +kernel)

/-- n = 1694041 (mod 8388608): B = 1951535314 (mod 9663676416), clock 30, endpoint 2112420566 + 10460353203 z. -/
def route1227 : Chain :=
  ⟨⟨1951535314, 9663676416⟩, 30, [], 30⟩

theorem line1227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1951535314 9663676416 :=
  path (face J) hinv route1227 (by decide +kernel)

/-- n = 1694351 (mod 8388608): B = 1951892434 (mod 9663676416), clock 30, endpoint 2898227 + 14348907 z. -/
def route1228 : Chain :=
  ⟨⟨1951892434, 9663676416⟩, 30, [], 30⟩

theorem line1228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1951892434 9663676416 :=
  path (face J) hinv route1228 (by decide +kernel)

/-- n = 1694751 (mod 8388608): B = 1952353234 (mod 9663676416), clock 30, endpoint 78270590 + 387420489 z. -/
def route1229 : Chain :=
  ⟨⟨1952353234, 9663676416⟩, 30, [], 30⟩

theorem line1229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1952353234 9663676416 :=
  path (face J) hinv route1229 (by decide +kernel)

/-- n = 1694974 (mod 8388608): B = 1952610130 (mod 9663676416), clock 30, endpoint 26093630 + 129140163 z. -/
def route1230 : Chain :=
  ⟨⟨1952610130, 9663676416⟩, 30, [], 30⟩

theorem line1230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1952610130 9663676416 :=
  path (face J) hinv route1230 (by decide +kernel)

/-- n = 1694981 (mod 8388608): B = 1952618194 (mod 9663676416), clock 30, endpoint 26093738 + 129140163 z. -/
def route1231 : Chain :=
  ⟨⟨1952618194, 9663676416⟩, 30, [], 30⟩

theorem line1231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1952618194 9663676416 :=
  path (face J) hinv route1231 (by decide +kernel)

/-- n = 1695558 (mod 8388608): B = 1953282898 (mod 9663676416), clock 30, endpoint 26102621 + 129140163 z. -/
def route1232 : Chain :=
  ⟨⟨1953282898, 9663676416⟩, 30, [], 30⟩

theorem line1232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1953282898 9663676416 :=
  path (face J) hinv route1232 (by decide +kernel)

/-- n = 1695779 (mod 8388608): B = 1953537490 (mod 9663676416), clock 30, endpoint 26106023 + 129140163 z. -/
def route1233 : Chain :=
  ⟨⟨1953537490, 9663676416⟩, 30, [], 30⟩

theorem line1233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1953537490 9663676416 :=
  path (face J) hinv route1233 (by decide +kernel)

/-- n = 1695859 (mod 8388608): B = 1953629650 (mod 9663676416), clock 30, endpoint 704895851 + 3486784401 z. -/
def route1234 : Chain :=
  ⟨⟨1953629650, 9663676416⟩, 30, [], 30⟩

theorem line1234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1953629650 9663676416 :=
  path (face J) hinv route1234 (by decide +kernel)

/-- n = 1695891 (mod 8388608): B = 1953666514 (mod 9663676416), clock 30, endpoint 78323240 + 387420489 z. -/
def route1235 : Chain :=
  ⟨⟨1953666514, 9663676416⟩, 30, [], 30⟩

theorem line1235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1953666514 9663676416 :=
  path (face J) hinv route1235 (by decide +kernel)

/-- n = 1696002 (mod 8388608): B = 1953794386 (mod 9663676416), clock 30, endpoint 234985097 + 1162261467 z. -/
def route1236 : Chain :=
  ⟨⟨1953794386, 9663676416⟩, 30, [], 30⟩

theorem line1236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1953794386 9663676416 :=
  path (face J) hinv route1236 (by decide +kernel)

/-- n = 1696078 (mod 8388608): B = 1953881938 (mod 9663676416), clock 30, endpoint 234995627 + 1162261467 z. -/
def route1237 : Chain :=
  ⟨⟨1953881938, 9663676416⟩, 30, [], 30⟩

theorem line1237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1953881938 9663676416 :=
  path (face J) hinv route1237 (by decide +kernel)

/-- n = 1696306 (mod 8388608): B = 1954144594 (mod 9663676416), clock 30, endpoint 235027217 + 1162261467 z. -/
def route1238 : Chain :=
  ⟨⟨1954144594, 9663676416⟩, 30, [], 30⟩

theorem line1238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1954144594 9663676416 :=
  path (face J) hinv route1238 (by decide +kernel)

/-- n = 1696606 (mod 8388608): B = 1954490194 (mod 9663676416), clock 30, endpoint 705206351 + 3486784401 z. -/
def route1239 : Chain :=
  ⟨⟨1954490194, 9663676416⟩, 30, [], 30⟩

theorem line1239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1954490194 9663676416 :=
  path (face J) hinv route1239 (by decide +kernel)

/-- n = 1696663 (mod 8388608): B = 1954555858 (mod 9663676416), clock 30, endpoint 235076681 + 1162261467 z. -/
def route1240 : Chain :=
  ⟨⟨1954555858, 9663676416⟩, 30, [], 30⟩

theorem line1240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1954555858 9663676416 :=
  path (face J) hinv route1240 (by decide +kernel)

/-- n = 1696669 (mod 8388608): B = 1954562770 (mod 9663676416), clock 30, endpoint 8706575 + 43046721 z. -/
def route1241 : Chain :=
  ⟨⟨1954562770, 9663676416⟩, 30, [], 30⟩

theorem line1241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1954562770 9663676416 :=
  path (face J) hinv route1241 (by decide +kernel)

/-- n = 1696766 (mod 8388608): B = 1954674514 (mod 9663676416), clock 30, endpoint 705272852 + 3486784401 z. -/
def route1242 : Chain :=
  ⟨⟨1954674514, 9663676416⟩, 30, [], 30⟩

theorem line1242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1954674514 9663676416 :=
  path (face J) hinv route1242 (by decide +kernel)

/-- n = 1696803 (mod 8388608): B = 1954717138 (mod 9663676416), clock 30, endpoint 78365360 + 387420489 z. -/
def route1243 : Chain :=
  ⟨⟨1954717138, 9663676416⟩, 30, [], 30⟩

theorem line1243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1954717138 9663676416 :=
  path (face J) hinv route1243 (by decide +kernel)

/-- n = 1696815 (mod 8388608): B = 1954730962 (mod 9663676416), clock 30, endpoint 235097741 + 1162261467 z. -/
def route1244 : Chain :=
  ⟨⟨1954730962, 9663676416⟩, 30, [], 30⟩

theorem line1244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1954730962 9663676416 :=
  path (face J) hinv route1244 (by decide +kernel)

/-- n = 1696902 (mod 8388608): B = 1954831186 (mod 9663676416), clock 30, endpoint 78369932 + 387420489 z. -/
def route1245 : Chain :=
  ⟨⟨1954831186, 9663676416⟩, 30, [], 30⟩

theorem line1245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1954831186 9663676416 :=
  path (face J) hinv route1245 (by decide +kernel)

/-- n = 1697157 (mod 8388608): B = 1955124946 (mod 9663676416), clock 30, endpoint 235145126 + 1162261467 z. -/
def route1246 : Chain :=
  ⟨⟨1955124946, 9663676416⟩, 30, [], 30⟩

theorem line1246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1955124946 9663676416 :=
  path (face J) hinv route1246 (by decide +kernel)

/-- n = 1697706 (mod 8388608): B = 1955757394 (mod 9663676416), clock 30, endpoint 705663569 + 3486784401 z. -/
def route1247 : Chain :=
  ⟨⟨1955757394, 9663676416⟩, 30, [], 30⟩

theorem line1247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1955757394 9663676416 :=
  path (face J) hinv route1247 (by decide +kernel)

/-- n = 1697778 (mod 8388608): B = 1955840338 (mod 9663676416), clock 30, endpoint 235231166 + 1162261467 z. -/
def route1248 : Chain :=
  ⟨⟨1955840338, 9663676416⟩, 30, [], 30⟩

theorem line1248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1955840338 9663676416 :=
  path (face J) hinv route1248 (by decide +kernel)

/-- n = 1697784 (mod 8388608): B = 1955847250 (mod 9663676416), clock 30, endpoint 78410666 + 387420489 z. -/
def route1249 : Chain :=
  ⟨⟨1955847250, 9663676416⟩, 30, [], 30⟩

theorem line1249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1955847250 9663676416 :=
  path (face J) hinv route1249 (by decide +kernel)

/-- n = 1697930 (mod 8388608): B = 1956015442 (mod 9663676416), clock 30, endpoint 235252226 + 1162261467 z. -/
def route1250 : Chain :=
  ⟨⟨1956015442, 9663676416⟩, 30, [], 30⟩

theorem line1250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1956015442 9663676416 :=
  path (face J) hinv route1250 (by decide +kernel)

/-- n = 1698287 (mod 8388608): B = 1956426706 (mod 9663676416), clock 30, endpoint 26144633 + 129140163 z. -/
def route1251 : Chain :=
  ⟨⟨1956426706, 9663676416⟩, 30, [], 30⟩

theorem line1251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1956426706 9663676416 :=
  path (face J) hinv route1251 (by decide +kernel)

/-- n = 1699199 (mod 8388608): B = 1957477330 (mod 9663676416), clock 30, endpoint 26158673 + 129140163 z. -/
def route1252 : Chain :=
  ⟨⟨1957477330, 9663676416⟩, 30, [], 30⟩

theorem line1252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1957477330 9663676416 :=
  path (face J) hinv route1252 (by decide +kernel)

/-- n = 1699278 (mod 8388608): B = 1957568338 (mod 9663676416), clock 30, endpoint 2118950948 + 10460353203 z. -/
def route1253 : Chain :=
  ⟨⟨1957568338, 9663676416⟩, 30, [], 30⟩

theorem line1253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1957568338 9663676416 :=
  path (face J) hinv route1253 (by decide +kernel)

/-- n = 1699311 (mod 8388608): B = 1957606354 (mod 9663676416), clock 30, endpoint 78481190 + 387420489 z. -/
def route1254 : Chain :=
  ⟨⟨1957606354, 9663676416⟩, 30, [], 30⟩

theorem line1254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1957606354 9663676416 :=
  path (face J) hinv route1254 (by decide +kernel)

/-- n = 1699555 (mod 8388608): B = 1957887442 (mod 9663676416), clock 30, endpoint 26164154 + 129140163 z. -/
def route1255 : Chain :=
  ⟨⟨1957887442, 9663676416⟩, 30, [], 30⟩

theorem line1255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1957887442 9663676416 :=
  path (face J) hinv route1255 (by decide +kernel)

/-- n = 1700570 (mod 8388608): B = 1959056722 (mod 9663676416), clock 30, endpoint 235618004 + 1162261467 z. -/
def route1256 : Chain :=
  ⟨⟨1959056722, 9663676416⟩, 30, [], 30⟩

theorem line1256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1959056722 9663676416 :=
  path (face J) hinv route1256 (by decide +kernel)

/-- n = 1700647 (mod 8388608): B = 1959145426 (mod 9663676416), clock 30, endpoint 2120658050 + 10460353203 z. -/
def route1257 : Chain :=
  ⟨⟨1959145426, 9663676416⟩, 30, [], 30⟩

theorem line1257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1959145426 9663676416 :=
  path (face J) hinv route1257 (by decide +kernel)

/-- n = 1701123 (mod 8388608): B = 1959693778 (mod 9663676416), clock 30, endpoint 26188292 + 129140163 z. -/
def route1258 : Chain :=
  ⟨⟨1959693778, 9663676416⟩, 30, [], 30⟩

theorem line1258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1959693778 9663676416 :=
  path (face J) hinv route1258 (by decide +kernel)

/-- n = 1701439 (mod 8388608): B = 1960057810 (mod 9663676416), clock 30, endpoint 235738406 + 1162261467 z. -/
def route1259 : Chain :=
  ⟨⟨1960057810, 9663676416⟩, 30, [], 30⟩

theorem line1259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1960057810 9663676416 :=
  path (face J) hinv route1259 (by decide +kernel)

/-- n = 1701503 (mod 8388608): B = 1960131538 (mod 9663676416), clock 30, endpoint 26194142 + 129140163 z. -/
def route1260 : Chain :=
  ⟨⟨1960131538, 9663676416⟩, 30, [], 30⟩

theorem line1260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1960131538 9663676416 :=
  path (face J) hinv route1260 (by decide +kernel)

/-- n = 1701941 (mod 8388608): B = 1960636114 (mod 9663676416), clock 30, endpoint 8733629 + 43046721 z. -/
def route1261 : Chain :=
  ⟨⟨1960636114, 9663676416⟩, 30, [], 30⟩

theorem line1261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1960636114 9663676416 :=
  path (face J) hinv route1261 (by decide +kernel)

/-- n = 1701959 (mod 8388608): B = 1960656850 (mod 9663676416), clock 30, endpoint 26201162 + 129140163 z. -/
def route1262 : Chain :=
  ⟨⟨1960656850, 9663676416⟩, 30, [], 30⟩

theorem line1262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1960656850 9663676416 :=
  path (face J) hinv route1262 (by decide +kernel)

/-- n = 1702135 (mod 8388608): B = 1960859602 (mod 9663676416), clock 30, endpoint 235834841 + 1162261467 z. -/
def route1263 : Chain :=
  ⟨⟨1960859602, 9663676416⟩, 30, [], 30⟩

theorem line1263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1960859602 9663676416 :=
  path (face J) hinv route1263 (by decide +kernel)

/-- n = 1702352 (mod 8388608): B = 1961109586 (mod 9663676416), clock 30, endpoint 78621635 + 387420489 z. -/
def route1264 : Chain :=
  ⟨⟨1961109586, 9663676416⟩, 30, [], 30⟩

theorem line1264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1961109586 9663676416 :=
  path (face J) hinv route1264 (by decide +kernel)

/-- n = 1702672 (mod 8388608): B = 1961478226 (mod 9663676416), clock 30, endpoint 235909241 + 1162261467 z. -/
def route1265 : Chain :=
  ⟨⟨1961478226, 9663676416⟩, 30, [], 30⟩

theorem line1265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1961478226 9663676416 :=
  path (face J) hinv route1265 (by decide +kernel)

/-- n = 1702704 (mod 8388608): B = 1961515090 (mod 9663676416), clock 30, endpoint 8737544 + 43046721 z. -/
def route1266 : Chain :=
  ⟨⟨1961515090, 9663676416⟩, 30, [], 30⟩

theorem line1266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1961515090 9663676416 :=
  path (face J) hinv route1266 (by decide +kernel)

/-- n = 1703294 (mod 8388608): B = 1962194770 (mod 9663676416), clock 30, endpoint 78665141 + 387420489 z. -/
def route1267 : Chain :=
  ⟨⟨1962194770, 9663676416⟩, 30, [], 30⟩

theorem line1267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1962194770 9663676416 :=
  path (face J) hinv route1267 (by decide +kernel)

/-- n = 1703303 (mod 8388608): B = 1962205138 (mod 9663676416), clock 30, endpoint 26221853 + 129140163 z. -/
def route1268 : Chain :=
  ⟨⟨1962205138, 9663676416⟩, 30, [], 30⟩

theorem line1268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1962205138 9663676416 :=
  path (face J) hinv route1268 (by decide +kernel)

/-- n = 1703378 (mod 8388608): B = 1962291538 (mod 9663676416), clock 30, endpoint 78669020 + 387420489 z. -/
def route1269 : Chain :=
  ⟨⟨1962291538, 9663676416⟩, 30, [], 30⟩

theorem line1269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1962291538 9663676416 :=
  path (face J) hinv route1269 (by decide +kernel)

/-- n = 1704051 (mod 8388608): B = 1963066834 (mod 9663676416), clock 30, endpoint 236100305 + 1162261467 z. -/
def route1270 : Chain :=
  ⟨⟨1963066834, 9663676416⟩, 30, [], 30⟩

theorem line1270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1963066834 9663676416 :=
  path (face J) hinv route1270 (by decide +kernel)

/-- n = 1704062 (mod 8388608): B = 1963079506 (mod 9663676416), clock 30, endpoint 78700610 + 387420489 z. -/
def route1271 : Chain :=
  ⟨⟨1963079506, 9663676416⟩, 30, [], 30⟩

theorem line1271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1963079506 9663676416 :=
  path (face J) hinv route1271 (by decide +kernel)

/-- n = 1704084 (mod 8388608): B = 1963104850 (mod 9663676416), clock 30, endpoint 236104877 + 1162261467 z. -/
def route1272 : Chain :=
  ⟨⟨1963104850, 9663676416⟩, 30, [], 30⟩

theorem line1272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1963104850 9663676416 :=
  path (face J) hinv route1272 (by decide +kernel)

/-- n = 1704365 (mod 8388608): B = 1963428562 (mod 9663676416), clock 30, endpoint 78714605 + 387420489 z. -/
def route1273 : Chain :=
  ⟨⟨1963428562, 9663676416⟩, 30, [], 30⟩

theorem line1273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1963428562 9663676416 :=
  path (face J) hinv route1273 (by decide +kernel)

/-- n = 1705379 (mod 8388608): B = 1964596690 (mod 9663676416), clock 30, endpoint 26253812 + 129140163 z. -/
def route1274 : Chain :=
  ⟨⟨1964596690, 9663676416⟩, 30, [], 30⟩

theorem line1274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1964596690 9663676416 :=
  path (face J) hinv route1274 (by decide +kernel)

/-- n = 1705464 (mod 8388608): B = 1964694610 (mod 9663676416), clock 30, endpoint 236296079 + 1162261467 z. -/
def route1275 : Chain :=
  ⟨⟨1964694610, 9663676416⟩, 30, [], 30⟩

theorem line1275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1964694610 9663676416 :=
  path (face J) hinv route1275 (by decide +kernel)

/-- n = 1706063 (mod 8388608): B = 1965384658 (mod 9663676416), clock 30, endpoint 26264342 + 129140163 z. -/
def route1276 : Chain :=
  ⟨⟨1965384658, 9663676416⟩, 30, [], 30⟩

theorem line1276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1965384658 9663676416 :=
  path (face J) hinv route1276 (by decide +kernel)

/-- n = 1706213 (mod 8388608): B = 1965557458 (mod 9663676416), clock 30, endpoint 78799952 + 387420489 z. -/
def route1277 : Chain :=
  ⟨⟨1965557458, 9663676416⟩, 30, [], 30⟩

theorem line1277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1965557458 9663676416 :=
  path (face J) hinv route1277 (by decide +kernel)

/-- n = 1706232 (mod 8388608): B = 1965579346 (mod 9663676416), clock 30, endpoint 236402489 + 1162261467 z. -/
def route1278 : Chain :=
  ⟨⟨1965579346, 9663676416⟩, 30, [], 30⟩

theorem line1278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1965579346 9663676416 :=
  path (face J) hinv route1278 (by decide +kernel)

/-- n = 1706506 (mod 8388608): B = 1965894994 (mod 9663676416), clock 30, endpoint 236440451 + 1162261467 z. -/
def route1279 : Chain :=
  ⟨⟨1965894994, 9663676416⟩, 30, [], 30⟩

theorem line1279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1965894994 9663676416 :=
  path (face J) hinv route1279 (by decide +kernel)

/-- n = 1706854 (mod 8388608): B = 1966295890 (mod 9663676416), clock 30, endpoint 26276519 + 129140163 z. -/
def route1280 : Chain :=
  ⟨⟨1966295890, 9663676416⟩, 30, [], 30⟩

theorem line1280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1966295890 9663676416 :=
  path (face J) hinv route1280 (by decide +kernel)

/-- n = 1706966 (mod 8388608): B = 1966424914 (mod 9663676416), clock 30, endpoint 6385612988 + 31381059609 z. -/
def route1281 : Chain :=
  ⟨⟨1966424914, 9663676416⟩, 30, [], 30⟩

theorem line1281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1966424914 9663676416 :=
  path (face J) hinv route1281 (by decide +kernel)

/-- n = 1706981 (mod 8388608): B = 1966442194 (mod 9663676416), clock 30, endpoint 709518791 + 3486784401 z. -/
def route1282 : Chain :=
  ⟨⟨1966442194, 9663676416⟩, 30, [], 30⟩

theorem line1282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1966442194 9663676416 :=
  path (face J) hinv route1282 (by decide +kernel)

/-- n = 1707175 (mod 8388608): B = 1966665682 (mod 9663676416), clock 30, endpoint 2128798280 + 10460353203 z. -/
def route1283 : Chain :=
  ⟨⟨1966665682, 9663676416⟩, 30, [], 30⟩

theorem line1283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1966665682 9663676416 :=
  path (face J) hinv route1283 (by decide +kernel)

/-- n = 1707202 (mod 8388608): B = 1966696786 (mod 9663676416), clock 30, endpoint 236536883 + 1162261467 z. -/
def route1284 : Chain :=
  ⟨⟨1966696786, 9663676416⟩, 30, [], 30⟩

theorem line1284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1966696786 9663676416 :=
  path (face J) hinv route1284 (by decide +kernel)

/-- n = 1707327 (mod 8388608): B = 1966840786 (mod 9663676416), clock 30, endpoint 2128987820 + 10460353203 z. -/
def route1285 : Chain :=
  ⟨⟨1966840786, 9663676416⟩, 30, [], 30⟩

theorem line1285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1966840786 9663676416 :=
  path (face J) hinv route1285 (by decide +kernel)

/-- n = 1707429 (mod 8388608): B = 1966958290 (mod 9663676416), clock 30, endpoint 709705010 + 3486784401 z. -/
def route1286 : Chain :=
  ⟨⟨1966958290, 9663676416⟩, 30, [], 30⟩

theorem line1286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1966958290 9663676416 :=
  path (face J) hinv route1286 (by decide +kernel)

/-- n = 1707446 (mod 8388608): B = 1966977874 (mod 9663676416), clock 30, endpoint 236570690 + 1162261467 z. -/
def route1287 : Chain :=
  ⟨⟨1966977874, 9663676416⟩, 30, [], 30⟩

theorem line1287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1966977874 9663676416 :=
  path (face J) hinv route1287 (by decide +kernel)

/-- n = 1707880 (mod 8388608): B = 1967477842 (mod 9663676416), clock 30, endpoint 26292314 + 129140163 z. -/
def route1288 : Chain :=
  ⟨⟨1967477842, 9663676416⟩, 30, [], 30⟩

theorem line1288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1967477842 9663676416 :=
  path (face J) hinv route1288 (by decide +kernel)

/-- n = 1707954 (mod 8388608): B = 1967563090 (mod 9663676416), clock 30, endpoint 709923224 + 3486784401 z. -/
def route1289 : Chain :=
  ⟨⟨1967563090, 9663676416⟩, 30, [], 30⟩

theorem line1289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1967563090 9663676416 :=
  path (face J) hinv route1289 (by decide +kernel)

/-- n = 1707960 (mod 8388608): B = 1967570002 (mod 9663676416), clock 30, endpoint 709925717 + 3486784401 z. -/
def route1290 : Chain :=
  ⟨⟨1967570002, 9663676416⟩, 30, [], 30⟩

theorem line1290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1967570002 9663676416 :=
  path (face J) hinv route1290 (by decide +kernel)

/-- n = 1708800 (mod 8388608): B = 1968537682 (mod 9663676416), clock 30, endpoint 710274869 + 3486784401 z. -/
def route1291 : Chain :=
  ⟨⟨1968537682, 9663676416⟩, 30, [], 30⟩

theorem line1291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1968537682 9663676416 :=
  path (face J) hinv route1291 (by decide +kernel)

/-- n = 1709607 (mod 8388608): B = 1969467346 (mod 9663676416), clock 30, endpoint 236870102 + 1162261467 z. -/
def route1292 : Chain :=
  ⟨⟨1969467346, 9663676416⟩, 30, [], 30⟩

theorem line1292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1969467346 9663676416 :=
  path (face J) hinv route1292 (by decide +kernel)

/-- n = 1709816 (mod 8388608): B = 1969708114 (mod 9663676416), clock 30, endpoint 710697179 + 3486784401 z. -/
def route1293 : Chain :=
  ⟨⟨1969708114, 9663676416⟩, 30, [], 30⟩

theorem line1293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1969708114 9663676416 :=
  path (face J) hinv route1293 (by decide +kernel)

/-- n = 1710149 (mod 8388608): B = 1970091730 (mod 9663676416), clock 30, endpoint 8775749 + 43046721 z. -/
def route1294 : Chain :=
  ⟨⟨1970091730, 9663676416⟩, 30, [], 30⟩

theorem line1294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1970091730 9663676416 :=
  path (face J) hinv route1294 (by decide +kernel)

/-- n = 1710215 (mod 8388608): B = 1970167762 (mod 9663676416), clock 30, endpoint 2132589080 + 10460353203 z. -/
def route1295 : Chain :=
  ⟨⟨1970167762, 9663676416⟩, 30, [], 30⟩

theorem line1295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1970167762 9663676416 :=
  path (face J) hinv route1295 (by decide +kernel)

/-- n = 1710388 (mod 8388608): B = 1970367058 (mod 9663676416), clock 30, endpoint 26330924 + 129140163 z. -/
def route1296 : Chain :=
  ⟨⟨1970367058, 9663676416⟩, 30, [], 30⟩

theorem line1296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1970367058 9663676416 :=
  path (face J) hinv route1296 (by decide +kernel)

/-- n = 1710417 (mod 8388608): B = 1970400466 (mod 9663676416), clock 30, endpoint 236982329 + 1162261467 z. -/
def route1297 : Chain :=
  ⟨⟨1970400466, 9663676416⟩, 30, [], 30⟩

theorem line1297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1970400466 9663676416 :=
  path (face J) hinv route1297 (by decide +kernel)

/-- n = 1711039 (mod 8388608): B = 1971117010 (mod 9663676416), clock 30, endpoint 79022837 + 387420489 z. -/
def route1298 : Chain :=
  ⟨⟨1971117010, 9663676416⟩, 30, [], 30⟩

theorem line1298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1971117010 9663676416 :=
  path (face J) hinv route1298 (by decide +kernel)

/-- n = 1711237 (mod 8388608): B = 1971345106 (mod 9663676416), clock 30, endpoint 79031981 + 387420489 z. -/
def route1299 : Chain :=
  ⟨⟨1971345106, 9663676416⟩, 30, [], 30⟩

theorem line1299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1971345106 9663676416 :=
  path (face J) hinv route1299 (by decide +kernel)

/-- n = 1711427 (mod 8388608): B = 1971563986 (mod 9663676416), clock 30, endpoint 79040756 + 387420489 z. -/
def route1300 : Chain :=
  ⟨⟨1971563986, 9663676416⟩, 30, [], 30⟩

theorem line1300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1971563986 9663676416 :=
  path (face J) hinv route1300 (by decide +kernel)

/-- n = 1711443 (mod 8388608): B = 1971582418 (mod 9663676416), clock 30, endpoint 237124484 + 1162261467 z. -/
def route1301 : Chain :=
  ⟨⟨1971582418, 9663676416⟩, 30, [], 30⟩

theorem line1301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1971582418 9663676416 :=
  path (face J) hinv route1301 (by decide +kernel)

/-- n = 1711754 (mod 8388608): B = 1971940690 (mod 9663676416), clock 30, endpoint 711502724 + 3486784401 z. -/
def route1302 : Chain :=
  ⟨⟨1971940690, 9663676416⟩, 30, [], 30⟩

theorem line1302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1971940690 9663676416 :=
  path (face J) hinv route1302 (by decide +kernel)

/-- n = 1711931 (mod 8388608): B = 1972144594 (mod 9663676416), clock 30, endpoint 8784893 + 43046721 z. -/
def route1303 : Chain :=
  ⟨⟨1972144594, 9663676416⟩, 30, [], 30⟩

theorem line1303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1972144594 9663676416 :=
  path (face J) hinv route1303 (by decide +kernel)

/-- n = 1711951 (mod 8388608): B = 1972167634 (mod 9663676416), clock 30, endpoint 79064957 + 387420489 z. -/
def route1304 : Chain :=
  ⟨⟨1972167634, 9663676416⟩, 30, [], 30⟩

theorem line1304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1972167634 9663676416 :=
  path (face J) hinv route1304 (by decide +kernel)

/-- n = 1712340 (mod 8388608): B = 1972615762 (mod 9663676416), clock 30, endpoint 237248765 + 1162261467 z. -/
def route1305 : Chain :=
  ⟨⟨1972615762, 9663676416⟩, 30, [], 30⟩

theorem line1305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1972615762 9663676416 :=
  path (face J) hinv route1305 (by decide +kernel)

/-- n = 1712594 (mod 8388608): B = 1972908370 (mod 9663676416), clock 30, endpoint 237283958 + 1162261467 z. -/
def route1306 : Chain :=
  ⟨⟨1972908370, 9663676416⟩, 30, [], 30⟩

theorem line1306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1972908370 9663676416 :=
  path (face J) hinv route1306 (by decide +kernel)

/-- n = 1712751 (mod 8388608): B = 1973089234 (mod 9663676416), clock 30, endpoint 26367302 + 129140163 z. -/
def route1307 : Chain :=
  ⟨⟨1973089234, 9663676416⟩, 30, [], 30⟩

theorem line1307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1973089234 9663676416 :=
  path (face J) hinv route1307 (by decide +kernel)

/-- n = 1712979 (mod 8388608): B = 1973351890 (mod 9663676416), clock 30, endpoint 26370812 + 129140163 z. -/
def route1308 : Chain :=
  ⟨⟨1973351890, 9663676416⟩, 30, [], 30⟩

theorem line1308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1973351890 9663676416 :=
  path (face J) hinv route1308 (by decide +kernel)

/-- n = 1713046 (mod 8388608): B = 1973429074 (mod 9663676416), clock 30, endpoint 79115528 + 387420489 z. -/
def route1309 : Chain :=
  ⟨⟨1973429074, 9663676416⟩, 30, [], 30⟩

theorem line1309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1973429074 9663676416 :=
  path (face J) hinv route1309 (by decide +kernel)

/-- n = 1713091 (mod 8388608): B = 1973480914 (mod 9663676416), clock 30, endpoint 79117607 + 387420489 z. -/
def route1310 : Chain :=
  ⟨⟨1973480914, 9663676416⟩, 30, [], 30⟩

theorem line1310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1973480914 9663676416 :=
  path (face J) hinv route1310 (by decide +kernel)

/-- n = 1713093 (mod 8388608): B = 1973483218 (mod 9663676416), clock 30, endpoint 26372567 + 129140163 z. -/
def route1311 : Chain :=
  ⟨⟨1973483218, 9663676416⟩, 30, [], 30⟩

theorem line1311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1973483218 9663676416 :=
  path (face J) hinv route1311 (by decide +kernel)

/-- n = 1713306 (mod 8388608): B = 1973728594 (mod 9663676416), clock 30, endpoint 237382607 + 1162261467 z. -/
def route1312 : Chain :=
  ⟨⟨1973728594, 9663676416⟩, 30, [], 30⟩

theorem line1312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1973728594 9663676416 :=
  path (face J) hinv route1312 (by decide +kernel)

/-- n = 1713365 (mod 8388608): B = 1973796562 (mod 9663676416), clock 30, endpoint 79130261 + 387420489 z. -/
def route1313 : Chain :=
  ⟨⟨1973796562, 9663676416⟩, 30, [], 30⟩

theorem line1313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1973796562 9663676416 :=
  path (face J) hinv route1313 (by decide +kernel)

/-- n = 1713610 (mod 8388608): B = 1974078802 (mod 9663676416), clock 30, endpoint 237424727 + 1162261467 z. -/
def route1314 : Chain :=
  ⟨⟨1974078802, 9663676416⟩, 30, [], 30⟩

theorem line1314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1974078802 9663676416 :=
  path (face J) hinv route1314 (by decide +kernel)

/-- n = 1713965 (mod 8388608): B = 1974487762 (mod 9663676416), clock 30, endpoint 79157972 + 387420489 z. -/
def route1315 : Chain :=
  ⟨⟨1974487762, 9663676416⟩, 30, [], 30⟩

theorem line1315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1974487762 9663676416 :=
  path (face J) hinv route1315 (by decide +kernel)

/-- n = 1714019 (mod 8388608): B = 1974549970 (mod 9663676416), clock 30, endpoint 26386823 + 129140163 z. -/
def route1316 : Chain :=
  ⟨⟨1974549970, 9663676416⟩, 30, [], 30⟩

theorem line1316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1974549970 9663676416 :=
  path (face J) hinv route1316 (by decide +kernel)

/-- n = 1714789 (mod 8388608): B = 1975437010 (mod 9663676416), clock 30, endpoint 26398676 + 129140163 z. -/
def route1317 : Chain :=
  ⟨⟨1975437010, 9663676416⟩, 30, [], 30⟩

theorem line1317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1975437010 9663676416 :=
  path (face J) hinv route1317 (by decide +kernel)

/-- n = 1715853 (mod 8388608): B = 1976662738 (mod 9663676416), clock 30, endpoint 26415056 + 129140163 z. -/
def route1318 : Chain :=
  ⟨⟨1976662738, 9663676416⟩, 30, [], 30⟩

theorem line1318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1976662738 9663676416 :=
  path (face J) hinv route1318 (by decide +kernel)

/-- n = 1715967 (mod 8388608): B = 1976794066 (mod 9663676416), clock 30, endpoint 26416811 + 129140163 z. -/
def route1319 : Chain :=
  ⟨⟨1976794066, 9663676416⟩, 30, [], 30⟩

theorem line1319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1976794066 9663676416 :=
  path (face J) hinv route1319 (by decide +kernel)

/-- n = 1716276 (mod 8388608): B = 1977150034 (mod 9663676416), clock 30, endpoint 79264703 + 387420489 z. -/
def route1320 : Chain :=
  ⟨⟨1977150034, 9663676416⟩, 30, [], 30⟩

theorem line1320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1977150034 9663676416 :=
  path (face J) hinv route1320 (by decide +kernel)

/-- n = 1717295 (mod 8388608): B = 1978323922 (mod 9663676416), clock 30, endpoint 713805878 + 3486784401 z. -/
def route1321 : Chain :=
  ⟨⟨1978323922, 9663676416⟩, 30, [], 30⟩

theorem line1321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1978323922 9663676416 :=
  path (face J) hinv route1321 (by decide +kernel)

/-- n = 1717454 (mod 8388608): B = 1978507090 (mod 9663676416), clock 30, endpoint 79319108 + 387420489 z. -/
def route1322 : Chain :=
  ⟨⟨1978507090, 9663676416⟩, 30, [], 30⟩

theorem line1322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1978507090 9663676416 :=
  path (face J) hinv route1322 (by decide +kernel)

/-- n = 1717546 (mod 8388608): B = 1978613074 (mod 9663676416), clock 30, endpoint 713910206 + 3486784401 z. -/
def route1323 : Chain :=
  ⟨⟨1978613074, 9663676416⟩, 30, [], 30⟩

theorem line1323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1978613074 9663676416 :=
  path (face J) hinv route1323 (by decide +kernel)

/-- n = 1717709 (mod 8388608): B = 1978800850 (mod 9663676416), clock 30, endpoint 237992654 + 1162261467 z. -/
def route1324 : Chain :=
  ⟨⟨1978800850, 9663676416⟩, 30, [], 30⟩

theorem line1324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1978800850 9663676416 :=
  path (face J) hinv route1324 (by decide +kernel)

/-- n = 1717912 (mod 8388608): B = 1979034706 (mod 9663676416), clock 30, endpoint 238020779 + 1162261467 z. -/
def route1325 : Chain :=
  ⟨⟨1979034706, 9663676416⟩, 30, [], 30⟩

theorem line1325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1979034706 9663676416 :=
  path (face J) hinv route1325 (by decide +kernel)

/-- n = 1718115 (mod 8388608): B = 1979268562 (mod 9663676416), clock 30, endpoint 8816627 + 43046721 z. -/
def route1326 : Chain :=
  ⟨⟨1979268562, 9663676416⟩, 30, [], 30⟩

theorem line1326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1979268562 9663676416 :=
  path (face J) hinv route1326 (by decide +kernel)

/-- n = 1718245 (mod 8388608): B = 1979418322 (mod 9663676416), clock 30, endpoint 714200753 + 3486784401 z. -/
def route1327 : Chain :=
  ⟨⟨1979418322, 9663676416⟩, 30, [], 30⟩

theorem line1327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1979418322 9663676416 :=
  path (face J) hinv route1327 (by decide +kernel)

/-- n = 1718374 (mod 8388608): B = 1979566930 (mod 9663676416), clock 30, endpoint 79361597 + 387420489 z. -/
def route1328 : Chain :=
  ⟨⟨1979566930, 9663676416⟩, 30, [], 30⟩

theorem line1328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1979566930 9663676416 :=
  path (face J) hinv route1328 (by decide +kernel)

/-- n = 1718482 (mod 8388608): B = 1979691346 (mod 9663676416), clock 30, endpoint 238099754 + 1162261467 z. -/
def route1329 : Chain :=
  ⟨⟨1979691346, 9663676416⟩, 30, [], 30⟩

theorem line1329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1979691346 9663676416 :=
  path (face J) hinv route1329 (by decide +kernel)

/-- n = 1718504 (mod 8388608): B = 1979716690 (mod 9663676416), clock 30, endpoint 238102802 + 1162261467 z. -/
def route1330 : Chain :=
  ⟨⟨1979716690, 9663676416⟩, 30, [], 30⟩

theorem line1330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1979716690 9663676416 :=
  path (face J) hinv route1330 (by decide +kernel)

/-- n = 1718910 (mod 8388608): B = 1980184402 (mod 9663676416), clock 30, endpoint 238159055 + 1162261467 z. -/
def route1331 : Chain :=
  ⟨⟨1980184402, 9663676416⟩, 30, [], 30⟩

theorem line1331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1980184402 9663676416 :=
  path (face J) hinv route1331 (by decide +kernel)

/-- n = 1718936 (mod 8388608): B = 1980214354 (mod 9663676416), clock 30, endpoint 79387553 + 387420489 z. -/
def route1332 : Chain :=
  ⟨⟨1980214354, 9663676416⟩, 30, [], 30⟩

theorem line1332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1980214354 9663676416 :=
  path (face J) hinv route1332 (by decide +kernel)

/-- n = 1719118 (mod 8388608): B = 1980424018 (mod 9663676416), clock 30, endpoint 238187873 + 1162261467 z. -/
def route1333 : Chain :=
  ⟨⟨1980424018, 9663676416⟩, 30, [], 30⟩

theorem line1333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1980424018 9663676416 :=
  path (face J) hinv route1333 (by decide +kernel)

/-- n = 1719128 (mod 8388608): B = 1980435538 (mod 9663676416), clock 30, endpoint 26465474 + 129140163 z. -/
def route1334 : Chain :=
  ⟨⟨1980435538, 9663676416⟩, 30, [], 30⟩

theorem line1334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1980435538 9663676416 :=
  path (face J) hinv route1334 (by decide +kernel)

/-- n = 1719172 (mod 8388608): B = 1980486226 (mod 9663676416), clock 30, endpoint 79398452 + 387420489 z. -/
def route1335 : Chain :=
  ⟨⟨1980486226, 9663676416⟩, 30, [], 30⟩

theorem line1335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1980486226 9663676416 :=
  path (face J) hinv route1335 (by decide +kernel)

/-- n = 1719235 (mod 8388608): B = 1980558802 (mod 9663676416), clock 30, endpoint 26467121 + 129140163 z. -/
def route1336 : Chain :=
  ⟨⟨1980558802, 9663676416⟩, 30, [], 30⟩

theorem line1336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1980558802 9663676416 :=
  path (face J) hinv route1336 (by decide +kernel)

/-- n = 1719248 (mod 8388608): B = 1980573778 (mod 9663676416), clock 30, endpoint 79401962 + 387420489 z. -/
def route1337 : Chain :=
  ⟨⟨1980573778, 9663676416⟩, 30, [], 30⟩

theorem line1337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1980573778 9663676416 :=
  path (face J) hinv route1337 (by decide +kernel)

/-- n = 1719252 (mod 8388608): B = 1980578386 (mod 9663676416), clock 30, endpoint 238206440 + 1162261467 z. -/
def route1338 : Chain :=
  ⟨⟨1980578386, 9663676416⟩, 30, [], 30⟩

theorem line1338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1980578386 9663676416 :=
  path (face J) hinv route1338 (by decide +kernel)

/-- n = 1719362 (mod 8388608): B = 1980705106 (mod 9663676416), clock 30, endpoint 79407227 + 387420489 z. -/
def route1339 : Chain :=
  ⟨⟨1980705106, 9663676416⟩, 30, [], 30⟩

theorem line1339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1980705106 9663676416 :=
  path (face J) hinv route1339 (by decide +kernel)

/-- n = 1719366 (mod 8388608): B = 1980709714 (mod 9663676416), clock 30, endpoint 238222235 + 1162261467 z. -/
def route1340 : Chain :=
  ⟨⟨1980709714, 9663676416⟩, 30, [], 30⟩

theorem line1340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1980709714 9663676416 :=
  path (face J) hinv route1340 (by decide +kernel)

/-- n = 1719594 (mod 8388608): B = 1980972370 (mod 9663676416), clock 30, endpoint 238253825 + 1162261467 z. -/
def route1341 : Chain :=
  ⟨⟨1980972370, 9663676416⟩, 30, [], 30⟩

theorem line1341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1980972370 9663676416 :=
  path (face J) hinv route1341 (by decide +kernel)

/-- n = 1719770 (mod 8388608): B = 1981175122 (mod 9663676416), clock 30, endpoint 2144503880 + 10460353203 z. -/
def route1342 : Chain :=
  ⟨⟨1981175122, 9663676416⟩, 30, [], 30⟩

theorem line1342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1981175122 9663676416 :=
  path (face J) hinv route1342 (by decide +kernel)

/-- n = 1719947 (mod 8388608): B = 1981379026 (mod 9663676416), clock 30, endpoint 79434245 + 387420489 z. -/
def route1343 : Chain :=
  ⟨⟨1981379026, 9663676416⟩, 30, [], 30⟩

theorem line1343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1981379026 9663676416 :=
  path (face J) hinv route1343 (by decide +kernel)

/-- n = 1720050 (mod 8388608): B = 1981497682 (mod 9663676416), clock 30, endpoint 238317005 + 1162261467 z. -/
def route1344 : Chain :=
  ⟨⟨1981497682, 9663676416⟩, 30, [], 30⟩

theorem line1344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1981497682 9663676416 :=
  path (face J) hinv route1344 (by decide +kernel)

/-- n = 1720734 (mod 8388608): B = 1982285650 (mod 9663676416), clock 30, endpoint 238411775 + 1162261467 z. -/
def route1345 : Chain :=
  ⟨⟨1982285650, 9663676416⟩, 30, [], 30⟩

theorem line1345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1982285650 9663676416 :=
  path (face J) hinv route1345 (by decide +kernel)

/-- n = 1721175 (mod 8388608): B = 1982793682 (mod 9663676416), clock 30, endpoint 238472876 + 1162261467 z. -/
def route1346 : Chain :=
  ⟨⟨1982793682, 9663676416⟩, 30, [], 30⟩

theorem line1346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1982793682 9663676416 :=
  path (face J) hinv route1346 (by decide +kernel)

/-- n = 1721554 (mod 8388608): B = 1983230290 (mod 9663676416), clock 30, endpoint 715576160 + 3486784401 z. -/
def route1347 : Chain :=
  ⟨⟨1983230290, 9663676416⟩, 30, [], 30⟩

theorem line1347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1983230290 9663676416 :=
  path (face J) hinv route1347 (by decide +kernel)

/-- n = 1722053 (mod 8388608): B = 1983805138 (mod 9663676416), clock 30, endpoint 2945612 + 14348907 z. -/
def route1348 : Chain :=
  ⟨⟨1983805138, 9663676416⟩, 30, [], 30⟩

theorem line1348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1983805138 9663676416 :=
  path (face J) hinv route1348 (by decide +kernel)

/-- n = 1722376 (mod 8388608): B = 1984177234 (mod 9663676416), clock 30, endpoint 238639277 + 1162261467 z. -/
def route1349 : Chain :=
  ⟨⟨1984177234, 9663676416⟩, 30, [], 30⟩

theorem line1349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1984177234 9663676416 :=
  path (face J) hinv route1349 (by decide +kernel)

/-- n = 1722406 (mod 8388608): B = 1984211794 (mod 9663676416), clock 30, endpoint 238643435 + 1162261467 z. -/
def route1350 : Chain :=
  ⟨⟨1984211794, 9663676416⟩, 30, [], 30⟩

theorem line1350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1984211794 9663676416 :=
  path (face J) hinv route1350 (by decide +kernel)

/-- n = 1722995 (mod 8388608): B = 1984890322 (mod 9663676416), clock 30, endpoint 79575014 + 387420489 z. -/
def route1351 : Chain :=
  ⟨⟨1984890322, 9663676416⟩, 30, [], 30⟩

theorem line1351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1984890322 9663676416 :=
  path (face J) hinv route1351 (by decide +kernel)

/-- n = 1723072 (mod 8388608): B = 1984979026 (mod 9663676416), clock 30, endpoint 238735709 + 1162261467 z. -/
def route1352 : Chain :=
  ⟨⟨1984979026, 9663676416⟩, 30, [], 30⟩

theorem line1352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1984979026 9663676416 :=
  path (face J) hinv route1352 (by decide +kernel)

/-- n = 1723218 (mod 8388608): B = 1985147218 (mod 9663676416), clock 30, endpoint 26528438 + 129140163 z. -/
def route1353 : Chain :=
  ⟨⟨1985147218, 9663676416⟩, 30, [], 30⟩

theorem line1353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1985147218 9663676416 :=
  path (face J) hinv route1353 (by decide +kernel)

/-- n = 1723263 (mod 8388608): B = 1985199058 (mod 9663676416), clock 30, endpoint 26529131 + 129140163 z. -/
def route1354 : Chain :=
  ⟨⟨1985199058, 9663676416⟩, 30, [], 30⟩

theorem line1354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1985199058 9663676416 :=
  path (face J) hinv route1354 (by decide +kernel)

/-- n = 1723712 (mod 8388608): B = 1985716306 (mod 9663676416), clock 30, endpoint 26536043 + 129140163 z. -/
def route1355 : Chain :=
  ⟨⟨1985716306, 9663676416⟩, 30, [], 30⟩

theorem line1355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1985716306 9663676416 :=
  path (face J) hinv route1355 (by decide +kernel)

/-- n = 1723862 (mod 8388608): B = 1985889106 (mod 9663676416), clock 30, endpoint 716535497 + 3486784401 z. -/
def route1356 : Chain :=
  ⟨⟨1985889106, 9663676416⟩, 30, [], 30⟩

theorem line1356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1985889106 9663676416 :=
  path (face J) hinv route1356 (by decide +kernel)

/-- n = 1724014 (mod 8388608): B = 1986064210 (mod 9663676416), clock 30, endpoint 716598677 + 3486784401 z. -/
def route1357 : Chain :=
  ⟨⟨1986064210, 9663676416⟩, 30, [], 30⟩

theorem line1357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1986064210 9663676416 :=
  path (face J) hinv route1357 (by decide +kernel)

/-- n = 1724242 (mod 8388608): B = 1986326866 (mod 9663676416), clock 30, endpoint 716693447 + 3486784401 z. -/
def route1358 : Chain :=
  ⟨⟨1986326866, 9663676416⟩, 30, [], 30⟩

theorem line1358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1986326866 9663676416 :=
  path (face J) hinv route1358 (by decide +kernel)

/-- n = 1724510 (mod 8388608): B = 1986635602 (mod 9663676416), clock 30, endpoint 26548328 + 129140163 z. -/
def route1359 : Chain :=
  ⟨⟨1986635602, 9663676416⟩, 30, [], 30⟩

theorem line1359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1986635602 9663676416 :=
  path (face J) hinv route1359 (by decide +kernel)

/-- n = 1724804 (mod 8388608): B = 1986974290 (mod 9663676416), clock 30, endpoint 79658561 + 387420489 z. -/
def route1360 : Chain :=
  ⟨⟨1986974290, 9663676416⟩, 30, [], 30⟩

theorem line1360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1986974290 9663676416 :=
  path (face J) hinv route1360 (by decide +kernel)

/-- n = 1725226 (mod 8388608): B = 1987460434 (mod 9663676416), clock 30, endpoint 717102452 + 3486784401 z. -/
def route1361 : Chain :=
  ⟨⟨1987460434, 9663676416⟩, 30, [], 30⟩

theorem line1361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1987460434 9663676416 :=
  path (face J) hinv route1361 (by decide +kernel)

/-- n = 1726658 (mod 8388608): B = 1989110098 (mod 9663676416), clock 30, endpoint 717697673 + 3486784401 z. -/
def route1362 : Chain :=
  ⟨⟨1989110098, 9663676416⟩, 30, [], 30⟩

theorem line1362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1989110098 9663676416 :=
  path (face J) hinv route1362 (by decide +kernel)

/-- n = 1726852 (mod 8388608): B = 1989333586 (mod 9663676416), clock 30, endpoint 239259440 + 1162261467 z. -/
def route1363 : Chain :=
  ⟨⟨1989333586, 9663676416⟩, 30, [], 30⟩

theorem line1363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1989333586 9663676416 :=
  path (face J) hinv route1363 (by decide +kernel)

/-- n = 1726866 (mod 8388608): B = 1989349714 (mod 9663676416), clock 30, endpoint 717784130 + 3486784401 z. -/
def route1364 : Chain :=
  ⟨⟨1989349714, 9663676416⟩, 30, [], 30⟩

theorem line1364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1989349714 9663676416 :=
  path (face J) hinv route1364 (by decide +kernel)

/-- n = 1727111 (mod 8388608): B = 1989631954 (mod 9663676416), clock 30, endpoint 239295323 + 1162261467 z. -/
def route1365 : Chain :=
  ⟨⟨1989631954, 9663676416⟩, 30, [], 30⟩

theorem line1365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1989631954 9663676416 :=
  path (face J) hinv route1365 (by decide +kernel)

/-- n = 1727246 (mod 8388608): B = 1989787474 (mod 9663676416), clock 30, endpoint 26590448 + 129140163 z. -/
def route1366 : Chain :=
  ⟨⟨1989787474, 9663676416⟩, 30, [], 30⟩

theorem line1366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1989787474 9663676416 :=
  path (face J) hinv route1366 (by decide +kernel)

/-- n = 1727438 (mod 8388608): B = 1990008658 (mod 9663676416), clock 30, endpoint 239340629 + 1162261467 z. -/
def route1367 : Chain :=
  ⟨⟨1990008658, 9663676416⟩, 30, [], 30⟩

theorem line1367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1990008658 9663676416 :=
  path (face J) hinv route1367 (by decide +kernel)

/-- n = 1727552 (mod 8388608): B = 1990139986 (mod 9663676416), clock 30, endpoint 239356424 + 1162261467 z. -/
def route1368 : Chain :=
  ⟨⟨1990139986, 9663676416⟩, 30, [], 30⟩

theorem line1368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1990139986 9663676416 :=
  path (face J) hinv route1368 (by decide +kernel)

/-- n = 1727639 (mod 8388608): B = 1990240210 (mod 9663676416), clock 30, endpoint 79789493 + 387420489 z. -/
def route1369 : Chain :=
  ⟨⟨1990240210, 9663676416⟩, 30, [], 30⟩

theorem line1369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1990240210 9663676416 :=
  path (face J) hinv route1369 (by decide +kernel)

/-- n = 1727704 (mod 8388608): B = 1990315090 (mod 9663676416), clock 30, endpoint 239377484 + 1162261467 z. -/
def route1370 : Chain :=
  ⟨⟨1990315090, 9663676416⟩, 30, [], 30⟩

theorem line1370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1990315090 9663676416 :=
  path (face J) hinv route1370 (by decide +kernel)

/-- n = 1728302 (mod 8388608): B = 1991003986 (mod 9663676416), clock 30, endpoint 239460338 + 1162261467 z. -/
def route1371 : Chain :=
  ⟨⟨1991003986, 9663676416⟩, 30, [], 30⟩

theorem line1371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1991003986 9663676416 :=
  path (face J) hinv route1371 (by decide +kernel)

/-- n = 1728467 (mod 8388608): B = 1991194066 (mod 9663676416), clock 30, endpoint 79827734 + 387420489 z. -/
def route1372 : Chain :=
  ⟨⟨1991194066, 9663676416⟩, 30, [], 30⟩

theorem line1372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1991194066 9663676416 :=
  path (face J) hinv route1372 (by decide +kernel)

/-- n = 1728658 (mod 8388608): B = 1991414098 (mod 9663676416), clock 30, endpoint 718528988 + 3486784401 z. -/
def route1373 : Chain :=
  ⟨⟨1991414098, 9663676416⟩, 30, [], 30⟩

theorem line1373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1991414098 9663676416 :=
  path (face J) hinv route1373 (by decide +kernel)

/-- n = 1728925 (mod 8388608): B = 1991721682 (mod 9663676416), clock 30, endpoint 26616296 + 129140163 z. -/
def route1374 : Chain :=
  ⟨⟨1991721682, 9663676416⟩, 30, [], 30⟩

theorem line1374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1991721682 9663676416 :=
  path (face J) hinv route1374 (by decide +kernel)

/-- n = 1729359 (mod 8388608): B = 1992221650 (mod 9663676416), clock 30, endpoint 8874326 + 43046721 z. -/
def route1375 : Chain :=
  ⟨⟨1992221650, 9663676416⟩, 30, [], 30⟩

theorem line1375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1992221650 9663676416 :=
  path (face J) hinv route1375 (by decide +kernel)

/-- n = 1729790 (mod 8388608): B = 1992718162 (mod 9663676416), clock 30, endpoint 79888835 + 387420489 z. -/
def route1376 : Chain :=
  ⟨⟨1992718162, 9663676416⟩, 30, [], 30⟩

theorem line1376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1992718162 9663676416 :=
  path (face J) hinv route1376 (by decide +kernel)

/-- n = 1730219 (mod 8388608): B = 1993212370 (mod 9663676416), clock 30, endpoint 239725943 + 1162261467 z. -/
def route1377 : Chain :=
  ⟨⟨1993212370, 9663676416⟩, 30, [], 30⟩

theorem line1377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1993212370 9663676416 :=
  path (face J) hinv route1377 (by decide +kernel)

/-- n = 1730463 (mod 8388608): B = 1993493458 (mod 9663676416), clock 30, endpoint 239759750 + 1162261467 z. -/
def route1378 : Chain :=
  ⟨⟨1993493458, 9663676416⟩, 30, [], 30⟩

theorem line1378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1993493458 9663676416 :=
  path (face J) hinv route1378 (by decide +kernel)

/-- n = 1730659 (mod 8388608): B = 1993719250 (mod 9663676416), clock 30, endpoint 26642990 + 129140163 z. -/
def route1379 : Chain :=
  ⟨⟨1993719250, 9663676416⟩, 30, [], 30⟩

theorem line1379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1993719250 9663676416 :=
  path (face J) hinv route1379 (by decide +kernel)

/-- n = 1730691 (mod 8388608): B = 1993756114 (mod 9663676416), clock 30, endpoint 239791340 + 1162261467 z. -/
def route1380 : Chain :=
  ⟨⟨1993756114, 9663676416⟩, 30, [], 30⟩

theorem line1380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1993756114 9663676416 :=
  path (face J) hinv route1380 (by decide +kernel)

/-- n = 1730863 (mod 8388608): B = 1993954258 (mod 9663676416), clock 30, endpoint 26646131 + 129140163 z. -/
def route1381 : Chain :=
  ⟨⟨1993954258, 9663676416⟩, 30, [], 30⟩

theorem line1381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1993954258 9663676416 :=
  path (face J) hinv route1381 (by decide +kernel)

/-- n = 1730999 (mod 8388608): B = 1994110930 (mod 9663676416), clock 30, endpoint 6475518371 + 31381059609 z. -/
def route1382 : Chain :=
  ⟨⟨1994110930, 9663676416⟩, 30, [], 30⟩

theorem line1382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1994110930 9663676416 :=
  path (face J) hinv route1382 (by decide +kernel)

/-- n = 1731241 (mod 8388608): B = 1994389714 (mod 9663676416), clock 30, endpoint 79955849 + 387420489 z. -/
def route1383 : Chain :=
  ⟨⟨1994389714, 9663676416⟩, 30, [], 30⟩

theorem line1383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1994389714 9663676416 :=
  path (face J) hinv route1383 (by decide +kernel)

/-- n = 1731925 (mod 8388608): B = 1995177682 (mod 9663676416), clock 30, endpoint 79987439 + 387420489 z. -/
def route1384 : Chain :=
  ⟨⟨1995177682, 9663676416⟩, 30, [], 30⟩

theorem line1384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1995177682 9663676416 :=
  path (face J) hinv route1384 (by decide +kernel)

/-- n = 1732401 (mod 8388608): B = 1995726034 (mod 9663676416), clock 30, endpoint 240028265 + 1162261467 z. -/
def route1385 : Chain :=
  ⟨⟨1995726034, 9663676416⟩, 30, [], 30⟩

theorem line1385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1995726034 9663676416 :=
  path (face J) hinv route1385 (by decide +kernel)

/-- n = 1732671 (mod 8388608): B = 1996037074 (mod 9663676416), clock 30, endpoint 720197021 + 3486784401 z. -/
def route1386 : Chain :=
  ⟨⟨1996037074, 9663676416⟩, 30, [], 30⟩

theorem line1386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1996037074 9663676416 :=
  path (face J) hinv route1386 (by decide +kernel)

/-- n = 1732673 (mod 8388608): B = 1996039378 (mod 9663676416), clock 30, endpoint 26673995 + 129140163 z. -/
def route1387 : Chain :=
  ⟨⟨1996039378, 9663676416⟩, 30, [], 30⟩

theorem line1387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1996039378 9663676416 :=
  path (face J) hinv route1387 (by decide +kernel)

/-- n = 1732777 (mod 8388608): B = 1996159186 (mod 9663676416), clock 30, endpoint 80026787 + 387420489 z. -/
def route1388 : Chain :=
  ⟨⟨1996159186, 9663676416⟩, 30, [], 30⟩

theorem line1388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1996159186 9663676416 :=
  path (face J) hinv route1388 (by decide +kernel)

/-- n = 1733167 (mod 8388608): B = 1996608466 (mod 9663676416), clock 30, endpoint 26681600 + 129140163 z. -/
def route1389 : Chain :=
  ⟨⟨1996608466, 9663676416⟩, 30, [], 30⟩

theorem line1389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1996608466 9663676416 :=
  path (face J) hinv route1389 (by decide +kernel)

/-- n = 1733571 (mod 8388608): B = 1997073874 (mod 9663676416), clock 30, endpoint 240190373 + 1162261467 z. -/
def route1390 : Chain :=
  ⟨⟨1997073874, 9663676416⟩, 30, [], 30⟩

theorem line1390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1997073874 9663676416 :=
  path (face J) hinv route1390 (by decide +kernel)

/-- n = 1733635 (mod 8388608): B = 1997147602 (mod 9663676416), clock 30, endpoint 80066414 + 387420489 z. -/
def route1391 : Chain :=
  ⟨⟨1997147602, 9663676416⟩, 30, [], 30⟩

theorem line1391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1997147602 9663676416 :=
  path (face J) hinv route1391 (by decide +kernel)

/-- n = 1734319 (mod 8388608): B = 1997935570 (mod 9663676416), clock 30, endpoint 80098004 + 387420489 z. -/
def route1392 : Chain :=
  ⟨⟨1997935570, 9663676416⟩, 30, [], 30⟩

theorem line1392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1997935570 9663676416 :=
  path (face J) hinv route1392 (by decide +kernel)

/-- n = 1734358 (mod 8388608): B = 1997980498 (mod 9663676416), clock 30, endpoint 80099804 + 387420489 z. -/
def route1393 : Chain :=
  ⟨⟨1997980498, 9663676416⟩, 30, [], 30⟩

theorem line1393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1997980498 9663676416 :=
  path (face J) hinv route1393 (by decide +kernel)

/-- n = 1734678 (mod 8388608): B = 1998349138 (mod 9663676416), clock 30, endpoint 240343748 + 1162261467 z. -/
def route1394 : Chain :=
  ⟨⟨1998349138, 9663676416⟩, 30, [], 30⟩

theorem line1394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1998349138 9663676416 :=
  path (face J) hinv route1394 (by decide +kernel)

/-- n = 1734739 (mod 8388608): B = 1998419410 (mod 9663676416), clock 30, endpoint 26705801 + 129140163 z. -/
def route1395 : Chain :=
  ⟨⟨1998419410, 9663676416⟩, 30, [], 30⟩

theorem line1395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1998419410 9663676416 :=
  path (face J) hinv route1395 (by decide +kernel)

/-- n = 1735312 (mod 8388608): B = 1999079506 (mod 9663676416), clock 30, endpoint 240431591 + 1162261467 z. -/
def route1396 : Chain :=
  ⟨⟨1999079506, 9663676416⟩, 30, [], 30⟩

theorem line1396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1999079506 9663676416 :=
  path (face J) hinv route1396 (by decide +kernel)

/-- n = 1735406 (mod 8388608): B = 1999187794 (mod 9663676416), clock 30, endpoint 240444614 + 1162261467 z. -/
def route1397 : Chain :=
  ⟨⟨1999187794, 9663676416⟩, 30, [], 30⟩

theorem line1397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1999187794 9663676416 :=
  path (face J) hinv route1397 (by decide +kernel)

/-- n = 1735662 (mod 8388608): B = 1999482706 (mod 9663676416), clock 30, endpoint 2164320749 + 10460353203 z. -/
def route1398 : Chain :=
  ⟨⟨1999482706, 9663676416⟩, 30, [], 30⟩

theorem line1398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1999482706 9663676416 :=
  path (face J) hinv route1398 (by decide +kernel)

/-- n = 1735675 (mod 8388608): B = 1999497682 (mod 9663676416), clock 30, endpoint 26720210 + 129140163 z. -/
def route1399 : Chain :=
  ⟨⟨1999497682, 9663676416⟩, 30, [], 30⟩

theorem line1399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1999497682 9663676416 :=
  path (face J) hinv route1399 (by decide +kernel)

/-- n = 1735764 (mod 8388608): B = 1999600210 (mod 9663676416), clock 30, endpoint 80164739 + 387420489 z. -/
def route1400 : Chain :=
  ⟨⟨1999600210, 9663676416⟩, 30, [], 30⟩

theorem line1400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1999600210 9663676416 :=
  path (face J) hinv route1400 (by decide +kernel)

/-- n = 1735882 (mod 8388608): B = 1999736146 (mod 9663676416), clock 30, endpoint 240510566 + 1162261467 z. -/
def route1401 : Chain :=
  ⟨⟨1999736146, 9663676416⟩, 30, [], 30⟩

theorem line1401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1999736146 9663676416 :=
  path (face J) hinv route1401 (by decide +kernel)

/-- n = 1736296 (mod 8388608): B = 2000213074 (mod 9663676416), clock 30, endpoint 80189309 + 387420489 z. -/
def route1402 : Chain :=
  ⟨⟨2000213074, 9663676416⟩, 30, [], 30⟩

theorem line1402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2000213074 9663676416 :=
  path (face J) hinv route1402 (by decide +kernel)

/-- n = 1736334 (mod 8388608): B = 2000256850 (mod 9663676416), clock 30, endpoint 80191064 + 387420489 z. -/
def route1403 : Chain :=
  ⟨⟨2000256850, 9663676416⟩, 30, [], 30⟩

theorem line1403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2000256850 9663676416 :=
  path (face J) hinv route1403 (by decide +kernel)

/-- n = 1736855 (mod 8388608): B = 2000857042 (mod 9663676416), clock 30, endpoint 240645377 + 1162261467 z. -/
def route1404 : Chain :=
  ⟨⟨2000857042, 9663676416⟩, 30, [], 30⟩

theorem line1404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2000857042 9663676416 :=
  path (face J) hinv route1404 (by decide +kernel)

/-- n = 1736927 (mod 8388608): B = 2000939986 (mod 9663676416), clock 30, endpoint 80218451 + 387420489 z. -/
def route1405 : Chain :=
  ⟨⟨2000939986, 9663676416⟩, 30, [], 30⟩

theorem line1405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2000939986 9663676416 :=
  path (face J) hinv route1405 (by decide +kernel)

/-- n = 1737567 (mod 8388608): B = 2001677266 (mod 9663676416), clock 30, endpoint 240744026 + 1162261467 z. -/
def route1406 : Chain :=
  ⟨⟨2001677266, 9663676416⟩, 30, [], 30⟩

theorem line1406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2001677266 9663676416 :=
  path (face J) hinv route1406 (by decide +kernel)

/-- n = 1737606 (mod 8388608): B = 2001722194 (mod 9663676416), clock 30, endpoint 26749937 + 129140163 z. -/
def route1407 : Chain :=
  ⟨⟨2001722194, 9663676416⟩, 30, [], 30⟩

theorem line1407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2001722194 9663676416 :=
  path (face J) hinv route1407 (by decide +kernel)

/-- n = 1737955 (mod 8388608): B = 2002124242 (mod 9663676416), clock 30, endpoint 26755310 + 129140163 z. -/
def route1408 : Chain :=
  ⟨⟨2002124242, 9663676416⟩, 30, [], 30⟩

theorem line1408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2002124242 9663676416 :=
  path (face J) hinv route1408 (by decide +kernel)

/-- n = 1738426 (mod 8388608): B = 2002666834 (mod 9663676416), clock 30, endpoint 240863042 + 1162261467 z. -/
def route1409 : Chain :=
  ⟨⟨2002666834, 9663676416⟩, 30, [], 30⟩

theorem line1409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2002666834 9663676416 :=
  path (face J) hinv route1409 (by decide +kernel)

/-- n = 1738707 (mod 8388608): B = 2002990546 (mod 9663676416), clock 30, endpoint 240901976 + 1162261467 z. -/
def route1410 : Chain :=
  ⟨⟨2002990546, 9663676416⟩, 30, [], 30⟩

theorem line1410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2002990546 9663676416 :=
  path (face J) hinv route1410 (by decide +kernel)

/-- n = 1738862 (mod 8388608): B = 2003169106 (mod 9663676416), clock 30, endpoint 722770352 + 3486784401 z. -/
def route1411 : Chain :=
  ⟨⟨2003169106, 9663676416⟩, 30, [], 30⟩

theorem line1411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2003169106 9663676416 :=
  path (face J) hinv route1411 (by decide +kernel)

/-- n = 1738865 (mod 8388608): B = 2003172562 (mod 9663676416), clock 30, endpoint 80307956 + 387420489 z. -/
def route1412 : Chain :=
  ⟨⟨2003172562, 9663676416⟩, 30, [], 30⟩

theorem line1412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2003172562 9663676416 :=
  path (face J) hinv route1412 (by decide +kernel)

/-- n = 1738882 (mod 8388608): B = 2003192146 (mod 9663676416), clock 30, endpoint 240926222 + 1162261467 z. -/
def route1413 : Chain :=
  ⟨⟨2003192146, 9663676416⟩, 30, [], 30⟩

theorem line1413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2003192146 9663676416 :=
  path (face J) hinv route1413 (by decide +kernel)

/-- n = 1739064 (mod 8388608): B = 2003401810 (mod 9663676416), clock 30, endpoint 26772383 + 129140163 z. -/
def route1414 : Chain :=
  ⟨⟨2003401810, 9663676416⟩, 30, [], 30⟩

theorem line1414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2003401810 9663676416 :=
  path (face J) hinv route1414 (by decide +kernel)

/-- n = 1739077 (mod 8388608): B = 2003416786 (mod 9663676416), clock 30, endpoint 8924195 + 43046721 z. -/
def route1415 : Chain :=
  ⟨⟨2003416786, 9663676416⟩, 30, [], 30⟩

theorem line1415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2003416786 9663676416 :=
  path (face J) hinv route1415 (by decide +kernel)

/-- n = 1739173 (mod 8388608): B = 2003527378 (mod 9663676416), clock 30, endpoint 240966542 + 1162261467 z. -/
def route1416 : Chain :=
  ⟨⟨2003527378, 9663676416⟩, 30, [], 30⟩

theorem line1416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2003527378 9663676416 :=
  path (face J) hinv route1416 (by decide +kernel)

/-- n = 1739207 (mod 8388608): B = 2003566546 (mod 9663676416), clock 30, endpoint 80323751 + 387420489 z. -/
def route1417 : Chain :=
  ⟨⟨2003566546, 9663676416⟩, 30, [], 30⟩

theorem line1417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2003566546 9663676416 :=
  path (face J) hinv route1417 (by decide +kernel)

/-- n = 1739224 (mod 8388608): B = 2003586130 (mod 9663676416), clock 30, endpoint 240973607 + 1162261467 z. -/
def route1418 : Chain :=
  ⟨⟨2003586130, 9663676416⟩, 30, [], 30⟩

theorem line1418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2003586130 9663676416 :=
  path (face J) hinv route1418 (by decide +kernel)

/-- n = 1739283 (mod 8388608): B = 2003654098 (mod 9663676416), clock 30, endpoint 80327261 + 387420489 z. -/
def route1419 : Chain :=
  ⟨⟨2003654098, 9663676416⟩, 30, [], 30⟩

theorem line1419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2003654098 9663676416 :=
  path (face J) hinv route1419 (by decide +kernel)

/-- n = 1739496 (mod 8388608): B = 2003899474 (mod 9663676416), clock 30, endpoint 80337098 + 387420489 z. -/
def route1420 : Chain :=
  ⟨⟨2003899474, 9663676416⟩, 30, [], 30⟩

theorem line1420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2003899474 9663676416 :=
  path (face J) hinv route1420 (by decide +kernel)

/-- n = 1740074 (mod 8388608): B = 2004565330 (mod 9663676416), clock 30, endpoint 723274130 + 3486784401 z. -/
def route1421 : Chain :=
  ⟨⟨2004565330, 9663676416⟩, 30, [], 30⟩

theorem line1421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2004565330 9663676416 :=
  path (face J) hinv route1421 (by decide +kernel)

/-- n = 1740202 (mod 8388608): B = 2004712786 (mod 9663676416), clock 30, endpoint 241109111 + 1162261467 z. -/
def route1422 : Chain :=
  ⟨⟨2004712786, 9663676416⟩, 30, [], 30⟩

theorem line1422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2004712786 9663676416 :=
  path (face J) hinv route1422 (by decide +kernel)

/-- n = 1740530 (mod 8388608): B = 2005090642 (mod 9663676416), clock 30, endpoint 723463670 + 3486784401 z. -/
def route1423 : Chain :=
  ⟨⟨2005090642, 9663676416⟩, 30, [], 30⟩

theorem line1423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2005090642 9663676416 :=
  path (face J) hinv route1423 (by decide +kernel)

/-- n = 1741221 (mod 8388608): B = 2005886674 (mod 9663676416), clock 30, endpoint 80416766 + 387420489 z. -/
def route1424 : Chain :=
  ⟨⟨2005886674, 9663676416⟩, 30, [], 30⟩

theorem line1424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2005886674 9663676416 :=
  path (face J) hinv route1424 (by decide +kernel)

/-- n = 1741254 (mod 8388608): B = 2005924690 (mod 9663676416), clock 30, endpoint 26806097 + 129140163 z. -/
def route1425 : Chain :=
  ⟨⟨2005924690, 9663676416⟩, 30, [], 30⟩

theorem line1425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2005924690 9663676416 :=
  path (face J) hinv route1425 (by decide +kernel)

/-- n = 1741400 (mod 8388608): B = 2006092882 (mod 9663676416), clock 30, endpoint 723825290 + 3486784401 z. -/
def route1426 : Chain :=
  ⟨⟨2006092882, 9663676416⟩, 30, [], 30⟩

theorem line1426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2006092882 9663676416 :=
  path (face J) hinv route1426 (by decide +kernel)

/-- n = 1742463 (mod 8388608): B = 2007317458 (mod 9663676416), clock 30, endpoint 241422383 + 1162261467 z. -/
def route1427 : Chain :=
  ⟨⟨2007317458, 9663676416⟩, 30, [], 30⟩

theorem line1427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2007317458 9663676416 :=
  path (face J) hinv route1427 (by decide +kernel)

/-- n = 1742477 (mod 8388608): B = 2007333586 (mod 9663676416), clock 30, endpoint 26824925 + 129140163 z. -/
def route1428 : Chain :=
  ⟨⟨2007333586, 9663676416⟩, 30, [], 30⟩

theorem line1428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2007333586 9663676416 :=
  path (face J) hinv route1428 (by decide +kernel)

/-- n = 1742635 (mod 8388608): B = 2007515602 (mod 9663676416), clock 30, endpoint 80482070 + 387420489 z. -/
def route1429 : Chain :=
  ⟨⟨2007515602, 9663676416⟩, 30, [], 30⟩

theorem line1429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2007515602 9663676416 :=
  path (face J) hinv route1429 (by decide +kernel)

/-- n = 1742703 (mod 8388608): B = 2007593938 (mod 9663676416), clock 30, endpoint 80485211 + 387420489 z. -/
def route1430 : Chain :=
  ⟨⟨2007593938, 9663676416⟩, 30, [], 30⟩

theorem line1430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2007593938 9663676416 :=
  path (face J) hinv route1430 (by decide +kernel)

/-- n = 1742855 (mod 8388608): B = 2007769042 (mod 9663676416), clock 30, endpoint 80492231 + 387420489 z. -/
def route1431 : Chain :=
  ⟨⟨2007769042, 9663676416⟩, 30, [], 30⟩

theorem line1431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2007769042 9663676416 :=
  path (face J) hinv route1431 (by decide +kernel)

/-- n = 1742943 (mod 8388608): B = 2007870418 (mod 9663676416), clock 30, endpoint 241488884 + 1162261467 z. -/
def route1432 : Chain :=
  ⟨⟨2007870418, 9663676416⟩, 30, [], 30⟩

theorem line1432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2007870418 9663676416 :=
  path (face J) hinv route1432 (by decide +kernel)

/-- n = 1742964 (mod 8388608): B = 2007894610 (mod 9663676416), clock 30, endpoint 26832422 + 129140163 z. -/
def route1433 : Chain :=
  ⟨⟨2007894610, 9663676416⟩, 30, [], 30⟩

theorem line1433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2007894610 9663676416 :=
  path (face J) hinv route1433 (by decide +kernel)

/-- n = 1743091 (mod 8388608): B = 2008040914 (mod 9663676416), clock 30, endpoint 80503130 + 387420489 z. -/
def route1434 : Chain :=
  ⟨⟨2008040914, 9663676416⟩, 30, [], 30⟩

theorem line1434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2008040914 9663676416 :=
  path (face J) hinv route1434 (by decide +kernel)

/-- n = 1743192 (mod 8388608): B = 2008157266 (mod 9663676416), clock 30, endpoint 724570148 + 3486784401 z. -/
def route1435 : Chain :=
  ⟨⟨2008157266, 9663676416⟩, 30, [], 30⟩

theorem line1435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2008157266 9663676416 :=
  path (face J) hinv route1435 (by decide +kernel)

/-- n = 1743351 (mod 8388608): B = 2008340434 (mod 9663676416), clock 30, endpoint 241545413 + 1162261467 z. -/
def route1436 : Chain :=
  ⟨⟨2008340434, 9663676416⟩, 30, [], 30⟩

theorem line1436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2008340434 9663676416 :=
  path (face J) hinv route1436 (by decide +kernel)

/-- n = 1743471 (mod 8388608): B = 2008478674 (mod 9663676416), clock 30, endpoint 80520680 + 387420489 z. -/
def route1437 : Chain :=
  ⟨⟨2008478674, 9663676416⟩, 30, [], 30⟩

theorem line1437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2008478674 9663676416 :=
  path (face J) hinv route1437 (by decide +kernel)

/-- n = 1743475 (mod 8388608): B = 2008483282 (mod 9663676416), clock 30, endpoint 241562594 + 1162261467 z. -/
def route1438 : Chain :=
  ⟨⟨2008483282, 9663676416⟩, 30, [], 30⟩

theorem line1438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2008483282 9663676416 :=
  path (face J) hinv route1438 (by decide +kernel)

/-- n = 1743726 (mod 8388608): B = 2008772434 (mod 9663676416), clock 30, endpoint 241597370 + 1162261467 z. -/
def route1439 : Chain :=
  ⟨⟨2008772434, 9663676416⟩, 30, [], 30⟩

theorem line1439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2008772434 9663676416 :=
  path (face J) hinv route1439 (by decide +kernel)

/-- n = 1744185 (mod 8388608): B = 2009301202 (mod 9663676416), clock 30, endpoint 80553656 + 387420489 z. -/
def route1440 : Chain :=
  ⟨⟨2009301202, 9663676416⟩, 30, [], 30⟩

theorem line1440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2009301202 9663676416 :=
  path (face J) hinv route1440 (by decide +kernel)

/-- n = 1744686 (mod 8388608): B = 2009878354 (mod 9663676416), clock 30, endpoint 725191139 + 3486784401 z. -/
def route1441 : Chain :=
  ⟨⟨2009878354, 9663676416⟩, 30, [], 30⟩

theorem line1441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2009878354 9663676416 :=
  path (face J) hinv route1441 (by decide +kernel)

/-- n = 1745071 (mod 8388608): B = 2010321874 (mod 9663676416), clock 30, endpoint 241783724 + 1162261467 z. -/
def route1442 : Chain :=
  ⟨⟨2010321874, 9663676416⟩, 30, [], 30⟩

theorem line1442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2010321874 9663676416 :=
  path (face J) hinv route1442 (by decide +kernel)

/-- n = 1745109 (mod 8388608): B = 2010365650 (mod 9663676416), clock 30, endpoint 241788989 + 1162261467 z. -/
def route1443 : Chain :=
  ⟨⟨2010365650, 9663676416⟩, 30, [], 30⟩

theorem line1443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2010365650 9663676416 :=
  path (face J) hinv route1443 (by decide +kernel)

/-- n = 1745491 (mod 8388608): B = 2010805714 (mod 9663676416), clock 30, endpoint 80613974 + 387420489 z. -/
def route1444 : Chain :=
  ⟨⟨2010805714, 9663676416⟩, 30, [], 30⟩

theorem line1444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2010805714 9663676416 :=
  path (face J) hinv route1444 (by decide +kernel)

/-- n = 1745502 (mod 8388608): B = 2010818386 (mod 9663676416), clock 30, endpoint 241843439 + 1162261467 z. -/
def route1445 : Chain :=
  ⟨⟨2010818386, 9663676416⟩, 30, [], 30⟩

theorem line1445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2010818386 9663676416 :=
  path (face J) hinv route1445 (by decide +kernel)

/-- n = 1745512 (mod 8388608): B = 2010829906 (mod 9663676416), clock 30, endpoint 241844825 + 1162261467 z. -/
def route1446 : Chain :=
  ⟨⟨2010829906, 9663676416⟩, 30, [], 30⟩

theorem line1446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2010829906 9663676416 :=
  path (face J) hinv route1446 (by decide +kernel)

/-- n = 1745546 (mod 8388608): B = 2010869074 (mod 9663676416), clock 30, endpoint 80616512 + 387420489 z. -/
def route1447 : Chain :=
  ⟨⟨2010869074, 9663676416⟩, 30, [], 30⟩

theorem line1447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2010869074 9663676416 :=
  path (face J) hinv route1447 (by decide +kernel)

/-- n = 1745669 (mod 8388608): B = 2011010770 (mod 9663676416), clock 30, endpoint 26874065 + 129140163 z. -/
def route1448 : Chain :=
  ⟨⟨2011010770, 9663676416⟩, 30, [], 30⟩

theorem line1448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2011010770 9663676416 :=
  path (face J) hinv route1448 (by decide +kernel)

/-- n = 1745845 (mod 8388608): B = 2011213522 (mod 9663676416), clock 30, endpoint 26876774 + 129140163 z. -/
def route1449 : Chain :=
  ⟨⟨2011213522, 9663676416⟩, 30, [], 30⟩

theorem line1449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2011213522 9663676416 :=
  path (face J) hinv route1449 (by decide +kernel)

/-- n = 1746257 (mod 8388608): B = 2011688146 (mod 9663676416), clock 30, endpoint 241948046 + 1162261467 z. -/
def route1450 : Chain :=
  ⟨⟨2011688146, 9663676416⟩, 30, [], 30⟩

theorem line1450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2011688146 9663676416 :=
  path (face J) hinv route1450 (by decide +kernel)

/-- n = 1746382 (mod 8388608): B = 2011832146 (mod 9663676416), clock 30, endpoint 80655122 + 387420489 z. -/
def route1451 : Chain :=
  ⟨⟨2011832146, 9663676416⟩, 30, [], 30⟩

theorem line1451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2011832146 9663676416 :=
  path (face J) hinv route1451 (by decide +kernel)

/-- n = 1746895 (mod 8388608): B = 2012423122 (mod 9663676416), clock 30, endpoint 242036444 + 1162261467 z. -/
def route1452 : Chain :=
  ⟨⟨2012423122, 9663676416⟩, 30, [], 30⟩

theorem line1452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2012423122 9663676416 :=
  path (face J) hinv route1452 (by decide +kernel)

/-- n = 1747051 (mod 8388608): B = 2012602834 (mod 9663676416), clock 30, endpoint 26895341 + 129140163 z. -/
def route1453 : Chain :=
  ⟨⟨2012602834, 9663676416⟩, 30, [], 30⟩

theorem line1453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2012602834 9663676416 :=
  path (face J) hinv route1453 (by decide +kernel)

/-- n = 1747059 (mod 8388608): B = 2012612050 (mod 9663676416), clock 30, endpoint 6535597448 + 31381059609 z. -/
def route1454 : Chain :=
  ⟨⟨2012612050, 9663676416⟩, 30, [], 30⟩

theorem line1454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2012612050 9663676416 :=
  path (face J) hinv route1454 (by decide +kernel)

/-- n = 1747077 (mod 8388608): B = 2012632786 (mod 9663676416), clock 30, endpoint 242061659 + 1162261467 z. -/
def route1455 : Chain :=
  ⟨⟨2012632786, 9663676416⟩, 30, [], 30⟩

theorem line1455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2012632786 9663676416 :=
  path (face J) hinv route1455 (by decide +kernel)

/-- n = 1747207 (mod 8388608): B = 2012782546 (mod 9663676416), clock 30, endpoint 242079671 + 1162261467 z. -/
def route1456 : Chain :=
  ⟨⟨2012782546, 9663676416⟩, 30, [], 30⟩

theorem line1456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2012782546 9663676416 :=
  path (face J) hinv route1456 (by decide +kernel)

/-- n = 1747479 (mod 8388608): B = 2013095890 (mod 9663676416), clock 30, endpoint 26901929 + 129140163 z. -/
def route1457 : Chain :=
  ⟨⟨2013095890, 9663676416⟩, 30, [], 30⟩

theorem line1457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2013095890 9663676416 :=
  path (face J) hinv route1457 (by decide +kernel)

/-- n = 1748148 (mod 8388608): B = 2013866578 (mod 9663676416), clock 30, endpoint 8970743 + 43046721 z. -/
def route1458 : Chain :=
  ⟨⟨2013866578, 9663676416⟩, 30, [], 30⟩

theorem line1458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2013866578 9663676416 :=
  path (face J) hinv route1458 (by decide +kernel)

/-- n = 1748262 (mod 8388608): B = 2013997906 (mod 9663676416), clock 30, endpoint 8971328 + 43046721 z. -/
def route1459 : Chain :=
  ⟨⟨2013997906, 9663676416⟩, 30, [], 30⟩

theorem line1459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2013997906 9663676416 :=
  path (face J) hinv route1459 (by decide +kernel)

/-- n = 1748345 (mod 8388608): B = 2014093522 (mod 9663676416), clock 30, endpoint 2990585 + 14348907 z. -/
def route1460 : Chain :=
  ⟨⟨2014093522, 9663676416⟩, 30, [], 30⟩

theorem line1460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2014093522 9663676416 :=
  path (face J) hinv route1460 (by decide +kernel)

/-- n = 1748723 (mod 8388608): B = 2014528978 (mod 9663676416), clock 30, endpoint 80763239 + 387420489 z. -/
def route1461 : Chain :=
  ⟨⟨2014528978, 9663676416⟩, 30, [], 30⟩

theorem line1461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2014528978 9663676416 :=
  path (face J) hinv route1461 (by decide +kernel)

/-- n = 1748725 (mod 8388608): B = 2014531282 (mod 9663676416), clock 30, endpoint 8973704 + 43046721 z. -/
def route1462 : Chain :=
  ⟨⟨2014531282, 9663676416⟩, 30, [], 30⟩

theorem line1462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2014531282 9663676416 :=
  path (face J) hinv route1462 (by decide +kernel)

/-- n = 1748771 (mod 8388608): B = 2014584274 (mod 9663676416), clock 30, endpoint 26921819 + 129140163 z. -/
def route1463 : Chain :=
  ⟨⟨2014584274, 9663676416⟩, 30, [], 30⟩

theorem line1463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2014584274 9663676416 :=
  path (face J) hinv route1463 (by decide +kernel)

/-- n = 1749400 (mod 8388608): B = 2015308882 (mod 9663676416), clock 30, endpoint 727150547 + 3486784401 z. -/
def route1464 : Chain :=
  ⟨⟨2015308882, 9663676416⟩, 30, [], 30⟩

theorem line1464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2015308882 9663676416 :=
  path (face J) hinv route1464 (by decide +kernel)

/-- n = 1750152 (mod 8388608): B = 2016175186 (mod 9663676416), clock 30, endpoint 80829236 + 387420489 z. -/
def route1465 : Chain :=
  ⟨⟨2016175186, 9663676416⟩, 30, [], 30⟩

theorem line1465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2016175186 9663676416 :=
  path (face J) hinv route1465 (by decide +kernel)

/-- n = 1750228 (mod 8388608): B = 2016262738 (mod 9663676416), clock 30, endpoint 80832746 + 387420489 z. -/
def route1466 : Chain :=
  ⟨⟨2016262738, 9663676416⟩, 30, [], 30⟩

theorem line1466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2016262738 9663676416 :=
  path (face J) hinv route1466 (by decide +kernel)

/-- n = 1750777 (mod 8388608): B = 2016895186 (mod 9663676416), clock 30, endpoint 8984234 + 43046721 z. -/
def route1467 : Chain :=
  ⟨⟨2016895186, 9663676416⟩, 30, [], 30⟩

theorem line1467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2016895186 9663676416 :=
  path (face J) hinv route1467 (by decide +kernel)

/-- n = 1750928 (mod 8388608): B = 2017069138 (mod 9663676416), clock 30, endpoint 242595224 + 1162261467 z. -/
def route1468 : Chain :=
  ⟨⟨2017069138, 9663676416⟩, 30, [], 30⟩

theorem line1468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2017069138 9663676416 :=
  path (face J) hinv route1468 (by decide +kernel)

/-- n = 1750988 (mod 8388608): B = 2017138258 (mod 9663676416), clock 30, endpoint 80867846 + 387420489 z. -/
def route1469 : Chain :=
  ⟨⟨2017138258, 9663676416⟩, 30, [], 30⟩

theorem line1469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2017138258 9663676416 :=
  path (face J) hinv route1469 (by decide +kernel)

/-- n = 1751144 (mod 8388608): B = 2017317970 (mod 9663676416), clock 30, endpoint 242625152 + 1162261467 z. -/
def route1470 : Chain :=
  ⟨⟨2017317970, 9663676416⟩, 30, [], 30⟩

theorem line1470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2017317970 9663676416 :=
  path (face J) hinv route1470 (by decide +kernel)

/-- n = 1751410 (mod 8388608): B = 2017624402 (mod 9663676416), clock 30, endpoint 242662007 + 1162261467 z. -/
def route1471 : Chain :=
  ⟨⟨2017624402, 9663676416⟩, 30, [], 30⟩

theorem line1471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2017624402 9663676416 :=
  path (face J) hinv route1471 (by decide +kernel)

/-- n = 1751486 (mod 8388608): B = 2017711954 (mod 9663676416), clock 30, endpoint 242672537 + 1162261467 z. -/
def route1472 : Chain :=
  ⟨⟨2017711954, 9663676416⟩, 30, [], 30⟩

theorem line1472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2017711954 9663676416 :=
  path (face J) hinv route1472 (by decide +kernel)

/-- n = 1751803 (mod 8388608): B = 2018077138 (mod 9663676416), clock 30, endpoint 8989499 + 43046721 z. -/
def route1473 : Chain :=
  ⟨⟨2018077138, 9663676416⟩, 30, [], 30⟩

theorem line1473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2018077138 9663676416 :=
  path (face J) hinv route1473 (by decide +kernel)

/-- n = 1751824 (mod 8388608): B = 2018101330 (mod 9663676416), clock 30, endpoint 80906456 + 387420489 z. -/
def route1474 : Chain :=
  ⟨⟨2018101330, 9663676416⟩, 30, [], 30⟩

theorem line1474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2018101330 9663676416 :=
  path (face J) hinv route1474 (by decide +kernel)

/-- n = 1752307 (mod 8388608): B = 2018657746 (mod 9663676416), clock 30, endpoint 242786288 + 1162261467 z. -/
def route1475 : Chain :=
  ⟨⟨2018657746, 9663676416⟩, 30, [], 30⟩

theorem line1475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2018657746 9663676416 :=
  path (face J) hinv route1475 (by decide +kernel)

/-- n = 1752894 (mod 8388608): B = 2019333970 (mod 9663676416), clock 30, endpoint 80955875 + 387420489 z. -/
def route1476 : Chain :=
  ⟨⟨2019333970, 9663676416⟩, 30, [], 30⟩

theorem line1476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2019333970 9663676416 :=
  path (face J) hinv route1476 (by decide +kernel)

/-- n = 1753171 (mod 8388608): B = 2019653074 (mod 9663676416), clock 30, endpoint 8996519 + 43046721 z. -/
def route1477 : Chain :=
  ⟨⟨2019653074, 9663676416⟩, 30, [], 30⟩

theorem line1477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2019653074 9663676416 :=
  path (face J) hinv route1477 (by decide +kernel)

/-- n = 1753310 (mod 8388608): B = 2019813202 (mod 9663676416), clock 30, endpoint 242925257 + 1162261467 z. -/
def route1478 : Chain :=
  ⟨⟨2019813202, 9663676416⟩, 30, [], 30⟩

theorem line1478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2019813202 9663676416 :=
  path (face J) hinv route1478 (by decide +kernel)

/-- n = 1753703 (mod 8388608): B = 2020265938 (mod 9663676416), clock 30, endpoint 242979707 + 1162261467 z. -/
def route1479 : Chain :=
  ⟨⟨2020265938, 9663676416⟩, 30, [], 30⟩

theorem line1479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2020265938 9663676416 :=
  path (face J) hinv route1479 (by decide +kernel)

/-- n = 1754410 (mod 8388608): B = 2021080402 (mod 9663676416), clock 30, endpoint 243077663 + 1162261467 z. -/
def route1480 : Chain :=
  ⟨⟨2021080402, 9663676416⟩, 30, [], 30⟩

theorem line1480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2021080402 9663676416 :=
  path (face J) hinv route1480 (by decide +kernel)

/-- n = 1754573 (mod 8388608): B = 2021268178 (mod 9663676416), clock 30, endpoint 81033416 + 387420489 z. -/
def route1481 : Chain :=
  ⟨⟨2021268178, 9663676416⟩, 30, [], 30⟩

theorem line1481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2021268178 9663676416 :=
  path (face J) hinv route1481 (by decide +kernel)

/-- n = 1754714 (mod 8388608): B = 2021430610 (mod 9663676416), clock 30, endpoint 243119783 + 1162261467 z. -/
def route1482 : Chain :=
  ⟨⟨2021430610, 9663676416⟩, 30, [], 30⟩

theorem line1482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2021430610 9663676416 :=
  path (face J) hinv route1482 (by decide +kernel)

/-- n = 1754887 (mod 8388608): B = 2021629906 (mod 9663676416), clock 30, endpoint 81047918 + 387420489 z. -/
def route1483 : Chain :=
  ⟨⟨2021629906, 9663676416⟩, 30, [], 30⟩

theorem line1483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2021629906 9663676416 :=
  path (face J) hinv route1483 (by decide +kernel)

/-- n = 1755382 (mod 8388608): B = 2022200146 (mod 9663676416), clock 30, endpoint 243212336 + 1162261467 z. -/
def route1484 : Chain :=
  ⟨⟨2022200146, 9663676416⟩, 30, [], 30⟩

theorem line1484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2022200146 9663676416 :=
  path (face J) hinv route1484 (by decide +kernel)

/-- n = 1755951 (mod 8388608): B = 2022855634 (mod 9663676416), clock 30, endpoint 729873524 + 3486784401 z. -/
def route1485 : Chain :=
  ⟨⟨2022855634, 9663676416⟩, 30, [], 30⟩

theorem line1485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2022855634 9663676416 :=
  path (face J) hinv route1485 (by decide +kernel)

/-- n = 1756072 (mod 8388608): B = 2022995026 (mod 9663676416), clock 30, endpoint 81102647 + 387420489 z. -/
def route1486 : Chain :=
  ⟨⟨2022995026, 9663676416⟩, 30, [], 30⟩

theorem line1486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2022995026 9663676416 :=
  path (face J) hinv route1486 (by decide +kernel)

/-- n = 1756402 (mod 8388608): B = 2023375186 (mod 9663676416), clock 30, endpoint 27039296 + 129140163 z. -/
def route1487 : Chain :=
  ⟨⟨2023375186, 9663676416⟩, 30, [], 30⟩

theorem line1487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2023375186 9663676416 :=
  path (face J) hinv route1487 (by decide +kernel)

/-- n = 1756414 (mod 8388608): B = 2023389010 (mod 9663676416), clock 30, endpoint 81118442 + 387420489 z. -/
def route1488 : Chain :=
  ⟨⟨2023389010, 9663676416⟩, 30, [], 30⟩

theorem line1488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2023389010 9663676416 :=
  path (face J) hinv route1488 (by decide +kernel)

/-- n = 1756830 (mod 8388608): B = 2023868242 (mod 9663676416), clock 30, endpoint 730238879 + 3486784401 z. -/
def route1489 : Chain :=
  ⟨⟨2023868242, 9663676416⟩, 30, [], 30⟩

theorem line1489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2023868242 9663676416 :=
  path (face J) hinv route1489 (by decide +kernel)

/-- n = 1756933 (mod 8388608): B = 2023986898 (mod 9663676416), clock 30, endpoint 9015824 + 43046721 z. -/
def route1490 : Chain :=
  ⟨⟨2023986898, 9663676416⟩, 30, [], 30⟩

theorem line1490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2023986898 9663676416 :=
  path (face J) hinv route1490 (by decide +kernel)

/-- n = 1757554 (mod 8388608): B = 2024702290 (mod 9663676416), clock 30, endpoint 81171092 + 387420489 z. -/
def route1491 : Chain :=
  ⟨⟨2024702290, 9663676416⟩, 30, [], 30⟩

theorem line1491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2024702290 9663676416 :=
  path (face J) hinv route1491 (by decide +kernel)

/-- n = 1758021 (mod 8388608): B = 2025240274 (mod 9663676416), clock 30, endpoint 3007136 + 14348907 z. -/
def route1492 : Chain :=
  ⟨⟨2025240274, 9663676416⟩, 30, [], 30⟩

theorem line1492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2025240274 9663676416 :=
  path (face J) hinv route1492 (by decide +kernel)

/-- n = 1758117 (mod 8388608): B = 2025350866 (mod 9663676416), clock 30, endpoint 81197093 + 387420489 z. -/
def route1493 : Chain :=
  ⟨⟨2025350866, 9663676416⟩, 30, [], 30⟩

theorem line1493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2025350866 9663676416 :=
  path (face J) hinv route1493 (by decide +kernel)

/-- n = 1758193 (mod 8388608): B = 2025438418 (mod 9663676416), clock 30, endpoint 81200603 + 387420489 z. -/
def route1494 : Chain :=
  ⟨⟨2025438418, 9663676416⟩, 30, [], 30⟩

theorem line1494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2025438418 9663676416 :=
  path (face J) hinv route1494 (by decide +kernel)

/-- n = 1758239 (mod 8388608): B = 2025491410 (mod 9663676416), clock 30, endpoint 81202727 + 387420489 z. -/
def route1495 : Chain :=
  ⟨⟨2025491410, 9663676416⟩, 30, [], 30⟩

theorem line1495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2025491410 9663676416 :=
  path (face J) hinv route1495 (by decide +kernel)

/-- n = 1758302 (mod 8388608): B = 2025563986 (mod 9663676416), clock 30, endpoint 27068546 + 129140163 z. -/
def route1496 : Chain :=
  ⟨⟨2025563986, 9663676416⟩, 30, [], 30⟩

theorem line1496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2025563986 9663676416 :=
  path (face J) hinv route1496 (by decide +kernel)

/-- n = 1758421 (mod 8388608): B = 2025701074 (mod 9663676416), clock 30, endpoint 81211133 + 387420489 z. -/
def route1497 : Chain :=
  ⟨⟨2025701074, 9663676416⟩, 30, [], 30⟩

theorem line1497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2025701074 9663676416 :=
  path (face J) hinv route1497 (by decide +kernel)

/-- n = 1758516 (mod 8388608): B = 2025810514 (mod 9663676416), clock 30, endpoint 243646562 + 1162261467 z. -/
def route1498 : Chain :=
  ⟨⟨2025810514, 9663676416⟩, 30, [], 30⟩

theorem line1498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2025810514 9663676416 :=
  path (face J) hinv route1498 (by decide +kernel)

/-- n = 1758858 (mod 8388608): B = 2026204498 (mod 9663676416), clock 30, endpoint 243693947 + 1162261467 z. -/
def route1499 : Chain :=
  ⟨⟨2026204498, 9663676416⟩, 30, [], 30⟩

theorem line1499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2026204498 9663676416 :=
  path (face J) hinv route1499 (by decide +kernel)

/-- n = 1759427 (mod 8388608): B = 2026859986 (mod 9663676416), clock 30, endpoint 9028622 + 43046721 z. -/
def route1500 : Chain :=
  ⟨⟨2026859986, 9663676416⟩, 30, [], 30⟩

theorem line1500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2026859986 9663676416 :=
  path (face J) hinv route1500 (by decide +kernel)

/-- n = 1759672 (mod 8388608): B = 2027142226 (mod 9663676416), clock 30, endpoint 243806726 + 1162261467 z. -/
def route1501 : Chain :=
  ⟨⟨2027142226, 9663676416⟩, 30, [], 30⟩

theorem line1501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2027142226 9663676416 :=
  path (face J) hinv route1501 (by decide +kernel)

/-- n = 1759911 (mod 8388608): B = 2027417554 (mod 9663676416), clock 30, endpoint 81279947 + 387420489 z. -/
def route1502 : Chain :=
  ⟨⟨2027417554, 9663676416⟩, 30, [], 30⟩

theorem line1502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2027417554 9663676416 :=
  path (face J) hinv route1502 (by decide +kernel)

/-- n = 1760174 (mod 8388608): B = 2027720530 (mod 9663676416), clock 30, endpoint 731628836 + 3486784401 z. -/
def route1503 : Chain :=
  ⟨⟨2027720530, 9663676416⟩, 30, [], 30⟩

theorem line1503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2027720530 9663676416 :=
  path (face J) hinv route1503 (by decide +kernel)

/-- n = 1760884 (mod 8388608): B = 2028538450 (mod 9663676416), clock 30, endpoint 81324884 + 387420489 z. -/
def route1504 : Chain :=
  ⟨⟨2028538450, 9663676416⟩, 30, [], 30⟩

theorem line1504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2028538450 9663676416 :=
  path (face J) hinv route1504 (by decide +kernel)

/-- n = 1760888 (mod 8388608): B = 2028543058 (mod 9663676416), clock 30, endpoint 243975206 + 1162261467 z. -/
def route1505 : Chain :=
  ⟨⟨2028543058, 9663676416⟩, 30, [], 30⟩

theorem line1505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2028543058 9663676416 :=
  path (face J) hinv route1505 (by decide +kernel)

/-- n = 1760922 (mod 8388608): B = 2028582226 (mod 9663676416), clock 30, endpoint 81326639 + 387420489 z. -/
def route1506 : Chain :=
  ⟨⟨2028582226, 9663676416⟩, 30, [], 30⟩

theorem line1506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2028582226 9663676416 :=
  path (face J) hinv route1506 (by decide +kernel)

/-- n = 1760997 (mod 8388608): B = 2028668626 (mod 9663676416), clock 30, endpoint 243990308 + 1162261467 z. -/
def route1507 : Chain :=
  ⟨⟨2028668626, 9663676416⟩, 30, [], 30⟩

theorem line1507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2028668626 9663676416 :=
  path (face J) hinv route1507 (by decide +kernel)

/-- n = 1761112 (mod 8388608): B = 2028801106 (mod 9663676416), clock 30, endpoint 81335414 + 387420489 z. -/
def route1508 : Chain :=
  ⟨⟨2028801106, 9663676416⟩, 30, [], 30⟩

theorem line1508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2028801106 9663676416 :=
  path (face J) hinv route1508 (by decide +kernel)

/-- n = 1761359 (mod 8388608): B = 2029085650 (mod 9663676416), clock 30, endpoint 244040465 + 1162261467 z. -/
def route1509 : Chain :=
  ⟨⟨2029085650, 9663676416⟩, 30, [], 30⟩

theorem line1509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2029085650 9663676416 :=
  path (face J) hinv route1509 (by decide +kernel)

/-- n = 1761511 (mod 8388608): B = 2029260754 (mod 9663676416), clock 30, endpoint 244061525 + 1162261467 z. -/
def route1510 : Chain :=
  ⟨⟨2029260754, 9663676416⟩, 30, [], 30⟩

theorem line1510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2029260754 9663676416 :=
  path (face J) hinv route1510 (by decide +kernel)

/-- n = 1762290 (mod 8388608): B = 2030158162 (mod 9663676416), clock 30, endpoint 81389819 + 387420489 z. -/
def route1511 : Chain :=
  ⟨⟨2030158162, 9663676416⟩, 30, [], 30⟩

theorem line1511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2030158162 9663676416 :=
  path (face J) hinv route1511 (by decide +kernel)

/-- n = 1762568 (mod 8388608): B = 2030478418 (mod 9663676416), clock 30, endpoint 2197871759 + 10460353203 z. -/
def route1512 : Chain :=
  ⟨⟨2030478418, 9663676416⟩, 30, [], 30⟩

theorem line1512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2030478418 9663676416 :=
  path (face J) hinv route1512 (by decide +kernel)

/-- n = 1762727 (mod 8388608): B = 2030661586 (mod 9663676416), clock 30, endpoint 244230005 + 1162261467 z. -/
def route1513 : Chain :=
  ⟨⟨2030661586, 9663676416⟩, 30, [], 30⟩

theorem line1513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2030661586 9663676416 :=
  path (face J) hinv route1513 (by decide +kernel)

/-- n = 1763123 (mod 8388608): B = 2031117778 (mod 9663676416), clock 30, endpoint 732854609 + 3486784401 z. -/
def route1514 : Chain :=
  ⟨⟨2031117778, 9663676416⟩, 30, [], 30⟩

theorem line1514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2031117778 9663676416 :=
  path (face J) hinv route1514 (by decide +kernel)

/-- n = 1763463 (mod 8388608): B = 2031509458 (mod 9663676416), clock 30, endpoint 27147998 + 129140163 z. -/
def route1515 : Chain :=
  ⟨⟨2031509458, 9663676416⟩, 30, [], 30⟩

theorem line1515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2031509458 9663676416 :=
  path (face J) hinv route1515 (by decide +kernel)

/-- n = 1763539 (mod 8388608): B = 2031597010 (mod 9663676416), clock 30, endpoint 27149168 + 129140163 z. -/
def route1516 : Chain :=
  ⟨⟨2031597010, 9663676416⟩, 30, [], 30⟩

theorem line1516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2031597010 9663676416 :=
  path (face J) hinv route1516 (by decide +kernel)

/-- n = 1764579 (mod 8388608): B = 2032795090 (mod 9663676416), clock 30, endpoint 27165179 + 129140163 z. -/
def route1517 : Chain :=
  ⟨⟨2032795090, 9663676416⟩, 30, [], 30⟩

theorem line1517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2032795090 9663676416 :=
  path (face J) hinv route1517 (by decide +kernel)

/-- n = 1764622 (mod 8388608): B = 2032844626 (mod 9663676416), clock 30, endpoint 81497522 + 387420489 z. -/
def route1518 : Chain :=
  ⟨⟨2032844626, 9663676416⟩, 30, [], 30⟩

theorem line1518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2032844626 9663676416 :=
  path (face J) hinv route1518 (by decide +kernel)

/-- n = 1765205 (mod 8388608): B = 2033516242 (mod 9663676416), clock 30, endpoint 244573337 + 1162261467 z. -/
def route1519 : Chain :=
  ⟨⟨2033516242, 9663676416⟩, 30, [], 30⟩

theorem line1519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2033516242 9663676416 :=
  path (face J) hinv route1519 (by decide +kernel)

/-- n = 1766289 (mod 8388608): B = 2034765010 (mod 9663676416), clock 30, endpoint 27191504 + 129140163 z. -/
def route1520 : Chain :=
  ⟨⟨2034765010, 9663676416⟩, 30, [], 30⟩

theorem line1520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2034765010 9663676416 :=
  path (face J) hinv route1520 (by decide +kernel)

/-- n = 1766440 (mod 8388608): B = 2034938962 (mod 9663676416), clock 30, endpoint 81581483 + 387420489 z. -/
def route1521 : Chain :=
  ⟨⟨2034938962, 9663676416⟩, 30, [], 30⟩

theorem line1521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2034938962 9663676416 :=
  path (face J) hinv route1521 (by decide +kernel)

/-- n = 1766482 (mod 8388608): B = 2034987346 (mod 9663676416), clock 30, endpoint 244750268 + 1162261467 z. -/
def route1522 : Chain :=
  ⟨⟨2034987346, 9663676416⟩, 30, [], 30⟩

theorem line1522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2034987346 9663676416 :=
  path (face J) hinv route1522 (by decide +kernel)

/-- n = 1766997 (mod 8388608): B = 2035580626 (mod 9663676416), clock 30, endpoint 27202403 + 129140163 z. -/
def route1523 : Chain :=
  ⟨⟨2035580626, 9663676416⟩, 30, [], 30⟩

theorem line1523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2035580626 9663676416 :=
  path (face J) hinv route1523 (by decide +kernel)

/-- n = 1767048 (mod 8388608): B = 2035639378 (mod 9663676416), clock 30, endpoint 81609563 + 387420489 z. -/
def route1524 : Chain :=
  ⟨⟨2035639378, 9663676416⟩, 30, [], 30⟩

theorem line1524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2035639378 9663676416 :=
  path (face J) hinv route1524 (by decide +kernel)

/-- n = 1767339 (mod 8388608): B = 2035974610 (mod 9663676416), clock 30, endpoint 27207668 + 129140163 z. -/
def route1525 : Chain :=
  ⟨⟨2035974610, 9663676416⟩, 30, [], 30⟩

theorem line1525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2035974610 9663676416 :=
  path (face J) hinv route1525 (by decide +kernel)

/-- n = 1767679 (mod 8388608): B = 2036366290 (mod 9663676416), clock 30, endpoint 734748347 + 3486784401 z. -/
def route1526 : Chain :=
  ⟨⟨2036366290, 9663676416⟩, 30, [], 30⟩

theorem line1526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2036366290 9663676416 :=
  path (face J) hinv route1526 (by decide +kernel)

/-- n = 1767774 (mod 8388608): B = 2036475730 (mod 9663676416), clock 30, endpoint 244929278 + 1162261467 z. -/
def route1527 : Chain :=
  ⟨⟨2036475730, 9663676416⟩, 30, [], 30⟩

theorem line1527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2036475730 9663676416 :=
  path (face J) hinv route1527 (by decide +kernel)

/-- n = 1767831 (mod 8388608): B = 2036541394 (mod 9663676416), clock 30, endpoint 2204434568 + 10460353203 z. -/
def route1528 : Chain :=
  ⟨⟨2036541394, 9663676416⟩, 30, [], 30⟩

theorem line1528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2036541394 9663676416 :=
  path (face J) hinv route1528 (by decide +kernel)

/-- n = 1767878 (mod 8388608): B = 2036595538 (mod 9663676416), clock 30, endpoint 27215966 + 129140163 z. -/
def route1529 : Chain :=
  ⟨⟨2036595538, 9663676416⟩, 30, [], 30⟩

theorem line1529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2036595538 9663676416 :=
  path (face J) hinv route1529 (by decide +kernel)

/-- n = 1768096 (mod 8388608): B = 2036846674 (mod 9663676416), clock 30, endpoint 244973891 + 1162261467 z. -/
def route1530 : Chain :=
  ⟨⟨2036846674, 9663676416⟩, 30, [], 30⟩

theorem line1530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2036846674 9663676416 :=
  path (face J) hinv route1530 (by decide +kernel)

/-- n = 1768400 (mod 8388608): B = 2037196882 (mod 9663676416), clock 30, endpoint 245016011 + 1162261467 z. -/
def route1531 : Chain :=
  ⟨⟨2037196882, 9663676416⟩, 30, [], 30⟩

theorem line1531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2037196882 9663676416 :=
  path (face J) hinv route1531 (by decide +kernel)

/-- n = 1768819 (mod 8388608): B = 2037679570 (mod 9663676416), clock 30, endpoint 81691355 + 387420489 z. -/
def route1532 : Chain :=
  ⟨⟨2037679570, 9663676416⟩, 30, [], 30⟩

theorem line1532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2037679570 9663676416 :=
  path (face J) hinv route1532 (by decide +kernel)

/-- n = 1769511 (mod 8388608): B = 2038476754 (mod 9663676416), clock 30, endpoint 735509828 + 3486784401 z. -/
def route1533 : Chain :=
  ⟨⟨2038476754, 9663676416⟩, 30, [], 30⟩

theorem line1533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2038476754 9663676416 :=
  path (face J) hinv route1533 (by decide +kernel)

/-- n = 1770584 (mod 8388608): B = 2039712850 (mod 9663676416), clock 30, endpoint 245318609 + 1162261467 z. -/
def route1534 : Chain :=
  ⟨⟨2039712850, 9663676416⟩, 30, [], 30⟩

theorem line1534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2039712850 9663676416 :=
  path (face J) hinv route1534 (by decide +kernel)

/-- n = 1770939 (mod 8388608): B = 2040121810 (mod 9663676416), clock 30, endpoint 81789266 + 387420489 z. -/
def route1535 : Chain :=
  ⟨⟨2040121810, 9663676416⟩, 30, [], 30⟩

theorem line1535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2040121810 9663676416 :=
  path (face J) hinv route1535 (by decide +kernel)

/-- n = 1771098 (mod 8388608): B = 2040304978 (mod 9663676416), clock 30, endpoint 736169474 + 3486784401 z. -/
def route1536 : Chain :=
  ⟨⟨2040304978, 9663676416⟩, 30, [], 30⟩

theorem line1536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2040304978 9663676416 :=
  path (face J) hinv route1536 (by decide +kernel)

/-- n = 1771214 (mod 8388608): B = 2040438610 (mod 9663676416), clock 30, endpoint 245405897 + 1162261467 z. -/
def route1537 : Chain :=
  ⟨⟨2040438610, 9663676416⟩, 30, [], 30⟩

theorem line1537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2040438610 9663676416 :=
  path (face J) hinv route1537 (by decide +kernel)

/-- n = 1771686 (mod 8388608): B = 2040982354 (mod 9663676416), clock 30, endpoint 245471294 + 1162261467 z. -/
def route1538 : Chain :=
  ⟨⟨2040982354, 9663676416⟩, 30, [], 30⟩

theorem line1538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2040982354 9663676416 :=
  path (face J) hinv route1538 (by decide +kernel)

/-- n = 1772766 (mod 8388608): B = 2042226514 (mod 9663676416), clock 30, endpoint 27291215 + 129140163 z. -/
def route1539 : Chain :=
  ⟨⟨2042226514, 9663676416⟩, 30, [], 30⟩

theorem line1539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2042226514 9663676416 :=
  path (face J) hinv route1539 (by decide +kernel)

/-- n = 1772982 (mod 8388608): B = 2042475346 (mod 9663676416), clock 30, endpoint 736952573 + 3486784401 z. -/
def route1540 : Chain :=
  ⟨⟨2042475346, 9663676416⟩, 30, [], 30⟩

theorem line1540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2042475346 9663676416 :=
  path (face J) hinv route1540 (by decide +kernel)

/-- n = 1773144 (mod 8388608): B = 2042661970 (mod 9663676416), clock 30, endpoint 737019911 + 3486784401 z. -/
def route1541 : Chain :=
  ⟨⟨2042661970, 9663676416⟩, 30, [], 30⟩

theorem line1541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2042661970 9663676416 :=
  path (face J) hinv route1541 (by decide +kernel)

/-- n = 1774141 (mod 8388608): B = 2043810514 (mod 9663676416), clock 30, endpoint 27312383 + 129140163 z. -/
def route1542 : Chain :=
  ⟨⟨2043810514, 9663676416⟩, 30, [], 30⟩

theorem line1542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2043810514 9663676416 :=
  path (face J) hinv route1542 (by decide +kernel)

/-- n = 1774419 (mod 8388608): B = 2044130770 (mod 9663676416), clock 30, endpoint 81949988 + 387420489 z. -/
def route1543 : Chain :=
  ⟨⟨2044130770, 9663676416⟩, 30, [], 30⟩

theorem line1543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2044130770 9663676416 :=
  path (face J) hinv route1543 (by decide +kernel)

/-- n = 1774509 (mod 8388608): B = 2044234450 (mod 9663676416), clock 30, endpoint 81954143 + 387420489 z. -/
def route1544 : Chain :=
  ⟨⟨2044234450, 9663676416⟩, 30, [], 30⟩

theorem line1544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2044234450 9663676416 :=
  path (face J) hinv route1544 (by decide +kernel)

/-- n = 1774595 (mod 8388608): B = 2044333522 (mod 9663676416), clock 30, endpoint 81958115 + 387420489 z. -/
def route1545 : Chain :=
  ⟨⟨2044333522, 9663676416⟩, 30, [], 30⟩

theorem line1545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2044333522 9663676416 :=
  path (face J) hinv route1545 (by decide +kernel)

/-- n = 1774641 (mod 8388608): B = 2044386514 (mod 9663676416), clock 30, endpoint 81960239 + 387420489 z. -/
def route1546 : Chain :=
  ⟨⟨2044386514, 9663676416⟩, 30, [], 30⟩

theorem line1546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2044386514 9663676416 :=
  path (face J) hinv route1546 (by decide +kernel)

/-- n = 1774803 (mod 8388608): B = 2044573138 (mod 9663676416), clock 30, endpoint 9107525 + 43046721 z. -/
def route1547 : Chain :=
  ⟨⟨2044573138, 9663676416⟩, 30, [], 30⟩

theorem line1547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2044573138 9663676416 :=
  path (face J) hinv route1547 (by decide +kernel)

/-- n = 1775135 (mod 8388608): B = 2044955602 (mod 9663676416), clock 30, endpoint 81983054 + 387420489 z. -/
def route1548 : Chain :=
  ⟨⟨2044955602, 9663676416⟩, 30, [], 30⟩

theorem line1548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2044955602 9663676416 :=
  path (face J) hinv route1548 (by decide +kernel)

/-- n = 1775857 (mod 8388608): B = 2045787346 (mod 9663676416), clock 30, endpoint 82016399 + 387420489 z. -/
def route1549 : Chain :=
  ⟨⟨2045787346, 9663676416⟩, 30, [], 30⟩

theorem line1549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2045787346 9663676416 :=
  path (face J) hinv route1549 (by decide +kernel)

/-- n = 1776029 (mod 8388608): B = 2045985490 (mod 9663676416), clock 30, endpoint 82024346 + 387420489 z. -/
def route1550 : Chain :=
  ⟨⟨2045985490, 9663676416⟩, 30, [], 30⟩

theorem line1550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2045985490 9663676416 :=
  path (face J) hinv route1550 (by decide +kernel)

/-- n = 1776107 (mod 8388608): B = 2046075346 (mod 9663676416), clock 30, endpoint 246083834 + 1162261467 z. -/
def route1551 : Chain :=
  ⟨⟨2046075346, 9663676416⟩, 30, [], 30⟩

theorem line1551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2046075346 9663676416 :=
  path (face J) hinv route1551 (by decide +kernel)

/-- n = 1776275 (mod 8388608): B = 2046268882 (mod 9663676416), clock 30, endpoint 82035704 + 387420489 z. -/
def route1552 : Chain :=
  ⟨⟨2046268882, 9663676416⟩, 30, [], 30⟩

theorem line1552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2046268882 9663676416 :=
  path (face J) hinv route1552 (by decide +kernel)

/-- n = 1776659 (mod 8388608): B = 2046711250 (mod 9663676416), clock 30, endpoint 246160316 + 1162261467 z. -/
def route1553 : Chain :=
  ⟨⟨2046711250, 9663676416⟩, 30, [], 30⟩

theorem line1553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2046711250 9663676416 :=
  path (face J) hinv route1553 (by decide +kernel)

/-- n = 1776991 (mod 8388608): B = 2047093714 (mod 9663676416), clock 30, endpoint 27356258 + 129140163 z. -/
def route1554 : Chain :=
  ⟨⟨2047093714, 9663676416⟩, 30, [], 30⟩

theorem line1554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2047093714 9663676416 :=
  path (face J) hinv route1554 (by decide +kernel)

/-- n = 1777331 (mod 8388608): B = 2047485394 (mod 9663676416), clock 30, endpoint 82084475 + 387420489 z. -/
def route1555 : Chain :=
  ⟨⟨2047485394, 9663676416⟩, 30, [], 30⟩

theorem line1555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2047485394 9663676416 :=
  path (face J) hinv route1555 (by decide +kernel)

/-- n = 1777357 (mod 8388608): B = 2047515346 (mod 9663676416), clock 30, endpoint 27361892 + 129140163 z. -/
def route1556 : Chain :=
  ⟨⟨2047515346, 9663676416⟩, 30, [], 30⟩

theorem line1556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2047515346 9663676416 :=
  path (face J) hinv route1556 (by decide +kernel)

/-- n = 1777605 (mod 8388608): B = 2047801042 (mod 9663676416), clock 30, endpoint 82097129 + 387420489 z. -/
def route1557 : Chain :=
  ⟨⟨2047801042, 9663676416⟩, 30, [], 30⟩

theorem line1557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2047801042 9663676416 :=
  path (face J) hinv route1557 (by decide +kernel)

/-- n = 1777939 (mod 8388608): B = 2048185810 (mod 9663676416), clock 30, endpoint 739012997 + 3486784401 z. -/
def route1558 : Chain :=
  ⟨⟨2048185810, 9663676416⟩, 30, [], 30⟩

theorem line1558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2048185810 9663676416 :=
  path (face J) hinv route1558 (by decide +kernel)

/-- n = 1778122 (mod 8388608): B = 2048396626 (mod 9663676416), clock 30, endpoint 82121006 + 387420489 z. -/
def route1559 : Chain :=
  ⟨⟨2048396626, 9663676416⟩, 30, [], 30⟩

theorem line1559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2048396626 9663676416 :=
  path (face J) hinv route1559 (by decide +kernel)

/-- n = 1778687 (mod 8388608): B = 2049047506 (mod 9663676416), clock 30, endpoint 27382367 + 129140163 z. -/
def route1560 : Chain :=
  ⟨⟨2049047506, 9663676416⟩, 30, [], 30⟩

theorem line1560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2049047506 9663676416 :=
  path (face J) hinv route1560 (by decide +kernel)

/-- n = 1778901 (mod 8388608): B = 2049294034 (mod 9663676416), clock 30, endpoint 246470951 + 1162261467 z. -/
def route1561 : Chain :=
  ⟨⟨2049294034, 9663676416⟩, 30, [], 30⟩

theorem line1561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2049294034 9663676416 :=
  path (face J) hinv route1561 (by decide +kernel)

/-- n = 1778920 (mod 8388608): B = 2049315922 (mod 9663676416), clock 30, endpoint 82157861 + 387420489 z. -/
def route1562 : Chain :=
  ⟨⟨2049315922, 9663676416⟩, 30, [], 30⟩

theorem line1562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2049315922 9663676416 :=
  path (face J) hinv route1562 (by decide +kernel)

/-- n = 1779143 (mod 8388608): B = 2049572818 (mod 9663676416), clock 30, endpoint 27389387 + 129140163 z. -/
def route1563 : Chain :=
  ⟨⟨2049572818, 9663676416⟩, 30, [], 30⟩

theorem line1563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2049572818 9663676416 :=
  path (face J) hinv route1563 (by decide +kernel)

/-- n = 1779825 (mod 8388608): B = 2050358482 (mod 9663676416), clock 30, endpoint 739796915 + 3486784401 z. -/
def route1564 : Chain :=
  ⟨⟨2050358482, 9663676416⟩, 30, [], 30⟩

theorem line1564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2050358482 9663676416 :=
  path (face J) hinv route1564 (by decide +kernel)

/-- n = 1779934 (mod 8388608): B = 2050484050 (mod 9663676416), clock 30, endpoint 739842221 + 3486784401 z. -/
def route1565 : Chain :=
  ⟨⟨2050484050, 9663676416⟩, 30, [], 30⟩

theorem line1565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2050484050 9663676416 :=
  path (face J) hinv route1565 (by decide +kernel)

/-- n = 1780069 (mod 8388608): B = 2050639570 (mod 9663676416), clock 30, endpoint 27403643 + 129140163 z. -/
def route1566 : Chain :=
  ⟨⟨2050639570, 9663676416⟩, 30, [], 30⟩

theorem line1566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2050639570 9663676416 :=
  path (face J) hinv route1566 (by decide +kernel)

/-- n = 1780167 (mod 8388608): B = 2050752466 (mod 9663676416), clock 30, endpoint 739939070 + 3486784401 z. -/
def route1567 : Chain :=
  ⟨⟨2050752466, 9663676416⟩, 30, [], 30⟩

theorem line1567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2050752466 9663676416 :=
  path (face J) hinv route1567 (by decide +kernel)

/-- n = 1780230 (mod 8388608): B = 2050825042 (mod 9663676416), clock 30, endpoint 3045125 + 14348907 z. -/
def route1568 : Chain :=
  ⟨⟨2050825042, 9663676416⟩, 30, [], 30⟩

theorem line1568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2050825042 9663676416 :=
  path (face J) hinv route1568 (by decide +kernel)

/-- n = 1780262 (mod 8388608): B = 2050861906 (mod 9663676416), clock 30, endpoint 2219935673 + 10460353203 z. -/
def route1569 : Chain :=
  ⟨⟨2050861906, 9663676416⟩, 30, [], 30⟩

theorem line1569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2050861906 9663676416 :=
  path (face J) hinv route1569 (by decide +kernel)

/-- n = 1780630 (mod 8388608): B = 2051285842 (mod 9663676416), clock 30, endpoint 82236836 + 387420489 z. -/
def route1570 : Chain :=
  ⟨⟨2051285842, 9663676416⟩, 30, [], 30⟩

theorem line1570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2051285842 9663676416 :=
  path (face J) hinv route1570 (by decide +kernel)

/-- n = 1781079 (mod 8388608): B = 2051803090 (mod 9663676416), clock 30, endpoint 740318150 + 3486784401 z. -/
def route1571 : Chain :=
  ⟨⟨2051803090, 9663676416⟩, 30, [], 30⟩

theorem line1571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2051803090 9663676416 :=
  path (face J) hinv route1571 (by decide +kernel)

/-- n = 1781124 (mod 8388608): B = 2051854930 (mod 9663676416), clock 30, endpoint 82259651 + 387420489 z. -/
def route1572 : Chain :=
  ⟨⟨2051854930, 9663676416⟩, 30, [], 30⟩

theorem line1572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2051854930 9663676416 :=
  path (face J) hinv route1572 (by decide +kernel)

/-- n = 1781178 (mod 8388608): B = 2051917138 (mod 9663676416), clock 30, endpoint 740359298 + 3486784401 z. -/
def route1573 : Chain :=
  ⟨⟨2051917138, 9663676416⟩, 30, [], 30⟩

theorem line1573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2051917138 9663676416 :=
  path (face J) hinv route1573 (by decide +kernel)

/-- n = 1781347 (mod 8388608): B = 2052111826 (mod 9663676416), clock 30, endpoint 27423317 + 129140163 z. -/
def route1574 : Chain :=
  ⟨⟨2052111826, 9663676416⟩, 30, [], 30⟩

theorem line1574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2052111826 9663676416 :=
  path (face J) hinv route1574 (by decide +kernel)

/-- n = 1781423 (mod 8388608): B = 2052199378 (mod 9663676416), clock 30, endpoint 27424487 + 129140163 z. -/
def route1575 : Chain :=
  ⟨⟨2052199378, 9663676416⟩, 30, [], 30⟩

theorem line1575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2052199378 9663676416 :=
  path (face J) hinv route1575 (by decide +kernel)

/-- n = 1782120 (mod 8388608): B = 2053002322 (mod 9663676416), clock 30, endpoint 82305650 + 387420489 z. -/
def route1576 : Chain :=
  ⟨⟨2053002322, 9663676416⟩, 30, [], 30⟩

theorem line1576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2053002322 9663676416 :=
  path (face J) hinv route1576 (by decide +kernel)

/-- n = 1782314 (mod 8388608): B = 2053225810 (mod 9663676416), clock 30, endpoint 246943829 + 1162261467 z. -/
def route1577 : Chain :=
  ⟨⟨2053225810, 9663676416⟩, 30, [], 30⟩

theorem line1577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2053225810 9663676416 :=
  path (face J) hinv route1577 (by decide +kernel)

/-- n = 1782466 (mod 8388608): B = 2053400914 (mod 9663676416), clock 30, endpoint 246964889 + 1162261467 z. -/
def route1578 : Chain :=
  ⟨⟨2053400914, 9663676416⟩, 30, [], 30⟩

theorem line1578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2053400914 9663676416 :=
  path (face J) hinv route1578 (by decide +kernel)

/-- n = 1782469 (mod 8388608): B = 2053404370 (mod 9663676416), clock 30, endpoint 9146864 + 43046721 z. -/
def route1579 : Chain :=
  ⟨⟨2053404370, 9663676416⟩, 30, [], 30⟩

theorem line1579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2053404370 9663676416 :=
  path (face J) hinv route1579 (by decide +kernel)

/-- n = 1782538 (mod 8388608): B = 2053483858 (mod 9663676416), clock 30, endpoint 82324955 + 387420489 z. -/
def route1580 : Chain :=
  ⟨⟨2053483858, 9663676416⟩, 30, [], 30⟩

theorem line1580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2053483858 9663676416 :=
  path (face J) hinv route1580 (by decide +kernel)

/-- n = 1782630 (mod 8388608): B = 2053589842 (mod 9663676416), clock 30, endpoint 246987611 + 1162261467 z. -/
def route1581 : Chain :=
  ⟨⟨2053589842, 9663676416⟩, 30, [], 30⟩

theorem line1581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2053589842 9663676416 :=
  path (face J) hinv route1581 (by decide +kernel)

/-- n = 1782766 (mod 8388608): B = 2053746514 (mod 9663676416), clock 30, endpoint 82335485 + 387420489 z. -/
def route1582 : Chain :=
  ⟨⟨2053746514, 9663676416⟩, 30, [], 30⟩

theorem line1582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2053746514 9663676416 :=
  path (face J) hinv route1582 (by decide +kernel)

/-- n = 1783011 (mod 8388608): B = 2054028754 (mod 9663676416), clock 30, endpoint 9149645 + 43046721 z. -/
def route1583 : Chain :=
  ⟨⟨2054028754, 9663676416⟩, 30, [], 30⟩

theorem line1583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2054028754 9663676416 :=
  path (face J) hinv route1583 (by decide +kernel)

/-- n = 1783518 (mod 8388608): B = 2054612818 (mod 9663676416), clock 30, endpoint 82370216 + 387420489 z. -/
def route1584 : Chain :=
  ⟨⟨2054612818, 9663676416⟩, 30, [], 30⟩

theorem line1584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2054612818 9663676416 :=
  path (face J) hinv route1584 (by decide +kernel)

/-- n = 1783857 (mod 8388608): B = 2055003346 (mod 9663676416), clock 30, endpoint 247157615 + 1162261467 z. -/
def route1585 : Chain :=
  ⟨⟨2055003346, 9663676416⟩, 30, [], 30⟩

theorem line1585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2055003346 9663676416 :=
  path (face J) hinv route1585 (by decide +kernel)

/-- n = 1784062 (mod 8388608): B = 2055239506 (mod 9663676416), clock 30, endpoint 247186019 + 1162261467 z. -/
def route1586 : Chain :=
  ⟨⟨2055239506, 9663676416⟩, 30, [], 30⟩

theorem line1586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2055239506 9663676416 :=
  path (face J) hinv route1586 (by decide +kernel)

/-- n = 1784197 (mod 8388608): B = 2055395026 (mod 9663676416), clock 30, endpoint 27467192 + 129140163 z. -/
def route1587 : Chain :=
  ⟨⟨2055395026, 9663676416⟩, 30, [], 30⟩

theorem line1587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2055395026 9663676416 :=
  path (face J) hinv route1587 (by decide +kernel)

/-- n = 1784275 (mod 8388608): B = 2055484882 (mod 9663676416), clock 30, endpoint 247215530 + 1162261467 z. -/
def route1588 : Chain :=
  ⟨⟨2055484882, 9663676416⟩, 30, [], 30⟩

theorem line1588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2055484882 9663676416 :=
  path (face J) hinv route1588 (by decide +kernel)

/-- n = 1784628 (mod 8388608): B = 2055891538 (mod 9663676416), clock 30, endpoint 82421480 + 387420489 z. -/
def route1589 : Chain :=
  ⟨⟨2055891538, 9663676416⟩, 30, [], 30⟩

theorem line1589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2055891538 9663676416 :=
  path (face J) hinv route1589 (by decide +kernel)

/-- n = 1784974 (mod 8388608): B = 2056290130 (mod 9663676416), clock 30, endpoint 247312379 + 1162261467 z. -/
def route1590 : Chain :=
  ⟨⟨2056290130, 9663676416⟩, 30, [], 30⟩

theorem line1590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2056290130 9663676416 :=
  path (face J) hinv route1590 (by decide +kernel)

/-- n = 1785221 (mod 8388608): B = 2056574674 (mod 9663676416), clock 30, endpoint 742039805 + 3486784401 z. -/
def route1591 : Chain :=
  ⟨⟨2056574674, 9663676416⟩, 30, [], 30⟩

theorem line1591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2056574674 9663676416 :=
  path (face J) hinv route1591 (by decide +kernel)

/-- n = 1785223 (mod 8388608): B = 2056576978 (mod 9663676416), clock 30, endpoint 27482987 + 129140163 z. -/
def route1592 : Chain :=
  ⟨⟨2056576978, 9663676416⟩, 30, [], 30⟩

theorem line1592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2056576978 9663676416 :=
  path (face J) hinv route1592 (by decide +kernel)

/-- n = 1786731 (mod 8388608): B = 2058314194 (mod 9663676416), clock 30, endpoint 82518608 + 387420489 z. -/
def route1593 : Chain :=
  ⟨⟨2058314194, 9663676416⟩, 30, [], 30⟩

theorem line1593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2058314194 9663676416 :=
  path (face J) hinv route1593 (by decide +kernel)

/-- n = 1786834 (mod 8388608): B = 2058432850 (mod 9663676416), clock 30, endpoint 247570085 + 1162261467 z. -/
def route1594 : Chain :=
  ⟨⟨2058432850, 9663676416⟩, 30, [], 30⟩

theorem line1594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2058432850 9663676416 :=
  path (face J) hinv route1594 (by decide +kernel)

/-- n = 1787046 (mod 8388608): B = 2058677074 (mod 9663676416), clock 30, endpoint 247599458 + 1162261467 z. -/
def route1595 : Chain :=
  ⟨⟨2058677074, 9663676416⟩, 30, [], 30⟩

theorem line1595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2058677074 9663676416 :=
  path (face J) hinv route1595 (by decide +kernel)

/-- n = 1787106 (mod 8388608): B = 2058746194 (mod 9663676416), clock 30, endpoint 82535924 + 387420489 z. -/
def route1596 : Chain :=
  ⟨⟨2058746194, 9663676416⟩, 30, [], 30⟩

theorem line1596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2058746194 9663676416 :=
  path (face J) hinv route1596 (by decide +kernel)

/-- n = 1787518 (mod 8388608): B = 2059220818 (mod 9663676416), clock 30, endpoint 247664855 + 1162261467 z. -/
def route1597 : Chain :=
  ⟨⟨2059220818, 9663676416⟩, 30, [], 30⟩

theorem line1597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2059220818 9663676416 :=
  path (face J) hinv route1597 (by decide +kernel)

/-- n = 1787693 (mod 8388608): B = 2059422418 (mod 9663676416), clock 30, endpoint 27521012 + 129140163 z. -/
def route1598 : Chain :=
  ⟨⟨2059422418, 9663676416⟩, 30, [], 30⟩

theorem line1598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2059422418 9663676416 :=
  path (face J) hinv route1598 (by decide +kernel)

/-- n = 1788254 (mod 8388608): B = 2060068690 (mod 9663676416), clock 30, endpoint 743300489 + 3486784401 z. -/
def route1599 : Chain :=
  ⟨⟨2060068690, 9663676416⟩, 30, [], 30⟩

theorem line1599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2060068690 9663676416 :=
  path (face J) hinv route1599 (by decide +kernel)

/-- n = 1788355 (mod 8388608): B = 2060185042 (mod 9663676416), clock 30, endpoint 9177068 + 43046721 z. -/
def route1600 : Chain :=
  ⟨⟨2060185042, 9663676416⟩, 30, [], 30⟩

theorem line1600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2060185042 9663676416 :=
  path (face J) hinv route1600 (by decide +kernel)

/-- n = 1788816 (mod 8388608): B = 2060716114 (mod 9663676416), clock 30, endpoint 82614899 + 387420489 z. -/
def route1601 : Chain :=
  ⟨⟨2060716114, 9663676416⟩, 30, [], 30⟩

theorem line1601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2060716114 9663676416 :=
  path (face J) hinv route1601 (by decide +kernel)

/-- n = 1788945 (mod 8388608): B = 2060864722 (mod 9663676416), clock 30, endpoint 82620857 + 387420489 z. -/
def route1602 : Chain :=
  ⟨⟨2060864722, 9663676416⟩, 30, [], 30⟩

theorem line1602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2060864722 9663676416 :=
  path (face J) hinv route1602 (by decide +kernel)

/-- n = 1789059 (mod 8388608): B = 2060996050 (mod 9663676416), clock 30, endpoint 82626122 + 387420489 z. -/
def route1603 : Chain :=
  ⟨⟨2060996050, 9663676416⟩, 30, [], 30⟩

theorem line1603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2060996050 9663676416 :=
  path (face J) hinv route1603 (by decide +kernel)

/-- n = 1790802 (mod 8388608): B = 2063003986 (mod 9663676416), clock 30, endpoint 27568874 + 129140163 z. -/
def route1604 : Chain :=
  ⟨⟨2063003986, 9663676416⟩, 30, [], 30⟩

theorem line1604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2063003986 9663676416 :=
  path (face J) hinv route1604 (by decide +kernel)

/-- n = 1791043 (mod 8388608): B = 2063281618 (mod 9663676416), clock 30, endpoint 82717751 + 387420489 z. -/
def route1605 : Chain :=
  ⟨⟨2063281618, 9663676416⟩, 30, [], 30⟩

theorem line1605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2063281618 9663676416 :=
  path (face J) hinv route1605 (by decide +kernel)

/-- n = 1791567 (mod 8388608): B = 2063885266 (mod 9663676416), clock 30, endpoint 82741952 + 387420489 z. -/
def route1606 : Chain :=
  ⟨⟨2063885266, 9663676416⟩, 30, [], 30⟩

theorem line1606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2063885266 9663676416 :=
  path (face J) hinv route1606 (by decide +kernel)

/-- n = 1791727 (mod 8388608): B = 2064069586 (mod 9663676416), clock 30, endpoint 82749341 + 387420489 z. -/
def route1607 : Chain :=
  ⟨⟨2064069586, 9663676416⟩, 30, [], 30⟩

theorem line1607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2064069586 9663676416 :=
  path (face J) hinv route1607 (by decide +kernel)

/-- n = 1791807 (mod 8388608): B = 2064161746 (mod 9663676416), clock 30, endpoint 248259107 + 1162261467 z. -/
def route1608 : Chain :=
  ⟨⟨2064161746, 9663676416⟩, 30, [], 30⟩

theorem line1608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2064161746 9663676416 :=
  path (face J) hinv route1608 (by decide +kernel)

/-- n = 1791961 (mod 8388608): B = 2064339154 (mod 9663676416), clock 30, endpoint 82760150 + 387420489 z. -/
def route1609 : Chain :=
  ⟨⟨2064339154, 9663676416⟩, 30, [], 30⟩

theorem line1609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2064339154 9663676416 :=
  path (face J) hinv route1609 (by decide +kernel)

/-- n = 1792259 (mod 8388608): B = 2064682450 (mod 9663676416), clock 30, endpoint 82773911 + 387420489 z. -/
def route1610 : Chain :=
  ⟨⟨2064682450, 9663676416⟩, 30, [], 30⟩

theorem line1610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2064682450 9663676416 :=
  path (face J) hinv route1610 (by decide +kernel)

/-- n = 1792438 (mod 8388608): B = 2064888658 (mod 9663676416), clock 30, endpoint 248346533 + 1162261467 z. -/
def route1611 : Chain :=
  ⟨⟨2064888658, 9663676416⟩, 30, [], 30⟩

theorem line1611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2064888658 9663676416 :=
  path (face J) hinv route1611 (by decide +kernel)

/-- n = 1792453 (mod 8388608): B = 2064905938 (mod 9663676416), clock 30, endpoint 2235137510 + 10460353203 z. -/
def route1612 : Chain :=
  ⟨⟨2064905938, 9663676416⟩, 30, [], 30⟩

theorem line1612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2064905938 9663676416 :=
  path (face J) hinv route1612 (by decide +kernel)

/-- n = 1792563 (mod 8388608): B = 2065032658 (mod 9663676416), clock 30, endpoint 82787951 + 387420489 z. -/
def route1613 : Chain :=
  ⟨⟨2065032658, 9663676416⟩, 30, [], 30⟩

theorem line1613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2065032658 9663676416 :=
  path (face J) hinv route1613 (by decide +kernel)

/-- n = 1792639 (mod 8388608): B = 2065120210 (mod 9663676416), clock 30, endpoint 82791461 + 387420489 z. -/
def route1614 : Chain :=
  ⟨⟨2065120210, 9663676416⟩, 30, [], 30⟩

theorem line1614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2065120210 9663676416 :=
  path (face J) hinv route1614 (by decide +kernel)

/-- n = 1792776 (mod 8388608): B = 2065278034 (mod 9663676416), clock 30, endpoint 82797788 + 387420489 z. -/
def route1615 : Chain :=
  ⟨⟨2065278034, 9663676416⟩, 30, [], 30⟩

theorem line1615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2065278034 9663676416 :=
  path (face J) hinv route1615 (by decide +kernel)

/-- n = 1792822 (mod 8388608): B = 2065331026 (mod 9663676416), clock 30, endpoint 745199210 + 3486784401 z. -/
def route1616 : Chain :=
  ⟨⟨2065331026, 9663676416⟩, 30, [], 30⟩

theorem line1616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2065331026 9663676416 :=
  path (face J) hinv route1616 (by decide +kernel)

/-- n = 1793165 (mod 8388608): B = 2065726162 (mod 9663676416), clock 30, endpoint 27605252 + 129140163 z. -/
def route1617 : Chain :=
  ⟨⟨2065726162, 9663676416⟩, 30, [], 30⟩

theorem line1617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2065726162 9663676416 :=
  path (face J) hinv route1617 (by decide +kernel)

/-- n = 1793371 (mod 8388608): B = 2065963474 (mod 9663676416), clock 30, endpoint 9202808 + 43046721 z. -/
def route1618 : Chain :=
  ⟨⟨2065963474, 9663676416⟩, 30, [], 30⟩

theorem line1618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2065963474 9663676416 :=
  path (face J) hinv route1618 (by decide +kernel)

/-- n = 1793707 (mod 8388608): B = 2066350546 (mod 9663676416), clock 30, endpoint 248522357 + 1162261467 z. -/
def route1619 : Chain :=
  ⟨⟨2066350546, 9663676416⟩, 30, [], 30⟩

theorem line1619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2066350546 9663676416 :=
  path (face J) hinv route1619 (by decide +kernel)

/-- n = 1796153 (mod 8388608): B = 2069168338 (mod 9663676416), clock 30, endpoint 27651251 + 129140163 z. -/
def route1620 : Chain :=
  ⟨⟨2069168338, 9663676416⟩, 30, [], 30⟩

theorem line1620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2069168338 9663676416 :=
  path (face J) hinv route1620 (by decide +kernel)

/-- n = 1796455 (mod 8388608): B = 2069516242 (mod 9663676416), clock 30, endpoint 746709293 + 3486784401 z. -/
def route1621 : Chain :=
  ⟨⟨2069516242, 9663676416⟩, 30, [], 30⟩

theorem line1621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2069516242 9663676416 :=
  path (face J) hinv route1621 (by decide +kernel)

/-- n = 1796457 (mod 8388608): B = 2069518546 (mod 9663676416), clock 30, endpoint 27655931 + 129140163 z. -/
def route1622 : Chain :=
  ⟨⟨2069518546, 9663676416⟩, 30, [], 30⟩

theorem line1622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2069518546 9663676416 :=
  path (face J) hinv route1622 (by decide +kernel)

/-- n = 1797589 (mod 8388608): B = 2070822610 (mod 9663676416), clock 30, endpoint 9224453 + 43046721 z. -/
def route1623 : Chain :=
  ⟨⟨2070822610, 9663676416⟩, 30, [], 30⟩

theorem line1623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2070822610 9663676416 :=
  path (face J) hinv route1623 (by decide +kernel)

/-- n = 1797610 (mod 8388608): B = 2070846802 (mod 9663676416), clock 30, endpoint 83021042 + 387420489 z. -/
def route1624 : Chain :=
  ⟨⟨2070846802, 9663676416⟩, 30, [], 30⟩

theorem line1624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2070846802 9663676416 :=
  path (face J) hinv route1624 (by decide +kernel)

/-- n = 1797711 (mod 8388608): B = 2070963154 (mod 9663676416), clock 30, endpoint 27675236 + 129140163 z. -/
def route1625 : Chain :=
  ⟨⟨2070963154, 9663676416⟩, 30, [], 30⟩

theorem line1625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2070963154 9663676416 :=
  path (face J) hinv route1625 (by decide +kernel)

/-- n = 1797861 (mod 8388608): B = 2071135954 (mod 9663676416), clock 30, endpoint 747293708 + 3486784401 z. -/
def route1626 : Chain :=
  ⟨⟨2071135954, 9663676416⟩, 30, [], 30⟩

theorem line1626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2071135954 9663676416 :=
  path (face J) hinv route1626 (by decide +kernel)

/-- n = 1797876 (mod 8388608): B = 2071153234 (mod 9663676416), clock 30, endpoint 83033327 + 387420489 z. -/
def route1627 : Chain :=
  ⟨⟨2071153234, 9663676416⟩, 30, [], 30⟩

theorem line1627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2071153234 9663676416 :=
  path (face J) hinv route1627 (by decide +kernel)

/-- n = 1797952 (mod 8388608): B = 2071240786 (mod 9663676416), clock 30, endpoint 83036837 + 387420489 z. -/
def route1628 : Chain :=
  ⟨⟨2071240786, 9663676416⟩, 30, [], 30⟩

theorem line1628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2071240786 9663676416 :=
  path (face J) hinv route1628 (by decide +kernel)

/-- n = 1797989 (mod 8388608): B = 2071283410 (mod 9663676416), clock 30, endpoint 83038547 + 387420489 z. -/
def route1629 : Chain :=
  ⟨⟨2071283410, 9663676416⟩, 30, [], 30⟩

theorem line1629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2071283410 9663676416 :=
  path (face J) hinv route1629 (by decide +kernel)

/-- n = 1798066 (mod 8388608): B = 2071372114 (mod 9663676416), clock 30, endpoint 83042102 + 387420489 z. -/
def route1630 : Chain :=
  ⟨⟨2071372114, 9663676416⟩, 30, [], 30⟩

theorem line1630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2071372114 9663676416 :=
  path (face J) hinv route1630 (by decide +kernel)

/-- n = 1798136 (mod 8388608): B = 2071452754 (mod 9663676416), clock 30, endpoint 249136004 + 1162261467 z. -/
def route1631 : Chain :=
  ⟨⟨2071452754, 9663676416⟩, 30, [], 30⟩

theorem line1631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2071452754 9663676416 :=
  path (face J) hinv route1631 (by decide +kernel)

/-- n = 1798286 (mod 8388608): B = 2071625554 (mod 9663676416), clock 30, endpoint 83052263 + 387420489 z. -/
def route1632 : Chain :=
  ⟨⟨2071625554, 9663676416⟩, 30, [], 30⟩

theorem line1632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2071625554 9663676416 :=
  path (face J) hinv route1632 (by decide +kernel)

/-- n = 1798514 (mod 8388608): B = 2071888210 (mod 9663676416), clock 30, endpoint 83062793 + 387420489 z. -/
def route1633 : Chain :=
  ⟨⟨2071888210, 9663676416⟩, 30, [], 30⟩

theorem line1633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2071888210 9663676416 :=
  path (face J) hinv route1633 (by decide +kernel)

/-- n = 1798547 (mod 8388608): B = 2071926226 (mod 9663676416), clock 30, endpoint 27688106 + 129140163 z. -/
def route1634 : Chain :=
  ⟨⟨2071926226, 9663676416⟩, 30, [], 30⟩

theorem line1634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2071926226 9663676416 :=
  path (face J) hinv route1634 (by decide +kernel)

/-- n = 1798786 (mod 8388608): B = 2072201554 (mod 9663676416), clock 30, endpoint 747678188 + 3486784401 z. -/
def route1635 : Chain :=
  ⟨⟨2072201554, 9663676416⟩, 30, [], 30⟩

theorem line1635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2072201554 9663676416 :=
  path (face J) hinv route1635 (by decide +kernel)

/-- n = 1798962 (mod 8388608): B = 2072404306 (mod 9663676416), clock 30, endpoint 249250448 + 1162261467 z. -/
def route1636 : Chain :=
  ⟨⟨2072404306, 9663676416⟩, 30, [], 30⟩

theorem line1636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2072404306 9663676416 :=
  path (face J) hinv route1636 (by decide +kernel)

/-- n = 1799016 (mod 8388608): B = 2072466514 (mod 9663676416), clock 30, endpoint 83085977 + 387420489 z. -/
def route1637 : Chain :=
  ⟨⟨2072466514, 9663676416⟩, 30, [], 30⟩

theorem line1637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2072466514 9663676416 :=
  path (face J) hinv route1637 (by decide +kernel)

/-- n = 1799054 (mod 8388608): B = 2072510290 (mod 9663676416), clock 30, endpoint 83087732 + 387420489 z. -/
def route1638 : Chain :=
  ⟨⟨2072510290, 9663676416⟩, 30, [], 30⟩

theorem line1638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2072510290 9663676416 :=
  path (face J) hinv route1638 (by decide +kernel)

/-- n = 1799537 (mod 8388608): B = 2073066706 (mod 9663676416), clock 30, endpoint 249330116 + 1162261467 z. -/
def route1639 : Chain :=
  ⟨⟨2073066706, 9663676416⟩, 30, [], 30⟩

theorem line1639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2073066706 9663676416 :=
  path (face J) hinv route1639 (by decide +kernel)

/-- n = 1800308 (mod 8388608): B = 2073954898 (mod 9663676416), clock 30, endpoint 83145647 + 387420489 z. -/
def route1640 : Chain :=
  ⟨⟨2073954898, 9663676416⟩, 30, [], 30⟩

theorem line1640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2073954898 9663676416 :=
  path (face J) hinv route1640 (by decide +kernel)

/-- n = 1800536 (mod 8388608): B = 2074217554 (mod 9663676416), clock 30, endpoint 83156177 + 387420489 z. -/
def route1641 : Chain :=
  ⟨⟨2074217554, 9663676416⟩, 30, [], 30⟩

theorem line1641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2074217554 9663676416 :=
  path (face J) hinv route1641 (by decide +kernel)

/-- n = 1800568 (mod 8388608): B = 2074254418 (mod 9663676416), clock 30, endpoint 27719219 + 129140163 z. -/
def route1642 : Chain :=
  ⟨⟨2074254418, 9663676416⟩, 30, [], 30⟩

theorem line1642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2074254418 9663676416 :=
  path (face J) hinv route1642 (by decide +kernel)

/-- n = 1801047 (mod 8388608): B = 2074806226 (mod 9663676416), clock 30, endpoint 249539330 + 1162261467 z. -/
def route1643 : Chain :=
  ⟨⟨2074806226, 9663676416⟩, 30, [], 30⟩

theorem line1643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2074806226 9663676416 :=
  path (face J) hinv route1643 (by decide +kernel)

/-- n = 1801471 (mod 8388608): B = 2075294674 (mod 9663676416), clock 30, endpoint 83199359 + 387420489 z. -/
def route1644 : Chain :=
  ⟨⟨2075294674, 9663676416⟩, 30, [], 30⟩

theorem line1644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2075294674 9663676416 :=
  path (face J) hinv route1644 (by decide +kernel)

/-- n = 1801475 (mod 8388608): B = 2075299282 (mod 9663676416), clock 30, endpoint 249598631 + 1162261467 z. -/
def route1645 : Chain :=
  ⟨⟨2075299282, 9663676416⟩, 30, [], 30⟩

theorem line1645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2075299282 9663676416 :=
  path (face J) hinv route1645 (by decide +kernel)

/-- n = 1801775 (mod 8388608): B = 2075644882 (mod 9663676416), clock 30, endpoint 83213399 + 387420489 z. -/
def route1646 : Chain :=
  ⟨⟨2075644882, 9663676416⟩, 30, [], 30⟩

theorem line1646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2075644882 9663676416 :=
  path (face J) hinv route1646 (by decide +kernel)

/-- n = 1802302 (mod 8388608): B = 2076251986 (mod 9663676416), clock 30, endpoint 27745913 + 129140163 z. -/
def route1647 : Chain :=
  ⟨⟨2076251986, 9663676416⟩, 30, [], 30⟩

theorem line1647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2076251986 9663676416 :=
  path (face J) hinv route1647 (by decide +kernel)

/-- n = 1802378 (mod 8388608): B = 2076339538 (mod 9663676416), clock 30, endpoint 27747083 + 129140163 z. -/
def route1648 : Chain :=
  ⟨⟨2076339538, 9663676416⟩, 30, [], 30⟩

theorem line1648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2076339538 9663676416 :=
  path (face J) hinv route1648 (by decide +kernel)

/-- n = 1802547 (mod 8388608): B = 2076534226 (mod 9663676416), clock 30, endpoint 2247724424 + 10460353203 z. -/
def route1649 : Chain :=
  ⟨⟨2076534226, 9663676416⟩, 30, [], 30⟩

theorem line1649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2076534226 9663676416 :=
  path (face J) hinv route1649 (by decide +kernel)

/-- n = 1802790 (mod 8388608): B = 2076814162 (mod 9663676416), clock 30, endpoint 249780827 + 1162261467 z. -/
def route1650 : Chain :=
  ⟨⟨2076814162, 9663676416⟩, 30, [], 30⟩

theorem line1650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2076814162 9663676416 :=
  path (face J) hinv route1650 (by decide +kernel)

/-- n = 1802894 (mod 8388608): B = 2076933970 (mod 9663676416), clock 30, endpoint 249795236 + 1162261467 z. -/
def route1651 : Chain :=
  ⟨⟨2076933970, 9663676416⟩, 30, [], 30⟩

theorem line1651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2076933970 9663676416 :=
  path (face J) hinv route1651 (by decide +kernel)

/-- n = 1803008 (mod 8388608): B = 2077065298 (mod 9663676416), clock 30, endpoint 249811031 + 1162261467 z. -/
def route1652 : Chain :=
  ⟨⟨2077065298, 9663676416⟩, 30, [], 30⟩

theorem line1652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2077065298 9663676416 :=
  path (face J) hinv route1652 (by decide +kernel)

/-- n = 1803100 (mod 8388608): B = 2077171282 (mod 9663676416), clock 30, endpoint 27758198 + 129140163 z. -/
def route1653 : Chain :=
  ⟨⟨2077171282, 9663676416⟩, 30, [], 30⟩

theorem line1653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2077171282 9663676416 :=
  path (face J) hinv route1653 (by decide +kernel)

/-- n = 1803155 (mod 8388608): B = 2077234642 (mod 9663676416), clock 30, endpoint 20236343258 + 94143178827 z. -/
def route1654 : Chain :=
  ⟨⟨2077234642, 9663676416⟩, 30, [], 30⟩

theorem line1654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2077234642 9663676416 :=
  path (face J) hinv route1654 (by decide +kernel)

/-- n = 1803646 (mod 8388608): B = 2077800274 (mod 9663676416), clock 30, endpoint 27766604 + 129140163 z. -/
def route1655 : Chain :=
  ⟨⟨2077800274, 9663676416⟩, 30, [], 30⟩

theorem line1655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2077800274 9663676416 :=
  path (face J) hinv route1655 (by decide +kernel)

/-- n = 1804272 (mod 8388608): B = 2078521426 (mod 9663676416), clock 30, endpoint 249986162 + 1162261467 z. -/
def route1656 : Chain :=
  ⟨⟨2078521426, 9663676416⟩, 30, [], 30⟩

theorem line1656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2078521426 9663676416 :=
  path (face J) hinv route1656 (by decide +kernel)

/-- n = 1804418 (mod 8388608): B = 2078689618 (mod 9663676416), clock 30, endpoint 750019169 + 3486784401 z. -/
def route1657 : Chain :=
  ⟨⟨2078689618, 9663676416⟩, 30, [], 30⟩

theorem line1657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2078689618 9663676416 :=
  path (face J) hinv route1657 (by decide +kernel)

/-- n = 1804429 (mod 8388608): B = 2078702290 (mod 9663676416), clock 30, endpoint 9259553 + 43046721 z. -/
def route1658 : Chain :=
  ⟨⟨2078702290, 9663676416⟩, 30, [], 30⟩

theorem line1658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2078702290 9663676416 :=
  path (face J) hinv route1658 (by decide +kernel)

/-- n = 1805207 (mod 8388608): B = 2079598546 (mod 9663676416), clock 30, endpoint 2251041374 + 10460353203 z. -/
def route1659 : Chain :=
  ⟨⟨2079598546, 9663676416⟩, 30, [], 30⟩

theorem line1659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2079598546 9663676416 :=
  path (face J) hinv route1659 (by decide +kernel)

/-- n = 1806064 (mod 8388608): B = 2080585810 (mod 9663676416), clock 30, endpoint 27803828 + 129140163 z. -/
def route1660 : Chain :=
  ⟨⟨2080585810, 9663676416⟩, 30, [], 30⟩

theorem line1660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2080585810 9663676416 :=
  path (face J) hinv route1660 (by decide +kernel)

/-- n = 1806145 (mod 8388608): B = 2080679122 (mod 9663676416), clock 30, endpoint 83415224 + 387420489 z. -/
def route1661 : Chain :=
  ⟨⟨2080679122, 9663676416⟩, 30, [], 30⟩

theorem line1661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2080679122 9663676416 :=
  path (face J) hinv route1661 (by decide +kernel)

/-- n = 1806875 (mod 8388608): B = 2081520082 (mod 9663676416), clock 30, endpoint 83448938 + 387420489 z. -/
def route1662 : Chain :=
  ⟨⟨2081520082, 9663676416⟩, 30, [], 30⟩

theorem line1662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2081520082 9663676416 :=
  path (face J) hinv route1662 (by decide +kernel)

/-- n = 1807102 (mod 8388608): B = 2081781586 (mod 9663676416), clock 30, endpoint 83459423 + 387420489 z. -/
def route1663 : Chain :=
  ⟨⟨2081781586, 9663676416⟩, 30, [], 30⟩

theorem line1663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2081781586 9663676416 :=
  path (face J) hinv route1663 (by decide +kernel)

/-- n = 1807103 (mod 8388608): B = 2081782738 (mod 9663676416), clock 30, endpoint 83459468 + 387420489 z. -/
def route1664 : Chain :=
  ⟨⟨2081782738, 9663676416⟩, 30, [], 30⟩

theorem line1664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2081782738 9663676416 :=
  path (face J) hinv route1664 (by decide +kernel)

/-- n = 1807358 (mod 8388608): B = 2082076498 (mod 9663676416), clock 30, endpoint 250413734 + 1162261467 z. -/
def route1665 : Chain :=
  ⟨⟨2082076498, 9663676416⟩, 30, [], 30⟩

theorem line1665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2082076498 9663676416 :=
  path (face J) hinv route1665 (by decide +kernel)

/-- n = 1807430 (mod 8388608): B = 2082159442 (mod 9663676416), clock 30, endpoint 751271132 + 3486784401 z. -/
def route1666 : Chain :=
  ⟨⟨2082159442, 9663676416⟩, 30, [], 30⟩

theorem line1666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2082159442 9663676416 :=
  path (face J) hinv route1666 (by decide +kernel)

/-- n = 1807743 (mod 8388608): B = 2082520018 (mod 9663676416), clock 30, endpoint 27829676 + 129140163 z. -/
def route1667 : Chain :=
  ⟨⟨2082520018, 9663676416⟩, 30, [], 30⟩

theorem line1667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2082520018 9663676416 :=
  path (face J) hinv route1667 (by decide +kernel)

/-- n = 1808085 (mod 8388608): B = 2082914002 (mod 9663676416), clock 30, endpoint 27834941 + 129140163 z. -/
def route1668 : Chain :=
  ⟨⟨2082914002, 9663676416⟩, 30, [], 30⟩

theorem line1668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2082914002 9663676416 :=
  path (face J) hinv route1668 (by decide +kernel)

/-- n = 1808551 (mod 8388608): B = 2083450834 (mod 9663676416), clock 30, endpoint 250579028 + 1162261467 z. -/
def route1669 : Chain :=
  ⟨⟨2083450834, 9663676416⟩, 30, [], 30⟩

theorem line1669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2083450834 9663676416 :=
  path (face J) hinv route1669 (by decide +kernel)

/-- n = 1808722 (mod 8388608): B = 2083647826 (mod 9663676416), clock 30, endpoint 83534240 + 387420489 z. -/
def route1670 : Chain :=
  ⟨⟨2083647826, 9663676416⟩, 30, [], 30⟩

theorem line1670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2083647826 9663676416 :=
  path (face J) hinv route1670 (by decide +kernel)

/-- n = 1808950 (mod 8388608): B = 2083910482 (mod 9663676416), clock 30, endpoint 83544770 + 387420489 z. -/
def route1671 : Chain :=
  ⟨⟨2083910482, 9663676416⟩, 30, [], 30⟩

theorem line1671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2083910482 9663676416 :=
  path (face J) hinv route1671 (by decide +kernel)

/-- n = 1808997 (mod 8388608): B = 2083964626 (mod 9663676416), clock 30, endpoint 27848981 + 129140163 z. -/
def route1672 : Chain :=
  ⟨⟨2083964626, 9663676416⟩, 30, [], 30⟩

theorem line1672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2083964626 9663676416 :=
  path (face J) hinv route1672 (by decide +kernel)

/-- n = 1809176 (mod 8388608): B = 2084170834 (mod 9663676416), clock 30, endpoint 751996865 + 3486784401 z. -/
def route1673 : Chain :=
  ⟨⟨2084170834, 9663676416⟩, 30, [], 30⟩

theorem line1673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2084170834 9663676416 :=
  path (face J) hinv route1673 (by decide +kernel)

/-- n = 1809182 (mod 8388608): B = 2084177746 (mod 9663676416), clock 30, endpoint 250666454 + 1162261467 z. -/
def route1674 : Chain :=
  ⟨⟨2084177746, 9663676416⟩, 30, [], 30⟩

theorem line1674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2084177746 9663676416 :=
  path (face J) hinv route1674 (by decide +kernel)

/-- n = 1809895 (mod 8388608): B = 2084999122 (mod 9663676416), clock 30, endpoint 250765247 + 1162261467 z. -/
def route1675 : Chain :=
  ⟨⟨2084999122, 9663676416⟩, 30, [], 30⟩

theorem line1675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2084999122 9663676416 :=
  path (face J) hinv route1675 (by decide +kernel)

/-- n = 1810511 (mod 8388608): B = 2085708754 (mod 9663676416), clock 30, endpoint 752551769 + 3486784401 z. -/
def route1676 : Chain :=
  ⟨⟨2085708754, 9663676416⟩, 30, [], 30⟩

theorem line1676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2085708754 9663676416 :=
  path (face J) hinv route1676 (by decide +kernel)

/-- n = 1810565 (mod 8388608): B = 2085770962 (mod 9663676416), clock 30, endpoint 250858073 + 1162261467 z. -/
def route1677 : Chain :=
  ⟨⟨2085770962, 9663676416⟩, 30, [], 30⟩

theorem line1677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2085770962 9663676416 :=
  path (face J) hinv route1677 (by decide +kernel)

/-- n = 1810953 (mod 8388608): B = 2086217938 (mod 9663676416), clock 30, endpoint 250911830 + 1162261467 z. -/
def route1678 : Chain :=
  ⟨⟨2086217938, 9663676416⟩, 30, [], 30⟩

theorem line1678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2086217938 9663676416 :=
  path (face J) hinv route1678 (by decide +kernel)

/-- n = 1811027 (mod 8388608): B = 2086303186 (mod 9663676416), clock 30, endpoint 9293411 + 43046721 z. -/
def route1679 : Chain :=
  ⟨⟨2086303186, 9663676416⟩, 30, [], 30⟩

theorem line1679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2086303186 9663676416 :=
  path (face J) hinv route1679 (by decide +kernel)

/-- n = 1811598 (mod 8388608): B = 2086960978 (mod 9663676416), clock 30, endpoint 753003587 + 3486784401 z. -/
def route1680 : Chain :=
  ⟨⟨2086960978, 9663676416⟩, 30, [], 30⟩

theorem line1680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2086960978 9663676416 :=
  path (face J) hinv route1680 (by decide +kernel)

/-- n = 1811847 (mod 8388608): B = 2087247826 (mod 9663676416), clock 30, endpoint 27892856 + 129140163 z. -/
def route1681 : Chain :=
  ⟨⟨2087247826, 9663676416⟩, 30, [], 30⟩

theorem line1681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2087247826 9663676416 :=
  path (face J) hinv route1681 (by decide +kernel)

/-- n = 1812287 (mod 8388608): B = 2087754706 (mod 9663676416), clock 30, endpoint 753289976 + 3486784401 z. -/
def route1682 : Chain :=
  ⟨⟨2087754706, 9663676416⟩, 30, [], 30⟩

theorem line1682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2087754706 9663676416 :=
  path (face J) hinv route1682 (by decide +kernel)

/-- n = 1812327 (mod 8388608): B = 2087800786 (mod 9663676416), clock 30, endpoint 27900245 + 129140163 z. -/
def route1683 : Chain :=
  ⟨⟨2087800786, 9663676416⟩, 30, [], 30⟩

theorem line1683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2087800786 9663676416 :=
  path (face J) hinv route1683 (by decide +kernel)

/-- n = 1812453 (mod 8388608): B = 2087945938 (mod 9663676416), clock 30, endpoint 83706554 + 387420489 z. -/
def route1684 : Chain :=
  ⟨⟨2087945938, 9663676416⟩, 30, [], 30⟩

theorem line1684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2087945938 9663676416 :=
  path (face J) hinv route1684 (by decide +kernel)

/-- n = 1813130 (mod 8388608): B = 2088725842 (mod 9663676416), clock 30, endpoint 83737820 + 387420489 z. -/
def route1685 : Chain :=
  ⟨⟨2088725842, 9663676416⟩, 30, [], 30⟩

theorem line1685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2088725842 9663676416 :=
  path (face J) hinv route1685 (by decide +kernel)

/-- n = 1813192 (mod 8388608): B = 2088797266 (mod 9663676416), clock 30, endpoint 251222048 + 1162261467 z. -/
def route1686 : Chain :=
  ⟨⟨2088797266, 9663676416⟩, 30, [], 30⟩

theorem line1686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2088797266 9663676416 :=
  path (face J) hinv route1686 (by decide +kernel)

/-- n = 1813602 (mod 8388608): B = 2089269586 (mod 9663676416), clock 30, endpoint 753836564 + 3486784401 z. -/
def route1687 : Chain :=
  ⟨⟨2089269586, 9663676416⟩, 30, [], 30⟩

theorem line1687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2089269586 9663676416 :=
  path (face J) hinv route1687 (by decide +kernel)

/-- n = 1813860 (mod 8388608): B = 2089566802 (mod 9663676416), clock 30, endpoint 83771534 + 387420489 z. -/
def route1688 : Chain :=
  ⟨⟨2089566802, 9663676416⟩, 30, [], 30⟩

theorem line1688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2089566802 9663676416 :=
  path (face J) hinv route1688 (by decide +kernel)

/-- n = 1813902 (mod 8388608): B = 2089615186 (mod 9663676416), clock 30, endpoint 251320421 + 1162261467 z. -/
def route1689 : Chain :=
  ⟨⟨2089615186, 9663676416⟩, 30, [], 30⟩

theorem line1689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2089615186 9663676416 :=
  path (face J) hinv route1689 (by decide +kernel)

/-- n = 1814118 (mod 8388608): B = 2089864018 (mod 9663676416), clock 30, endpoint 83783450 + 387420489 z. -/
def route1690 : Chain :=
  ⟨⟨2089864018, 9663676416⟩, 30, [], 30⟩

theorem line1690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2089864018 9663676416 :=
  path (face J) hinv route1690 (by decide +kernel)

/-- n = 1814244 (mod 8388608): B = 2090009170 (mod 9663676416), clock 30, endpoint 251367806 + 1162261467 z. -/
def route1691 : Chain :=
  ⟨⟨2090009170, 9663676416⟩, 30, [], 30⟩

theorem line1691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2090009170 9663676416 :=
  path (face J) hinv route1691 (by decide +kernel)

/-- n = 1814430 (mod 8388608): B = 2090223442 (mod 9663676416), clock 30, endpoint 83797859 + 387420489 z. -/
def route1692 : Chain :=
  ⟨⟨2090223442, 9663676416⟩, 30, [], 30⟩

theorem line1692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2090223442 9663676416 :=
  path (face J) hinv route1692 (by decide +kernel)

/-- n = 1814680 (mod 8388608): B = 2090511442 (mod 9663676416), clock 30, endpoint 251428214 + 1162261467 z. -/
def route1693 : Chain :=
  ⟨⟨2090511442, 9663676416⟩, 30, [], 30⟩

theorem line1693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2090511442 9663676416 :=
  path (face J) hinv route1693 (by decide +kernel)

/-- n = 1814776 (mod 8388608): B = 2090622034 (mod 9663676416), clock 30, endpoint 251441516 + 1162261467 z. -/
def route1694 : Chain :=
  ⟨⟨2090622034, 9663676416⟩, 30, [], 30⟩

theorem line1694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2090622034 9663676416 :=
  path (face J) hinv route1694 (by decide +kernel)

/-- n = 1814848 (mod 8388608): B = 2090704978 (mod 9663676416), clock 30, endpoint 83817164 + 387420489 z. -/
def route1695 : Chain :=
  ⟨⟨2090704978, 9663676416⟩, 30, [], 30⟩

theorem line1695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2090704978 9663676416 :=
  path (face J) hinv route1695 (by decide +kernel)

/-- n = 1815103 (mod 8388608): B = 2090998738 (mod 9663676416), clock 30, endpoint 251486822 + 1162261467 z. -/
def route1696 : Chain :=
  ⟨⟨2090998738, 9663676416⟩, 30, [], 30⟩

theorem line1696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2090998738 9663676416 :=
  path (face J) hinv route1696 (by decide +kernel)

/-- n = 1815291 (mod 8388608): B = 2091215314 (mod 9663676416), clock 30, endpoint 27945875 + 129140163 z. -/
def route1697 : Chain :=
  ⟨⟨2091215314, 9663676416⟩, 30, [], 30⟩

theorem line1697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2091215314 9663676416 :=
  path (face J) hinv route1697 (by decide +kernel)

/-- n = 1815380 (mod 8388608): B = 2091317842 (mod 9663676416), clock 30, endpoint 83841734 + 387420489 z. -/
def route1698 : Chain :=
  ⟨⟨2091317842, 9663676416⟩, 30, [], 30⟩

theorem line1698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2091317842 9663676416 :=
  path (face J) hinv route1698 (by decide +kernel)

/-- n = 1815384 (mod 8388608): B = 2091322450 (mod 9663676416), clock 30, endpoint 251525756 + 1162261467 z. -/
def route1699 : Chain :=
  ⟨⟨2091322450, 9663676416⟩, 30, [], 30⟩

theorem line1699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2091322450 9663676416 :=
  path (face J) hinv route1699 (by decide +kernel)

/-- n = 1815559 (mod 8388608): B = 2091524050 (mod 9663676416), clock 30, endpoint 251550002 + 1162261467 z. -/
def route1700 : Chain :=
  ⟨⟨2091524050, 9663676416⟩, 30, [], 30⟩

theorem line1700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2091524050 9663676416 :=
  path (face J) hinv route1700 (by decide +kernel)

/-- n = 1815631 (mod 8388608): B = 2091606994 (mod 9663676416), clock 30, endpoint 754679936 + 3486784401 z. -/
def route1701 : Chain :=
  ⟨⟨2091606994, 9663676416⟩, 30, [], 30⟩

theorem line1701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2091606994 9663676416 :=
  path (face J) hinv route1701 (by decide +kernel)

/-- n = 1815922 (mod 8388608): B = 2091942226 (mod 9663676416), clock 30, endpoint 9318530 + 43046721 z. -/
def route1702 : Chain :=
  ⟨⟨2091942226, 9663676416⟩, 30, [], 30⟩

theorem line1702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2091942226 9663676416 :=
  path (face J) hinv route1702 (by decide +kernel)

/-- n = 1816155 (mod 8388608): B = 2092210642 (mod 9663676416), clock 30, endpoint 83877527 + 387420489 z. -/
def route1703 : Chain :=
  ⟨⟨2092210642, 9663676416⟩, 30, [], 30⟩

theorem line1703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2092210642 9663676416 :=
  path (face J) hinv route1703 (by decide +kernel)

/-- n = 1816554 (mod 8388608): B = 2092670290 (mod 9663676416), clock 30, endpoint 251687861 + 1162261467 z. -/
def route1704 : Chain :=
  ⟨⟨2092670290, 9663676416⟩, 30, [], 30⟩

theorem line1704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2092670290 9663676416 :=
  path (face J) hinv route1704 (by decide +kernel)

/-- n = 1816756 (mod 8388608): B = 2092902994 (mod 9663676416), clock 30, endpoint 27968429 + 129140163 z. -/
def route1705 : Chain :=
  ⟨⟨2092902994, 9663676416⟩, 30, [], 30⟩

theorem line1705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2092902994 9663676416 :=
  path (face J) hinv route1705 (by decide +kernel)

/-- n = 1817183 (mod 8388608): B = 2093394898 (mod 9663676416), clock 30, endpoint 251775011 + 1162261467 z. -/
def route1706 : Chain :=
  ⟨⟨2093394898, 9663676416⟩, 30, [], 30⟩

theorem line1706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2093394898 9663676416 :=
  path (face J) hinv route1706 (by decide +kernel)

/-- n = 1818194 (mod 8388608): B = 2094559570 (mod 9663676416), clock 30, endpoint 251915087 + 1162261467 z. -/
def route1707 : Chain :=
  ⟨⟨2094559570, 9663676416⟩, 30, [], 30⟩

theorem line1707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2094559570 9663676416 :=
  path (face J) hinv route1707 (by decide +kernel)

/-- n = 1818215 (mod 8388608): B = 2094583762 (mod 9663676416), clock 30, endpoint 83972666 + 387420489 z. -/
def route1708 : Chain :=
  ⟨⟨2094583762, 9663676416⟩, 30, [], 30⟩

theorem line1708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2094583762 9663676416 :=
  path (face J) hinv route1708 (by decide +kernel)

/-- n = 1818322 (mod 8388608): B = 2094707026 (mod 9663676416), clock 30, endpoint 755798465 + 3486784401 z. -/
def route1709 : Chain :=
  ⟨⟨2094707026, 9663676416⟩, 30, [], 30⟩

theorem line1709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2094707026 9663676416 :=
  path (face J) hinv route1709 (by decide +kernel)

/-- n = 1818430 (mod 8388608): B = 2094831442 (mod 9663676416), clock 30, endpoint 9331400 + 43046721 z. -/
def route1710 : Chain :=
  ⟨⟨2094831442, 9663676416⟩, 30, [], 30⟩

theorem line1710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2094831442 9663676416 :=
  path (face J) hinv route1710 (by decide +kernel)

/-- n = 1818481 (mod 8388608): B = 2094890194 (mod 9663676416), clock 30, endpoint 83984951 + 387420489 z. -/
def route1711 : Chain :=
  ⟨⟨2094890194, 9663676416⟩, 30, [], 30⟩

theorem line1711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2094890194 9663676416 :=
  path (face J) hinv route1711 (by decide +kernel)

/-- n = 1818688 (mod 8388608): B = 2095128658 (mod 9663676416), clock 30, endpoint 251983532 + 1162261467 z. -/
def route1712 : Chain :=
  ⟨⟨2095128658, 9663676416⟩, 30, [], 30⟩

theorem line1712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2095128658 9663676416 :=
  path (face J) hinv route1712 (by decide +kernel)

/-- n = 1819697 (mod 8388608): B = 2096291026 (mod 9663676416), clock 30, endpoint 84041111 + 387420489 z. -/
def route1713 : Chain :=
  ⟨⟨2096291026, 9663676416⟩, 30, [], 30⟩

theorem line1713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2096291026 9663676416 :=
  path (face J) hinv route1713 (by decide +kernel)

/-- n = 1819946 (mod 8388608): B = 2096577874 (mod 9663676416), clock 30, endpoint 756473492 + 3486784401 z. -/
def route1714 : Chain :=
  ⟨⟨2096577874, 9663676416⟩, 30, [], 30⟩

theorem line1714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2096577874 9663676416 :=
  path (face J) hinv route1714 (by decide +kernel)

/-- n = 1820035 (mod 8388608): B = 2096680402 (mod 9663676416), clock 30, endpoint 252170162 + 1162261467 z. -/
def route1715 : Chain :=
  ⟨⟨2096680402, 9663676416⟩, 30, [], 30⟩

theorem line1715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2096680402 9663676416 :=
  path (face J) hinv route1715 (by decide +kernel)

/-- n = 1820457 (mod 8388608): B = 2097166546 (mod 9663676416), clock 30, endpoint 84076211 + 387420489 z. -/
def route1716 : Chain :=
  ⟨⟨2097166546, 9663676416⟩, 30, [], 30⟩

theorem line1716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2097166546 9663676416 :=
  path (face J) hinv route1716 (by decide +kernel)

/-- n = 1821110 (mod 8388608): B = 2097918802 (mod 9663676416), clock 30, endpoint 84106370 + 387420489 z. -/
def route1717 : Chain :=
  ⟨⟨2097918802, 9663676416⟩, 30, [], 30⟩

theorem line1717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2097918802 9663676416 :=
  path (face J) hinv route1717 (by decide +kernel)

/-- n = 1822055 (mod 8388608): B = 2099007442 (mod 9663676416), clock 30, endpoint 252450038 + 1162261467 z. -/
def route1718 : Chain :=
  ⟨⟨2099007442, 9663676416⟩, 30, [], 30⟩

theorem line1718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2099007442 9663676416 :=
  path (face J) hinv route1718 (by decide +kernel)

/-- n = 1822078 (mod 8388608): B = 2099033938 (mod 9663676416), clock 30, endpoint 9350120 + 43046721 z. -/
def route1719 : Chain :=
  ⟨⟨2099033938, 9663676416⟩, 30, [], 30⟩

theorem line1719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2099033938 9663676416 :=
  path (face J) hinv route1719 (by decide +kernel)

/-- n = 1822214 (mod 8388608): B = 2099190610 (mod 9663676416), clock 30, endpoint 28052453 + 129140163 z. -/
def route1720 : Chain :=
  ⟨⟨2099190610, 9663676416⟩, 30, [], 30⟩

theorem line1720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2099190610 9663676416 :=
  path (face J) hinv route1720 (by decide +kernel)

/-- n = 1822534 (mod 8388608): B = 2099559250 (mod 9663676416), clock 30, endpoint 9352460 + 43046721 z. -/
def route1721 : Chain :=
  ⟨⟨2099559250, 9663676416⟩, 30, [], 30⟩

theorem line1721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2099559250 9663676416 :=
  path (face J) hinv route1721 (by decide +kernel)

/-- n = 1822547 (mod 8388608): B = 2099574226 (mod 9663676416), clock 30, endpoint 84172736 + 387420489 z. -/
def route1722 : Chain :=
  ⟨⟨2099574226, 9663676416⟩, 30, [], 30⟩

theorem line1722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2099574226 9663676416 :=
  path (face J) hinv route1722 (by decide +kernel)

/-- n = 1823114 (mod 8388608): B = 2100227410 (mod 9663676416), clock 30, endpoint 252596765 + 1162261467 z. -/
def route1723 : Chain :=
  ⟨⟨2100227410, 9663676416⟩, 30, [], 30⟩

theorem line1723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2100227410 9663676416 :=
  path (face J) hinv route1723 (by decide +kernel)

/-- n = 1823155 (mod 8388608): B = 2100274642 (mod 9663676416), clock 30, endpoint 84200816 + 387420489 z. -/
def route1724 : Chain :=
  ⟨⟨2100274642, 9663676416⟩, 30, [], 30⟩

theorem line1724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2100274642 9663676416 :=
  path (face J) hinv route1724 (by decide +kernel)

/-- n = 1823239 (mod 8388608): B = 2100371410 (mod 9663676416), clock 30, endpoint 84204695 + 387420489 z. -/
def route1725 : Chain :=
  ⟨⟨2100371410, 9663676416⟩, 30, [], 30⟩

theorem line1725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2100371410 9663676416 :=
  path (face J) hinv route1725 (by decide +kernel)

/-- n = 1823461 (mod 8388608): B = 2100627154 (mod 9663676416), clock 30, endpoint 28071650 + 129140163 z. -/
def route1726 : Chain :=
  ⟨⟨2100627154, 9663676416⟩, 30, [], 30⟩

theorem line1726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2100627154 9663676416 :=
  path (face J) hinv route1726 (by decide +kernel)

/-- n = 1823923 (mod 8388608): B = 2101159378 (mod 9663676416), clock 30, endpoint 84236285 + 387420489 z. -/
def route1727 : Chain :=
  ⟨⟨2101159378, 9663676416⟩, 30, [], 30⟩

theorem line1727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2101159378 9663676416 :=
  path (face J) hinv route1727 (by decide +kernel)

/-- n = 1824123 (mod 8388608): B = 2101389778 (mod 9663676416), clock 30, endpoint 9360614 + 43046721 z. -/
def route1728 : Chain :=
  ⟨⟨2101389778, 9663676416⟩, 30, [], 30⟩

theorem line1728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2101389778 9663676416 :=
  path (face J) hinv route1728 (by decide +kernel)

/-- n = 1824485 (mod 8388608): B = 2101806802 (mod 9663676416), clock 30, endpoint 84262241 + 387420489 z. -/
def route1729 : Chain :=
  ⟨⟨2101806802, 9663676416⟩, 30, [], 30⟩

theorem line1729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2101806802 9663676416 :=
  path (face J) hinv route1729 (by decide +kernel)

/-- n = 1825010 (mod 8388608): B = 2102411602 (mod 9663676416), clock 30, endpoint 84286487 + 387420489 z. -/
def route1730 : Chain :=
  ⟨⟨2102411602, 9663676416⟩, 30, [], 30⟩

theorem line1730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2102411602 9663676416 :=
  path (face J) hinv route1730 (by decide +kernel)

/-- n = 1825511 (mod 8388608): B = 2102988754 (mod 9663676416), clock 30, endpoint 84309626 + 387420489 z. -/
def route1731 : Chain :=
  ⟨⟨2102988754, 9663676416⟩, 30, [], 30⟩

theorem line1731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2102988754 9663676416 :=
  path (face J) hinv route1731 (by decide +kernel)

/-- n = 1825830 (mod 8388608): B = 2103356242 (mod 9663676416), clock 30, endpoint 252973073 + 1162261467 z. -/
def route1732 : Chain :=
  ⟨⟨2103356242, 9663676416⟩, 30, [], 30⟩

theorem line1732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2103356242 9663676416 :=
  path (face J) hinv route1732 (by decide +kernel)

/-- n = 1825835 (mod 8388608): B = 2103362002 (mod 9663676416), clock 30, endpoint 252973766 + 1162261467 z. -/
def route1733 : Chain :=
  ⟨⟨2103362002, 9663676416⟩, 30, [], 30⟩

theorem line1733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2103362002 9663676416 :=
  path (face J) hinv route1733 (by decide +kernel)

/-- n = 1826367 (mod 8388608): B = 2103974866 (mod 9663676416), clock 30, endpoint 253047476 + 1162261467 z. -/
def route1734 : Chain :=
  ⟨⟨2103974866, 9663676416⟩, 30, [], 30⟩

theorem line1734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2103974866 9663676416 :=
  path (face J) hinv route1734 (by decide +kernel)

/-- n = 1826639 (mod 8388608): B = 2104288210 (mod 9663676416), clock 30, endpoint 28120574 + 129140163 z. -/
def route1735 : Chain :=
  ⟨⟨2104288210, 9663676416⟩, 30, [], 30⟩

theorem line1735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2104288210 9663676416 :=
  path (face J) hinv route1735 (by decide +kernel)

/-- n = 1826887 (mod 8388608): B = 2104573906 (mod 9663676416), clock 30, endpoint 9374798 + 43046721 z. -/
def route1736 : Chain :=
  ⟨⟨2104573906, 9663676416⟩, 30, [], 30⟩

theorem line1736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2104573906 9663676416 :=
  path (face J) hinv route1736 (by decide +kernel)

/-- n = 1827393 (mod 8388608): B = 2105156818 (mod 9663676416), clock 30, endpoint 253189631 + 1162261467 z. -/
def route1737 : Chain :=
  ⟨⟨2105156818, 9663676416⟩, 30, [], 30⟩

theorem line1737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2105156818 9663676416 :=
  path (face J) hinv route1737 (by decide +kernel)

/-- n = 1827475 (mod 8388608): B = 2105251282 (mod 9663676416), clock 30, endpoint 28133444 + 129140163 z. -/
def route1738 : Chain :=
  ⟨⟨2105251282, 9663676416⟩, 30, [], 30⟩

theorem line1738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2105251282 9663676416 :=
  path (face J) hinv route1738 (by decide +kernel)

/-- n = 1827891 (mod 8388608): B = 2105730514 (mod 9663676416), clock 30, endpoint 759775889 + 3486784401 z. -/
def route1739 : Chain :=
  ⟨⟨2105730514, 9663676416⟩, 30, [], 30⟩

theorem line1739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2105730514 9663676416 :=
  path (face J) hinv route1739 (by decide +kernel)

/-- n = 1828225 (mod 8388608): B = 2106115282 (mod 9663676416), clock 30, endpoint 84434969 + 387420489 z. -/
def route1740 : Chain :=
  ⟨⟨2106115282, 9663676416⟩, 30, [], 30⟩

theorem line1740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2106115282 9663676416 :=
  path (face J) hinv route1740 (by decide +kernel)

/-- n = 1828314 (mod 8388608): B = 2106217810 (mod 9663676416), clock 30, endpoint 759951710 + 3486784401 z. -/
def route1741 : Chain :=
  ⟨⟨2106217810, 9663676416⟩, 30, [], 30⟩

theorem line1741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2106217810 9663676416 :=
  path (face J) hinv route1741 (by decide +kernel)

/-- n = 1828694 (mod 8388608): B = 2106655570 (mod 9663676416), clock 30, endpoint 760109660 + 3486784401 z. -/
def route1742 : Chain :=
  ⟨⟨2106655570, 9663676416⟩, 30, [], 30⟩

theorem line1742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2106655570 9663676416 :=
  path (face J) hinv route1742 (by decide +kernel)

/-- n = 1829071 (mod 8388608): B = 2107089874 (mod 9663676416), clock 30, endpoint 28158014 + 129140163 z. -/
def route1743 : Chain :=
  ⟨⟨2107089874, 9663676416⟩, 30, [], 30⟩

theorem line1743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2107089874 9663676416 :=
  path (face J) hinv route1743 (by decide +kernel)

/-- n = 1829185 (mod 8388608): B = 2107221202 (mod 9663676416), clock 30, endpoint 28159769 + 129140163 z. -/
def route1744 : Chain :=
  ⟨⟨2107221202, 9663676416⟩, 30, [], 30⟩

theorem line1744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2107221202 9663676416 :=
  path (face J) hinv route1744 (by decide +kernel)

/-- n = 1829458 (mod 8388608): B = 2107535698 (mod 9663676416), clock 30, endpoint 253475741 + 1162261467 z. -/
def route1745 : Chain :=
  ⟨⟨2107535698, 9663676416⟩, 30, [], 30⟩

theorem line1745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2107535698 9663676416 :=
  path (face J) hinv route1745 (by decide +kernel)

/-- n = 1829527 (mod 8388608): B = 2107615186 (mod 9663676416), clock 30, endpoint 28165034 + 129140163 z. -/
def route1746 : Chain :=
  ⟨⟨2107615186, 9663676416⟩, 30, [], 30⟩

theorem line1746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2107615186 9663676416 :=
  path (face J) hinv route1746 (by decide +kernel)

/-- n = 1829702 (mod 8388608): B = 2107816786 (mod 9663676416), clock 30, endpoint 9389243 + 43046721 z. -/
def route1747 : Chain :=
  ⟨⟨2107816786, 9663676416⟩, 30, [], 30⟩

theorem line1747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2107816786 9663676416 :=
  path (face J) hinv route1747 (by decide +kernel)

/-- n = 1829848 (mod 8388608): B = 2107984978 (mod 9663676416), clock 30, endpoint 253529777 + 1162261467 z. -/
def route1748 : Chain :=
  ⟨⟨2107984978, 9663676416⟩, 30, [], 30⟩

theorem line1748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2107984978 9663676416 :=
  path (face J) hinv route1748 (by decide +kernel)

/-- n = 1829920 (mod 8388608): B = 2108067922 (mod 9663676416), clock 30, endpoint 84513251 + 387420489 z. -/
def route1749 : Chain :=
  ⟨⟨2108067922, 9663676416⟩, 30, [], 30⟩

theorem line1749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2108067922 9663676416 :=
  path (face J) hinv route1749 (by decide +kernel)

/-- n = 1830152 (mod 8388608): B = 2108335186 (mod 9663676416), clock 30, endpoint 253571897 + 1162261467 z. -/
def route1750 : Chain :=
  ⟨⟨2108335186, 9663676416⟩, 30, [], 30⟩

theorem line1750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2108335186 9663676416 :=
  path (face J) hinv route1750 (by decide +kernel)

/-- n = 1830158 (mod 8388608): B = 2108342098 (mod 9663676416), clock 30, endpoint 9391583 + 43046721 z. -/
def route1751 : Chain :=
  ⟨⟨2108342098, 9663676416⟩, 30, [], 30⟩

theorem line1751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2108342098 9663676416 :=
  path (face J) hinv route1751 (by decide +kernel)

/-- n = 1830224 (mod 8388608): B = 2108418130 (mod 9663676416), clock 30, endpoint 84527291 + 387420489 z. -/
def route1752 : Chain :=
  ⟨⟨2108418130, 9663676416⟩, 30, [], 30⟩

theorem line1752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2108418130 9663676416 :=
  path (face J) hinv route1752 (by decide +kernel)

/-- n = 1830474 (mod 8388608): B = 2108706130 (mod 9663676416), clock 30, endpoint 253616510 + 1162261467 z. -/
def route1753 : Chain :=
  ⟨⟨2108706130, 9663676416⟩, 30, [], 30⟩

theorem line1753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2108706130 9663676416 :=
  path (face J) hinv route1753 (by decide +kernel)

/-- n = 1830649 (mod 8388608): B = 2108907730 (mod 9663676416), clock 30, endpoint 9394103 + 43046721 z. -/
def route1754 : Chain :=
  ⟨⟨2108907730, 9663676416⟩, 30, [], 30⟩

theorem line1754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2108907730 9663676416 :=
  path (face J) hinv route1754 (by decide +kernel)

/-- n = 1830667 (mod 8388608): B = 2108928466 (mod 9663676416), clock 30, endpoint 28182584 + 129140163 z. -/
def route1755 : Chain :=
  ⟨⟨2108928466, 9663676416⟩, 30, [], 30⟩

theorem line1755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2108928466 9663676416 :=
  path (face J) hinv route1755 (by decide +kernel)

/-- n = 1830679 (mod 8388608): B = 2108942290 (mod 9663676416), clock 30, endpoint 84548306 + 387420489 z. -/
def route1756 : Chain :=
  ⟨⟨2108942290, 9663676416⟩, 30, [], 30⟩

theorem line1756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2108942290 9663676416 :=
  path (face J) hinv route1756 (by decide +kernel)

/-- n = 1830760 (mod 8388608): B = 2109035602 (mod 9663676416), clock 30, endpoint 253656137 + 1162261467 z. -/
def route1757 : Chain :=
  ⟨⟨2109035602, 9663676416⟩, 30, [], 30⟩

theorem line1757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2109035602 9663676416 :=
  path (face J) hinv route1757 (by decide +kernel)

/-- n = 1830870 (mod 8388608): B = 2109162322 (mod 9663676416), clock 30, endpoint 84557126 + 387420489 z. -/
def route1758 : Chain :=
  ⟨⟨2109162322, 9663676416⟩, 30, [], 30⟩

theorem line1758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2109162322 9663676416 :=
  path (face J) hinv route1758 (by decide +kernel)

/-- n = 1831424 (mod 8388608): B = 2109800530 (mod 9663676416), clock 30, endpoint 253748135 + 1162261467 z. -/
def route1759 : Chain :=
  ⟨⟨2109800530, 9663676416⟩, 30, [], 30⟩

theorem line1759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2109800530 9663676416 :=
  path (face J) hinv route1759 (by decide +kernel)

/-- n = 1831866 (mod 8388608): B = 2110309714 (mod 9663676416), clock 30, endpoint 761428124 + 3486784401 z. -/
def route1760 : Chain :=
  ⟨⟨2110309714, 9663676416⟩, 30, [], 30⟩

theorem line1760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2110309714 9663676416 :=
  path (face J) hinv route1760 (by decide +kernel)

/-- n = 1832111 (mod 8388608): B = 2110591954 (mod 9663676416), clock 30, endpoint 28204814 + 129140163 z. -/
def route1761 : Chain :=
  ⟨⟨2110591954, 9663676416⟩, 30, [], 30⟩

theorem line1761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2110591954 9663676416 :=
  path (face J) hinv route1761 (by decide +kernel)

/-- n = 1832542 (mod 8388608): B = 2111088466 (mod 9663676416), clock 30, endpoint 84634346 + 387420489 z. -/
def route1762 : Chain :=
  ⟨⟨2111088466, 9663676416⟩, 30, [], 30⟩

theorem line1762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2111088466 9663676416 :=
  path (face J) hinv route1762 (by decide +kernel)

/-- n = 1833030 (mod 8388608): B = 2111650642 (mod 9663676416), clock 30, endpoint 28218962 + 129140163 z. -/
def route1763 : Chain :=
  ⟨⟨2111650642, 9663676416⟩, 30, [], 30⟩

theorem line1763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2111650642 9663676416 :=
  path (face J) hinv route1763 (by decide +kernel)

/-- n = 1833139 (mod 8388608): B = 2111776210 (mod 9663676416), clock 30, endpoint 253985753 + 1162261467 z. -/
def route1764 : Chain :=
  ⟨⟨2111776210, 9663676416⟩, 30, [], 30⟩

theorem line1764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2111776210 9663676416 :=
  path (face J) hinv route1764 (by decide +kernel)

/-- n = 1834026 (mod 8388608): B = 2112798034 (mod 9663676416), clock 30, endpoint 254108648 + 1162261467 z. -/
def route1765 : Chain :=
  ⟨⟨2112798034, 9663676416⟩, 30, [], 30⟩

theorem line1765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2112798034 9663676416 :=
  path (face J) hinv route1765 (by decide +kernel)

/-- n = 1834087 (mod 8388608): B = 2112868306 (mod 9663676416), clock 30, endpoint 28235234 + 129140163 z. -/
def route1766 : Chain :=
  ⟨⟨2112868306, 9663676416⟩, 30, [], 30⟩

theorem line1766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2112868306 9663676416 :=
  path (face J) hinv route1766 (by decide +kernel)

/-- n = 1834189 (mod 8388608): B = 2112985810 (mod 9663676416), clock 30, endpoint 84710411 + 387420489 z. -/
def route1767 : Chain :=
  ⟨⟨2112985810, 9663676416⟩, 30, [], 30⟩

theorem line1767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2112985810 9663676416 :=
  path (face J) hinv route1767 (by decide +kernel)

/-- n = 1835047 (mod 8388608): B = 2113974226 (mod 9663676416), clock 30, endpoint 2288250992 + 10460353203 z. -/
def route1768 : Chain :=
  ⟨⟨2113974226, 9663676416⟩, 30, [], 30⟩

theorem line1768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2113974226 9663676416 :=
  path (face J) hinv route1768 (by decide +kernel)

/-- n = 1836120 (mod 8388608): B = 2115210322 (mod 9663676416), clock 30, endpoint 763196330 + 3486784401 z. -/
def route1769 : Chain :=
  ⟨⟨2115210322, 9663676416⟩, 30, [], 30⟩

theorem line1769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2115210322 9663676416 :=
  path (face J) hinv route1769 (by decide +kernel)

/-- n = 1836155 (mod 8388608): B = 2115250642 (mod 9663676416), clock 30, endpoint 3140786 + 14348907 z. -/
def route1770 : Chain :=
  ⟨⟨2115250642, 9663676416⟩, 30, [], 30⟩

theorem line1770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2115250642 9663676416 :=
  path (face J) hinv route1770 (by decide +kernel)

/-- n = 1837391 (mod 8388608): B = 2116674514 (mod 9663676416), clock 30, endpoint 84858293 + 387420489 z. -/
def route1771 : Chain :=
  ⟨⟨2116674514, 9663676416⟩, 30, [], 30⟩

theorem line1771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2116674514 9663676416 :=
  path (face J) hinv route1771 (by decide +kernel)

/-- n = 1837695 (mod 8388608): B = 2117024722 (mod 9663676416), clock 30, endpoint 84872333 + 387420489 z. -/
def route1772 : Chain :=
  ⟨⟨2117024722, 9663676416⟩, 30, [], 30⟩

theorem line1772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2117024722 9663676416 :=
  path (face J) hinv route1772 (by decide +kernel)

/-- n = 1837765 (mod 8388608): B = 2117105362 (mod 9663676416), clock 30, endpoint 3143540 + 14348907 z. -/
def route1773 : Chain :=
  ⟨⟨2117105362, 9663676416⟩, 30, [], 30⟩

theorem line1773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2117105362 9663676416 :=
  path (face J) hinv route1773 (by decide +kernel)

/-- n = 1838683 (mod 8388608): B = 2118162898 (mod 9663676416), clock 30, endpoint 84917963 + 387420489 z. -/
def route1774 : Chain :=
  ⟨⟨2118162898, 9663676416⟩, 30, [], 30⟩

theorem line1774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2118162898 9663676416 :=
  path (face J) hinv route1774 (by decide +kernel)

/-- n = 1838949 (mod 8388608): B = 2118469330 (mod 9663676416), clock 30, endpoint 84930248 + 387420489 z. -/
def route1775 : Chain :=
  ⟨⟨2118469330, 9663676416⟩, 30, [], 30⟩

theorem line1775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2118469330 9663676416 :=
  path (face J) hinv route1775 (by decide +kernel)

/-- n = 1839668 (mod 8388608): B = 2119297618 (mod 9663676416), clock 30, endpoint 254890361 + 1162261467 z. -/
def route1776 : Chain :=
  ⟨⟨2119297618, 9663676416⟩, 30, [], 30⟩

theorem line1776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2119297618 9663676416 :=
  path (face J) hinv route1776 (by decide +kernel)

/-- n = 1839680 (mod 8388608): B = 2119311442 (mod 9663676416), clock 30, endpoint 254892023 + 1162261467 z. -/
def route1777 : Chain :=
  ⟨⟨2119311442, 9663676416⟩, 30, [], 30⟩

theorem line1777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2119311442 9663676416 :=
  path (face J) hinv route1777 (by decide +kernel)

/-- n = 1839821 (mod 8388608): B = 2119473874 (mod 9663676416), clock 30, endpoint 84970520 + 387420489 z. -/
def route1778 : Chain :=
  ⟨⟨2119473874, 9663676416⟩, 30, [], 30⟩

theorem line1778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2119473874 9663676416 :=
  path (face J) hinv route1778 (by decide +kernel)

/-- n = 1839955 (mod 8388608): B = 2119628242 (mod 9663676416), clock 30, endpoint 9441857 + 43046721 z. -/
def route1779 : Chain :=
  ⟨⟨2119628242, 9663676416⟩, 30, [], 30⟩

theorem line1779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2119628242 9663676416 :=
  path (face J) hinv route1779 (by decide +kernel)

/-- n = 1839987 (mod 8388608): B = 2119665106 (mod 9663676416), clock 30, endpoint 254934560 + 1162261467 z. -/
def route1780 : Chain :=
  ⟨⟨2119665106, 9663676416⟩, 30, [], 30⟩

theorem line1780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2119665106 9663676416 :=
  path (face J) hinv route1780 (by decide +kernel)

/-- n = 1840070 (mod 8388608): B = 2119760722 (mod 9663676416), clock 30, endpoint 254946062 + 1162261467 z. -/
def route1781 : Chain :=
  ⟨⟨2119760722, 9663676416⟩, 30, [], 30⟩

theorem line1781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2119760722 9663676416 :=
  path (face J) hinv route1781 (by decide +kernel)

/-- n = 1840134 (mod 8388608): B = 2119834450 (mod 9663676416), clock 30, endpoint 84984977 + 387420489 z. -/
def route1782 : Chain :=
  ⟨⟨2119834450, 9663676416⟩, 30, [], 30⟩

theorem line1782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2119834450 9663676416 :=
  path (face J) hinv route1782 (by decide +kernel)

/-- n = 1840197 (mod 8388608): B = 2119907026 (mod 9663676416), clock 30, endpoint 9443099 + 43046721 z. -/
def route1783 : Chain :=
  ⟨⟨2119907026, 9663676416⟩, 30, [], 30⟩

theorem line1783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2119907026 9663676416 :=
  path (face J) hinv route1783 (by decide +kernel)

/-- n = 1840223 (mod 8388608): B = 2119936978 (mod 9663676416), clock 30, endpoint 254967257 + 1162261467 z. -/
def route1784 : Chain :=
  ⟨⟨2119936978, 9663676416⟩, 30, [], 30⟩

theorem line1784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2119936978 9663676416 :=
  path (face J) hinv route1784 (by decide +kernel)

/-- n = 1840483 (mod 8388608): B = 2120236498 (mod 9663676416), clock 30, endpoint 85001096 + 387420489 z. -/
def route1785 : Chain :=
  ⟨⟨2120236498, 9663676416⟩, 30, [], 30⟩

theorem line1785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2120236498 9663676416 :=
  path (face J) hinv route1785 (by decide +kernel)

/-- n = 1840773 (mod 8388608): B = 2120570578 (mod 9663676416), clock 30, endpoint 85014488 + 387420489 z. -/
def route1786 : Chain :=
  ⟨⟨2120570578, 9663676416⟩, 30, [], 30⟩

theorem line1786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2120570578 9663676416 :=
  path (face J) hinv route1786 (by decide +kernel)

/-- n = 1840926 (mod 8388608): B = 2120746834 (mod 9663676416), clock 30, endpoint 765193979 + 3486784401 z. -/
def route1787 : Chain :=
  ⟨⟨2120746834, 9663676416⟩, 30, [], 30⟩

theorem line1787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2120746834 9663676416 :=
  path (face J) hinv route1787 (by decide +kernel)

/-- n = 1841195 (mod 8388608): B = 2121056722 (mod 9663676416), clock 30, endpoint 255101930 + 1162261467 z. -/
def route1788 : Chain :=
  ⟨⟨2121056722, 9663676416⟩, 30, [], 30⟩

theorem line1788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2121056722 9663676416 :=
  path (face J) hinv route1788 (by decide +kernel)

/-- n = 1841565 (mod 8388608): B = 2121482962 (mod 9663676416), clock 30, endpoint 9450119 + 43046721 z. -/
def route1789 : Chain :=
  ⟨⟨2121482962, 9663676416⟩, 30, [], 30⟩

theorem line1789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2121482962 9663676416 :=
  path (face J) hinv route1789 (by decide +kernel)

/-- n = 1841591 (mod 8388608): B = 2121512914 (mod 9663676416), clock 30, endpoint 255156797 + 1162261467 z. -/
def route1790 : Chain :=
  ⟨⟨2121512914, 9663676416⟩, 30, [], 30⟩

theorem line1790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2121512914 9663676416 :=
  path (face J) hinv route1790 (by decide +kernel)

/-- n = 1841791 (mod 8388608): B = 2121743314 (mod 9663676416), clock 30, endpoint 255184508 + 1162261467 z. -/
def route1791 : Chain :=
  ⟨⟨2121743314, 9663676416⟩, 30, [], 30⟩

theorem line1791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2121743314 9663676416 :=
  path (face J) hinv route1791 (by decide +kernel)

/-- n = 1842134 (mod 8388608): B = 2122138450 (mod 9663676416), clock 30, endpoint 85077344 + 387420489 z. -/
def route1792 : Chain :=
  ⟨⟨2122138450, 9663676416⟩, 30, [], 30⟩

theorem line1792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2122138450 9663676416 :=
  path (face J) hinv route1792 (by decide +kernel)

/-- n = 1842635 (mod 8388608): B = 2122715602 (mod 9663676416), clock 30, endpoint 85100483 + 387420489 z. -/
def route1793 : Chain :=
  ⟨⟨2122715602, 9663676416⟩, 30, [], 30⟩

theorem line1793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2122715602 9663676416 :=
  path (face J) hinv route1793 (by decide +kernel)

/-- n = 1842792 (mod 8388608): B = 2122896466 (mod 9663676416), clock 30, endpoint 2297908784 + 10460353203 z. -/
def route1794 : Chain :=
  ⟨⟨2122896466, 9663676416⟩, 30, [], 30⟩

theorem line1794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2122896466 9663676416 :=
  path (face J) hinv route1794 (by decide +kernel)

/-- n = 1843141 (mod 8388608): B = 2123298514 (mod 9663676416), clock 30, endpoint 255371555 + 1162261467 z. -/
def route1795 : Chain :=
  ⟨⟨2123298514, 9663676416⟩, 30, [], 30⟩

theorem line1795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2123298514 9663676416 :=
  path (face J) hinv route1795 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow1Depth23D
