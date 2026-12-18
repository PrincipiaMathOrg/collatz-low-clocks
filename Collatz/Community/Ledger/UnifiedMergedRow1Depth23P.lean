import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,1) depth 23 P: 1796 of 32315 merged classes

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

namespace CollatzConjecture.UnifiedMergedRow1Depth23P
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 6997618 (mod 8388608): B = 8061256018 (mod 9663676416), clock 30, endpoint 323178842 + 387420489 z. -/
def route0 : Chain :=
  ⟨⟨8061256018, 9663676416⟩, 30, [], 30⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8061256018 9663676416 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 6997753 (mod 8388608): B = 8061411538 (mod 9663676416), clock 30, endpoint 323185079 + 387420489 z. -/
def route1 : Chain :=
  ⟨⟨8061411538, 9663676416⟩, 30, [], 30⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8061411538 9663676416 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 6997931 (mod 8388608): B = 8061616594 (mod 9663676416), clock 30, endpoint 107731100 + 129140163 z. -/
def route2 : Chain :=
  ⟨⟨8061616594, 9663676416⟩, 30, [], 30⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8061616594 9663676416 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 6998287 (mod 8388608): B = 8062026706 (mod 9663676416), clock 30, endpoint 107736581 + 129140163 z. -/
def route3 : Chain :=
  ⟨⟨8062026706, 9663676416⟩, 30, [], 30⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8062026706 9663676416 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 6998465 (mod 8388608): B = 8062231762 (mod 9663676416), clock 30, endpoint 969653879 + 1162261467 z. -/
def route4 : Chain :=
  ⟨⟨8062231762, 9663676416⟩, 30, [], 30⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8062231762 9663676416 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 6999057 (mod 8388608): B = 8062913746 (mod 9663676416), clock 30, endpoint 107748434 + 129140163 z. -/
def route5 : Chain :=
  ⟨⟨8062913746, 9663676416⟩, 30, [], 30⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8062913746 9663676416 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 6999558 (mod 8388608): B = 8063490898 (mod 9663676416), clock 30, endpoint 107756147 + 129140163 z. -/
def route6 : Chain :=
  ⟨⟨8063490898, 9663676416⟩, 30, [], 30⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8063490898 9663676416 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 6999905 (mod 8388608): B = 8063890642 (mod 9663676416), clock 30, endpoint 323284466 + 387420489 z. -/
def route7 : Chain :=
  ⟨⟨8063890642, 9663676416⟩, 30, [], 30⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8063890642 9663676416 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 6999983 (mod 8388608): B = 8063980498 (mod 9663676416), clock 30, endpoint 107762690 + 129140163 z. -/
def route8 : Chain :=
  ⟨⟨8063980498, 9663676416⟩, 30, [], 30⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8063980498 9663676416 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 7000062 (mod 8388608): B = 8064071506 (mod 9663676416), clock 30, endpoint 8728876325 + 10460353203 z. -/
def route9 : Chain :=
  ⟨⟨8064071506, 9663676416⟩, 30, [], 30⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8064071506 9663676416 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 7000202 (mod 8388608): B = 8064232786 (mod 9663676416), clock 30, endpoint 323298182 + 387420489 z. -/
def route10 : Chain :=
  ⟨⟨8064232786, 9663676416⟩, 30, [], 30⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8064232786 9663676416 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 7000241 (mod 8388608): B = 8064277714 (mod 9663676416), clock 30, endpoint 969899948 + 1162261467 z. -/
def route11 : Chain :=
  ⟨⟨8064277714, 9663676416⟩, 30, [], 30⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8064277714 9663676416 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 7000411 (mod 8388608): B = 8064473554 (mod 9663676416), clock 30, endpoint 969923504 + 1162261467 z. -/
def route12 : Chain :=
  ⟨⟨8064473554, 9663676416⟩, 30, [], 30⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8064473554 9663676416 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 7000525 (mod 8388608): B = 8064604882 (mod 9663676416), clock 30, endpoint 969939299 + 1162261467 z. -/
def route13 : Chain :=
  ⟨⟨8064604882, 9663676416⟩, 30, [], 30⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8064604882 9663676416 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 7000561 (mod 8388608): B = 8064646354 (mod 9663676416), clock 30, endpoint 969944285 + 1162261467 z. -/
def route14 : Chain :=
  ⟨⟨8064646354, 9663676416⟩, 30, [], 30⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8064646354 9663676416 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 7000667 (mod 8388608): B = 8064768466 (mod 9663676416), clock 30, endpoint 107773220 + 129140163 z. -/
def route15 : Chain :=
  ⟨⟨8064768466, 9663676416⟩, 30, [], 30⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8064768466 9663676416 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 7001571 (mod 8388608): B = 8065809874 (mod 9663676416), clock 30, endpoint 35929046 + 43046721 z. -/
def route16 : Chain :=
  ⟨⟨8065809874, 9663676416⟩, 30, [], 30⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8065809874 9663676416 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 7001945 (mod 8388608): B = 8066240722 (mod 9663676416), clock 30, endpoint 107792894 + 129140163 z. -/
def route17 : Chain :=
  ⟨⟨8066240722, 9663676416⟩, 30, [], 30⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8066240722 9663676416 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 7002406 (mod 8388608): B = 8066771794 (mod 9663676416), clock 30, endpoint 323399972 + 387420489 z. -/
def route18 : Chain :=
  ⟨⟨8066771794, 9663676416⟩, 30, [], 30⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8066771794 9663676416 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 7002674 (mod 8388608): B = 8067080530 (mod 9663676416), clock 30, endpoint 970237046 + 1162261467 z. -/
def route19 : Chain :=
  ⟨⟨8067080530, 9663676416⟩, 30, [], 30⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8067080530 9663676416 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 7003456 (mod 8388608): B = 8067981394 (mod 9663676416), clock 30, endpoint 970345394 + 1162261467 z. -/
def route20 : Chain :=
  ⟨⟨8067981394, 9663676416⟩, 30, [], 30⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8067981394 9663676416 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 7003503 (mod 8388608): B = 8068035538 (mod 9663676416), clock 30, endpoint 107816879 + 129140163 z. -/
def route21 : Chain :=
  ⟨⟨8068035538, 9663676416⟩, 30, [], 30⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8068035538 9663676416 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 7003634 (mod 8388608): B = 8068186450 (mod 9663676416), clock 30, endpoint 970370057 + 1162261467 z. -/
def route22 : Chain :=
  ⟨⟨8068186450, 9663676416⟩, 30, [], 30⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8068186450 9663676416 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 7003973 (mod 8388608): B = 8068576978 (mod 9663676416), clock 30, endpoint 107824115 + 129140163 z. -/
def route23 : Chain :=
  ⟨⟨8068576978, 9663676416⟩, 30, [], 30⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8068576978 9663676416 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 7004046 (mod 8388608): B = 8068661074 (mod 9663676416), clock 30, endpoint 2911281419 + 3486784401 z. -/
def route24 : Chain :=
  ⟨⟨8068661074, 9663676416⟩, 30, [], 30⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8068661074 9663676416 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 7004048 (mod 8388608): B = 8068663378 (mod 9663676416), clock 30, endpoint 323475806 + 387420489 z. -/
def route25 : Chain :=
  ⟨⟨8068663378, 9663676416⟩, 30, [], 30⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8068663378 9663676416 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 7004123 (mod 8388608): B = 8068749778 (mod 9663676416), clock 30, endpoint 323479271 + 387420489 z. -/
def route26 : Chain :=
  ⟨⟨8068749778, 9663676416⟩, 30, [], 30⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8068749778 9663676416 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 7004160 (mod 8388608): B = 8068792402 (mod 9663676416), clock 30, endpoint 2911328804 + 3486784401 z. -/
def route27 : Chain :=
  ⟨⟨8068792402, 9663676416⟩, 30, [], 30⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8068792402 9663676416 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 7004162 (mod 8388608): B = 8068794706 (mod 9663676416), clock 30, endpoint 323481071 + 387420489 z. -/
def route28 : Chain :=
  ⟨⟨8068794706, 9663676416⟩, 30, [], 30⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8068794706 9663676416 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 7004618 (mod 8388608): B = 8069320018 (mod 9663676416), clock 30, endpoint 323502131 + 387420489 z. -/
def route29 : Chain :=
  ⟨⟨8069320018, 9663676416⟩, 30, [], 30⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8069320018 9663676416 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 7004990 (mod 8388608): B = 8069748562 (mod 9663676416), clock 30, endpoint 323519312 + 387420489 z. -/
def route30 : Chain :=
  ⟨⟨8069748562, 9663676416⟩, 30, [], 30⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8069748562 9663676416 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 7005416 (mod 8388608): B = 8070239314 (mod 9663676416), clock 30, endpoint 323538986 + 387420489 z. -/
def route31 : Chain :=
  ⟨⟨8070239314, 9663676416⟩, 30, [], 30⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8070239314 9663676416 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 7005747 (mod 8388608): B = 8070620626 (mod 9663676416), clock 30, endpoint 970662818 + 1162261467 z. -/
def route32 : Chain :=
  ⟨⟨8070620626, 9663676416⟩, 30, [], 30⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8070620626 9663676416 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 7006739 (mod 8388608): B = 8071763410 (mod 9663676416), clock 30, endpoint 2912400785 + 3486784401 z. -/
def route33 : Chain :=
  ⟨⟨8071763410, 9663676416⟩, 30, [], 30⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8071763410 9663676416 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 7006948 (mod 8388608): B = 8072004178 (mod 9663676416), clock 30, endpoint 970829219 + 1162261467 z. -/
def route34 : Chain :=
  ⟨⟨8072004178, 9663676416⟩, 30, [], 30⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8072004178 9663676416 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 7007144 (mod 8388608): B = 8072229970 (mod 9663676416), clock 30, endpoint 107872931 + 129140163 z. -/
def route35 : Chain :=
  ⟨⟨8072229970, 9663676416⟩, 30, [], 30⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8072229970 9663676416 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 7007358 (mod 8388608): B = 8072476498 (mod 9663676416), clock 30, endpoint 970886027 + 1162261467 z. -/
def route36 : Chain :=
  ⟨⟨8072476498, 9663676416⟩, 30, [], 30⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8072476498 9663676416 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 7007450 (mod 8388608): B = 8072582482 (mod 9663676416), clock 30, endpoint 2912696315 + 3486784401 z. -/
def route37 : Chain :=
  ⟨⟨8072582482, 9663676416⟩, 30, [], 30⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8072582482 9663676416 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 7007736 (mod 8388608): B = 8072911954 (mod 9663676416), clock 30, endpoint 970938398 + 1162261467 z. -/
def route38 : Chain :=
  ⟨⟨8072911954, 9663676416⟩, 30, [], 30⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8072911954 9663676416 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 7008002 (mod 8388608): B = 8073218386 (mod 9663676416), clock 30, endpoint 970975253 + 1162261467 z. -/
def route39 : Chain :=
  ⟨⟨8073218386, 9663676416⟩, 30, [], 30⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8073218386 9663676416 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 7008130 (mod 8388608): B = 8073365842 (mod 9663676416), clock 30, endpoint 2912978963 + 3486784401 z. -/
def route40 : Chain :=
  ⟨⟨8073365842, 9663676416⟩, 30, [], 30⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8073365842 9663676416 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 7008786 (mod 8388608): B = 8074121554 (mod 9663676416), clock 30, endpoint 2913251633 + 3486784401 z. -/
def route41 : Chain :=
  ⟨⟨8074121554, 9663676416⟩, 30, [], 30⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8074121554 9663676416 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 7009175 (mod 8388608): B = 8074569682 (mod 9663676416), clock 30, endpoint 8740239977 + 10460353203 z. -/
def route42 : Chain :=
  ⟨⟨8074569682, 9663676416⟩, 30, [], 30⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8074569682 9663676416 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 7009462 (mod 8388608): B = 8074900306 (mod 9663676416), clock 30, endpoint 107908616 + 129140163 z. -/
def route43 : Chain :=
  ⟨⟨8074900306, 9663676416⟩, 30, [], 30⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8074900306 9663676416 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 7010374 (mod 8388608): B = 8075950930 (mod 9663676416), clock 30, endpoint 107922656 + 129140163 z. -/
def route44 : Chain :=
  ⟨⟨8075950930, 9663676416⟩, 30, [], 30⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8075950930 9663676416 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 7010569 (mod 8388608): B = 8076175570 (mod 9663676416), clock 30, endpoint 323776973 + 387420489 z. -/
def route45 : Chain :=
  ⟨⟨8076175570, 9663676416⟩, 30, [], 30⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8076175570 9663676416 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 7010897 (mod 8388608): B = 8076553426 (mod 9663676416), clock 30, endpoint 971376362 + 1162261467 z. -/
def route46 : Chain :=
  ⟨⟨8076553426, 9663676416⟩, 30, [], 30⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8076553426 9663676416 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 7011195 (mod 8388608): B = 8076896722 (mod 9663676416), clock 30, endpoint 3997604 + 4782969 z. -/
def route47 : Chain :=
  ⟨⟨8076896722, 9663676416⟩, 30, [], 30⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8076896722 9663676416 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 7011253 (mod 8388608): B = 8076963538 (mod 9663676416), clock 30, endpoint 323808563 + 387420489 z. -/
def route48 : Chain :=
  ⟨⟨8076963538, 9663676416⟩, 30, [], 30⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8076963538 9663676416 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 7011379 (mod 8388608): B = 8077108690 (mod 9663676416), clock 30, endpoint 971443145 + 1162261467 z. -/
def route49 : Chain :=
  ⟨⟨8077108690, 9663676416⟩, 30, [], 30⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8077108690 9663676416 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 7011481 (mod 8388608): B = 8077226194 (mod 9663676416), clock 30, endpoint 323819093 + 387420489 z. -/
def route50 : Chain :=
  ⟨⟨8077226194, 9663676416⟩, 30, [], 30⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8077226194 9663676416 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 7011907 (mod 8388608): B = 8077716946 (mod 9663676416), clock 30, endpoint 323838767 + 387420489 z. -/
def route51 : Chain :=
  ⟨⟨8077716946, 9663676416⟩, 30, [], 30⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8077716946 9663676416 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 7012211 (mod 8388608): B = 8078067154 (mod 9663676416), clock 30, endpoint 323852807 + 387420489 z. -/
def route52 : Chain :=
  ⟨⟨8078067154, 9663676416⟩, 30, [], 30⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8078067154 9663676416 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 7012238 (mod 8388608): B = 8078098258 (mod 9663676416), clock 30, endpoint 971562161 + 1162261467 z. -/
def route53 : Chain :=
  ⟨⟨8078098258, 9663676416⟩, 30, [], 30⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8078098258 9663676416 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 7012483 (mod 8388608): B = 8078380498 (mod 9663676416), clock 30, endpoint 971596106 + 1162261467 z. -/
def route54 : Chain :=
  ⟨⟨8078380498, 9663676416⟩, 30, [], 30⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8078380498 9663676416 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 7012504 (mod 8388608): B = 8078404690 (mod 9663676416), clock 30, endpoint 971599016 + 1162261467 z. -/
def route55 : Chain :=
  ⟨⟨8078404690, 9663676416⟩, 30, [], 30⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8078404690 9663676416 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 7012591 (mod 8388608): B = 8078504914 (mod 9663676416), clock 30, endpoint 323870357 + 387420489 z. -/
def route56 : Chain :=
  ⟨⟨8078504914, 9663676416⟩, 30, [], 30⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8078504914 9663676416 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 7012694 (mod 8388608): B = 8078623570 (mod 9663676416), clock 30, endpoint 971625341 + 1162261467 z. -/
def route57 : Chain :=
  ⟨⟨8078623570, 9663676416⟩, 30, [], 30⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8078623570 9663676416 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 7012826 (mod 8388608): B = 8078775634 (mod 9663676416), clock 30, endpoint 8744792663 + 10460353203 z. -/
def route58 : Chain :=
  ⟨⟨8078775634, 9663676416⟩, 30, [], 30⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8078775634 9663676416 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 7013172 (mod 8388608): B = 8079174226 (mod 9663676416), clock 30, endpoint 971691572 + 1162261467 z. -/
def route59 : Chain :=
  ⟨⟨8079174226, 9663676416⟩, 30, [], 30⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8079174226 9663676416 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 7013944 (mod 8388608): B = 8080063570 (mod 9663676416), clock 30, endpoint 323932844 + 387420489 z. -/
def route60 : Chain :=
  ⟨⟨8080063570, 9663676416⟩, 30, [], 30⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8080063570 9663676416 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 7014360 (mod 8388608): B = 8080542802 (mod 9663676416), clock 30, endpoint 2915568506 + 3486784401 z. -/
def route61 : Chain :=
  ⟨⟨8080542802, 9663676416⟩, 30, [], 30⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8080542802 9663676416 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 7014447 (mod 8388608): B = 8080643026 (mod 9663676416), clock 30, endpoint 107985359 + 129140163 z. -/
def route62 : Chain :=
  ⟨⟨8080643026, 9663676416⟩, 30, [], 30⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8080643026 9663676416 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 7014622 (mod 8388608): B = 8080844626 (mod 9663676416), clock 30, endpoint 971892470 + 1162261467 z. -/
def route63 : Chain :=
  ⟨⟨8080844626, 9663676416⟩, 30, [], 30⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8080844626 9663676416 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 7014761 (mod 8388608): B = 8081004754 (mod 9663676416), clock 30, endpoint 971911730 + 1162261467 z. -/
def route64 : Chain :=
  ⟨⟨8081004754, 9663676416⟩, 30, [], 30⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8081004754 9663676416 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 7014789 (mod 8388608): B = 8081037010 (mod 9663676416), clock 30, endpoint 107990624 + 129140163 z. -/
def route65 : Chain :=
  ⟨⟨8081037010, 9663676416⟩, 30, [], 30⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8081037010 9663676416 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 7014995 (mod 8388608): B = 8081274322 (mod 9663676416), clock 30, endpoint 35997932 + 43046721 z. -/
def route66 : Chain :=
  ⟨⟨8081274322, 9663676416⟩, 30, [], 30⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8081274322 9663676416 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 7015179 (mod 8388608): B = 8081486290 (mod 9663676416), clock 30, endpoint 971969645 + 1162261467 z. -/
def route67 : Chain :=
  ⟨⟨8081486290, 9663676416⟩, 30, [], 30⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8081486290 9663676416 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 7015821 (mod 8388608): B = 8082225874 (mod 9663676416), clock 30, endpoint 36002171 + 43046721 z. -/
def route68 : Chain :=
  ⟨⟨8082225874, 9663676416⟩, 30, [], 30⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8082225874 9663676416 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 7016478 (mod 8388608): B = 8082982738 (mod 9663676416), clock 30, endpoint 2916448868 + 3486784401 z. -/
def route69 : Chain :=
  ⟨⟨8082982738, 9663676416⟩, 30, [], 30⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8082982738 9663676416 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 7017093 (mod 8388608): B = 8083691218 (mod 9663676416), clock 30, endpoint 108026093 + 129140163 z. -/
def route70 : Chain :=
  ⟨⟨8083691218, 9663676416⟩, 30, [], 30⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8083691218 9663676416 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 7017329 (mod 8388608): B = 8083963090 (mod 9663676416), clock 30, endpoint 2916802592 + 3486784401 z. -/
def route71 : Chain :=
  ⟨⟨8083963090, 9663676416⟩, 30, [], 30⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8083963090 9663676416 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 7017841 (mod 8388608): B = 8084552914 (mod 9663676416), clock 30, endpoint 2917015409 + 3486784401 z. -/
def route72 : Chain :=
  ⟨⟨8084552914, 9663676416⟩, 30, [], 30⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8084552914 9663676416 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 7018245 (mod 8388608): B = 8085018322 (mod 9663676416), clock 30, endpoint 324131483 + 387420489 z. -/
def route73 : Chain :=
  ⟨⟨8085018322, 9663676416⟩, 30, [], 30⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8085018322 9663676416 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 7018283 (mod 8388608): B = 8085062098 (mod 9663676416), clock 30, endpoint 972399710 + 1162261467 z. -/
def route74 : Chain :=
  ⟨⟨8085062098, 9663676416⟩, 30, [], 30⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8085062098 9663676416 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 7018710 (mod 8388608): B = 8085554002 (mod 9663676416), clock 30, endpoint 2917376615 + 3486784401 z. -/
def route75 : Chain :=
  ⟨⟨8085554002, 9663676416⟩, 30, [], 30⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8085554002 9663676416 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 7018884 (mod 8388608): B = 8085754450 (mod 9663676416), clock 30, endpoint 324160994 + 387420489 z. -/
def route76 : Chain :=
  ⟨⟨8085754450, 9663676416⟩, 30, [], 30⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8085754450 9663676416 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 7018917 (mod 8388608): B = 8085792466 (mod 9663676416), clock 30, endpoint 108054173 + 129140163 z. -/
def route77 : Chain :=
  ⟨⟨8085792466, 9663676416⟩, 30, [], 30⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8085792466 9663676416 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 7019022 (mod 8388608): B = 8085913426 (mod 9663676416), clock 30, endpoint 972502100 + 1162261467 z. -/
def route78 : Chain :=
  ⟨⟨8085913426, 9663676416⟩, 30, [], 30⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8085913426 9663676416 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 7019466 (mod 8388608): B = 8086424914 (mod 9663676416), clock 30, endpoint 972563618 + 1162261467 z. -/
def route79 : Chain :=
  ⟨⟨8086424914, 9663676416⟩, 30, [], 30⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8086424914 9663676416 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 7019712 (mod 8388608): B = 8086708306 (mod 9663676416), clock 30, endpoint 972597701 + 1162261467 z. -/
def route80 : Chain :=
  ⟨⟨8086708306, 9663676416⟩, 30, [], 30⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8086708306 9663676416 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 7020378 (mod 8388608): B = 8087475538 (mod 9663676416), clock 30, endpoint 2918069930 + 3486784401 z. -/
def route81 : Chain :=
  ⟨⟨8087475538, 9663676416⟩, 30, [], 30⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8087475538 9663676416 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 7020401 (mod 8388608): B = 8087502034 (mod 9663676416), clock 30, endpoint 972693164 + 1162261467 z. -/
def route82 : Chain :=
  ⟨⟨8087502034, 9663676416⟩, 30, [], 30⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8087502034 9663676416 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 7020627 (mod 8388608): B = 8087762386 (mod 9663676416), clock 30, endpoint 108080498 + 129140163 z. -/
def route83 : Chain :=
  ⟨⟨8087762386, 9663676416⟩, 30, [], 30⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8087762386 9663676416 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 7020923 (mod 8388608): B = 8088103378 (mod 9663676416), clock 30, endpoint 36028352 + 43046721 z. -/
def route84 : Chain :=
  ⟨⟨8088103378, 9663676416⟩, 30, [], 30⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8088103378 9663676416 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 7021301 (mod 8388608): B = 8088538834 (mod 9663676416), clock 30, endpoint 108090875 + 129140163 z. -/
def route85 : Chain :=
  ⟨⟨8088538834, 9663676416⟩, 30, [], 30⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8088538834 9663676416 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 7022065 (mod 8388608): B = 8089418962 (mod 9663676416), clock 30, endpoint 2918771144 + 3486784401 z. -/
def route86 : Chain :=
  ⟨⟨8089418962, 9663676416⟩, 30, [], 30⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8089418962 9663676416 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 7022216 (mod 8388608): B = 8089592914 (mod 9663676416), clock 30, endpoint 108104960 + 129140163 z. -/
def route87 : Chain :=
  ⟨⟨8089592914, 9663676416⟩, 30, [], 30⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8089592914 9663676416 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 7023173 (mod 8388608): B = 8090695378 (mod 9663676416), clock 30, endpoint 108119693 + 129140163 z. -/
def route88 : Chain :=
  ⟨⟨8090695378, 9663676416⟩, 30, [], 30⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8090695378 9663676416 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 7023242 (mod 8388608): B = 8090774866 (mod 9663676416), clock 30, endpoint 108120755 + 129140163 z. -/
def route89 : Chain :=
  ⟨⟨8090774866, 9663676416⟩, 30, [], 30⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8090774866 9663676416 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 7023818 (mod 8388608): B = 8091438418 (mod 9663676416), clock 30, endpoint 973166597 + 1162261467 z. -/
def route90 : Chain :=
  ⟨⟨8091438418, 9663676416⟩, 30, [], 30⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8091438418 9663676416 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 7023962 (mod 8388608): B = 8091604306 (mod 9663676416), clock 30, endpoint 2919559646 + 3486784401 z. -/
def route91 : Chain :=
  ⟨⟨8091604306, 9663676416⟩, 30, [], 30⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8091604306 9663676416 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 7024062 (mod 8388608): B = 8091719506 (mod 9663676416), clock 30, endpoint 973200404 + 1162261467 z. -/
def route92 : Chain :=
  ⟨⟨8091719506, 9663676416⟩, 30, [], 30⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8091719506 9663676416 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 7024798 (mod 8388608): B = 8092567378 (mod 9663676416), clock 30, endpoint 2919907136 + 3486784401 z. -/
def route93 : Chain :=
  ⟨⟨8092567378, 9663676416⟩, 30, [], 30⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8092567378 9663676416 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 7025522 (mod 8388608): B = 8093401426 (mod 9663676416), clock 30, endpoint 108155855 + 129140163 z. -/
def route94 : Chain :=
  ⟨⟨8093401426, 9663676416⟩, 30, [], 30⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8093401426 9663676416 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 7025603 (mod 8388608): B = 8093494738 (mod 9663676416), clock 30, endpoint 324471305 + 387420489 z. -/
def route95 : Chain :=
  ⟨⟨8093494738, 9663676416⟩, 30, [], 30⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8093494738 9663676416 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 7026094 (mod 8388608): B = 8094060370 (mod 9663676416), clock 30, endpoint 8761337480 + 10460353203 z. -/
def route96 : Chain :=
  ⟨⟨8094060370, 9663676416⟩, 30, [], 30⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8094060370 9663676416 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 7026389 (mod 8388608): B = 8094400210 (mod 9663676416), clock 30, endpoint 973522820 + 1162261467 z. -/
def route97 : Chain :=
  ⟨⟨8094400210, 9663676416⟩, 30, [], 30⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8094400210 9663676416 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 7026561 (mod 8388608): B = 8094598354 (mod 9663676416), clock 30, endpoint 324515549 + 387420489 z. -/
def route98 : Chain :=
  ⟨⟨8094598354, 9663676416⟩, 30, [], 30⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8094598354 9663676416 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 7026986 (mod 8388608): B = 8095087954 (mod 9663676416), clock 30, endpoint 2920816592 + 3486784401 z. -/
def route99 : Chain :=
  ⟨⟨8095087954, 9663676416⟩, 30, [], 30⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8095087954 9663676416 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 7027239 (mod 8388608): B = 8095379410 (mod 9663676416), clock 30, endpoint 973640585 + 1162261467 z. -/
def route100 : Chain :=
  ⟨⟨8095379410, 9663676416⟩, 30, [], 30⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8095379410 9663676416 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 7027351 (mod 8388608): B = 8095508434 (mod 9663676416), clock 30, endpoint 324552035 + 387420489 z. -/
def route101 : Chain :=
  ⟨⟨8095508434, 9663676416⟩, 30, [], 30⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8095508434 9663676416 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 7027543 (mod 8388608): B = 8095729618 (mod 9663676416), clock 30, endpoint 973682705 + 1162261467 z. -/
def route102 : Chain :=
  ⟨⟨8095729618, 9663676416⟩, 30, [], 30⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8095729618 9663676416 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 7027655 (mod 8388608): B = 8095858642 (mod 9663676416), clock 30, endpoint 324566075 + 387420489 z. -/
def route103 : Chain :=
  ⟨⟨8095858642, 9663676416⟩, 30, [], 30⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8095858642 9663676416 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 7027749 (mod 8388608): B = 8095966930 (mod 9663676416), clock 30, endpoint 36063380 + 43046721 z. -/
def route104 : Chain :=
  ⟨⟨8095966930, 9663676416⟩, 30, [], 30⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8095966930 9663676416 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 7028030 (mod 8388608): B = 8096290642 (mod 9663676416), clock 30, endpoint 108194465 + 129140163 z. -/
def route105 : Chain :=
  ⟨⟨8096290642, 9663676416⟩, 30, [], 30⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8096290642 9663676416 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 7028091 (mod 8388608): B = 8096360914 (mod 9663676416), clock 30, endpoint 36065135 + 43046721 z. -/
def route106 : Chain :=
  ⟨⟨8096360914, 9663676416⟩, 30, [], 30⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8096360914 9663676416 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 7028222 (mod 8388608): B = 8096511826 (mod 9663676416), clock 30, endpoint 973776782 + 1162261467 z. -/
def route107 : Chain :=
  ⟨⟨8096511826, 9663676416⟩, 30, [], 30⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8096511826 9663676416 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 7028298 (mod 8388608): B = 8096599378 (mod 9663676416), clock 30, endpoint 973787312 + 1162261467 z. -/
def route108 : Chain :=
  ⟨⟨8096599378, 9663676416⟩, 30, [], 30⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8096599378 9663676416 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 7028488 (mod 8388608): B = 8096818258 (mod 9663676416), clock 30, endpoint 973813637 + 1162261467 z. -/
def route109 : Chain :=
  ⟨⟨8096818258, 9663676416⟩, 30, [], 30⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8096818258 9663676416 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 7028569 (mod 8388608): B = 8096911570 (mod 9663676416), clock 30, endpoint 108202763 + 129140163 z. -/
def route110 : Chain :=
  ⟨⟨8096911570, 9663676416⟩, 30, [], 30⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8096911570 9663676416 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 7028693 (mod 8388608): B = 8097054418 (mod 9663676416), clock 30, endpoint 973842041 + 1162261467 z. -/
def route111 : Chain :=
  ⟨⟨8097054418, 9663676416⟩, 30, [], 30⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8097054418 9663676416 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 7029054 (mod 8388608): B = 8097470290 (mod 9663676416), clock 30, endpoint 2921676176 + 3486784401 z. -/
def route112 : Chain :=
  ⟨⟨8097470290, 9663676416⟩, 30, [], 30⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8097470290 9663676416 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 7029286 (mod 8388608): B = 8097737554 (mod 9663676416), clock 30, endpoint 973924202 + 1162261467 z. -/
def route113 : Chain :=
  ⟨⟨8097737554, 9663676416⟩, 30, [], 30⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8097737554 9663676416 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 7029354 (mod 8388608): B = 8097815890 (mod 9663676416), clock 30, endpoint 2921800868 + 3486784401 z. -/
def route114 : Chain :=
  ⟨⟨8097815890, 9663676416⟩, 30, [], 30⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8097815890 9663676416 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 7029867 (mod 8388608): B = 8098406866 (mod 9663676416), clock 30, endpoint 324668234 + 387420489 z. -/
def route115 : Chain :=
  ⟨⟨8098406866, 9663676416⟩, 30, [], 30⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8098406866 9663676416 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 7029946 (mod 8388608): B = 8098497874 (mod 9663676416), clock 30, endpoint 2922046937 + 3486784401 z. -/
def route116 : Chain :=
  ⟨⟨8098497874, 9663676416⟩, 30, [], 30⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8098497874 9663676416 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 7029951 (mod 8388608): B = 8098503634 (mod 9663676416), clock 30, endpoint 108224039 + 129140163 z. -/
def route117 : Chain :=
  ⟨⟨8098503634, 9663676416⟩, 30, [], 30⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8098503634 9663676416 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 7030143 (mod 8388608): B = 8098724818 (mod 9663676416), clock 30, endpoint 36075665 + 43046721 z. -/
def route118 : Chain :=
  ⟨⟨8098724818, 9663676416⟩, 30, [], 30⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8098724818 9663676416 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 7030814 (mod 8388608): B = 8099497810 (mod 9663676416), clock 30, endpoint 78905008649 + 94143178827 z. -/
def route119 : Chain :=
  ⟨⟨8099497810, 9663676416⟩, 30, [], 30⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8099497810 9663676416 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 7030851 (mod 8388608): B = 8099540434 (mod 9663676416), clock 30, endpoint 974141036 + 1162261467 z. -/
def route120 : Chain :=
  ⟨⟨8099540434, 9663676416⟩, 30, [], 30⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8099540434 9663676416 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 7030987 (mod 8388608): B = 8099697106 (mod 9663676416), clock 30, endpoint 108239987 + 129140163 z. -/
def route121 : Chain :=
  ⟨⟨8099697106, 9663676416⟩, 30, [], 30⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8099697106 9663676416 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 7031182 (mod 8388608): B = 8099921746 (mod 9663676416), clock 30, endpoint 324728966 + 387420489 z. -/
def route122 : Chain :=
  ⟨⟨8099921746, 9663676416⟩, 30, [], 30⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8099921746 9663676416 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 7031291 (mod 8388608): B = 8100047314 (mod 9663676416), clock 30, endpoint 108244667 + 129140163 z. -/
def route123 : Chain :=
  ⟨⟨8100047314, 9663676416⟩, 30, [], 30⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8100047314 9663676416 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 7031311 (mod 8388608): B = 8100070354 (mod 9663676416), clock 30, endpoint 36081659 + 43046721 z. -/
def route124 : Chain :=
  ⟨⟨8100070354, 9663676416⟩, 30, [], 30⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8100070354 9663676416 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 7031346 (mod 8388608): B = 8100110674 (mod 9663676416), clock 30, endpoint 8767886573 + 10460353203 z. -/
def route125 : Chain :=
  ⟨⟨8100110674, 9663676416⟩, 30, [], 30⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8100110674 9663676416 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 7032577 (mod 8388608): B = 8101528786 (mod 9663676416), clock 30, endpoint 974380178 + 1162261467 z. -/
def route126 : Chain :=
  ⟨⟨8101528786, 9663676416⟩, 30, [], 30⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8101528786 9663676416 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 7032659 (mod 8388608): B = 8101623250 (mod 9663676416), clock 30, endpoint 108265727 + 129140163 z. -/
def route127 : Chain :=
  ⟨⟨8101623250, 9663676416⟩, 30, [], 30⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8101623250 9663676416 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 7033029 (mod 8388608): B = 8102049490 (mod 9663676416), clock 30, endpoint 108271424 + 129140163 z. -/
def route128 : Chain :=
  ⟨⟨8102049490, 9663676416⟩, 30, [], 30⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8102049490 9663676416 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 7033061 (mod 8388608): B = 8102086354 (mod 9663676416), clock 30, endpoint 974447237 + 1162261467 z. -/
def route129 : Chain :=
  ⟨⟨8102086354, 9663676416⟩, 30, [], 30⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8102086354 9663676416 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 7033267 (mod 8388608): B = 8102323666 (mod 9663676416), clock 30, endpoint 108275087 + 129140163 z. -/
def route130 : Chain :=
  ⟨⟨8102323666, 9663676416⟩, 30, [], 30⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8102323666 9663676416 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 7033609 (mod 8388608): B = 8102717650 (mod 9663676416), clock 30, endpoint 108280352 + 129140163 z. -/
def route131 : Chain :=
  ⟨⟨8102717650, 9663676416⟩, 30, [], 30⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8102717650 9663676416 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 7033621 (mod 8388608): B = 8102731474 (mod 9663676416), clock 30, endpoint 324841610 + 387420489 z. -/
def route132 : Chain :=
  ⟨⟨8102731474, 9663676416⟩, 30, [], 30⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8102731474 9663676416 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 7033804 (mod 8388608): B = 8102942290 (mod 9663676416), clock 30, endpoint 324850061 + 387420489 z. -/
def route133 : Chain :=
  ⟨⟨8102942290, 9663676416⟩, 30, [], 30⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8102942290 9663676416 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 7034010 (mod 8388608): B = 8103179602 (mod 9663676416), clock 30, endpoint 2923736168 + 3486784401 z. -/
def route134 : Chain :=
  ⟨⟨8103179602, 9663676416⟩, 30, [], 30⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8103179602 9663676416 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 7034115 (mod 8388608): B = 8103300562 (mod 9663676416), clock 30, endpoint 974593271 + 1162261467 z. -/
def route135 : Chain :=
  ⟨⟨8103300562, 9663676416⟩, 30, [], 30⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8103300562 9663676416 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 7035022 (mod 8388608): B = 8104345426 (mod 9663676416), clock 30, endpoint 974718938 + 1162261467 z. -/
def route136 : Chain :=
  ⟨⟨8104345426, 9663676416⟩, 30, [], 30⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8104345426 9663676416 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 7035446 (mod 8388608): B = 8104833874 (mod 9663676416), clock 30, endpoint 324925895 + 387420489 z. -/
def route137 : Chain :=
  ⟨⟨8104833874, 9663676416⟩, 30, [], 30⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8104833874 9663676416 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 7035482 (mod 8388608): B = 8104875346 (mod 9663676416), clock 30, endpoint 2924348015 + 3486784401 z. -/
def route138 : Chain :=
  ⟨⟨8104875346, 9663676416⟩, 30, [], 30⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8104875346 9663676416 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 7035734 (mod 8388608): B = 8105165650 (mod 9663676416), clock 30, endpoint 974817587 + 1162261467 z. -/
def route139 : Chain :=
  ⟨⟨8105165650, 9663676416⟩, 30, [], 30⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8105165650 9663676416 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 7035742 (mod 8388608): B = 8105174866 (mod 9663676416), clock 30, endpoint 324939566 + 387420489 z. -/
def route140 : Chain :=
  ⟨⟨8105174866, 9663676416⟩, 30, [], 30⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8105174866 9663676416 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 7035826 (mod 8388608): B = 8105271634 (mod 9663676416), clock 30, endpoint 324943445 + 387420489 z. -/
def route141 : Chain :=
  ⟨⟨8105271634, 9663676416⟩, 30, [], 30⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8105271634 9663676416 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 7036008 (mod 8388608): B = 8105481298 (mod 9663676416), clock 30, endpoint 324951851 + 387420489 z. -/
def route142 : Chain :=
  ⟨⟨8105481298, 9663676416⟩, 30, [], 30⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8105481298 9663676416 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 7036423 (mod 8388608): B = 8105959378 (mod 9663676416), clock 30, endpoint 974913050 + 1162261467 z. -/
def route143 : Chain :=
  ⟨⟨8105959378, 9663676416⟩, 30, [], 30⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8105959378 9663676416 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 7036776 (mod 8388608): B = 8106366034 (mod 9663676416), clock 30, endpoint 324987320 + 387420489 z. -/
def route144 : Chain :=
  ⟨⟨8106366034, 9663676416⟩, 30, [], 30⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8106366034 9663676416 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 7037111 (mod 8388608): B = 8106751954 (mod 9663676416), clock 30, endpoint 2925025121 + 3486784401 z. -/
def route145 : Chain :=
  ⟨⟨8106751954, 9663676416⟩, 30, [], 30⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8106751954 9663676416 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 7037141 (mod 8388608): B = 8106786514 (mod 9663676416), clock 30, endpoint 2925037595 + 3486784401 z. -/
def route146 : Chain :=
  ⟨⟨8106786514, 9663676416⟩, 30, [], 30⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8106786514 9663676416 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 7037183 (mod 8388608): B = 8106834898 (mod 9663676416), clock 30, endpoint 975018350 + 1162261467 z. -/
def route147 : Chain :=
  ⟨⟨8106834898, 9663676416⟩, 30, [], 30⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8106834898 9663676416 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 7037297 (mod 8388608): B = 8106966226 (mod 9663676416), clock 30, endpoint 975034145 + 1162261467 z. -/
def route148 : Chain :=
  ⟨⟨8106966226, 9663676416⟩, 30, [], 30⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8106966226 9663676416 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 7037682 (mod 8388608): B = 8107409746 (mod 9663676416), clock 30, endpoint 108343055 + 129140163 z. -/
def route149 : Chain :=
  ⟨⟨8107409746, 9663676416⟩, 30, [], 30⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8107409746 9663676416 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 7037688 (mod 8388608): B = 8107416658 (mod 9663676416), clock 30, endpoint 325029440 + 387420489 z. -/
def route150 : Chain :=
  ⟨⟨8107416658, 9663676416⟩, 30, [], 30⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8107416658 9663676416 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 7038022 (mod 8388608): B = 8107801426 (mod 9663676416), clock 30, endpoint 325044866 + 387420489 z. -/
def route151 : Chain :=
  ⟨⟨8107801426, 9663676416⟩, 30, [], 30⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8107801426 9663676416 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 7038224 (mod 8388608): B = 8108034130 (mod 9663676416), clock 30, endpoint 975162584 + 1162261467 z. -/
def route152 : Chain :=
  ⟨⟨8108034130, 9663676416⟩, 30, [], 30⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8108034130 9663676416 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 7038352 (mod 8388608): B = 8108181586 (mod 9663676416), clock 30, endpoint 108353369 + 129140163 z. -/
def route153 : Chain :=
  ⟨⟨8108181586, 9663676416⟩, 30, [], 30⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8108181586 9663676416 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 7038422 (mod 8388608): B = 8108262226 (mod 9663676416), clock 30, endpoint 975190016 + 1162261467 z. -/
def route154 : Chain :=
  ⟨⟨8108262226, 9663676416⟩, 30, [], 30⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8108262226 9663676416 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 7038566 (mod 8388608): B = 8108428114 (mod 9663676416), clock 30, endpoint 975209969 + 1162261467 z. -/
def route155 : Chain :=
  ⟨⟨8108428114, 9663676416⟩, 30, [], 30⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8108428114 9663676416 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 7038906 (mod 8388608): B = 8108819794 (mod 9663676416), clock 30, endpoint 975257075 + 1162261467 z. -/
def route156 : Chain :=
  ⟨⟨8108819794, 9663676416⟩, 30, [], 30⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8108819794 9663676416 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 7038931 (mod 8388608): B = 8108848594 (mod 9663676416), clock 30, endpoint 975260540 + 1162261467 z. -/
def route157 : Chain :=
  ⟨⟨8108848594, 9663676416⟩, 30, [], 30⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8108848594 9663676416 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 7038992 (mod 8388608): B = 8108918866 (mod 9663676416), clock 30, endpoint 975268991 + 1162261467 z. -/
def route158 : Chain :=
  ⟨⟨8108918866, 9663676416⟩, 30, [], 30⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8108918866 9663676416 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 7039688 (mod 8388608): B = 8109720658 (mod 9663676416), clock 30, endpoint 975365423 + 1162261467 z. -/
def route159 : Chain :=
  ⟨⟨8109720658, 9663676416⟩, 30, [], 30⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8109720658 9663676416 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 7040350 (mod 8388608): B = 8110483282 (mod 9663676416), clock 30, endpoint 975457145 + 1162261467 z. -/
def route160 : Chain :=
  ⟨⟨8110483282, 9663676416⟩, 30, [], 30⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8110483282 9663676416 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 7041236 (mod 8388608): B = 8111503954 (mod 9663676416), clock 30, endpoint 975579902 + 1162261467 z. -/
def route161 : Chain :=
  ⟨⟨8111503954, 9663676416⟩, 30, [], 30⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8111503954 9663676416 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 7041974 (mod 8388608): B = 8112354130 (mod 9663676416), clock 30, endpoint 975682154 + 1162261467 z. -/
def route162 : Chain :=
  ⟨⟨8112354130, 9663676416⟩, 30, [], 30⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8112354130 9663676416 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 7042392 (mod 8388608): B = 8112835666 (mod 9663676416), clock 30, endpoint 325246691 + 387420489 z. -/
def route163 : Chain :=
  ⟨⟨8112835666, 9663676416⟩, 30, [], 30⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8112835666 9663676416 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 7042717 (mod 8388608): B = 8113210066 (mod 9663676416), clock 30, endpoint 325261700 + 387420489 z. -/
def route164 : Chain :=
  ⟨⟨8113210066, 9663676416⟩, 30, [], 30⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8113210066 9663676416 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 7042917 (mod 8388608): B = 8113440466 (mod 9663676416), clock 30, endpoint 325270937 + 387420489 z. -/
def route165 : Chain :=
  ⟨⟨8113440466, 9663676416⟩, 30, [], 30⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8113440466 9663676416 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 7043875 (mod 8388608): B = 8114544082 (mod 9663676416), clock 30, endpoint 325315181 + 387420489 z. -/
def route166 : Chain :=
  ⟨⟨8114544082, 9663676416⟩, 30, [], 30⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8114544082 9663676416 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 7043923 (mod 8388608): B = 8114599378 (mod 9663676416), clock 30, endpoint 36146378 + 43046721 z. -/
def route167 : Chain :=
  ⟨⟨8114599378, 9663676416⟩, 30, [], 30⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8114599378 9663676416 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 7043955 (mod 8388608): B = 8114636242 (mod 9663676416), clock 30, endpoint 975956627 + 1162261467 z. -/
def route168 : Chain :=
  ⟨⟨8114636242, 9663676416⟩, 30, [], 30⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8114636242 9663676416 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 7044158 (mod 8388608): B = 8114870098 (mod 9663676416), clock 30, endpoint 36147584 + 43046721 z. -/
def route169 : Chain :=
  ⟨⟨8114870098, 9663676416⟩, 30, [], 30⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8114870098 9663676416 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 7044510 (mod 8388608): B = 8115275602 (mod 9663676416), clock 30, endpoint 976033523 + 1162261467 z. -/
def route170 : Chain :=
  ⟨⟨8115275602, 9663676416⟩, 30, [], 30⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8115275602 9663676416 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 7044662 (mod 8388608): B = 8115450706 (mod 9663676416), clock 30, endpoint 976054583 + 1162261467 z. -/
def route171 : Chain :=
  ⟨⟨8115450706, 9663676416⟩, 30, [], 30⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8115450706 9663676416 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 7044711 (mod 8388608): B = 8115507154 (mod 9663676416), clock 30, endpoint 325353791 + 387420489 z. -/
def route172 : Chain :=
  ⟨⟨8115507154, 9663676416⟩, 30, [], 30⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8115507154 9663676416 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 7044741 (mod 8388608): B = 8115541714 (mod 9663676416), clock 30, endpoint 325355177 + 387420489 z. -/
def route173 : Chain :=
  ⟨⟨8115541714, 9663676416⟩, 30, [], 30⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8115541714 9663676416 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 7044929 (mod 8388608): B = 8115758290 (mod 9663676416), clock 30, endpoint 325363859 + 387420489 z. -/
def route174 : Chain :=
  ⟨⟨8115758290, 9663676416⟩, 30, [], 30⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8115758290 9663676416 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 7044966 (mod 8388608): B = 8115800914 (mod 9663676416), clock 30, endpoint 976096703 + 1162261467 z. -/
def route175 : Chain :=
  ⟨⟨8115800914, 9663676416⟩, 30, [], 30⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8115800914 9663676416 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 7045114 (mod 8388608): B = 8115971410 (mod 9663676416), clock 30, endpoint 325372403 + 387420489 z. -/
def route176 : Chain :=
  ⟨⟨8115971410, 9663676416⟩, 30, [], 30⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8115971410 9663676416 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 7045623 (mod 8388608): B = 8116557778 (mod 9663676416), clock 30, endpoint 325395911 + 387420489 z. -/
def route177 : Chain :=
  ⟨⟨8116557778, 9663676416⟩, 30, [], 30⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8116557778 9663676416 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 7045779 (mod 8388608): B = 8116737490 (mod 9663676416), clock 30, endpoint 976209347 + 1162261467 z. -/
def route178 : Chain :=
  ⟨⟨8116737490, 9663676416⟩, 30, [], 30⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8116737490 9663676416 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 7046286 (mod 8388608): B = 8117321554 (mod 9663676416), clock 30, endpoint 976279592 + 1162261467 z. -/
def route179 : Chain :=
  ⟨⟨8117321554, 9663676416⟩, 30, [], 30⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8117321554 9663676416 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 7047166 (mod 8388608): B = 8118335314 (mod 9663676416), clock 30, endpoint 325467173 + 387420489 z. -/
def route180 : Chain :=
  ⟨⟨8118335314, 9663676416⟩, 30, [], 30⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8118335314 9663676416 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 7047251 (mod 8388608): B = 8118433234 (mod 9663676416), clock 30, endpoint 108490367 + 129140163 z. -/
def route181 : Chain :=
  ⟨⟨8118433234, 9663676416⟩, 30, [], 30⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8118433234 9663676416 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 7047807 (mod 8388608): B = 8119073746 (mod 9663676416), clock 30, endpoint 108498926 + 129140163 z. -/
def route182 : Chain :=
  ⟨⟨8119073746, 9663676416⟩, 30, [], 30⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8119073746 9663676416 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 7047821 (mod 8388608): B = 8119089874 (mod 9663676416), clock 30, endpoint 108499142 + 129140163 z. -/
def route183 : Chain :=
  ⟨⟨8119089874, 9663676416⟩, 30, [], 30⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8119089874 9663676416 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 7047921 (mod 8388608): B = 8119205074 (mod 9663676416), clock 30, endpoint 108500681 + 129140163 z. -/
def route184 : Chain :=
  ⟨⟨8119205074, 9663676416⟩, 30, [], 30⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8119205074 9663676416 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 7048301 (mod 8388608): B = 8119642834 (mod 9663676416), clock 30, endpoint 108506531 + 129140163 z. -/
def route185 : Chain :=
  ⟨⟨8119642834, 9663676416⟩, 30, [], 30⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8119642834 9663676416 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 7048505 (mod 8388608): B = 8119877842 (mod 9663676416), clock 30, endpoint 108509672 + 129140163 z. -/
def route186 : Chain :=
  ⟨⟨8119877842, 9663676416⟩, 30, [], 30⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8119877842 9663676416 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 7049783 (mod 8388608): B = 8121350098 (mod 9663676416), clock 30, endpoint 108529346 + 129140163 z. -/
def route187 : Chain :=
  ⟨⟨8121350098, 9663676416⟩, 30, [], 30⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8121350098 9663676416 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 7050066 (mod 8388608): B = 8121676114 (mod 9663676416), clock 30, endpoint 8791229882 + 10460353203 z. -/
def route188 : Chain :=
  ⟨⟨8121676114, 9663676416⟩, 30, [], 30⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8121676114 9663676416 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 7050410 (mod 8388608): B = 8122072402 (mod 9663676416), clock 30, endpoint 8791658831 + 10460353203 z. -/
def route189 : Chain :=
  ⟨⟨8122072402, 9663676416⟩, 30, [], 30⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8122072402 9663676416 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 7050415 (mod 8388608): B = 8122078162 (mod 9663676416), clock 30, endpoint 976851677 + 1162261467 z. -/
def route190 : Chain :=
  ⟨⟨8122078162, 9663676416⟩, 30, [], 30⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8122078162 9663676416 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 7050548 (mod 8388608): B = 8122231378 (mod 9663676416), clock 30, endpoint 325623368 + 387420489 z. -/
def route191 : Chain :=
  ⟨⟨8122231378, 9663676416⟩, 30, [], 30⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8122231378 9663676416 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 7050890 (mod 8388608): B = 8122625362 (mod 9663676416), clock 30, endpoint 325639163 + 387420489 z. -/
def route192 : Chain :=
  ⟨⟨8122625362, 9663676416⟩, 30, [], 30⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8122625362 9663676416 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 7051016 (mod 8388608): B = 8122770514 (mod 9663676416), clock 30, endpoint 976934945 + 1162261467 z. -/
def route193 : Chain :=
  ⟨⟨8122770514, 9663676416⟩, 30, [], 30⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8122770514 9663676416 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 7051247 (mod 8388608): B = 8123036626 (mod 9663676416), clock 30, endpoint 36183962 + 43046721 z. -/
def route194 : Chain :=
  ⟨⟨8123036626, 9663676416⟩, 30, [], 30⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8123036626 9663676416 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 7051316 (mod 8388608): B = 8123116114 (mod 9663676416), clock 30, endpoint 325658837 + 387420489 z. -/
def route195 : Chain :=
  ⟨⟨8123116114, 9663676416⟩, 30, [], 30⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8123116114 9663676416 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 7051326 (mod 8388608): B = 8123127634 (mod 9663676416), clock 30, endpoint 36184367 + 43046721 z. -/
def route196 : Chain :=
  ⟨⟨8123127634, 9663676416⟩, 30, [], 30⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8123127634 9663676416 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 7051576 (mod 8388608): B = 8123415634 (mod 9663676416), clock 30, endpoint 108556949 + 129140163 z. -/
def route197 : Chain :=
  ⟨⟨8123415634, 9663676416⟩, 30, [], 30⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8123415634 9663676416 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 7051586 (mod 8388608): B = 8123427154 (mod 9663676416), clock 30, endpoint 977013920 + 1162261467 z. -/
def route198 : Chain :=
  ⟨⟨8123427154, 9663676416⟩, 30, [], 30⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8123427154 9663676416 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 7051658 (mod 8388608): B = 8123510098 (mod 9663676416), clock 30, endpoint 325674632 + 387420489 z. -/
def route199 : Chain :=
  ⟨⟨8123510098, 9663676416⟩, 30, [], 30⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8123510098 9663676416 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 7051662 (mod 8388608): B = 8123514706 (mod 9663676416), clock 30, endpoint 977024450 + 1162261467 z. -/
def route200 : Chain :=
  ⟨⟨8123514706, 9663676416⟩, 30, [], 30⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8123514706 9663676416 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 7051814 (mod 8388608): B = 8123689810 (mod 9663676416), clock 30, endpoint 977045510 + 1162261467 z. -/
def route201 : Chain :=
  ⟨⟨8123689810, 9663676416⟩, 30, [], 30⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8123689810 9663676416 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 7051892 (mod 8388608): B = 8123779666 (mod 9663676416), clock 30, endpoint 977056316 + 1162261467 z. -/
def route202 : Chain :=
  ⟨⟨8123779666, 9663676416⟩, 30, [], 30⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8123779666 9663676416 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 7052255 (mod 8388608): B = 8124197842 (mod 9663676416), clock 30, endpoint 977106611 + 1162261467 z. -/
def route203 : Chain :=
  ⟨⟨8124197842, 9663676416⟩, 30, [], 30⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8124197842 9663676416 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 7052303 (mod 8388608): B = 8124253138 (mod 9663676416), clock 30, endpoint 325704422 + 387420489 z. -/
def route204 : Chain :=
  ⟨⟨8124253138, 9663676416⟩, 30, [], 30⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8124253138 9663676416 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 7052608 (mod 8388608): B = 8124604498 (mod 9663676416), clock 30, endpoint 325718507 + 387420489 z. -/
def route205 : Chain :=
  ⟨⟨8124604498, 9663676416⟩, 30, [], 30⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8124604498 9663676416 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 7052711 (mod 8388608): B = 8124723154 (mod 9663676416), clock 30, endpoint 977169791 + 1162261467 z. -/
def route206 : Chain :=
  ⟨⟨8124723154, 9663676416⟩, 30, [], 30⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8124723154 9663676416 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 7052863 (mod 8388608): B = 8124898258 (mod 9663676416), clock 30, endpoint 977190851 + 1162261467 z. -/
def route207 : Chain :=
  ⟨⟨8124898258, 9663676416⟩, 30, [], 30⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8124898258 9663676416 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 7052965 (mod 8388608): B = 8125015762 (mod 9663676416), clock 30, endpoint 108578333 + 129140163 z. -/
def route208 : Chain :=
  ⟨⟨8125015762, 9663676416⟩, 30, [], 30⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8125015762 9663676416 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 7052967 (mod 8388608): B = 8125018066 (mod 9663676416), clock 30, endpoint 977205260 + 1162261467 z. -/
def route209 : Chain :=
  ⟨⟨8125018066, 9663676416⟩, 30, [], 30⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8125018066 9663676416 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 7053203 (mod 8388608): B = 8125289938 (mod 9663676416), clock 30, endpoint 108581996 + 129140163 z. -/
def route210 : Chain :=
  ⟨⟨8125289938, 9663676416⟩, 30, [], 30⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8125289938 9663676416 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 7053271 (mod 8388608): B = 8125368274 (mod 9663676416), clock 30, endpoint 977247380 + 1162261467 z. -/
def route211 : Chain :=
  ⟨⟨8125368274, 9663676416⟩, 30, [], 30⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8125368274 9663676416 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 7053296 (mod 8388608): B = 8125397074 (mod 9663676416), clock 30, endpoint 977250845 + 1162261467 z. -/
def route212 : Chain :=
  ⟨⟨8125397074, 9663676416⟩, 30, [], 30⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8125397074 9663676416 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 7053659 (mod 8388608): B = 8125815250 (mod 9663676416), clock 30, endpoint 108589016 + 129140163 z. -/
def route213 : Chain :=
  ⟨⟨8125815250, 9663676416⟩, 30, [], 30⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8125815250 9663676416 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 7053748 (mod 8388608): B = 8125917778 (mod 9663676416), clock 30, endpoint 325771157 + 387420489 z. -/
def route214 : Chain :=
  ⟨⟨8125917778, 9663676416⟩, 30, [], 30⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8125917778 9663676416 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 7054216 (mod 8388608): B = 8126456914 (mod 9663676416), clock 30, endpoint 977378312 + 1162261467 z. -/
def route215 : Chain :=
  ⟨⟨8126456914, 9663676416⟩, 30, [], 30⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8126456914 9663676416 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 7054222 (mod 8388608): B = 8126463826 (mod 9663676416), clock 30, endpoint 108597683 + 129140163 z. -/
def route216 : Chain :=
  ⟨⟨8126463826, 9663676416⟩, 30, [], 30⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8126463826 9663676416 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 7054319 (mod 8388608): B = 8126575570 (mod 9663676416), clock 30, endpoint 108599177 + 129140163 z. -/
def route217 : Chain :=
  ⟨⟨8126575570, 9663676416⟩, 30, [], 30⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8126575570 9663676416 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 7054725 (mod 8388608): B = 8127043282 (mod 9663676416), clock 30, endpoint 977448836 + 1162261467 z. -/
def route218 : Chain :=
  ⟨⟨8127043282, 9663676416⟩, 30, [], 30⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8127043282 9663676416 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 7054786 (mod 8388608): B = 8127113554 (mod 9663676416), clock 30, endpoint 977457287 + 1162261467 z. -/
def route219 : Chain :=
  ⟨⟨8127113554, 9663676416⟩, 30, [], 30⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8127113554 9663676416 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 7055248 (mod 8388608): B = 8127645778 (mod 9663676416), clock 30, endpoint 108613478 + 129140163 z. -/
def route220 : Chain :=
  ⟨⟨8127645778, 9663676416⟩, 30, [], 30⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8127645778 9663676416 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 7055430 (mod 8388608): B = 8127855442 (mod 9663676416), clock 30, endpoint 36205427 + 43046721 z. -/
def route221 : Chain :=
  ⟨⟨8127855442, 9663676416⟩, 30, [], 30⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8127855442 9663676416 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 7055987 (mod 8388608): B = 8128497106 (mod 9663676416), clock 30, endpoint 8798613194 + 10460353203 z. -/
def route222 : Chain :=
  ⟨⟨8128497106, 9663676416⟩, 30, [], 30⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8128497106 9663676416 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 7056127 (mod 8388608): B = 8128658386 (mod 9663676416), clock 30, endpoint 325881029 + 387420489 z. -/
def route223 : Chain :=
  ⟨⟨8128658386, 9663676416⟩, 30, [], 30⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8128658386 9663676416 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 7056144 (mod 8388608): B = 8128677970 (mod 9663676416), clock 30, endpoint 977645441 + 1162261467 z. -/
def route224 : Chain :=
  ⟨⟨8128677970, 9663676416⟩, 30, [], 30⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8128677970 9663676416 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 7057364 (mod 8388608): B = 8130083410 (mod 9663676416), clock 30, endpoint 2933443424 + 3486784401 z. -/
def route225 : Chain :=
  ⟨⟨8130083410, 9663676416⟩, 30, [], 30⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8130083410 9663676416 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 7057951 (mod 8388608): B = 8130759634 (mod 9663676416), clock 30, endpoint 325965269 + 387420489 z. -/
def route226 : Chain :=
  ⟨⟨8130759634, 9663676416⟩, 30, [], 30⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8130759634 9663676416 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 7058271 (mod 8388608): B = 8131128274 (mod 9663676416), clock 30, endpoint 2933820425 + 3486784401 z. -/
def route227 : Chain :=
  ⟨⟨8131128274, 9663676416⟩, 30, [], 30⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8131128274 9663676416 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 7058680 (mod 8388608): B = 8131599442 (mod 9663676416), clock 30, endpoint 325998938 + 387420489 z. -/
def route228 : Chain :=
  ⟨⟨8131599442, 9663676416⟩, 30, [], 30⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8131599442 9663676416 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 7058803 (mod 8388608): B = 8131741138 (mod 9663676416), clock 30, endpoint 2934041555 + 3486784401 z. -/
def route229 : Chain :=
  ⟨⟨8131741138, 9663676416⟩, 30, [], 30⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8131741138 9663676416 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 7059086 (mod 8388608): B = 8132067154 (mod 9663676416), clock 30, endpoint 108672563 + 129140163 z. -/
def route230 : Chain :=
  ⟨⟨8132067154, 9663676416⟩, 30, [], 30⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8132067154 9663676416 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 7059527 (mod 8388608): B = 8132575186 (mod 9663676416), clock 30, endpoint 36226451 + 43046721 z. -/
def route231 : Chain :=
  ⟨⟨8132575186, 9663676416⟩, 30, [], 30⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8132575186 9663676416 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 7059891 (mod 8388608): B = 8132994514 (mod 9663676416), clock 30, endpoint 978164597 + 1162261467 z. -/
def route232 : Chain :=
  ⟨⟨8132994514, 9663676416⟩, 30, [], 30⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8132994514 9663676416 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 7060005 (mod 8388608): B = 8133125842 (mod 9663676416), clock 30, endpoint 108686711 + 129140163 z. -/
def route233 : Chain :=
  ⟨⟨8133125842, 9663676416⟩, 30, [], 30⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8133125842 9663676416 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 7060114 (mod 8388608): B = 8133251410 (mod 9663676416), clock 30, endpoint 978195494 + 1162261467 z. -/
def route234 : Chain :=
  ⟨⟨8133251410, 9663676416⟩, 30, [], 30⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8133251410 9663676416 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 7060152 (mod 8388608): B = 8133295186 (mod 9663676416), clock 30, endpoint 978200759 + 1162261467 z. -/
def route235 : Chain :=
  ⟨⟨8133295186, 9663676416⟩, 30, [], 30⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8133295186 9663676416 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 7060231 (mod 8388608): B = 8133386194 (mod 9663676416), clock 30, endpoint 326070569 + 387420489 z. -/
def route236 : Chain :=
  ⟨⟨8133386194, 9663676416⟩, 30, [], 30⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8133386194 9663676416 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 7060233 (mod 8388608): B = 8133388498 (mod 9663676416), clock 30, endpoint 108690221 + 129140163 z. -/
def route237 : Chain :=
  ⟨⟨8133388498, 9663676416⟩, 30, [], 30⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8133388498 9663676416 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 7060581 (mod 8388608): B = 8133789394 (mod 9663676416), clock 30, endpoint 326086733 + 387420489 z. -/
def route238 : Chain :=
  ⟨⟨8133789394, 9663676416⟩, 30, [], 30⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8133789394 9663676416 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 7060695 (mod 8388608): B = 8133920722 (mod 9663676416), clock 30, endpoint 326091998 + 387420489 z. -/
def route239 : Chain :=
  ⟨⟨8133920722, 9663676416⟩, 30, [], 30⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8133920722 9663676416 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 7060718 (mod 8388608): B = 8133947218 (mod 9663676416), clock 30, endpoint 2934837542 + 3486784401 z. -/
def route240 : Chain :=
  ⟨⟨8133947218, 9663676416⟩, 30, [], 30⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8133947218 9663676416 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 7060775 (mod 8388608): B = 8134012882 (mod 9663676416), clock 30, endpoint 978287078 + 1162261467 z. -/
def route241 : Chain :=
  ⟨⟨8134012882, 9663676416⟩, 30, [], 30⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8134012882 9663676416 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 7060874 (mod 8388608): B = 8134126930 (mod 9663676416), clock 30, endpoint 978300794 + 1162261467 z. -/
def route242 : Chain :=
  ⟨⟨8134126930, 9663676416⟩, 30, [], 30⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8134126930 9663676416 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 7060878 (mod 8388608): B = 8134131538 (mod 9663676416), clock 30, endpoint 2934904043 + 3486784401 z. -/
def route243 : Chain :=
  ⟨⟨8134131538, 9663676416⟩, 30, [], 30⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8134131538 9663676416 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 7060927 (mod 8388608): B = 8134187986 (mod 9663676416), clock 30, endpoint 978308138 + 1162261467 z. -/
def route244 : Chain :=
  ⟨⟨8134187986, 9663676416⟩, 30, [], 30⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8134187986 9663676416 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 7061062 (mod 8388608): B = 8134343506 (mod 9663676416), clock 30, endpoint 108702983 + 129140163 z. -/
def route245 : Chain :=
  ⟨⟨8134343506, 9663676416⟩, 30, [], 30⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8134343506 9663676416 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 7061237 (mod 8388608): B = 8134545106 (mod 9663676416), clock 30, endpoint 36235226 + 43046721 z. -/
def route246 : Chain :=
  ⟨⟨8134545106, 9663676416⟩, 30, [], 30⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8134545106 9663676416 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 7061607 (mod 8388608): B = 8134971346 (mod 9663676416), clock 30, endpoint 326134118 + 387420489 z. -/
def route247 : Chain :=
  ⟨⟨8134971346, 9663676416⟩, 30, [], 30⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8134971346 9663676416 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 7061683 (mod 8388608): B = 8135058898 (mod 9663676416), clock 30, endpoint 326137628 + 387420489 z. -/
def route248 : Chain :=
  ⟨⟨8135058898, 9663676416⟩, 30, [], 30⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8135058898 9663676416 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 7062270 (mod 8388608): B = 8135735122 (mod 9663676416), clock 30, endpoint 978494213 + 1162261467 z. -/
def route249 : Chain :=
  ⟨⟨8135735122, 9663676416⟩, 30, [], 30⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8135735122 9663676416 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 7062399 (mod 8388608): B = 8135883730 (mod 9663676416), clock 30, endpoint 108723566 + 129140163 z. -/
def route250 : Chain :=
  ⟨⟨8135883730, 9663676416⟩, 30, [], 30⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8135883730 9663676416 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 7062841 (mod 8388608): B = 8136392914 (mod 9663676416), clock 30, endpoint 108730370 + 129140163 z. -/
def route251 : Chain :=
  ⟨⟨8136392914, 9663676416⟩, 30, [], 30⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8136392914 9663676416 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 7063297 (mod 8388608): B = 8136918226 (mod 9663676416), clock 30, endpoint 108737390 + 129140163 z. -/
def route252 : Chain :=
  ⟨⟨8136918226, 9663676416⟩, 30, [], 30⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8136918226 9663676416 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 7063423 (mod 8388608): B = 8137063378 (mod 9663676416), clock 30, endpoint 326217989 + 387420489 z. -/
def route253 : Chain :=
  ⟨⟨8137063378, 9663676416⟩, 30, [], 30⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8137063378 9663676416 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 7063466 (mod 8388608): B = 8137112914 (mod 9663676416), clock 30, endpoint 978659921 + 1162261467 z. -/
def route254 : Chain :=
  ⟨⟨8137112914, 9663676416⟩, 30, [], 30⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8137112914 9663676416 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 7065214 (mod 8388608): B = 8139126610 (mod 9663676416), clock 30, endpoint 8810119001 + 10460353203 z. -/
def route255 : Chain :=
  ⟨⟨8139126610, 9663676416⟩, 30, [], 30⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8139126610 9663676416 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 7065221 (mod 8388608): B = 8139134674 (mod 9663676416), clock 30, endpoint 978903083 + 1162261467 z. -/
def route256 : Chain :=
  ⟨⟨8139134674, 9663676416⟩, 30, [], 30⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8139134674 9663676416 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 7065370 (mod 8388608): B = 8139306322 (mod 9663676416), clock 30, endpoint 2936771174 + 3486784401 z. -/
def route257 : Chain :=
  ⟨⟨8139306322, 9663676416⟩, 30, [], 30⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8139306322 9663676416 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 7065506 (mod 8388608): B = 8139462994 (mod 9663676416), clock 30, endpoint 326314190 + 387420489 z. -/
def route258 : Chain :=
  ⟨⟨8139462994, 9663676416⟩, 30, [], 30⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8139462994 9663676416 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 7065615 (mod 8388608): B = 8139588562 (mod 9663676416), clock 30, endpoint 108773075 + 129140163 z. -/
def route259 : Chain :=
  ⟨⟨8139588562, 9663676416⟩, 30, [], 30⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8139588562 9663676416 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 7065620 (mod 8388608): B = 8139594322 (mod 9663676416), clock 30, endpoint 326319455 + 387420489 z. -/
def route260 : Chain :=
  ⟨⟨8139594322, 9663676416⟩, 30, [], 30⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8139594322 9663676416 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 7065741 (mod 8388608): B = 8139733714 (mod 9663676416), clock 30, endpoint 326325044 + 387420489 z. -/
def route261 : Chain :=
  ⟨⟨8139733714, 9663676416⟩, 30, [], 30⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8139733714 9663676416 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 7065841 (mod 8388608): B = 8139848914 (mod 9663676416), clock 30, endpoint 2936966951 + 3486784401 z. -/
def route262 : Chain :=
  ⟨⟨8139848914, 9663676416⟩, 30, [], 30⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8139848914 9663676416 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 7065925 (mod 8388608): B = 8139945682 (mod 9663676416), clock 30, endpoint 36259283 + 43046721 z. -/
def route263 : Chain :=
  ⟨⟨8139945682, 9663676416⟩, 30, [], 30⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8139945682 9663676416 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 7065957 (mod 8388608): B = 8139982546 (mod 9663676416), clock 30, endpoint 108778340 + 129140163 z. -/
def route264 : Chain :=
  ⟨⟨8139982546, 9663676416⟩, 30, [], 30⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8139982546 9663676416 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 7065969 (mod 8388608): B = 8139996370 (mod 9663676416), clock 30, endpoint 326335574 + 387420489 z. -/
def route265 : Chain :=
  ⟨⟨8139996370, 9663676416⟩, 30, [], 30⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8139996370 9663676416 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 7066031 (mod 8388608): B = 8140067794 (mod 9663676416), clock 30, endpoint 2937045926 + 3486784401 z. -/
def route266 : Chain :=
  ⟨⟨8140067794, 9663676416⟩, 30, [], 30⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8140067794 9663676416 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 7066425 (mod 8388608): B = 8140521682 (mod 9663676416), clock 30, endpoint 326356634 + 387420489 z. -/
def route267 : Chain :=
  ⟨⟨8140521682, 9663676416⟩, 30, [], 30⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8140521682 9663676416 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 7067095 (mod 8388608): B = 8141293522 (mod 9663676416), clock 30, endpoint 2937488186 + 3486784401 z. -/
def route268 : Chain :=
  ⟨⟨8141293522, 9663676416⟩, 30, [], 30⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8141293522 9663676416 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 7067109 (mod 8388608): B = 8141309650 (mod 9663676416), clock 30, endpoint 326388224 + 387420489 z. -/
def route269 : Chain :=
  ⟨⟨8141309650, 9663676416⟩, 30, [], 30⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8141309650 9663676416 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 7067126 (mod 8388608): B = 8141329234 (mod 9663676416), clock 30, endpoint 979167023 + 1162261467 z. -/
def route270 : Chain :=
  ⟨⟨8141329234, 9663676416⟩, 30, [], 30⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8141329234 9663676416 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 7067294 (mod 8388608): B = 8141522770 (mod 9663676416), clock 30, endpoint 979190300 + 1162261467 z. -/
def route271 : Chain :=
  ⟨⟨8141522770, 9663676416⟩, 30, [], 30⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8141522770 9663676416 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 7067322 (mod 8388608): B = 8141555026 (mod 9663676416), clock 30, endpoint 979194179 + 1162261467 z. -/
def route272 : Chain :=
  ⟨⟨8141555026, 9663676416⟩, 30, [], 30⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8141555026 9663676416 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 7067406 (mod 8388608): B = 8141651794 (mod 9663676416), clock 30, endpoint 326401940 + 387420489 z. -/
def route273 : Chain :=
  ⟨⟨8141651794, 9663676416⟩, 30, [], 30⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8141651794 9663676416 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 7067415 (mod 8388608): B = 8141662162 (mod 9663676416), clock 30, endpoint 108800786 + 129140163 z. -/
def route274 : Chain :=
  ⟨⟨8141662162, 9663676416⟩, 30, [], 30⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8141662162 9663676416 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 7067536 (mod 8388608): B = 8141801554 (mod 9663676416), clock 30, endpoint 2937671489 + 3486784401 z. -/
def route275 : Chain :=
  ⟨⟨8141801554, 9663676416⟩, 30, [], 30⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8141801554 9663676416 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 7067735 (mod 8388608): B = 8142030802 (mod 9663676416), clock 30, endpoint 36268571 + 43046721 z. -/
def route276 : Chain :=
  ⟨⟨8142030802, 9663676416⟩, 30, [], 30⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8142030802 9663676416 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 7068110 (mod 8388608): B = 8142462802 (mod 9663676416), clock 30, endpoint 8813730224 + 10460353203 z. -/
def route277 : Chain :=
  ⟨⟨8142462802, 9663676416⟩, 30, [], 30⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8142462802 9663676416 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 7068326 (mod 8388608): B = 8142711634 (mod 9663676416), clock 30, endpoint 326444429 + 387420489 z. -/
def route278 : Chain :=
  ⟨⟨8142711634, 9663676416⟩, 30, [], 30⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8142711634 9663676416 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 7068630 (mod 8388608): B = 8143061842 (mod 9663676416), clock 30, endpoint 326458469 + 387420489 z. -/
def route279 : Chain :=
  ⟨⟨8143061842, 9663676416⟩, 30, [], 30⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8143061842 9663676416 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 7068848 (mod 8388608): B = 8143312978 (mod 9663676416), clock 30, endpoint 326468537 + 387420489 z. -/
def route280 : Chain :=
  ⟨⟨8143312978, 9663676416⟩, 30, [], 30⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8143312978 9663676416 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 7069307 (mod 8388608): B = 8143841746 (mod 9663676416), clock 30, endpoint 12092213 + 14348907 z. -/
def route281 : Chain :=
  ⟨⟨8143841746, 9663676416⟩, 30, [], 30⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8143841746 9663676416 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 7069445 (mod 8388608): B = 8144000722 (mod 9663676416), clock 30, endpoint 36277346 + 43046721 z. -/
def route282 : Chain :=
  ⟨⟨8144000722, 9663676416⟩, 30, [], 30⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8144000722 9663676416 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 7069510 (mod 8388608): B = 8144075602 (mod 9663676416), clock 30, endpoint 326499113 + 387420489 z. -/
def route283 : Chain :=
  ⟨⟨8144075602, 9663676416⟩, 30, [], 30⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8144075602 9663676416 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 7069911 (mod 8388608): B = 8144537554 (mod 9663676416), clock 30, endpoint 979552892 + 1162261467 z. -/
def route284 : Chain :=
  ⟨⟨8144537554, 9663676416⟩, 30, [], 30⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8144537554 9663676416 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 7070054 (mod 8388608): B = 8144702290 (mod 9663676416), clock 30, endpoint 108841412 + 129140163 z. -/
def route285 : Chain :=
  ⟨⟨8144702290, 9663676416⟩, 30, [], 30⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8144702290 9663676416 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 7070471 (mod 8388608): B = 8145182674 (mod 9663676416), clock 30, endpoint 979630481 + 1162261467 z. -/
def route286 : Chain :=
  ⟨⟨8145182674, 9663676416⟩, 30, [], 30⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8145182674 9663676416 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 7071080 (mod 8388608): B = 8145884242 (mod 9663676416), clock 30, endpoint 108857207 + 129140163 z. -/
def route287 : Chain :=
  ⟨⟨8145884242, 9663676416⟩, 30, [], 30⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8145884242 9663676416 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 7071189 (mod 8388608): B = 8146009810 (mod 9663676416), clock 30, endpoint 326576654 + 387420489 z. -/
def route288 : Chain :=
  ⟨⟨8146009810, 9663676416⟩, 30, [], 30⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8146009810 9663676416 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 7071330 (mod 8388608): B = 8146172242 (mod 9663676416), clock 30, endpoint 979749497 + 1162261467 z. -/
def route289 : Chain :=
  ⟨⟨8146172242, 9663676416⟩, 30, [], 30⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8146172242 9663676416 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 7071398 (mod 8388608): B = 8146250578 (mod 9663676416), clock 30, endpoint 108862103 + 129140163 z. -/
def route290 : Chain :=
  ⟨⟨8146250578, 9663676416⟩, 30, [], 30⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8146250578 9663676416 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 7071498 (mod 8388608): B = 8146365778 (mod 9663676416), clock 30, endpoint 108863642 + 129140163 z. -/
def route291 : Chain :=
  ⟨⟨8146365778, 9663676416⟩, 30, [], 30⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8146365778 9663676416 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 7071672 (mod 8388608): B = 8146566226 (mod 9663676416), clock 30, endpoint 979796882 + 1162261467 z. -/
def route292 : Chain :=
  ⟨⟨8146566226, 9663676416⟩, 30, [], 30⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8146566226 9663676416 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 7071998 (mod 8388608): B = 8146941778 (mod 9663676416), clock 30, endpoint 979842050 + 1162261467 z. -/
def route293 : Chain :=
  ⟨⟨8146941778, 9663676416⟩, 30, [], 30⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8146941778 9663676416 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 7072408 (mod 8388608): B = 8147414098 (mod 9663676416), clock 30, endpoint 2939696570 + 3486784401 z. -/
def route294 : Chain :=
  ⟨⟨8147414098, 9663676416⟩, 30, [], 30⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8147414098 9663676416 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 7072570 (mod 8388608): B = 8147600722 (mod 9663676416), clock 30, endpoint 2939763905 + 3486784401 z. -/
def route295 : Chain :=
  ⟨⟨8147600722, 9663676416⟩, 30, [], 30⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8147600722 9663676416 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 7072978 (mod 8388608): B = 8148070738 (mod 9663676416), clock 30, endpoint 2939933495 + 3486784401 z. -/
def route296 : Chain :=
  ⟨⟨8148070738, 9663676416⟩, 30, [], 30⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8148070738 9663676416 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 7073144 (mod 8388608): B = 8148261970 (mod 9663676416), clock 30, endpoint 326666945 + 387420489 z. -/
def route297 : Chain :=
  ⟨⟨8148261970, 9663676416⟩, 30, [], 30⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8148261970 9663676416 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 7073193 (mod 8388608): B = 8148318418 (mod 9663676416), clock 30, endpoint 36296579 + 43046721 z. -/
def route298 : Chain :=
  ⟨⟨8148318418, 9663676416⟩, 30, [], 30⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8148318418 9663676416 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 7073334 (mod 8388608): B = 8148480850 (mod 9663676416), clock 30, endpoint 980027156 + 1162261467 z. -/
def route299 : Chain :=
  ⟨⟨8148480850, 9663676416⟩, 30, [], 30⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8148480850 9663676416 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 7073582 (mod 8388608): B = 8148766546 (mod 9663676416), clock 30, endpoint 2940184550 + 3486784401 z. -/
def route300 : Chain :=
  ⟨⟨8148766546, 9663676416⟩, 30, [], 30⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8148766546 9663676416 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 7073848 (mod 8388608): B = 8149072978 (mod 9663676416), clock 30, endpoint 2940295115 + 3486784401 z. -/
def route301 : Chain :=
  ⟨⟨8149072978, 9663676416⟩, 30, [], 30⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8149072978 9663676416 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 7074163 (mod 8388608): B = 8149435858 (mod 9663676416), clock 30, endpoint 326714006 + 387420489 z. -/
def route302 : Chain :=
  ⟨⟨8149435858, 9663676416⟩, 30, [], 30⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8149435858 9663676416 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 7075539 (mod 8388608): B = 8151021010 (mod 9663676416), clock 30, endpoint 326777555 + 387420489 z. -/
def route303 : Chain :=
  ⟨⟨8151021010, 9663676416⟩, 30, [], 30⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8151021010 9663676416 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 7075640 (mod 8388608): B = 8151137362 (mod 9663676416), clock 30, endpoint 2941039973 + 3486784401 z. -/
def route304 : Chain :=
  ⟨⟨8151137362, 9663676416⟩, 30, [], 30⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8151137362 9663676416 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 7075973 (mod 8388608): B = 8151520978 (mod 9663676416), clock 30, endpoint 980392796 + 1162261467 z. -/
def route305 : Chain :=
  ⟨⟨8151520978, 9663676416⟩, 30, [], 30⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8151520978 9663676416 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 7076026 (mod 8388608): B = 8151582034 (mod 9663676416), clock 30, endpoint 2941200416 + 3486784401 z. -/
def route306 : Chain :=
  ⟨⟨8151582034, 9663676416⟩, 30, [], 30⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8151582034 9663676416 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 7076174 (mod 8388608): B = 8151752530 (mod 9663676416), clock 30, endpoint 980420645 + 1162261467 z. -/
def route307 : Chain :=
  ⟨⟨8151752530, 9663676416⟩, 30, [], 30⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8151752530 9663676416 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 7076222 (mod 8388608): B = 8151807826 (mod 9663676416), clock 30, endpoint 326809100 + 387420489 z. -/
def route308 : Chain :=
  ⟨⟨8151807826, 9663676416⟩, 30, [], 30⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8151807826 9663676416 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 7076251 (mod 8388608): B = 8151841234 (mod 9663676416), clock 30, endpoint 326810438 + 387420489 z. -/
def route309 : Chain :=
  ⟨⟨8151841234, 9663676416⟩, 30, [], 30⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8151841234 9663676416 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 7076863 (mod 8388608): B = 8152546258 (mod 9663676416), clock 30, endpoint 108946235 + 129140163 z. -/
def route310 : Chain :=
  ⟨⟨8152546258, 9663676416⟩, 30, [], 30⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8152546258 9663676416 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 7076896 (mod 8388608): B = 8152584274 (mod 9663676416), clock 30, endpoint 980520680 + 1162261467 z. -/
def route311 : Chain :=
  ⟨⟨8152584274, 9663676416⟩, 30, [], 30⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8152584274 9663676416 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 7076934 (mod 8388608): B = 8152628050 (mod 9663676416), clock 30, endpoint 980525945 + 1162261467 z. -/
def route312 : Chain :=
  ⟨⟨8152628050, 9663676416⟩, 30, [], 30⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8152628050 9663676416 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 7077255 (mod 8388608): B = 8152997842 (mod 9663676416), clock 30, endpoint 326856809 + 387420489 z. -/
def route313 : Chain :=
  ⟨⟨8152997842, 9663676416⟩, 30, [], 30⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8152997842 9663676416 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 7077614 (mod 8388608): B = 8153411410 (mod 9663676416), clock 30, endpoint 326873387 + 387420489 z. -/
def route314 : Chain :=
  ⟨⟨8153411410, 9663676416⟩, 30, [], 30⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8153411410 9663676416 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 7077874 (mod 8388608): B = 8153710930 (mod 9663676416), clock 30, endpoint 980656184 + 1162261467 z. -/
def route315 : Chain :=
  ⟨⟨8153710930, 9663676416⟩, 30, [], 30⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8153710930 9663676416 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 7077974 (mod 8388608): B = 8153826130 (mod 9663676416), clock 30, endpoint 2942010116 + 3486784401 z. -/
def route316 : Chain :=
  ⟨⟨8153826130, 9663676416⟩, 30, [], 30⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8153826130 9663676416 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 7078293 (mod 8388608): B = 8154193618 (mod 9663676416), clock 30, endpoint 108968249 + 129140163 z. -/
def route317 : Chain :=
  ⟨⟨8154193618, 9663676416⟩, 30, [], 30⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8154193618 9663676416 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 7079187 (mod 8388608): B = 8155223506 (mod 9663676416), clock 30, endpoint 326946035 + 387420489 z. -/
def route318 : Chain :=
  ⟨⟨8155223506, 9663676416⟩, 30, [], 30⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8155223506 9663676416 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 7079485 (mod 8388608): B = 8155566802 (mod 9663676416), clock 30, endpoint 108986600 + 129140163 z. -/
def route319 : Chain :=
  ⟨⟨8155566802, 9663676416⟩, 30, [], 30⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8155566802 9663676416 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 7080079 (mod 8388608): B = 8156251090 (mod 9663676416), clock 30, endpoint 108995744 + 129140163 z. -/
def route320 : Chain :=
  ⟨⟨8156251090, 9663676416⟩, 30, [], 30⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8156251090 9663676416 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 7080681 (mod 8388608): B = 8156944594 (mod 9663676416), clock 30, endpoint 981045101 + 1162261467 z. -/
def route321 : Chain :=
  ⟨⟨8156944594, 9663676416⟩, 30, [], 30⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8156944594 9663676416 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 7081443 (mod 8388608): B = 8157822418 (mod 9663676416), clock 30, endpoint 36338915 + 43046721 z. -/
def route322 : Chain :=
  ⟨⟨8157822418, 9663676416⟩, 30, [], 30⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8157822418 9663676416 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 7081879 (mod 8388608): B = 8158324690 (mod 9663676416), clock 30, endpoint 109023455 + 129140163 z. -/
def route323 : Chain :=
  ⟨⟨8158324690, 9663676416⟩, 30, [], 30⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8158324690 9663676416 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 7081908 (mod 8388608): B = 8158358098 (mod 9663676416), clock 30, endpoint 327071702 + 387420489 z. -/
def route324 : Chain :=
  ⟨⟨8158358098, 9663676416⟩, 30, [], 30⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8158358098 9663676416 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 7082008 (mod 8388608): B = 8158473298 (mod 9663676416), clock 30, endpoint 981228959 + 1162261467 z. -/
def route325 : Chain :=
  ⟨⟨8158473298, 9663676416⟩, 30, [], 30⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8158473298 9663676416 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 7082197 (mod 8388608): B = 8158691026 (mod 9663676416), clock 30, endpoint 327085049 + 387420489 z. -/
def route326 : Chain :=
  ⟨⟨8158691026, 9663676416⟩, 30, [], 30⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8158691026 9663676416 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 7082397 (mod 8388608): B = 8158921426 (mod 9663676416), clock 30, endpoint 109031429 + 129140163 z. -/
def route327 : Chain :=
  ⟨⟨8158921426, 9663676416⟩, 30, [], 30⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8158921426 9663676416 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 7082587 (mod 8388608): B = 8159140306 (mod 9663676416), clock 30, endpoint 109034354 + 129140163 z. -/
def route328 : Chain :=
  ⟨⟨8159140306, 9663676416⟩, 30, [], 30⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8159140306 9663676416 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 7083059 (mod 8388608): B = 8159684050 (mod 9663676416), clock 30, endpoint 2944123733 + 3486784401 z. -/
def route329 : Chain :=
  ⟨⟨8159684050, 9663676416⟩, 30, [], 30⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8159684050 9663676416 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 7083247 (mod 8388608): B = 8159900626 (mod 9663676416), clock 30, endpoint 109044515 + 129140163 z. -/
def route330 : Chain :=
  ⟨⟨8159900626, 9663676416⟩, 30, [], 30⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8159900626 9663676416 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 7083347 (mod 8388608): B = 8160015826 (mod 9663676416), clock 30, endpoint 109046054 + 129140163 z. -/
def route331 : Chain :=
  ⟨⟨8160015826, 9663676416⟩, 30, [], 30⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8160015826 9663676416 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 7083511 (mod 8388608): B = 8160204754 (mod 9663676416), clock 30, endpoint 327145736 + 387420489 z. -/
def route332 : Chain :=
  ⟨⟨8160204754, 9663676416⟩, 30, [], 30⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8160204754 9663676416 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 7083550 (mod 8388608): B = 8160249682 (mod 9663676416), clock 30, endpoint 327147536 + 387420489 z. -/
def route333 : Chain :=
  ⟨⟨8160249682, 9663676416⟩, 30, [], 30⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8160249682 9663676416 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 7083625 (mod 8388608): B = 8160336082 (mod 9663676416), clock 30, endpoint 327151001 + 387420489 z. -/
def route334 : Chain :=
  ⟨⟨8160336082, 9663676416⟩, 30, [], 30⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8160336082 9663676416 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 7083664 (mod 8388608): B = 8160381010 (mod 9663676416), clock 30, endpoint 327152801 + 387420489 z. -/
def route335 : Chain :=
  ⟨⟨8160381010, 9663676416⟩, 30, [], 30⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8160381010 9663676416 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 7084150 (mod 8388608): B = 8160940882 (mod 9663676416), clock 30, endpoint 327175247 + 387420489 z. -/
def route336 : Chain :=
  ⟨⟨8160940882, 9663676416⟩, 30, [], 30⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8160940882 9663676416 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 7084158 (mod 8388608): B = 8160950098 (mod 9663676416), clock 30, endpoint 327175616 + 387420489 z. -/
def route337 : Chain :=
  ⟨⟨8160950098, 9663676416⟩, 30, [], 30⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8160950098 9663676416 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 7084295 (mod 8388608): B = 8161107922 (mod 9663676416), clock 30, endpoint 2944637489 + 3486784401 z. -/
def route338 : Chain :=
  ⟨⟨8161107922, 9663676416⟩, 30, [], 30⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8161107922 9663676416 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 7084679 (mod 8388608): B = 8161550290 (mod 9663676416), clock 30, endpoint 981599033 + 1162261467 z. -/
def route339 : Chain :=
  ⟨⟨8161550290, 9663676416⟩, 30, [], 30⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8161550290 9663676416 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 7084881 (mod 8388608): B = 8161782994 (mod 9663676416), clock 30, endpoint 981627020 + 1162261467 z. -/
def route340 : Chain :=
  ⟨⟨8161782994, 9663676416⟩, 30, [], 30⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8161782994 9663676416 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 7084979 (mod 8388608): B = 8161895890 (mod 9663676416), clock 30, endpoint 2944921799 + 3486784401 z. -/
def route341 : Chain :=
  ⟨⟨8161895890, 9663676416⟩, 30, [], 30⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8161895890 9663676416 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 7085062 (mod 8388608): B = 8161991506 (mod 9663676416), clock 30, endpoint 327217367 + 387420489 z. -/
def route342 : Chain :=
  ⟨⟨8161991506, 9663676416⟩, 30, [], 30⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8161991506 9663676416 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 7085074 (mod 8388608): B = 8162005330 (mod 9663676416), clock 30, endpoint 981653762 + 1162261467 z. -/
def route343 : Chain :=
  ⟨⟨8162005330, 9663676416⟩, 30, [], 30⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8162005330 9663676416 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 7085176 (mod 8388608): B = 8162122834 (mod 9663676416), clock 30, endpoint 327222632 + 387420489 z. -/
def route344 : Chain :=
  ⟨⟨8162122834, 9663676416⟩, 30, [], 30⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8162122834 9663676416 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 7085378 (mod 8388608): B = 8162355538 (mod 9663676416), clock 30, endpoint 981695882 + 1162261467 z. -/
def route345 : Chain :=
  ⟨⟨8162355538, 9663676416⟩, 30, [], 30⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8162355538 9663676416 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 7085944 (mod 8388608): B = 8163007570 (mod 9663676416), clock 30, endpoint 327258101 + 387420489 z. -/
def route346 : Chain :=
  ⟨⟨8163007570, 9663676416⟩, 30, [], 30⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8163007570 9663676416 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 7086378 (mod 8388608): B = 8163507538 (mod 9663676416), clock 30, endpoint 26509529684 + 31381059609 z. -/
def route347 : Chain :=
  ⟨⟨8163507538, 9663676416⟩, 30, [], 30⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8163507538 9663676416 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 7086518 (mod 8388608): B = 8163668818 (mod 9663676416), clock 30, endpoint 981853832 + 1162261467 z. -/
def route348 : Chain :=
  ⟨⟨8163668818, 9663676416⟩, 30, [], 30⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8163668818 9663676416 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 7086684 (mod 8388608): B = 8163860050 (mod 9663676416), clock 30, endpoint 109097426 + 129140163 z. -/
def route349 : Chain :=
  ⟨⟨8163860050, 9663676416⟩, 30, [], 30⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8163860050 9663676416 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 7086912 (mod 8388608): B = 8164122706 (mod 9663676416), clock 30, endpoint 109100936 + 129140163 z. -/
def route350 : Chain :=
  ⟨⟨8164122706, 9663676416⟩, 30, [], 30⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8164122706 9663676416 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 7086981 (mod 8388608): B = 8164202194 (mod 9663676416), clock 30, endpoint 981917984 + 1162261467 z. -/
def route351 : Chain :=
  ⟨⟨8164202194, 9663676416⟩, 30, [], 30⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8164202194 9663676416 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 7087086 (mod 8388608): B = 8164323154 (mod 9663676416), clock 30, endpoint 981932528 + 1162261467 z. -/
def route352 : Chain :=
  ⟨⟨8164323154, 9663676416⟩, 30, [], 30⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8164323154 9663676416 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 7087298 (mod 8388608): B = 8164567378 (mod 9663676416), clock 30, endpoint 981961901 + 1162261467 z. -/
def route353 : Chain :=
  ⟨⟨8164567378, 9663676416⟩, 30, [], 30⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8164567378 9663676416 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 7087335 (mod 8388608): B = 8164610002 (mod 9663676416), clock 30, endpoint 327322343 + 387420489 z. -/
def route354 : Chain :=
  ⟨⟨8164610002, 9663676416⟩, 30, [], 30⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8164610002 9663676416 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 7087526 (mod 8388608): B = 8164830034 (mod 9663676416), clock 30, endpoint 981993491 + 1162261467 z. -/
def route355 : Chain :=
  ⟨⟨8164830034, 9663676416⟩, 30, [], 30⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8164830034 9663676416 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 7087732 (mod 8388608): B = 8165067346 (mod 9663676416), clock 30, endpoint 982022033 + 1162261467 z. -/
def route356 : Chain :=
  ⟨⟨8165067346, 9663676416⟩, 30, [], 30⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8165067346 9663676416 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 7087830 (mod 8388608): B = 8165180242 (mod 9663676416), clock 30, endpoint 982035611 + 1162261467 z. -/
def route357 : Chain :=
  ⟨⟨8165180242, 9663676416⟩, 30, [], 30⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8165180242 9663676416 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 7087960 (mod 8388608): B = 8165330002 (mod 9663676416), clock 30, endpoint 982053623 + 1162261467 z. -/
def route358 : Chain :=
  ⟨⟨8165330002, 9663676416⟩, 30, [], 30⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8165330002 9663676416 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 7088166 (mod 8388608): B = 8165567314 (mod 9663676416), clock 30, endpoint 109120241 + 129140163 z. -/
def route359 : Chain :=
  ⟨⟨8165567314, 9663676416⟩, 30, [], 30⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8165567314 9663676416 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 7088541 (mod 8388608): B = 8165999314 (mod 9663676416), clock 30, endpoint 327378044 + 387420489 z. -/
def route360 : Chain :=
  ⟨⟨8165999314, 9663676416⟩, 30, [], 30⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8165999314 9663676416 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 7089166 (mod 8388608): B = 8166719314 (mod 9663676416), clock 30, endpoint 982220717 + 1162261467 z. -/
def route361 : Chain :=
  ⟨⟨8166719314, 9663676416⟩, 30, [], 30⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8166719314 9663676416 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 7089534 (mod 8388608): B = 8167143250 (mod 9663676416), clock 30, endpoint 109141301 + 129140163 z. -/
def route362 : Chain :=
  ⟨⟨8167143250, 9663676416⟩, 30, [], 30⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8167143250 9663676416 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 7089598 (mod 8388608): B = 8167216978 (mod 9663676416), clock 30, endpoint 2946841715 + 3486784401 z. -/
def route363 : Chain :=
  ⟨⟨8167216978, 9663676416⟩, 30, [], 30⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8167216978 9663676416 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 7090770 (mod 8388608): B = 8168567122 (mod 9663676416), clock 30, endpoint 2947328864 + 3486784401 z. -/
def route364 : Chain :=
  ⟨⟨8168567122, 9663676416⟩, 30, [], 30⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8168567122 9663676416 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 7091223 (mod 8388608): B = 8169088978 (mod 9663676416), clock 30, endpoint 982505720 + 1162261467 z. -/
def route365 : Chain :=
  ⟨⟨8169088978, 9663676416⟩, 30, [], 30⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8169088978 9663676416 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 7091371 (mod 8388608): B = 8169259474 (mod 9663676416), clock 30, endpoint 327508742 + 387420489 z. -/
def route366 : Chain :=
  ⟨⟨8169259474, 9663676416⟩, 30, [], 30⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8169259474 9663676416 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 7091599 (mod 8388608): B = 8169522130 (mod 9663676416), clock 30, endpoint 327519272 + 387420489 z. -/
def route367 : Chain :=
  ⟨⟨8169522130, 9663676416⟩, 30, [], 30⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8169522130 9663676416 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 7091667 (mod 8388608): B = 8169600466 (mod 9663676416), clock 30, endpoint 327522413 + 387420489 z. -/
def route368 : Chain :=
  ⟨⟨8169600466, 9663676416⟩, 30, [], 30⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8169600466 9663676416 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 7091751 (mod 8388608): B = 8169697234 (mod 9663676416), clock 30, endpoint 327526292 + 387420489 z. -/
def route369 : Chain :=
  ⟨⟨8169697234, 9663676416⟩, 30, [], 30⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8169697234 9663676416 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 7091875 (mod 8388608): B = 8169840082 (mod 9663676416), clock 30, endpoint 36392447 + 43046721 z. -/
def route370 : Chain :=
  ⟨⟨8169840082, 9663676416⟩, 30, [], 30⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8169840082 9663676416 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 7091945 (mod 8388608): B = 8169920722 (mod 9663676416), clock 30, endpoint 982605755 + 1162261467 z. -/
def route371 : Chain :=
  ⟨⟨8169920722, 9663676416⟩, 30, [], 30⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8169920722 9663676416 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 7092581 (mod 8388608): B = 8170653394 (mod 9663676416), clock 30, endpoint 109188209 + 129140163 z. -/
def route372 : Chain :=
  ⟨⟨8170653394, 9663676416⟩, 30, [], 30⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8170653394 9663676416 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 7092591 (mod 8388608): B = 8170664914 (mod 9663676416), clock 30, endpoint 982695260 + 1162261467 z. -/
def route373 : Chain :=
  ⟨⟨8170664914, 9663676416⟩, 30, [], 30⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8170664914 9663676416 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 7092766 (mod 8388608): B = 8170866514 (mod 9663676416), clock 30, endpoint 982719506 + 1162261467 z. -/
def route374 : Chain :=
  ⟨⟨8170866514, 9663676416⟩, 30, [], 30⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8170866514 9663676416 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 7093157 (mod 8388608): B = 8171316946 (mod 9663676416), clock 30, endpoint 327591227 + 387420489 z. -/
def route375 : Chain :=
  ⟨⟨8171316946, 9663676416⟩, 30, [], 30⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8171316946 9663676416 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 7093560 (mod 8388608): B = 8171781202 (mod 9663676416), clock 30, endpoint 327609839 + 387420489 z. -/
def route376 : Chain :=
  ⟨⟨8171781202, 9663676416⟩, 30, [], 30⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8171781202 9663676416 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 7093605 (mod 8388608): B = 8171833042 (mod 9663676416), clock 30, endpoint 327611918 + 387420489 z. -/
def route377 : Chain :=
  ⟨⟨8171833042, 9663676416⟩, 30, [], 30⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8171833042 9663676416 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 7093706 (mod 8388608): B = 8171949394 (mod 9663676416), clock 30, endpoint 982849745 + 1162261467 z. -/
def route378 : Chain :=
  ⟨⟨8171949394, 9663676416⟩, 30, [], 30⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8171949394 9663676416 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 7093902 (mod 8388608): B = 8172175186 (mod 9663676416), clock 30, endpoint 327625634 + 387420489 z. -/
def route379 : Chain :=
  ⟨⟨8172175186, 9663676416⟩, 30, [], 30⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8172175186 9663676416 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 7094738 (mod 8388608): B = 8173138258 (mod 9663676416), clock 30, endpoint 327664244 + 387420489 z. -/
def route380 : Chain :=
  ⟨⟨8173138258, 9663676416⟩, 30, [], 30⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8173138258 9663676416 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 7095282 (mod 8388608): B = 8173764946 (mod 9663676416), clock 30, endpoint 8847612929 + 10460353203 z. -/
def route381 : Chain :=
  ⟨⟨8173764946, 9663676416⟩, 30, [], 30⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8173764946 9663676416 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 7095403 (mod 8388608): B = 8173904338 (mod 9663676416), clock 30, endpoint 983084870 + 1162261467 z. -/
def route382 : Chain :=
  ⟨⟨8173904338, 9663676416⟩, 30, [], 30⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8173904338 9663676416 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 7095667 (mod 8388608): B = 8174208466 (mod 9663676416), clock 30, endpoint 983121446 + 1162261467 z. -/
def route383 : Chain :=
  ⟨⟨8174208466, 9663676416⟩, 30, [], 30⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8174208466 9663676416 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 7095695 (mod 8388608): B = 8174240722 (mod 9663676416), clock 30, endpoint 327708443 + 387420489 z. -/
def route384 : Chain :=
  ⟨⟨8174240722, 9663676416⟩, 30, [], 30⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8174240722 9663676416 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 7095759 (mod 8388608): B = 8174314450 (mod 9663676416), clock 30, endpoint 109237133 + 129140163 z. -/
def route385 : Chain :=
  ⟨⟨8174314450, 9663676416⟩, 30, [], 30⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8174314450 9663676416 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 7096931 (mod 8388608): B = 8175664594 (mod 9663676416), clock 30, endpoint 983296577 + 1162261467 z. -/
def route386 : Chain :=
  ⟨⟨8175664594, 9663676416⟩, 30, [], 30⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8175664594 9663676416 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 7097279 (mod 8388608): B = 8176065490 (mod 9663676416), clock 30, endpoint 109260533 + 129140163 z. -/
def route387 : Chain :=
  ⟨⟨8176065490, 9663676416⟩, 30, [], 30⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8176065490 9663676416 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 7097695 (mod 8388608): B = 8176544722 (mod 9663676416), clock 30, endpoint 2950207292 + 3486784401 z. -/
def route388 : Chain :=
  ⟨⟨8176544722, 9663676416⟩, 30, [], 30⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8176544722 9663676416 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 7097811 (mod 8388608): B = 8176678354 (mod 9663676416), clock 30, endpoint 109268723 + 129140163 z. -/
def route389 : Chain :=
  ⟨⟨8176678354, 9663676416⟩, 30, [], 30⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8176678354 9663676416 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 7097954 (mod 8388608): B = 8176843090 (mod 9663676416), clock 30, endpoint 983438315 + 1162261467 z. -/
def route390 : Chain :=
  ⟨⟨8176843090, 9663676416⟩, 30, [], 30⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8176843090 9663676416 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 7098229 (mod 8388608): B = 8177159890 (mod 9663676416), clock 30, endpoint 109275158 + 129140163 z. -/
def route391 : Chain :=
  ⟨⟨8177159890, 9663676416⟩, 30, [], 30⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8177159890 9663676416 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 7098235 (mod 8388608): B = 8177166802 (mod 9663676416), clock 30, endpoint 12141695 + 14348907 z. -/
def route392 : Chain :=
  ⟨⟨8177166802, 9663676416⟩, 30, [], 30⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8177166802 9663676416 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 7098373 (mod 8388608): B = 8177325778 (mod 9663676416), clock 30, endpoint 36425792 + 43046721 z. -/
def route393 : Chain :=
  ⟨⟨8177325778, 9663676416⟩, 30, [], 30⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8177325778 9663676416 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 7098398 (mod 8388608): B = 8177354578 (mod 9663676416), clock 30, endpoint 983499833 + 1162261467 z. -/
def route394 : Chain :=
  ⟨⟨8177354578, 9663676416⟩, 30, [], 30⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8177354578 9663676416 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 7098626 (mod 8388608): B = 8177617234 (mod 9663676416), clock 30, endpoint 983531423 + 1162261467 z. -/
def route395 : Chain :=
  ⟨⟨8177617234, 9663676416⟩, 30, [], 30⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8177617234 9663676416 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 7098647 (mod 8388608): B = 8177641426 (mod 9663676416), clock 30, endpoint 109281593 + 129140163 z. -/
def route396 : Chain :=
  ⟨⟨8177641426, 9663676416⟩, 30, [], 30⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8177641426 9663676416 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 7098837 (mod 8388608): B = 8177860306 (mod 9663676416), clock 30, endpoint 109284518 + 129140163 z. -/
def route397 : Chain :=
  ⟨⟨8177860306, 9663676416⟩, 30, [], 30⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8177860306 9663676416 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 7098888 (mod 8388608): B = 8177919058 (mod 9663676416), clock 30, endpoint 327855908 + 387420489 z. -/
def route398 : Chain :=
  ⟨⟨8177919058, 9663676416⟩, 30, [], 30⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8177919058 9663676416 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 7098930 (mod 8388608): B = 8177967442 (mod 9663676416), clock 30, endpoint 983573543 + 1162261467 z. -/
def route399 : Chain :=
  ⟨⟨8177967442, 9663676416⟩, 30, [], 30⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8177967442 9663676416 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 7098962 (mod 8388608): B = 8178004306 (mod 9663676416), clock 30, endpoint 2950733927 + 3486784401 z. -/
def route400 : Chain :=
  ⟨⟨8178004306, 9663676416⟩, 30, [], 30⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8178004306 9663676416 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 7099343 (mod 8388608): B = 8178443218 (mod 9663676416), clock 30, endpoint 327876923 + 387420489 z. -/
def route401 : Chain :=
  ⟨⟨8178443218, 9663676416⟩, 30, [], 30⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8178443218 9663676416 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 7099458 (mod 8388608): B = 8178575698 (mod 9663676416), clock 30, endpoint 327882233 + 387420489 z. -/
def route402 : Chain :=
  ⟨⟨8178575698, 9663676416⟩, 30, [], 30⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8178575698 9663676416 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 7099559 (mod 8388608): B = 8178692050 (mod 9663676416), clock 30, endpoint 2950982075 + 3486784401 z. -/
def route403 : Chain :=
  ⟨⟨8178692050, 9663676416⟩, 30, [], 30⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8178692050 9663676416 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 7099994 (mod 8388608): B = 8179193170 (mod 9663676416), clock 30, endpoint 2951162885 + 3486784401 z. -/
def route404 : Chain :=
  ⟨⟨8179193170, 9663676416⟩, 30, [], 30⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8179193170 9663676416 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 7100408 (mod 8388608): B = 8179670098 (mod 9663676416), clock 30, endpoint 327926108 + 387420489 z. -/
def route405 : Chain :=
  ⟨⟨8179670098, 9663676416⟩, 30, [], 30⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8179670098 9663676416 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 7100511 (mod 8388608): B = 8179788754 (mod 9663676416), clock 30, endpoint 983792594 + 1162261467 z. -/
def route406 : Chain :=
  ⟨⟨8179788754, 9663676416⟩, 30, [], 30⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8179788754 9663676416 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 7100967 (mod 8388608): B = 8180314066 (mod 9663676416), clock 30, endpoint 983855774 + 1162261467 z. -/
def route407 : Chain :=
  ⟨⟨8180314066, 9663676416⟩, 30, [], 30⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8180314066 9663676416 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 7101352 (mod 8388608): B = 8180757586 (mod 9663676416), clock 30, endpoint 109323236 + 129140163 z. -/
def route408 : Chain :=
  ⟨⟨8180757586, 9663676416⟩, 30, [], 30⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8180757586 9663676416 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 7101662 (mod 8388608): B = 8181114706 (mod 9663676416), clock 30, endpoint 327984023 + 387420489 z. -/
def route409 : Chain :=
  ⟨⟨8181114706, 9663676416⟩, 30, [], 30⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8181114706 9663676416 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 7103032 (mod 8388608): B = 8182692946 (mod 9663676416), clock 30, endpoint 984141884 + 1162261467 z. -/
def route410 : Chain :=
  ⟨⟨8182692946, 9663676416⟩, 30, [], 30⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8182692946 9663676416 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 7103091 (mod 8388608): B = 8182760914 (mod 9663676416), clock 30, endpoint 328050020 + 387420489 z. -/
def route411 : Chain :=
  ⟨⟨8182760914, 9663676416⟩, 30, [], 30⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8182760914 9663676416 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 7103207 (mod 8388608): B = 8182894546 (mod 9663676416), clock 30, endpoint 109351793 + 129140163 z. -/
def route412 : Chain :=
  ⟨⟨8182894546, 9663676416⟩, 30, [], 30⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8182894546 9663676416 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 7103314 (mod 8388608): B = 8183017810 (mod 9663676416), clock 30, endpoint 109353440 + 129140163 z. -/
def route413 : Chain :=
  ⟨⟨8183017810, 9663676416⟩, 30, [], 30⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8183017810 9663676416 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 7103578 (mod 8388608): B = 8183321938 (mod 9663676416), clock 30, endpoint 2952652601 + 3486784401 z. -/
def route414 : Chain :=
  ⟨⟨8183321938, 9663676416⟩, 30, [], 30⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8183321938 9663676416 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 7103845 (mod 8388608): B = 8183629522 (mod 9663676416), clock 30, endpoint 984254528 + 1162261467 z. -/
def route415 : Chain :=
  ⟨⟨8183629522, 9663676416⟩, 30, [], 30⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8183629522 9663676416 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 7104442 (mod 8388608): B = 8184317266 (mod 9663676416), clock 30, endpoint 2953011728 + 3486784401 z. -/
def route416 : Chain :=
  ⟨⟨8184317266, 9663676416⟩, 30, [], 30⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8184317266 9663676416 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 7104960 (mod 8388608): B = 8184914002 (mod 9663676416), clock 30, endpoint 984409013 + 1162261467 z. -/
def route417 : Chain :=
  ⟨⟨8184914002, 9663676416⟩, 30, [], 30⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8184914002 9663676416 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 7105275 (mod 8388608): B = 8185276882 (mod 9663676416), clock 30, endpoint 12153737 + 14348907 z. -/
def route418 : Chain :=
  ⟨⟨8185276882, 9663676416⟩, 30, [], 30⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8185276882 9663676416 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 7105592 (mod 8388608): B = 8185642066 (mod 9663676416), clock 30, endpoint 2953489736 + 3486784401 z. -/
def route419 : Chain :=
  ⟨⟨8185642066, 9663676416⟩, 30, [], 30⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8185642066 9663676416 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 7106050 (mod 8388608): B = 8186169682 (mod 9663676416), clock 30, endpoint 109395560 + 129140163 z. -/
def route420 : Chain :=
  ⟨⟨8186169682, 9663676416⟩, 30, [], 30⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8186169682 9663676416 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 7106473 (mod 8388608): B = 8186656978 (mod 9663676416), clock 30, endpoint 328206215 + 387420489 z. -/
def route421 : Chain :=
  ⟨⟨8186656978, 9663676416⟩, 30, [], 30⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8186656978 9663676416 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 7106511 (mod 8388608): B = 8186700754 (mod 9663676416), clock 30, endpoint 328207970 + 387420489 z. -/
def route422 : Chain :=
  ⟨⟨8186700754, 9663676416⟩, 30, [], 30⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8186700754 9663676416 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 7106575 (mod 8388608): B = 8186774482 (mod 9663676416), clock 30, endpoint 984632780 + 1162261467 z. -/
def route423 : Chain :=
  ⟨⟨8186774482, 9663676416⟩, 30, [], 30⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8186774482 9663676416 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 7106599 (mod 8388608): B = 8186802130 (mod 9663676416), clock 30, endpoint 984636101 + 1162261467 z. -/
def route424 : Chain :=
  ⟨⟨8186802130, 9663676416⟩, 30, [], 30⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8186802130 9663676416 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 7106602 (mod 8388608): B = 8186805586 (mod 9663676416), clock 30, endpoint 2953909547 + 3486784401 z. -/
def route425 : Chain :=
  ⟨⟨8186805586, 9663676416⟩, 30, [], 30⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8186805586 9663676416 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 7106703 (mod 8388608): B = 8186921938 (mod 9663676416), clock 30, endpoint 109405613 + 129140163 z. -/
def route426 : Chain :=
  ⟨⟨8186921938, 9663676416⟩, 30, [], 30⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8186921938 9663676416 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 7106815 (mod 8388608): B = 8187050962 (mod 9663676416), clock 30, endpoint 328222010 + 387420489 z. -/
def route427 : Chain :=
  ⟨⟨8187050962, 9663676416⟩, 30, [], 30⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8187050962 9663676416 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 7107583 (mod 8388608): B = 8187935698 (mod 9663676416), clock 30, endpoint 328257479 + 387420489 z. -/
def route428 : Chain :=
  ⟨⟨8187935698, 9663676416⟩, 30, [], 30⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8187935698 9663676416 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 7107648 (mod 8388608): B = 8188010578 (mod 9663676416), clock 30, endpoint 984781442 + 1162261467 z. -/
def route429 : Chain :=
  ⟨⟨8188010578, 9663676416⟩, 30, [], 30⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8188010578 9663676416 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 7108484 (mod 8388608): B = 8188973650 (mod 9663676416), clock 30, endpoint 984897272 + 1162261467 z. -/
def route430 : Chain :=
  ⟨⟨8188973650, 9663676416⟩, 30, [], 30⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8188973650 9663676416 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 7108712 (mod 8388608): B = 8189236306 (mod 9663676416), clock 30, endpoint 984928862 + 1162261467 z. -/
def route431 : Chain :=
  ⟨⟨8189236306, 9663676416⟩, 30, [], 30⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8189236306 9663676416 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 7108723 (mod 8388608): B = 8189248978 (mod 9663676416), clock 30, endpoint 328310129 + 387420489 z. -/
def route432 : Chain :=
  ⟨⟨8189248978, 9663676416⟩, 30, [], 30⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8189248978 9663676416 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 7108754 (mod 8388608): B = 8189284690 (mod 9663676416), clock 30, endpoint 2954804042 + 3486784401 z. -/
def route433 : Chain :=
  ⟨⟨8189284690, 9663676416⟩, 30, [], 30⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8189284690 9663676416 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 7108755 (mod 8388608): B = 8189285842 (mod 9663676416), clock 30, endpoint 109437203 + 129140163 z. -/
def route434 : Chain :=
  ⟨⟨8189285842, 9663676416⟩, 30, [], 30⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8189285842 9663676416 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 7108902 (mod 8388608): B = 8189455186 (mod 9663676416), clock 30, endpoint 984955187 + 1162261467 z. -/
def route435 : Chain :=
  ⟨⟨8189455186, 9663676416⟩, 30, [], 30⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8189455186 9663676416 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 7109037 (mod 8388608): B = 8189610706 (mod 9663676416), clock 30, endpoint 12160172 + 14348907 z. -/
def route436 : Chain :=
  ⟨⟨8189610706, 9663676416⟩, 30, [], 30⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8189610706 9663676416 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 7109054 (mod 8388608): B = 8189630290 (mod 9663676416), clock 30, endpoint 984976247 + 1162261467 z. -/
def route437 : Chain :=
  ⟨⟨8189630290, 9663676416⟩, 30, [], 30⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8189630290 9663676416 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 7109317 (mod 8388608): B = 8189933266 (mod 9663676416), clock 30, endpoint 36481952 + 43046721 z. -/
def route438 : Chain :=
  ⟨⟨8189933266, 9663676416⟩, 30, [], 30⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8189933266 9663676416 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 7109335 (mod 8388608): B = 8189954002 (mod 9663676416), clock 30, endpoint 985015181 + 1162261467 z. -/
def route439 : Chain :=
  ⟨⟨8189954002, 9663676416⟩, 30, [], 30⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8189954002 9663676416 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 7109392 (mod 8388608): B = 8190019666 (mod 9663676416), clock 30, endpoint 328341026 + 387420489 z. -/
def route440 : Chain :=
  ⟨⟨8190019666, 9663676416⟩, 30, [], 30⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8190019666 9663676416 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 7109987 (mod 8388608): B = 8190705106 (mod 9663676416), clock 30, endpoint 36485390 + 43046721 z. -/
def route441 : Chain :=
  ⟨⟨8190705106, 9663676416⟩, 30, [], 30⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8190705106 9663676416 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 7110501 (mod 8388608): B = 8191297234 (mod 9663676416), clock 30, endpoint 328392245 + 387420489 z. -/
def route442 : Chain :=
  ⟨⟨8191297234, 9663676416⟩, 30, [], 30⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8191297234 9663676416 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 7111007 (mod 8388608): B = 8191880146 (mod 9663676416), clock 30, endpoint 985246841 + 1162261467 z. -/
def route443 : Chain :=
  ⟨⟨8191880146, 9663676416⟩, 30, [], 30⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8191880146 9663676416 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 7111114 (mod 8388608): B = 8192003410 (mod 9663676416), clock 30, endpoint 8867354978 + 10460353203 z. -/
def route444 : Chain :=
  ⟨⟨8192003410, 9663676416⟩, 30, [], 30⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8192003410 9663676416 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 7111591 (mod 8388608): B = 8192552914 (mod 9663676416), clock 30, endpoint 109480862 + 129140163 z. -/
def route445 : Chain :=
  ⟨⟨8192552914, 9663676416⟩, 30, [], 30⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8192552914 9663676416 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 7111641 (mod 8388608): B = 8192610514 (mod 9663676416), clock 30, endpoint 328444895 + 387420489 z. -/
def route446 : Chain :=
  ⟨⟨8192610514, 9663676416⟩, 30, [], 30⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8192610514 9663676416 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 7112883 (mod 8388608): B = 8194041298 (mod 9663676416), clock 30, endpoint 109500752 + 129140163 z. -/
def route447 : Chain :=
  ⟨⟨8194041298, 9663676416⟩, 30, [], 30⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8194041298 9663676416 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 7113230 (mod 8388608): B = 8194441042 (mod 9663676416), clock 30, endpoint 328518281 + 387420489 z. -/
def route448 : Chain :=
  ⟨⟨8194441042, 9663676416⟩, 30, [], 30⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8194441042 9663676416 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 7113304 (mod 8388608): B = 8194526290 (mod 9663676416), clock 30, endpoint 2956695281 + 3486784401 z. -/
def route449 : Chain :=
  ⟨⟨8194526290, 9663676416⟩, 30, [], 30⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8194526290 9663676416 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 7113543 (mod 8388608): B = 8194801618 (mod 9663676416), clock 30, endpoint 109510913 + 129140163 z. -/
def route450 : Chain :=
  ⟨⟨8194801618, 9663676416⟩, 30, [], 30⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8194801618 9663676416 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 7114712 (mod 8388608): B = 8196148306 (mod 9663676416), clock 30, endpoint 328586726 + 387420489 z. -/
def route451 : Chain :=
  ⟨⟨8196148306, 9663676416⟩, 30, [], 30⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8196148306 9663676416 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 7114794 (mod 8388608): B = 8196242770 (mod 9663676416), clock 30, endpoint 2957314610 + 3486784401 z. -/
def route452 : Chain :=
  ⟨⟨8196242770, 9663676416⟩, 30, [], 30⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8196242770 9663676416 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 7115214 (mod 8388608): B = 8196726610 (mod 9663676416), clock 30, endpoint 328609910 + 387420489 z. -/
def route453 : Chain :=
  ⟨⟨8196726610, 9663676416⟩, 30, [], 30⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8196726610 9663676416 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 7115218 (mod 8388608): B = 8196731218 (mod 9663676416), clock 30, endpoint 985830284 + 1162261467 z. -/
def route454 : Chain :=
  ⟨⟨8196731218, 9663676416⟩, 30, [], 30⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8196731218 9663676416 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 7115277 (mod 8388608): B = 8196799186 (mod 9663676416), clock 30, endpoint 109537607 + 129140163 z. -/
def route455 : Chain :=
  ⟨⟨8196799186, 9663676416⟩, 30, [], 30⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8196799186 9663676416 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 7115505 (mod 8388608): B = 8197061842 (mod 9663676416), clock 30, endpoint 109541117 + 129140163 z. -/
def route456 : Chain :=
  ⟨⟨8197061842, 9663676416⟩, 30, [], 30⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8197061842 9663676416 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 7115826 (mod 8388608): B = 8197431634 (mod 9663676416), clock 30, endpoint 985914524 + 1162261467 z. -/
def route457 : Chain :=
  ⟨⟨8197431634, 9663676416⟩, 30, [], 30⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8197431634 9663676416 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 7116126 (mod 8388608): B = 8197777234 (mod 9663676416), clock 30, endpoint 328652030 + 387420489 z. -/
def route458 : Chain :=
  ⟨⟨8197777234, 9663676416⟩, 30, [], 30⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8197777234 9663676416 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 7116164 (mod 8388608): B = 8197821010 (mod 9663676416), clock 30, endpoint 328653785 + 387420489 z. -/
def route459 : Chain :=
  ⟨⟨8197821010, 9663676416⟩, 30, [], 30⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8197821010 9663676416 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 7117102 (mod 8388608): B = 8198901586 (mod 9663676416), clock 30, endpoint 2958273947 + 3486784401 z. -/
def route460 : Chain :=
  ⟨⟨8198901586, 9663676416⟩, 30, [], 30⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8198901586 9663676416 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 7117671 (mod 8388608): B = 8199557074 (mod 9663676416), clock 30, endpoint 109574462 + 129140163 z. -/
def route461 : Chain :=
  ⟨⟨8199557074, 9663676416⟩, 30, [], 30⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8199557074 9663676416 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 7117869 (mod 8388608): B = 8199785170 (mod 9663676416), clock 30, endpoint 109577510 + 129140163 z. -/
def route462 : Chain :=
  ⟨⟨8199785170, 9663676416⟩, 30, [], 30⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8199785170 9663676416 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 7118087 (mod 8388608): B = 8200036306 (mod 9663676416), clock 30, endpoint 328742597 + 387420489 z. -/
def route463 : Chain :=
  ⟨⟨8200036306, 9663676416⟩, 30, [], 30⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8200036306 9663676416 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 7118182 (mod 8388608): B = 8200145746 (mod 9663676416), clock 30, endpoint 986240954 + 1162261467 z. -/
def route464 : Chain :=
  ⟨⟨8200145746, 9663676416⟩, 30, [], 30⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8200145746 9663676416 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 7118790 (mod 8388608): B = 8200846162 (mod 9663676416), clock 30, endpoint 986325194 + 1162261467 z. -/
def route465 : Chain :=
  ⟨⟨8200846162, 9663676416⟩, 30, [], 30⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8200846162 9663676416 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 7118999 (mod 8388608): B = 8201086930 (mod 9663676416), clock 30, endpoint 328784717 + 387420489 z. -/
def route466 : Chain :=
  ⟨⟨8201086930, 9663676416⟩, 30, [], 30⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8201086930 9663676416 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 7119054 (mod 8388608): B = 8201150290 (mod 9663676416), clock 30, endpoint 986361770 + 1162261467 z. -/
def route467 : Chain :=
  ⟨⟨8201150290, 9663676416⟩, 30, [], 30⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8201150290 9663676416 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 7119190 (mod 8388608): B = 8201306962 (mod 9663676416), clock 30, endpoint 986380613 + 1162261467 z. -/
def route468 : Chain :=
  ⟨⟨8201306962, 9663676416⟩, 30, [], 30⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8201306962 9663676416 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 7119282 (mod 8388608): B = 8201412946 (mod 9663676416), clock 30, endpoint 986393360 + 1162261467 z. -/
def route469 : Chain :=
  ⟨⟨8201412946, 9663676416⟩, 30, [], 30⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8201412946 9663676416 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 7119624 (mod 8388608): B = 8201806930 (mod 9663676416), clock 30, endpoint 986440745 + 1162261467 z. -/
def route470 : Chain :=
  ⟨⟨8201806930, 9663676416⟩, 30, [], 30⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8201806930 9663676416 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 7120120 (mod 8388608): B = 8202378322 (mod 9663676416), clock 30, endpoint 986509469 + 1162261467 z. -/
def route471 : Chain :=
  ⟨⟨8202378322, 9663676416⟩, 30, [], 30⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8202378322 9663676416 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 7120248 (mod 8388608): B = 8202525778 (mod 9663676416), clock 30, endpoint 109614134 + 129140163 z. -/
def route472 : Chain :=
  ⟨⟨8202525778, 9663676416⟩, 30, [], 30⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8202525778 9663676416 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 7120432 (mod 8388608): B = 8202737746 (mod 9663676416), clock 30, endpoint 986552696 + 1162261467 z. -/
def route473 : Chain :=
  ⟨⟨8202737746, 9663676416⟩, 30, [], 30⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8202737746 9663676416 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 7120526 (mod 8388608): B = 8202846034 (mod 9663676416), clock 30, endpoint 328855241 + 387420489 z. -/
def route474 : Chain :=
  ⟨⟨8202846034, 9663676416⟩, 30, [], 30⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8202846034 9663676416 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 7120595 (mod 8388608): B = 8202925522 (mod 9663676416), clock 30, endpoint 328858427 + 387420489 z. -/
def route475 : Chain :=
  ⟨⟨8202925522, 9663676416⟩, 30, [], 30⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8202925522 9663676416 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 7120803 (mod 8388608): B = 8203165138 (mod 9663676416), clock 30, endpoint 36540893 + 43046721 z. -/
def route476 : Chain :=
  ⟨⟨8203165138, 9663676416⟩, 30, [], 30⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8203165138 9663676416 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 7120942 (mod 8388608): B = 8203325266 (mod 9663676416), clock 30, endpoint 2959870070 + 3486784401 z. -/
def route477 : Chain :=
  ⟨⟨8203325266, 9663676416⟩, 30, [], 30⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8203325266 9663676416 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 7121045 (mod 8388608): B = 8203443922 (mod 9663676416), clock 30, endpoint 36542135 + 43046721 z. -/
def route478 : Chain :=
  ⟨⟨8203443922, 9663676416⟩, 30, [], 30⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8203443922 9663676416 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 7121298 (mod 8388608): B = 8203735378 (mod 9663676416), clock 30, endpoint 8880054131 + 10460353203 z. -/
def route479 : Chain :=
  ⟨⟨8203735378, 9663676416⟩, 30, [], 30⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8203735378 9663676416 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 7121496 (mod 8388608): B = 8203963474 (mod 9663676416), clock 30, endpoint 2960100344 + 3486784401 z. -/
def route480 : Chain :=
  ⟨⟨8203963474, 9663676416⟩, 30, [], 30⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8203963474 9663676416 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 7121766 (mod 8388608): B = 8204274514 (mod 9663676416), clock 30, endpoint 2960212574 + 3486784401 z. -/
def route481 : Chain :=
  ⟨⟨8204274514, 9663676416⟩, 30, [], 30⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8204274514 9663676416 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 7122741 (mod 8388608): B = 8205397714 (mod 9663676416), clock 30, endpoint 36550838 + 43046721 z. -/
def route482 : Chain :=
  ⟨⟨8205397714, 9663676416⟩, 30, [], 30⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8205397714 9663676416 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 7122921 (mod 8388608): B = 8205605074 (mod 9663676416), clock 30, endpoint 328965851 + 387420489 z. -/
def route483 : Chain :=
  ⟨⟨8205605074, 9663676416⟩, 30, [], 30⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8205605074 9663676416 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 7123491 (mod 8388608): B = 8206261714 (mod 9663676416), clock 30, endpoint 328992176 + 387420489 z. -/
def route484 : Chain :=
  ⟨⟨8206261714, 9663676416⟩, 30, [], 30⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8206261714 9663676416 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 7123822 (mod 8388608): B = 8206643026 (mod 9663676416), clock 30, endpoint 987022388 + 1162261467 z. -/
def route485 : Chain :=
  ⟨⟨8206643026, 9663676416⟩, 30, [], 30⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8206643026 9663676416 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 7124359 (mod 8388608): B = 8207261650 (mod 9663676416), clock 30, endpoint 109677422 + 129140163 z. -/
def route486 : Chain :=
  ⟨⟨8207261650, 9663676416⟩, 30, [], 30⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8207261650 9663676416 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 7124773 (mod 8388608): B = 8207738578 (mod 9663676416), clock 30, endpoint 329051384 + 387420489 z. -/
def route487 : Chain :=
  ⟨⟨8207738578, 9663676416⟩, 30, [], 30⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8207738578 9663676416 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 7124835 (mod 8388608): B = 8207810002 (mod 9663676416), clock 30, endpoint 36561584 + 43046721 z. -/
def route488 : Chain :=
  ⟨⟨8207810002, 9663676416⟩, 30, [], 30⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8207810002 9663676416 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 7125086 (mod 8388608): B = 8208099154 (mod 9663676416), clock 30, endpoint 329065841 + 387420489 z. -/
def route489 : Chain :=
  ⟨⟨8208099154, 9663676416⟩, 30, [], 30⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8208099154 9663676416 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 7125167 (mod 8388608): B = 8208192466 (mod 9663676416), clock 30, endpoint 987208742 + 1162261467 z. -/
def route490 : Chain :=
  ⟨⟨8208192466, 9663676416⟩, 30, [], 30⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8208192466 9663676416 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 7125224 (mod 8388608): B = 8208258130 (mod 9663676416), clock 30, endpoint 329072213 + 387420489 z. -/
def route491 : Chain :=
  ⟨⟨8208258130, 9663676416⟩, 30, [], 30⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8208258130 9663676416 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 7125342 (mod 8388608): B = 8208394066 (mod 9663676416), clock 30, endpoint 987232988 + 1162261467 z. -/
def route492 : Chain :=
  ⟨⟨8208394066, 9663676416⟩, 30, [], 30⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8208394066 9663676416 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 7125598 (mod 8388608): B = 8208688978 (mod 9663676416), clock 30, endpoint 987268457 + 1162261467 z. -/
def route493 : Chain :=
  ⟨⟨8208688978, 9663676416⟩, 30, [], 30⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8208688978 9663676416 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 7125608 (mod 8388608): B = 8208700498 (mod 9663676416), clock 30, endpoint 987269843 + 1162261467 z. -/
def route494 : Chain :=
  ⟨⟨8208700498, 9663676416⟩, 30, [], 30⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8208700498 9663676416 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 7126169 (mod 8388608): B = 8209346770 (mod 9663676416), clock 30, endpoint 109705286 + 129140163 z. -/
def route495 : Chain :=
  ⟨⟨8209346770, 9663676416⟩, 30, [], 30⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8209346770 9663676416 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 7126607 (mod 8388608): B = 8209851346 (mod 9663676416), clock 30, endpoint 329136086 + 387420489 z. -/
def route496 : Chain :=
  ⟨⟨8209851346, 9663676416⟩, 30, [], 30⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8209851346 9663676416 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 7126891 (mod 8388608): B = 8210178514 (mod 9663676416), clock 30, endpoint 109716401 + 129140163 z. -/
def route497 : Chain :=
  ⟨⟨8210178514, 9663676416⟩, 30, [], 30⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8210178514 9663676416 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 7127151 (mod 8388608): B = 8210478034 (mod 9663676416), clock 30, endpoint 987483629 + 1162261467 z. -/
def route498 : Chain :=
  ⟨⟨8210478034, 9663676416⟩, 30, [], 30⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8210478034 9663676416 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 7127587 (mod 8388608): B = 8210980306 (mod 9663676416), clock 30, endpoint 329181347 + 387420489 z. -/
def route499 : Chain :=
  ⟨⟨8210980306, 9663676416⟩, 30, [], 30⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8210980306 9663676416 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 7127651 (mod 8388608): B = 8211054034 (mod 9663676416), clock 30, endpoint 109728101 + 129140163 z. -/
def route500 : Chain :=
  ⟨⟨8211054034, 9663676416⟩, 30, [], 30⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8211054034 9663676416 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 7127687 (mod 8388608): B = 8211095506 (mod 9663676416), clock 30, endpoint 26664063104 + 31381059609 z. -/
def route501 : Chain :=
  ⟨⟨8211095506, 9663676416⟩, 30, [], 30⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8211095506 9663676416 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 7127858 (mod 8388608): B = 8211292498 (mod 9663676416), clock 30, endpoint 8888234267 + 10460353203 z. -/
def route502 : Chain :=
  ⟨⟨8211292498, 9663676416⟩, 30, [], 30⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8211292498 9663676416 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 7130095 (mod 8388608): B = 8213869522 (mod 9663676416), clock 30, endpoint 329297177 + 387420489 z. -/
def route503 : Chain :=
  ⟨⟨8213869522, 9663676416⟩, 30, [], 30⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8213869522 9663676416 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 7130159 (mod 8388608): B = 8213943250 (mod 9663676416), clock 30, endpoint 109766711 + 129140163 z. -/
def route504 : Chain :=
  ⟨⟨8213943250, 9663676416⟩, 30, [], 30⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8213943250 9663676416 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 7130280 (mod 8388608): B = 8214082642 (mod 9663676416), clock 30, endpoint 109768574 + 129140163 z. -/
def route505 : Chain :=
  ⟨⟨8214082642, 9663676416⟩, 30, [], 30⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8214082642 9663676416 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 7130324 (mod 8388608): B = 8214133330 (mod 9663676416), clock 30, endpoint 329307752 + 387420489 z. -/
def route506 : Chain :=
  ⟨⟨8214133330, 9663676416⟩, 30, [], 30⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8214133330 9663676416 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 7130425 (mod 8388608): B = 8214249682 (mod 9663676416), clock 30, endpoint 109770806 + 129140163 z. -/
def route507 : Chain :=
  ⟨⟨8214249682, 9663676416⟩, 30, [], 30⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8214249682 9663676416 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 7130501 (mod 8388608): B = 8214337234 (mod 9663676416), clock 30, endpoint 109771976 + 129140163 z. -/
def route508 : Chain :=
  ⟨⟨8214337234, 9663676416⟩, 30, [], 30⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8214337234 9663676416 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 7130715 (mod 8388608): B = 8214583762 (mod 9663676416), clock 30, endpoint 987977432 + 1162261467 z. -/
def route509 : Chain :=
  ⟨⟨8214583762, 9663676416⟩, 30, [], 30⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8214583762 9663676416 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 7130974 (mod 8388608): B = 8214882130 (mod 9663676416), clock 30, endpoint 988013315 + 1162261467 z. -/
def route510 : Chain :=
  ⟨⟨8214882130, 9663676416⟩, 30, [], 30⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8214882130 9663676416 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 7131160 (mod 8388608): B = 8215096402 (mod 9663676416), clock 30, endpoint 329346362 + 387420489 z. -/
def route511 : Chain :=
  ⟨⟨8215096402, 9663676416⟩, 30, [], 30⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8215096402 9663676416 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 7131236 (mod 8388608): B = 8215183954 (mod 9663676416), clock 30, endpoint 329349872 + 387420489 z. -/
def route512 : Chain :=
  ⟨⟨8215183954, 9663676416⟩, 30, [], 30⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8215183954 9663676416 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 7131399 (mod 8388608): B = 8215371730 (mod 9663676416), clock 30, endpoint 988072202 + 1162261467 z. -/
def route513 : Chain :=
  ⟨⟨8215371730, 9663676416⟩, 30, [], 30⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8215371730 9663676416 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 7131943 (mod 8388608): B = 8215998418 (mod 9663676416), clock 30, endpoint 8893328141 + 10460353203 z. -/
def route514 : Chain :=
  ⟨⟨8215998418, 9663676416⟩, 30, [], 30⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8215998418 9663676416 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 7131958 (mod 8388608): B = 8216015698 (mod 9663676416), clock 30, endpoint 329383217 + 387420489 z. -/
def route515 : Chain :=
  ⟨⟨8216015698, 9663676416⟩, 30, [], 30⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8216015698 9663676416 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 7132479 (mod 8388608): B = 8216615890 (mod 9663676416), clock 30, endpoint 988221836 + 1162261467 z. -/
def route516 : Chain :=
  ⟨⟨8216615890, 9663676416⟩, 30, [], 30⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8216615890 9663676416 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 7132710 (mod 8388608): B = 8216882002 (mod 9663676416), clock 30, endpoint 329417948 + 387420489 z. -/
def route517 : Chain :=
  ⟨⟨8216882002, 9663676416⟩, 30, [], 30⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8216882002 9663676416 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 7132984 (mod 8388608): B = 8217197650 (mod 9663676416), clock 30, endpoint 329430602 + 387420489 z. -/
def route518 : Chain :=
  ⟨⟨8217197650, 9663676416⟩, 30, [], 30⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8217197650 9663676416 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 7133239 (mod 8388608): B = 8217491410 (mod 9663676416), clock 30, endpoint 988327136 + 1162261467 z. -/
def route519 : Chain :=
  ⟨⟨8217491410, 9663676416⟩, 30, [], 30⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8217491410 9663676416 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 7133623 (mod 8388608): B = 8217933778 (mod 9663676416), clock 30, endpoint 2965141019 + 3486784401 z. -/
def route520 : Chain :=
  ⟨⟨8217933778, 9663676416⟩, 30, [], 30⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8217933778 9663676416 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 7134227 (mod 8388608): B = 8218629586 (mod 9663676416), clock 30, endpoint 988464026 + 1162261467 z. -/
def route521 : Chain :=
  ⟨⟨8218629586, 9663676416⟩, 30, [], 30⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8218629586 9663676416 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 7134375 (mod 8388608): B = 8218800082 (mod 9663676416), clock 30, endpoint 329494844 + 387420489 z. -/
def route522 : Chain :=
  ⟨⟨8218800082, 9663676416⟩, 30, [], 30⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8218800082 9663676416 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 7134825 (mod 8388608): B = 8219318482 (mod 9663676416), clock 30, endpoint 988546880 + 1162261467 z. -/
def route523 : Chain :=
  ⟨⟨8219318482, 9663676416⟩, 30, [], 30⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8219318482 9663676416 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 7135046 (mod 8388608): B = 8219573074 (mod 9663676416), clock 30, endpoint 36613982 + 43046721 z. -/
def route524 : Chain :=
  ⟨⟨8219573074, 9663676416⟩, 30, [], 30⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8219573074 9663676416 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 7135114 (mod 8388608): B = 8219651410 (mod 9663676416), clock 30, endpoint 988586921 + 1162261467 z. -/
def route525 : Chain :=
  ⟨⟨8219651410, 9663676416⟩, 30, [], 30⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8219651410 9663676416 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 7135332 (mod 8388608): B = 8219902546 (mod 9663676416), clock 30, endpoint 329539043 + 387420489 z. -/
def route526 : Chain :=
  ⟨⟨8219902546, 9663676416⟩, 30, [], 30⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8219902546 9663676416 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 7136306 (mod 8388608): B = 8221024594 (mod 9663676416), clock 30, endpoint 2966256227 + 3486784401 z. -/
def route527 : Chain :=
  ⟨⟨8221024594, 9663676416⟩, 30, [], 30⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8221024594 9663676416 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 7136739 (mod 8388608): B = 8221523410 (mod 9663676416), clock 30, endpoint 12207557 + 14348907 z. -/
def route528 : Chain :=
  ⟨⟨8221523410, 9663676416⟩, 30, [], 30⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8221523410 9663676416 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 7136866 (mod 8388608): B = 8221669714 (mod 9663676416), clock 30, endpoint 2966488994 + 3486784401 z. -/
def route529 : Chain :=
  ⟨⟨8221669714, 9663676416⟩, 30, [], 30⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8221669714 9663676416 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 7136914 (mod 8388608): B = 8221725010 (mod 9663676416), clock 30, endpoint 2966508947 + 3486784401 z. -/
def route530 : Chain :=
  ⟨⟨8221725010, 9663676416⟩, 30, [], 30⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8221725010 9663676416 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 7136997 (mod 8388608): B = 8221820626 (mod 9663676416), clock 30, endpoint 329615939 + 387420489 z. -/
def route531 : Chain :=
  ⟨⟨8221820626, 9663676416⟩, 30, [], 30⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8221820626 9663676416 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 7137073 (mod 8388608): B = 8221908178 (mod 9663676416), clock 30, endpoint 329619449 + 387420489 z. -/
def route532 : Chain :=
  ⟨⟨8221908178, 9663676416⟩, 30, [], 30⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8221908178 9663676416 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 7137144 (mod 8388608): B = 8221989970 (mod 9663676416), clock 30, endpoint 109874243 + 129140163 z. -/
def route533 : Chain :=
  ⟨⟨8221989970, 9663676416⟩, 30, [], 30⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8221989970 9663676416 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 7137147 (mod 8388608): B = 8221993426 (mod 9663676416), clock 30, endpoint 36624764 + 43046721 z. -/
def route534 : Chain :=
  ⟨⟨8221993426, 9663676416⟩, 30, [], 30⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8221993426 9663676416 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 7137156 (mod 8388608): B = 8222003794 (mod 9663676416), clock 30, endpoint 988869845 + 1162261467 z. -/
def route535 : Chain :=
  ⟨⟨8222003794, 9663676416⟩, 30, [], 30⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8222003794 9663676416 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 7137668 (mod 8388608): B = 8222593618 (mod 9663676416), clock 30, endpoint 36627437 + 43046721 z. -/
def route536 : Chain :=
  ⟨⟨8222593618, 9663676416⟩, 30, [], 30⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8222593618 9663676416 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 7137726 (mod 8388608): B = 8222660434 (mod 9663676416), clock 30, endpoint 329649608 + 387420489 z. -/
def route537 : Chain :=
  ⟨⟨8222660434, 9663676416⟩, 30, [], 30⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8222660434 9663676416 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 7137887 (mod 8388608): B = 8222845906 (mod 9663676416), clock 30, endpoint 2966913380 + 3486784401 z. -/
def route538 : Chain :=
  ⟨⟨8222845906, 9663676416⟩, 30, [], 30⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8222845906 9663676416 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 7138137 (mod 8388608): B = 8223133906 (mod 9663676416), clock 30, endpoint 329668589 + 387420489 z. -/
def route539 : Chain :=
  ⟨⟨8223133906, 9663676416⟩, 30, [], 30⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8223133906 9663676416 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 7138414 (mod 8388608): B = 8223453010 (mod 9663676416), clock 30, endpoint 2967132431 + 3486784401 z. -/
def route540 : Chain :=
  ⟨⟨8223453010, 9663676416⟩, 30, [], 30⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8223453010 9663676416 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 7138531 (mod 8388608): B = 8223587794 (mod 9663676416), clock 30, endpoint 329686787 + 387420489 z. -/
def route541 : Chain :=
  ⟨⟨8223587794, 9663676416⟩, 30, [], 30⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8223587794 9663676416 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 7138854 (mod 8388608): B = 8223959890 (mod 9663676416), clock 30, endpoint 109900568 + 129140163 z. -/
def route542 : Chain :=
  ⟨⟨8223959890, 9663676416⟩, 30, [], 30⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8223959890 9663676416 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 7138883 (mod 8388608): B = 8223993298 (mod 9663676416), clock 30, endpoint 989109125 + 1162261467 z. -/
def route543 : Chain :=
  ⟨⟨8223993298, 9663676416⟩, 30, [], 30⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8223993298 9663676416 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 7138915 (mod 8388608): B = 8224030162 (mod 9663676416), clock 30, endpoint 36633836 + 43046721 z. -/
def route544 : Chain :=
  ⟨⟨8224030162, 9663676416⟩, 30, [], 30⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8224030162 9663676416 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 7139163 (mod 8388608): B = 8224315858 (mod 9663676416), clock 30, endpoint 329715974 + 387420489 z. -/
def route545 : Chain :=
  ⟨⟨8224315858, 9663676416⟩, 30, [], 30⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8224315858 9663676416 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 7139426 (mod 8388608): B = 8224618834 (mod 9663676416), clock 30, endpoint 989184359 + 1162261467 z. -/
def route546 : Chain :=
  ⟨⟨8224618834, 9663676416⟩, 30, [], 30⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8224618834 9663676416 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 7139475 (mod 8388608): B = 8224675282 (mod 9663676416), clock 30, endpoint 329730383 + 387420489 z. -/
def route547 : Chain :=
  ⟨⟨8224675282, 9663676416⟩, 30, [], 30⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8224675282 9663676416 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 7139878 (mod 8388608): B = 8225139538 (mod 9663676416), clock 30, endpoint 2967740957 + 3486784401 z. -/
def route548 : Chain :=
  ⟨⟨8225139538, 9663676416⟩, 30, [], 30⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8225139538 9663676416 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 7140034 (mod 8388608): B = 8225319250 (mod 9663676416), clock 30, endpoint 989268599 + 1162261467 z. -/
def route549 : Chain :=
  ⟨⟨8225319250, 9663676416⟩, 30, [], 30⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8225319250 9663676416 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 7140083 (mod 8388608): B = 8225375698 (mod 9663676416), clock 30, endpoint 329758463 + 387420489 z. -/
def route550 : Chain :=
  ⟨⟨8225375698, 9663676416⟩, 30, [], 30⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8225375698 9663676416 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 7140241 (mod 8388608): B = 8225557714 (mod 9663676416), clock 30, endpoint 329765762 + 387420489 z. -/
def route551 : Chain :=
  ⟨⟨8225557714, 9663676416⟩, 30, [], 30⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8225557714 9663676416 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 7140391 (mod 8388608): B = 8225730514 (mod 9663676416), clock 30, endpoint 989318063 + 1162261467 z. -/
def route552 : Chain :=
  ⟨⟨8225730514, 9663676416⟩, 30, [], 30⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8225730514 9663676416 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 7140420 (mod 8388608): B = 8225763922 (mod 9663676416), clock 30, endpoint 109924676 + 129140163 z. -/
def route553 : Chain :=
  ⟨⟨8225763922, 9663676416⟩, 30, [], 30⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8225763922 9663676416 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 7140531 (mod 8388608): B = 8225891794 (mod 9663676416), clock 30, endpoint 329779154 + 387420489 z. -/
def route554 : Chain :=
  ⟨⟨8225891794, 9663676416⟩, 30, [], 30⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8225891794 9663676416 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 7140999 (mod 8388608): B = 8226430930 (mod 9663676416), clock 30, endpoint 989402303 + 1162261467 z. -/
def route555 : Chain :=
  ⟨⟨8226430930, 9663676416⟩, 30, [], 30⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8226430930 9663676416 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 7141170 (mod 8388608): B = 8226627922 (mod 9663676416), clock 30, endpoint 329808665 + 387420489 z. -/
def route556 : Chain :=
  ⟨⟨8226627922, 9663676416⟩, 30, [], 30⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8226627922 9663676416 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 7142071 (mod 8388608): B = 8227665874 (mod 9663676416), clock 30, endpoint 989550830 + 1162261467 z. -/
def route557 : Chain :=
  ⟨⟨8227665874, 9663676416⟩, 30, [], 30⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8227665874 9663676416 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 7142233 (mod 8388608): B = 8227852498 (mod 9663676416), clock 30, endpoint 989573276 + 1162261467 z. -/
def route558 : Chain :=
  ⟨⟨8227852498, 9663676416⟩, 30, [], 30⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8227852498 9663676416 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 7142641 (mod 8388608): B = 8228322514 (mod 9663676416), clock 30, endpoint 989629805 + 1162261467 z. -/
def route559 : Chain :=
  ⟨⟨8228322514, 9663676416⟩, 30, [], 30⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8228322514 9663676416 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 7142791 (mod 8388608): B = 8228495314 (mod 9663676416), clock 30, endpoint 36653726 + 43046721 z. -/
def route560 : Chain :=
  ⟨⟨8228495314, 9663676416⟩, 30, [], 30⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8228495314 9663676416 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 7143032 (mod 8388608): B = 8228772946 (mod 9663676416), clock 30, endpoint 329894660 + 387420489 z. -/
def route561 : Chain :=
  ⟨⟨8228772946, 9663676416⟩, 30, [], 30⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8228772946 9663676416 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 7143155 (mod 8388608): B = 8228914642 (mod 9663676416), clock 30, endpoint 109966781 + 129140163 z. -/
def route562 : Chain :=
  ⟨⟨8228914642, 9663676416⟩, 30, [], 30⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8228914642 9663676416 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 7143269 (mod 8388608): B = 8229045970 (mod 9663676416), clock 30, endpoint 109968536 + 129140163 z. -/
def route563 : Chain :=
  ⟨⟨8229045970, 9663676416⟩, 30, [], 30⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8229045970 9663676416 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 7143391 (mod 8388608): B = 8229186514 (mod 9663676416), clock 30, endpoint 989733719 + 1162261467 z. -/
def route564 : Chain :=
  ⟨⟨8229186514, 9663676416⟩, 30, [], 30⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8229186514 9663676416 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 7143401 (mod 8388608): B = 8229198034 (mod 9663676416), clock 30, endpoint 989735105 + 1162261467 z. -/
def route565 : Chain :=
  ⟨⟨8229198034, 9663676416⟩, 30, [], 30⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8229198034 9663676416 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 7143587 (mod 8388608): B = 8229412306 (mod 9663676416), clock 30, endpoint 329920292 + 387420489 z. -/
def route566 : Chain :=
  ⟨⟨8229412306, 9663676416⟩, 30, [], 30⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8229412306 9663676416 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 7144303 (mod 8388608): B = 8230237138 (mod 9663676416), clock 30, endpoint 989860079 + 1162261467 z. -/
def route567 : Chain :=
  ⟨⟨8230237138, 9663676416⟩, 30, [], 30⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8230237138 9663676416 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 7144583 (mod 8388608): B = 8230559698 (mod 9663676416), clock 30, endpoint 2969696621 + 3486784401 z. -/
def route568 : Chain :=
  ⟨⟨8230559698, 9663676416⟩, 30, [], 30⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8230559698 9663676416 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 7144723 (mod 8388608): B = 8230720978 (mod 9663676416), clock 30, endpoint 989918273 + 1162261467 z. -/
def route569 : Chain :=
  ⟨⟨8230720978, 9663676416⟩, 30, [], 30⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8230720978 9663676416 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 7144775 (mod 8388608): B = 8230780882 (mod 9663676416), clock 30, endpoint 109991720 + 129140163 z. -/
def route570 : Chain :=
  ⟨⟨8230780882, 9663676416⟩, 30, [], 30⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8230780882 9663676416 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 7144851 (mod 8388608): B = 8230868434 (mod 9663676416), clock 30, endpoint 109992890 + 129140163 z. -/
def route571 : Chain :=
  ⟨⟨8230868434, 9663676416⟩, 30, [], 30⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8230868434 9663676416 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 7145459 (mod 8388608): B = 8231568850 (mod 9663676416), clock 30, endpoint 110002250 + 129140163 z. -/
def route572 : Chain :=
  ⟨⟨8231568850, 9663676416⟩, 30, [], 30⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8231568850 9663676416 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 7145678 (mod 8388608): B = 8231821138 (mod 9663676416), clock 30, endpoint 990050588 + 1162261467 z. -/
def route573 : Chain :=
  ⟨⟨8231821138, 9663676416⟩, 30, [], 30⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8231821138 9663676416 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 7145797 (mod 8388608): B = 8231958226 (mod 9663676416), clock 30, endpoint 36669152 + 43046721 z. -/
def route574 : Chain :=
  ⟨⟨8231958226, 9663676416⟩, 30, [], 30⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8231958226 9663676416 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 7146200 (mod 8388608): B = 8232422482 (mod 9663676416), clock 30, endpoint 8911106210 + 10460353203 z. -/
def route575 : Chain :=
  ⟨⟨8232422482, 9663676416⟩, 30, [], 30⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8232422482 9663676416 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 7146240 (mod 8388608): B = 8232468562 (mod 9663676416), clock 30, endpoint 2970385364 + 3486784401 z. -/
def route576 : Chain :=
  ⟨⟨8232468562, 9663676416⟩, 30, [], 30⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8232468562 9663676416 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 7146350 (mod 8388608): B = 8232595282 (mod 9663676416), clock 30, endpoint 990143696 + 1162261467 z. -/
def route577 : Chain :=
  ⟨⟨8232595282, 9663676416⟩, 30, [], 30⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8232595282 9663676416 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 7147090 (mod 8388608): B = 8233447762 (mod 9663676416), clock 30, endpoint 990246224 + 1162261467 z. -/
def route578 : Chain :=
  ⟨⟨8233447762, 9663676416⟩, 30, [], 30⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8233447762 9663676416 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 7147242 (mod 8388608): B = 8233622866 (mod 9663676416), clock 30, endpoint 990267284 + 1162261467 z. -/
def route579 : Chain :=
  ⟨⟨8233622866, 9663676416⟩, 30, [], 30⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8233622866 9663676416 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 7147259 (mod 8388608): B = 8233642450 (mod 9663676416), clock 30, endpoint 110029961 + 129140163 z. -/
def route580 : Chain :=
  ⟨⟨8233642450, 9663676416⟩, 30, [], 30⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8233642450 9663676416 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 7147281 (mod 8388608): B = 8233667794 (mod 9663676416), clock 30, endpoint 2970818066 + 3486784401 z. -/
def route581 : Chain :=
  ⟨⟨8233667794, 9663676416⟩, 30, [], 30⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8233667794 9663676416 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 7147828 (mod 8388608): B = 8234297938 (mod 9663676416), clock 30, endpoint 330116159 + 387420489 z. -/
def route582 : Chain :=
  ⟨⟨8234297938, 9663676416⟩, 30, [], 30⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8234297938 9663676416 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 7147832 (mod 8388608): B = 8234302546 (mod 9663676416), clock 30, endpoint 990349031 + 1162261467 z. -/
def route583 : Chain :=
  ⟨⟨8234302546, 9663676416⟩, 30, [], 30⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8234302546 9663676416 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 7147934 (mod 8388608): B = 8234420050 (mod 9663676416), clock 30, endpoint 330121055 + 387420489 z. -/
def route584 : Chain :=
  ⟨⟨8234420050, 9663676416⟩, 30, [], 30⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8234420050 9663676416 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 7148174 (mod 8388608): B = 8234696530 (mod 9663676416), clock 30, endpoint 990396416 + 1162261467 z. -/
def route585 : Chain :=
  ⟨⟨8234696530, 9663676416⟩, 30, [], 30⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8234696530 9663676416 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 7148627 (mod 8388608): B = 8235218386 (mod 9663676416), clock 30, endpoint 110051021 + 129140163 z. -/
def route586 : Chain :=
  ⟨⟨8235218386, 9663676416⟩, 30, [], 30⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8235218386 9663676416 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 7149310 (mod 8388608): B = 8236005202 (mod 9663676416), clock 30, endpoint 330184604 + 387420489 z. -/
def route587 : Chain :=
  ⟨⟨8236005202, 9663676416⟩, 30, [], 30⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8236005202 9663676416 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 7149335 (mod 8388608): B = 8236034002 (mod 9663676416), clock 30, endpoint 110061920 + 129140163 z. -/
def route588 : Chain :=
  ⟨⟨8236034002, 9663676416⟩, 30, [], 30⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8236034002 9663676416 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 7149556 (mod 8388608): B = 8236288594 (mod 9663676416), clock 30, endpoint 110065322 + 129140163 z. -/
def route589 : Chain :=
  ⟨⟨8236288594, 9663676416⟩, 30, [], 30⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8236288594 9663676416 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 7150240 (mod 8388608): B = 8237076562 (mod 9663676416), clock 30, endpoint 110075852 + 129140163 z. -/
def route590 : Chain :=
  ⟨⟨8237076562, 9663676416⟩, 30, [], 30⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8237076562 9663676416 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 7150386 (mod 8388608): B = 8237244754 (mod 9663676416), clock 30, endpoint 990702893 + 1162261467 z. -/
def route591 : Chain :=
  ⟨⟨8237244754, 9663676416⟩, 30, [], 30⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8237244754 9663676416 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 7151158 (mod 8388608): B = 8238134098 (mod 9663676416), clock 30, endpoint 990809855 + 1162261467 z. -/
def route592 : Chain :=
  ⟨⟨8238134098, 9663676416⟩, 30, [], 30⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8238134098 9663676416 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 7151214 (mod 8388608): B = 8238198610 (mod 9663676416), clock 30, endpoint 990817616 + 1162261467 z. -/
def route593 : Chain :=
  ⟨⟨8238198610, 9663676416⟩, 30, [], 30⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8238198610 9663676416 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 7151428 (mod 8388608): B = 8238445138 (mod 9663676416), clock 30, endpoint 330282422 + 387420489 z. -/
def route594 : Chain :=
  ⟨⟨8238445138, 9663676416⟩, 30, [], 30⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8238445138 9663676416 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 7152233 (mod 8388608): B = 8239372498 (mod 9663676416), clock 30, endpoint 8918629193 + 10460353203 z. -/
def route595 : Chain :=
  ⟨⟨8239372498, 9663676416⟩, 30, [], 30⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8239372498 9663676416 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 7152646 (mod 8388608): B = 8239848274 (mod 9663676416), clock 30, endpoint 330338675 + 387420489 z. -/
def route596 : Chain :=
  ⟨⟨8239848274, 9663676416⟩, 30, [], 30⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8239848274 9663676416 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 7152710 (mod 8388608): B = 8239922002 (mod 9663676416), clock 30, endpoint 110113877 + 129140163 z. -/
def route597 : Chain :=
  ⟨⟨8239922002, 9663676416⟩, 30, [], 30⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8239922002 9663676416 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 7152756 (mod 8388608): B = 8239974994 (mod 9663676416), clock 30, endpoint 2973093785 + 3486784401 z. -/
def route598 : Chain :=
  ⟨⟨8239974994, 9663676416⟩, 30, [], 30⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8239974994 9663676416 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 7153285 (mod 8388608): B = 8240584402 (mod 9663676416), clock 30, endpoint 330368186 + 387420489 z. -/
def route599 : Chain :=
  ⟨⟨8240584402, 9663676416⟩, 30, [], 30⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8240584402 9663676416 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 7153325 (mod 8388608): B = 8240630482 (mod 9663676416), clock 30, endpoint 110123345 + 129140163 z. -/
def route600 : Chain :=
  ⟨⟨8240630482, 9663676416⟩, 30, [], 30⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8240630482 9663676416 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 7153394 (mod 8388608): B = 8240709970 (mod 9663676416), clock 30, endpoint 110124407 + 129140163 z. -/
def route601 : Chain :=
  ⟨⟨8240709970, 9663676416⟩, 30, [], 30⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8240709970 9663676416 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 7153893 (mod 8388608): B = 8241284818 (mod 9663676416), clock 30, endpoint 330396266 + 387420489 z. -/
def route602 : Chain :=
  ⟨⟨8241284818, 9663676416⟩, 30, [], 30⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8241284818 9663676416 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 7154021 (mod 8388608): B = 8241432274 (mod 9663676416), clock 30, endpoint 330402179 + 387420489 z. -/
def route603 : Chain :=
  ⟨⟨8241432274, 9663676416⟩, 30, [], 30⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8241432274 9663676416 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 7154077 (mod 8388608): B = 8241496786 (mod 9663676416), clock 30, endpoint 36711641 + 43046721 z. -/
def route604 : Chain :=
  ⟨⟨8241496786, 9663676416⟩, 30, [], 30⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8241496786 9663676416 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 7154311 (mod 8388608): B = 8241766354 (mod 9663676416), clock 30, endpoint 330415571 + 387420489 z. -/
def route605 : Chain :=
  ⟨⟨8241766354, 9663676416⟩, 30, [], 30⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8241766354 9663676416 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 7154737 (mod 8388608): B = 8242257106 (mod 9663676416), clock 30, endpoint 330435245 + 387420489 z. -/
def route606 : Chain :=
  ⟨⟨8242257106, 9663676416⟩, 30, [], 30⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8242257106 9663676416 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 7155339 (mod 8388608): B = 8242950610 (mod 9663676416), clock 30, endpoint 110154350 + 129140163 z. -/
def route607 : Chain :=
  ⟨⟨8242950610, 9663676416⟩, 30, [], 30⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8242950610 9663676416 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 7155679 (mod 8388608): B = 8243342290 (mod 9663676416), clock 30, endpoint 330478751 + 387420489 z. -/
def route608 : Chain :=
  ⟨⟨8243342290, 9663676416⟩, 30, [], 30⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8243342290 9663676416 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 7155839 (mod 8388608): B = 8243526610 (mod 9663676416), clock 30, endpoint 330486140 + 387420489 z. -/
def route609 : Chain :=
  ⟨⟨8243526610, 9663676416⟩, 30, [], 30⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8243526610 9663676416 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 7156033 (mod 8388608): B = 8243750098 (mod 9663676416), clock 30, endpoint 991485299 + 1162261467 z. -/
def route610 : Chain :=
  ⟨⟨8243750098, 9663676416⟩, 30, [], 30⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8243750098 9663676416 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 7156181 (mod 8388608): B = 8243920594 (mod 9663676416), clock 30, endpoint 330501935 + 387420489 z. -/
def route611 : Chain :=
  ⟨⟨8243920594, 9663676416⟩, 30, [], 30⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8243920594 9663676416 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 7156344 (mod 8388608): B = 8244108370 (mod 9663676416), clock 30, endpoint 991528391 + 1162261467 z. -/
def route612 : Chain :=
  ⟨⟨8244108370, 9663676416⟩, 30, [], 30⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8244108370 9663676416 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 7156738 (mod 8388608): B = 8244562258 (mod 9663676416), clock 30, endpoint 110175887 + 129140163 z. -/
def route613 : Chain :=
  ⟨⟨8244562258, 9663676416⟩, 30, [], 30⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8244562258 9663676416 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 7156903 (mod 8388608): B = 8244752338 (mod 9663676416), clock 30, endpoint 330535280 + 387420489 z. -/
def route614 : Chain :=
  ⟨⟨8244752338, 9663676416⟩, 30, [], 30⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8244752338 9663676416 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 7157418 (mod 8388608): B = 8245345618 (mod 9663676416), clock 30, endpoint 2975031578 + 3486784401 z. -/
def route615 : Chain :=
  ⟨⟨8245345618, 9663676416⟩, 30, [], 30⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8245345618 9663676416 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 7157496 (mod 8388608): B = 8245435474 (mod 9663676416), clock 30, endpoint 330562667 + 387420489 z. -/
def route616 : Chain :=
  ⟨⟨8245435474, 9663676416⟩, 30, [], 30⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8245435474 9663676416 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 7158458 (mod 8388608): B = 8246543698 (mod 9663676416), clock 30, endpoint 8926391585 + 10460353203 z. -/
def route617 : Chain :=
  ⟨⟨8246543698, 9663676416⟩, 30, [], 30⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8246543698 9663676416 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 7159305 (mod 8388608): B = 8247519442 (mod 9663676416), clock 30, endpoint 330646214 + 387420489 z. -/
def route618 : Chain :=
  ⟨⟨8247519442, 9663676416⟩, 30, [], 30⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8247519442 9663676416 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 7159636 (mod 8388608): B = 8247900754 (mod 9663676416), clock 30, endpoint 8927860520 + 10460353203 z. -/
def route619 : Chain :=
  ⟨⟨8247900754, 9663676416⟩, 30, [], 30⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8247900754 9663676416 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 7159793 (mod 8388608): B = 8248081618 (mod 9663676416), clock 30, endpoint 992006255 + 1162261467 z. -/
def route620 : Chain :=
  ⟨⟨8248081618, 9663676416⟩, 30, [], 30⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8248081618 9663676416 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 7160049 (mod 8388608): B = 8248376530 (mod 9663676416), clock 30, endpoint 330680576 + 387420489 z. -/
def route621 : Chain :=
  ⟨⟨8248376530, 9663676416⟩, 30, [], 30⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8248376530 9663676416 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 7160277 (mod 8388608): B = 8248639186 (mod 9663676416), clock 30, endpoint 330691106 + 387420489 z. -/
def route622 : Chain :=
  ⟨⟨8248639186, 9663676416⟩, 30, [], 30⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8248639186 9663676416 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 7161285 (mod 8388608): B = 8249800402 (mod 9663676416), clock 30, endpoint 992212976 + 1162261467 z. -/
def route623 : Chain :=
  ⟨⟨8249800402, 9663676416⟩, 30, [], 30⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8249800402 9663676416 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 7161738 (mod 8388608): B = 8250322258 (mod 9663676416), clock 30, endpoint 992275739 + 1162261467 z. -/
def route624 : Chain :=
  ⟨⟨8250322258, 9663676416⟩, 30, [], 30⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8250322258 9663676416 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 7161906 (mod 8388608): B = 8250515794 (mod 9663676416), clock 30, endpoint 992299016 + 1162261467 z. -/
def route625 : Chain :=
  ⟨⟨8250515794, 9663676416⟩, 30, [], 30⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8250515794 9663676416 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 7162296 (mod 8388608): B = 8250965074 (mod 9663676416), clock 30, endpoint 992353052 + 1162261467 z. -/
def route626 : Chain :=
  ⟨⟨8250965074, 9663676416⟩, 30, [], 30⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8250965074 9663676416 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 7162398 (mod 8388608): B = 8251082578 (mod 9663676416), clock 30, endpoint 330789062 + 387420489 z. -/
def route627 : Chain :=
  ⟨⟨8251082578, 9663676416⟩, 30, [], 30⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8251082578 9663676416 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 7162467 (mod 8388608): B = 8251162066 (mod 9663676416), clock 30, endpoint 2977130234 + 3486784401 z. -/
def route628 : Chain :=
  ⟨⟨8251162066, 9663676416⟩, 30, [], 30⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8251162066 9663676416 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 7162770 (mod 8388608): B = 8251511122 (mod 9663676416), clock 30, endpoint 992418725 + 1162261467 z. -/
def route629 : Chain :=
  ⟨⟨8251511122, 9663676416⟩, 30, [], 30⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8251511122 9663676416 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 7162922 (mod 8388608): B = 8251686226 (mod 9663676416), clock 30, endpoint 992439785 + 1162261467 z. -/
def route630 : Chain :=
  ⟨⟨8251686226, 9663676416⟩, 30, [], 30⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8251686226 9663676416 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 7163074 (mod 8388608): B = 8251861330 (mod 9663676416), clock 30, endpoint 992460845 + 1162261467 z. -/
def route631 : Chain :=
  ⟨⟨8251861330, 9663676416⟩, 30, [], 30⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8251861330 9663676416 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 7163115 (mod 8388608): B = 8251908562 (mod 9663676416), clock 30, endpoint 110274059 + 129140163 z. -/
def route632 : Chain :=
  ⟨⟨8251908562, 9663676416⟩, 30, [], 30⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8251908562 9663676416 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 7163128 (mod 8388608): B = 8251923538 (mod 9663676416), clock 30, endpoint 330822776 + 387420489 z. -/
def route633 : Chain :=
  ⟨⟨8251923538, 9663676416⟩, 30, [], 30⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8251923538 9663676416 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 7163343 (mod 8388608): B = 8252171218 (mod 9663676416), clock 30, endpoint 110277569 + 129140163 z. -/
def route634 : Chain :=
  ⟨⟨8252171218, 9663676416⟩, 30, [], 30⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8252171218 9663676416 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 7163455 (mod 8388608): B = 8252300242 (mod 9663676416), clock 30, endpoint 2977540904 + 3486784401 z. -/
def route635 : Chain :=
  ⟨⟨8252300242, 9663676416⟩, 30, [], 30⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8252300242 9663676416 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 7163512 (mod 8388608): B = 8252365906 (mod 9663676416), clock 30, endpoint 992521532 + 1162261467 z. -/
def route636 : Chain :=
  ⟨⟨8252365906, 9663676416⟩, 30, [], 30⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8252365906 9663676416 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 7163660 (mod 8388608): B = 8252536402 (mod 9663676416), clock 30, endpoint 330847346 + 387420489 z. -/
def route637 : Chain :=
  ⟨⟨8252536402, 9663676416⟩, 30, [], 30⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8252536402 9663676416 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 7163786 (mod 8388608): B = 8252681554 (mod 9663676416), clock 30, endpoint 8933035448 + 10460353203 z. -/
def route638 : Chain :=
  ⟨⟨8252681554, 9663676416⟩, 30, [], 30⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8252681554 9663676416 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 7164139 (mod 8388608): B = 8253088210 (mod 9663676416), clock 30, endpoint 2977825214 + 3486784401 z. -/
def route639 : Chain :=
  ⟨⟨8253088210, 9663676416⟩, 30, [], 30⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8253088210 9663676416 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 7164230 (mod 8388608): B = 8253193042 (mod 9663676416), clock 30, endpoint 330873671 + 387420489 z. -/
def route640 : Chain :=
  ⟨⟨8253193042, 9663676416⟩, 30, [], 30⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8253193042 9663676416 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 7164724 (mod 8388608): B = 8253762130 (mod 9663676416), clock 30, endpoint 330896486 + 387420489 z. -/
def route641 : Chain :=
  ⟨⟨8253762130, 9663676416⟩, 30, [], 30⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8253762130 9663676416 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 7164792 (mod 8388608): B = 8253840466 (mod 9663676416), clock 30, endpoint 330899627 + 387420489 z. -/
def route642 : Chain :=
  ⟨⟨8253840466, 9663676416⟩, 30, [], 30⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8253840466 9663676416 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 7165359 (mod 8388608): B = 8254493650 (mod 9663676416), clock 30, endpoint 992777438 + 1162261467 z. -/
def route643 : Chain :=
  ⟨⟨8254493650, 9663676416⟩, 30, [], 30⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8254493650 9663676416 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 7165587 (mod 8388608): B = 8254756306 (mod 9663676416), clock 30, endpoint 992809028 + 1162261467 z. -/
def route644 : Chain :=
  ⟨⟨8254756306, 9663676416⟩, 30, [], 30⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8254756306 9663676416 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 7165762 (mod 8388608): B = 8254957906 (mod 9663676416), clock 30, endpoint 992833274 + 1162261467 z. -/
def route645 : Chain :=
  ⟨⟨8254957906, 9663676416⟩, 30, [], 30⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8254957906 9663676416 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 7165971 (mod 8388608): B = 8255198674 (mod 9663676416), clock 30, endpoint 2978586695 + 3486784401 z. -/
def route646 : Chain :=
  ⟨⟨8255198674, 9663676416⟩, 30, [], 30⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8255198674 9663676416 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 7166682 (mod 8388608): B = 8256017746 (mod 9663676416), clock 30, endpoint 2978882225 + 3486784401 z. -/
def route647 : Chain :=
  ⟨⟨8256017746, 9663676416⟩, 30, [], 30⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8256017746 9663676416 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 7166702 (mod 8388608): B = 8256040786 (mod 9663676416), clock 30, endpoint 992963513 + 1162261467 z. -/
def route648 : Chain :=
  ⟨⟨8256040786, 9663676416⟩, 30, [], 30⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8256040786 9663676416 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 7166930 (mod 8388608): B = 8256303442 (mod 9663676416), clock 30, endpoint 992995103 + 1162261467 z. -/
def route649 : Chain :=
  ⟨⟨8256303442, 9663676416⟩, 30, [], 30⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8256303442 9663676416 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 7166932 (mod 8388608): B = 8256305746 (mod 9663676416), clock 30, endpoint 992995382 + 1162261467 z. -/
def route650 : Chain :=
  ⟨⟨8256305746, 9663676416⟩, 30, [], 30⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8256305746 9663676416 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 7166968 (mod 8388608): B = 8256347218 (mod 9663676416), clock 30, endpoint 993000368 + 1162261467 z. -/
def route651 : Chain :=
  ⟨⟨8256347218, 9663676416⟩, 30, [], 30⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8256347218 9663676416 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 7167326 (mod 8388608): B = 8256759634 (mod 9663676416), clock 30, endpoint 110338886 + 129140163 z. -/
def route652 : Chain :=
  ⟨⟨8256759634, 9663676416⟩, 30, [], 30⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8256759634 9663676416 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 7167758 (mod 8388608): B = 8257257298 (mod 9663676416), clock 30, endpoint 110345537 + 129140163 z. -/
def route653 : Chain :=
  ⟨⟨8257257298, 9663676416⟩, 30, [], 30⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8257257298 9663676416 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 7167977 (mod 8388608): B = 8257509586 (mod 9663676416), clock 30, endpoint 331046723 + 387420489 z. -/
def route654 : Chain :=
  ⟨⟨8257509586, 9663676416⟩, 30, [], 30⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8257509586 9663676416 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 7168185 (mod 8388608): B = 8257749202 (mod 9663676416), clock 30, endpoint 36784037 + 43046721 z. -/
def route655 : Chain :=
  ⟨⟨8257749202, 9663676416⟩, 30, [], 30⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8257749202 9663676416 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 7168568 (mod 8388608): B = 8258190418 (mod 9663676416), clock 30, endpoint 2979666155 + 3486784401 z. -/
def route656 : Chain :=
  ⟨⟨8258190418, 9663676416⟩, 30, [], 30⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8258190418 9663676416 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 7169262 (mod 8388608): B = 8258989906 (mod 9663676416), clock 30, endpoint 2979954623 + 3486784401 z. -/
def route657 : Chain :=
  ⟨⟨8258989906, 9663676416⟩, 30, [], 30⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8258989906 9663676416 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 7169319 (mod 8388608): B = 8259055570 (mod 9663676416), clock 30, endpoint 8939934947 + 10460353203 z. -/
def route658 : Chain :=
  ⟨⟨8259055570, 9663676416⟩, 30, [], 30⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8259055570 9663676416 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 7169345 (mod 8388608): B = 8259085522 (mod 9663676416), clock 30, endpoint 331109903 + 387420489 z. -/
def route659 : Chain :=
  ⟨⟨8259085522, 9663676416⟩, 30, [], 30⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8259085522 9663676416 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 7169801 (mod 8388608): B = 8259610834 (mod 9663676416), clock 30, endpoint 331130963 + 387420489 z. -/
def route660 : Chain :=
  ⟨⟨8259610834, 9663676416⟩, 30, [], 30⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8259610834 9663676416 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 7169913 (mod 8388608): B = 8259739858 (mod 9663676416), clock 30, endpoint 12264302 + 14348907 z. -/
def route661 : Chain :=
  ⟨⟨8259739858, 9663676416⟩, 30, [], 30⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8259739858 9663676416 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 7170306 (mod 8388608): B = 8260192594 (mod 9663676416), clock 30, endpoint 2980388567 + 3486784401 z. -/
def route662 : Chain :=
  ⟨⟨8260192594, 9663676416⟩, 30, [], 30⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8260192594 9663676416 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 7170569 (mod 8388608): B = 8260495570 (mod 9663676416), clock 30, endpoint 331166432 + 387420489 z. -/
def route663 : Chain :=
  ⟨⟨8260495570, 9663676416⟩, 30, [], 30⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8260495570 9663676416 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 7170611 (mod 8388608): B = 8260543954 (mod 9663676416), clock 30, endpoint 993505115 + 1162261467 z. -/
def route664 : Chain :=
  ⟨⟨8260543954, 9663676416⟩, 30, [], 30⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8260543954 9663676416 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 7170630 (mod 8388608): B = 8260565842 (mod 9663676416), clock 30, endpoint 2980523243 + 3486784401 z. -/
def route665 : Chain :=
  ⟨⟨8260565842, 9663676416⟩, 30, [], 30⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8260565842 9663676416 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 7170827 (mod 8388608): B = 8260792786 (mod 9663676416), clock 30, endpoint 331178348 + 387420489 z. -/
def route666 : Chain :=
  ⟨⟨8260792786, 9663676416⟩, 30, [], 30⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8260792786 9663676416 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 7171090 (mod 8388608): B = 8261095762 (mod 9663676416), clock 30, endpoint 993571481 + 1162261467 z. -/
def route667 : Chain :=
  ⟨⟨8261095762, 9663676416⟩, 30, [], 30⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8261095762 9663676416 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 7171139 (mod 8388608): B = 8261152210 (mod 9663676416), clock 30, endpoint 331192757 + 387420489 z. -/
def route668 : Chain :=
  ⟨⟨8261152210, 9663676416⟩, 30, [], 30⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8261152210 9663676416 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 7171214 (mod 8388608): B = 8261238610 (mod 9663676416), clock 30, endpoint 331196222 + 387420489 z. -/
def route669 : Chain :=
  ⟨⟨8261238610, 9663676416⟩, 30, [], 30⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8261238610 9663676416 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 7171432 (mod 8388608): B = 8261489746 (mod 9663676416), clock 30, endpoint 993618866 + 1162261467 z. -/
def route670 : Chain :=
  ⟨⟨8261489746, 9663676416⟩, 30, [], 30⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8261489746 9663676416 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 7171470 (mod 8388608): B = 8261533522 (mod 9663676416), clock 30, endpoint 993624131 + 1162261467 z. -/
def route671 : Chain :=
  ⟨⟨8261533522, 9663676416⟩, 30, [], 30⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8261533522 9663676416 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 7171823 (mod 8388608): B = 8261940178 (mod 9663676416), clock 30, endpoint 331224347 + 387420489 z. -/
def route672 : Chain :=
  ⟨⟨8261940178, 9663676416⟩, 30, [], 30⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8261940178 9663676416 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 7172207 (mod 8388608): B = 8262382546 (mod 9663676416), clock 30, endpoint 993726245 + 1162261467 z. -/
def route673 : Chain :=
  ⟨⟨8262382546, 9663676416⟩, 30, [], 30⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8262382546 9663676416 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 7172344 (mod 8388608): B = 8262540370 (mod 9663676416), clock 30, endpoint 993745226 + 1162261467 z. -/
def route674 : Chain :=
  ⟨⟨8262540370, 9663676416⟩, 30, [], 30⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8262540370 9663676416 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 7172663 (mod 8388608): B = 8262907858 (mod 9663676416), clock 30, endpoint 993789425 + 1162261467 z. -/
def route675 : Chain :=
  ⟨⟨8262907858, 9663676416⟩, 30, [], 30⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8262907858 9663676416 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 7172766 (mod 8388608): B = 8263026514 (mod 9663676416), clock 30, endpoint 2981411084 + 3486784401 z. -/
def route676 : Chain :=
  ⟨⟨8263026514, 9663676416⟩, 30, [], 30⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8263026514 9663676416 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 7172849 (mod 8388608): B = 8263122130 (mod 9663676416), clock 30, endpoint 331271732 + 387420489 z. -/
def route677 : Chain :=
  ⟨⟨8263122130, 9663676416⟩, 30, [], 30⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8263122130 9663676416 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 7172967 (mod 8388608): B = 8263258066 (mod 9663676416), clock 30, endpoint 993831545 + 1162261467 z. -/
def route678 : Chain :=
  ⟨⟨8263258066, 9663676416⟩, 30, [], 30⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8263258066 9663676416 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 7173208 (mod 8388608): B = 8263535698 (mod 9663676416), clock 30, endpoint 993864935 + 1162261467 z. -/
def route679 : Chain :=
  ⟨⟨8263535698, 9663676416⟩, 30, [], 30⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8263535698 9663676416 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 7173897 (mod 8388608): B = 8264329426 (mod 9663676416), clock 30, endpoint 993960398 + 1162261467 z. -/
def route680 : Chain :=
  ⟨⟨8264329426, 9663676416⟩, 30, [], 30⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8264329426 9663676416 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 7174341 (mod 8388608): B = 8264840914 (mod 9663676416), clock 30, endpoint 36815627 + 43046721 z. -/
def route681 : Chain :=
  ⟨⟨8264840914, 9663676416⟩, 30, [], 30⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8264840914 9663676416 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 7174430 (mod 8388608): B = 8264943442 (mod 9663676416), clock 30, endpoint 331344749 + 387420489 z. -/
def route682 : Chain :=
  ⟨⟨8264943442, 9663676416⟩, 30, [], 30⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8264943442 9663676416 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 7174919 (mod 8388608): B = 8265506770 (mod 9663676416), clock 30, endpoint 110455778 + 129140163 z. -/
def route683 : Chain :=
  ⟨⟨8265506770, 9663676416⟩, 30, [], 30⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8265506770 9663676416 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 7175126 (mod 8388608): B = 8265745234 (mod 9663676416), clock 30, endpoint 8947176104 + 10460353203 z. -/
def route684 : Chain :=
  ⟨⟨8265745234, 9663676416⟩, 30, [], 30⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8265745234 9663676416 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 7175710 (mod 8388608): B = 8266418002 (mod 9663676416), clock 30, endpoint 2982634778 + 3486784401 z. -/
def route685 : Chain :=
  ⟨⟨8266418002, 9663676416⟩, 30, [], 30⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8266418002 9663676416 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 7175959 (mod 8388608): B = 8266704850 (mod 9663676416), clock 30, endpoint 110471789 + 129140163 z. -/
def route686 : Chain :=
  ⟨⟨8266704850, 9663676416⟩, 30, [], 30⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8266704850 9663676416 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 7175988 (mod 8388608): B = 8266738258 (mod 9663676416), clock 30, endpoint 2982750338 + 3486784401 z. -/
def route687 : Chain :=
  ⟨⟨8266738258, 9663676416⟩, 30, [], 30⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8266738258 9663676416 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 7176223 (mod 8388608): B = 8267008978 (mod 9663676416), clock 30, endpoint 994282670 + 1162261467 z. -/
def route688 : Chain :=
  ⟨⟨8267008978, 9663676416⟩, 30, [], 30⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8267008978 9663676416 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 7176357 (mod 8388608): B = 8267163346 (mod 9663676416), clock 30, endpoint 994301237 + 1162261467 z. -/
def route689 : Chain :=
  ⟨⟨8267163346, 9663676416⟩, 30, [], 30⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8267163346 9663676416 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 7176667 (mod 8388608): B = 8267520466 (mod 9663676416), clock 30, endpoint 110482688 + 129140163 z. -/
def route690 : Chain :=
  ⟨⟨8267520466, 9663676416⟩, 30, [], 30⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8267520466 9663676416 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 7177465 (mod 8388608): B = 8268439762 (mod 9663676416), clock 30, endpoint 110494973 + 129140163 z. -/
def route691 : Chain :=
  ⟨⟨8268439762, 9663676416⟩, 30, [], 30⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8268439762 9663676416 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 7177470 (mod 8388608): B = 8268445522 (mod 9663676416), clock 30, endpoint 331485149 + 387420489 z. -/
def route692 : Chain :=
  ⟨⟨8268445522, 9663676416⟩, 30, [], 30⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8268445522 9663676416 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 7177598 (mod 8388608): B = 8268592978 (mod 9663676416), clock 30, endpoint 331491062 + 387420489 z. -/
def route693 : Chain :=
  ⟨⟨8268592978, 9663676416⟩, 30, [], 30⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8268592978 9663676416 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 7177714 (mod 8388608): B = 8268726610 (mod 9663676416), clock 30, endpoint 2983467755 + 3486784401 z. -/
def route694 : Chain :=
  ⟨⟨8268726610, 9663676416⟩, 30, [], 30⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8268726610 9663676416 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 7177837 (mod 8388608): B = 8268868306 (mod 9663676416), clock 30, endpoint 12277856 + 14348907 z. -/
def route695 : Chain :=
  ⟨⟨8268868306, 9663676416⟩, 30, [], 30⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8268868306 9663676416 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 7178118 (mod 8388608): B = 8269192018 (mod 9663676416), clock 30, endpoint 110505026 + 129140163 z. -/
def route696 : Chain :=
  ⟨⟨8269192018, 9663676416⟩, 30, [], 30⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8269192018 9663676416 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 7178292 (mod 8388608): B = 8269392466 (mod 9663676416), clock 30, endpoint 994569335 + 1162261467 z. -/
def route697 : Chain :=
  ⟨⟨8269392466, 9663676416⟩, 30, [], 30⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8269392466 9663676416 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 7178830 (mod 8388608): B = 8270012242 (mod 9663676416), clock 30, endpoint 994643876 + 1162261467 z. -/
def route698 : Chain :=
  ⟨⟨8270012242, 9663676416⟩, 30, [], 30⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8270012242 9663676416 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 7178882 (mod 8388608): B = 8270072146 (mod 9663676416), clock 30, endpoint 2983953242 + 3486784401 z. -/
def route699 : Chain :=
  ⟨⟨8270072146, 9663676416⟩, 30, [], 30⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8270072146 9663676416 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 7178944 (mod 8388608): B = 8270143570 (mod 9663676416), clock 30, endpoint 994659671 + 1162261467 z. -/
def route700 : Chain :=
  ⟨⟨8270143570, 9663676416⟩, 30, [], 30⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8270143570 9663676416 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 7179378 (mod 8388608): B = 8270643538 (mod 9663676416), clock 30, endpoint 331573268 + 387420489 z. -/
def route701 : Chain :=
  ⟨⟨8270643538, 9663676416⟩, 30, [], 30⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8270643538 9663676416 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 7179382 (mod 8388608): B = 8270648146 (mod 9663676416), clock 30, endpoint 994720358 + 1162261467 z. -/
def route702 : Chain :=
  ⟨⟨8270648146, 9663676416⟩, 30, [], 30⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8270648146 9663676416 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 7179496 (mod 8388608): B = 8270779474 (mod 9663676416), clock 30, endpoint 994736153 + 1162261467 z. -/
def route703 : Chain :=
  ⟨⟨8270779474, 9663676416⟩, 30, [], 30⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8270779474 9663676416 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 7179633 (mod 8388608): B = 8270937298 (mod 9663676416), clock 30, endpoint 994755134 + 1162261467 z. -/
def route704 : Chain :=
  ⟨⟨8270937298, 9663676416⟩, 30, [], 30⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8270937298 9663676416 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 7179949 (mod 8388608): B = 8271301330 (mod 9663676416), clock 30, endpoint 110533214 + 129140163 z. -/
def route705 : Chain :=
  ⟨⟨8271301330, 9663676416⟩, 30, [], 30⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8271301330 9663676416 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 7180127 (mod 8388608): B = 8271506386 (mod 9663676416), clock 30, endpoint 994823579 + 1162261467 z. -/
def route706 : Chain :=
  ⟨⟨8271506386, 9663676416⟩, 30, [], 30⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8271506386 9663676416 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 7180290 (mod 8388608): B = 8271694162 (mod 9663676416), clock 30, endpoint 331615388 + 387420489 z. -/
def route707 : Chain :=
  ⟨⟨8271694162, 9663676416⟩, 30, [], 30⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8271694162 9663676416 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 7181295 (mod 8388608): B = 8272851922 (mod 9663676416), clock 30, endpoint 36851312 + 43046721 z. -/
def route708 : Chain :=
  ⟨⟨8272851922, 9663676416⟩, 30, [], 30⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8272851922 9663676416 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 7181552 (mod 8388608): B = 8273147986 (mod 9663676416), clock 30, endpoint 110557892 + 129140163 z. -/
def route709 : Chain :=
  ⟨⟨8273147986, 9663676416⟩, 30, [], 30⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8273147986 9663676416 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 7182164 (mod 8388608): B = 8273853010 (mod 9663676416), clock 30, endpoint 995105810 + 1162261467 z. -/
def route710 : Chain :=
  ⟨⟨8273853010, 9663676416⟩, 30, [], 30⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8273853010 9663676416 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 7182224 (mod 8388608): B = 8273922130 (mod 9663676416), clock 30, endpoint 995114123 + 1162261467 z. -/
def route711 : Chain :=
  ⟨⟨8273922130, 9663676416⟩, 30, [], 30⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8273922130 9663676416 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 7183314 (mod 8388608): B = 8275177810 (mod 9663676416), clock 30, endpoint 2985795434 + 3486784401 z. -/
def route712 : Chain :=
  ⟨⟨8275177810, 9663676416⟩, 30, [], 30⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8275177810 9663676416 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 7183392 (mod 8388608): B = 8275267666 (mod 9663676416), clock 30, endpoint 995275952 + 1162261467 z. -/
def route713 : Chain :=
  ⟨⟨8275267666, 9663676416⟩, 30, [], 30⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8275267666 9663676416 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 7184017 (mod 8388608): B = 8275987666 (mod 9663676416), clock 30, endpoint 36865280 + 43046721 z. -/
def route714 : Chain :=
  ⟨⟨8275987666, 9663676416⟩, 30, [], 30⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8275987666 9663676416 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 7184030 (mod 8388608): B = 8276002642 (mod 9663676416), clock 30, endpoint 2986093046 + 3486784401 z. -/
def route715 : Chain :=
  ⟨⟨8276002642, 9663676416⟩, 30, [], 30⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8276002642 9663676416 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 7184102 (mod 8388608): B = 8276085586 (mod 9663676416), clock 30, endpoint 995374325 + 1162261467 z. -/
def route716 : Chain :=
  ⟨⟨8276085586, 9663676416⟩, 30, [], 30⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8276085586 9663676416 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 7184131 (mod 8388608): B = 8276118994 (mod 9663676416), clock 30, endpoint 36865865 + 43046721 z. -/
def route717 : Chain :=
  ⟨⟨8276118994, 9663676416⟩, 30, [], 30⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8276118994 9663676416 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 7184184 (mod 8388608): B = 8276180050 (mod 9663676416), clock 30, endpoint 110598410 + 129140163 z. -/
def route718 : Chain :=
  ⟨⟨8276180050, 9663676416⟩, 30, [], 30⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8276180050 9663676416 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 7184590 (mod 8388608): B = 8276647762 (mod 9663676416), clock 30, endpoint 2986325813 + 3486784401 z. -/
def route719 : Chain :=
  ⟨⟨8276647762, 9663676416⟩, 30, [], 30⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8276647762 9663676416 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 7185414 (mod 8388608): B = 8277597010 (mod 9663676416), clock 30, endpoint 110617346 + 129140163 z. -/
def route720 : Chain :=
  ⟨⟨8277597010, 9663676416⟩, 30, [], 30⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8277597010 9663676416 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 7185648 (mod 8388608): B = 8277866578 (mod 9663676416), clock 30, endpoint 36873650 + 43046721 z. -/
def route721 : Chain :=
  ⟨⟨8277866578, 9663676416⟩, 30, [], 30⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8277866578 9663676416 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 7185671 (mod 8388608): B = 8277893074 (mod 9663676416), clock 30, endpoint 331863905 + 387420489 z. -/
def route722 : Chain :=
  ⟨⟨8277893074, 9663676416⟩, 30, [], 30⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8277893074 9663676416 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 7187264 (mod 8388608): B = 8279728210 (mod 9663676416), clock 30, endpoint 995812427 + 1162261467 z. -/
def route723 : Chain :=
  ⟨⟨8279728210, 9663676416⟩, 30, [], 30⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8279728210 9663676416 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 7187416 (mod 8388608): B = 8279903314 (mod 9663676416), clock 30, endpoint 995833487 + 1162261467 z. -/
def route724 : Chain :=
  ⟨⟨8279903314, 9663676416⟩, 30, [], 30⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8279903314 9663676416 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 7187758 (mod 8388608): B = 8280297298 (mod 9663676416), clock 30, endpoint 995880872 + 1162261467 z. -/
def route725 : Chain :=
  ⟨⟨8280297298, 9663676416⟩, 30, [], 30⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8280297298 9663676416 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 7188370 (mod 8388608): B = 8281002322 (mod 9663676416), clock 30, endpoint 2987896997 + 3486784401 z. -/
def route726 : Chain :=
  ⟨⟨8281002322, 9663676416⟩, 30, [], 30⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8281002322 9663676416 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 7188818 (mod 8388608): B = 8281518418 (mod 9663676416), clock 30, endpoint 332009246 + 387420489 z. -/
def route727 : Chain :=
  ⟨⟨8281518418, 9663676416⟩, 30, [], 30⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8281518418 9663676416 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 7188941 (mod 8388608): B = 8281660114 (mod 9663676416), clock 30, endpoint 110671643 + 129140163 z. -/
def route728 : Chain :=
  ⟨⟨8281660114, 9663676416⟩, 30, [], 30⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8281660114 9663676416 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 7188951 (mod 8388608): B = 8281671634 (mod 9663676416), clock 30, endpoint 996046166 + 1162261467 z. -/
def route729 : Chain :=
  ⟨⟨8281671634, 9663676416⟩, 30, [], 30⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8281671634 9663676416 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 7189395 (mod 8388608): B = 8282183122 (mod 9663676416), clock 30, endpoint 332035895 + 387420489 z. -/
def route730 : Chain :=
  ⟨⟨8282183122, 9663676416⟩, 30, [], 30⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8282183122 9663676416 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 7189543 (mod 8388608): B = 8282353618 (mod 9663676416), clock 30, endpoint 2988384563 + 3486784401 z. -/
def route731 : Chain :=
  ⟨⟨8282353618, 9663676416⟩, 30, [], 30⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8282353618 9663676416 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 7189942 (mod 8388608): B = 8282813266 (mod 9663676416), clock 30, endpoint 996183470 + 1162261467 z. -/
def route732 : Chain :=
  ⟨⟨8282813266, 9663676416⟩, 30, [], 30⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8282813266 9663676416 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 7190523 (mod 8388608): B = 8283482578 (mod 9663676416), clock 30, endpoint 110695997 + 129140163 z. -/
def route733 : Chain :=
  ⟨⟨8283482578, 9663676416⟩, 30, [], 30⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8283482578 9663676416 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 7192005 (mod 8388608): B = 8285189842 (mod 9663676416), clock 30, endpoint 110718812 + 129140163 z. -/
def route734 : Chain :=
  ⟨⟨8285189842, 9663676416⟩, 30, [], 30⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8285189842 9663676416 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 7192231 (mod 8388608): B = 8285450194 (mod 9663676416), clock 30, endpoint 2989501850 + 3486784401 z. -/
def route735 : Chain :=
  ⟨⟨8285450194, 9663676416⟩, 30, [], 30⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8285450194 9663676416 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 7192337 (mod 8388608): B = 8285572306 (mod 9663676416), clock 30, endpoint 332171768 + 387420489 z. -/
def route736 : Chain :=
  ⟨⟨8285572306, 9663676416⟩, 30, [], 30⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8285572306 9663676416 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 7192967 (mod 8388608): B = 8286298066 (mod 9663676416), clock 30, endpoint 332200865 + 387420489 z. -/
def route737 : Chain :=
  ⟨⟨8286298066, 9663676416⟩, 30, [], 30⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8286298066 9663676416 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 7193059 (mod 8388608): B = 8286404050 (mod 9663676416), clock 30, endpoint 110735039 + 129140163 z. -/
def route738 : Chain :=
  ⟨⟨8286404050, 9663676416⟩, 30, [], 30⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8286404050 9663676416 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 7193302 (mod 8388608): B = 8286683986 (mod 9663676416), clock 30, endpoint 332216336 + 387420489 z. -/
def route739 : Chain :=
  ⟨⟨8286683986, 9663676416⟩, 30, [], 30⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8286683986 9663676416 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 7193423 (mod 8388608): B = 8286823378 (mod 9663676416), clock 30, endpoint 332221925 + 387420489 z. -/
def route740 : Chain :=
  ⟨⟨8286823378, 9663676416⟩, 30, [], 30⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8286823378 9663676416 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 7193523 (mod 8388608): B = 8286938578 (mod 9663676416), clock 30, endpoint 2990038880 + 3486784401 z. -/
def route741 : Chain :=
  ⟨⟨8286938578, 9663676416⟩, 30, [], 30⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8286938578 9663676416 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 7193546 (mod 8388608): B = 8286965074 (mod 9663676416), clock 30, endpoint 2990048438 + 3486784401 z. -/
def route742 : Chain :=
  ⟨⟨8286965074, 9663676416⟩, 30, [], 30⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8286965074 9663676416 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 7193751 (mod 8388608): B = 8287201234 (mod 9663676416), clock 30, endpoint 2990133650 + 3486784401 z. -/
def route743 : Chain :=
  ⟨⟨8287201234, 9663676416⟩, 30, [], 30⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8287201234 9663676416 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 7193829 (mod 8388608): B = 8287291090 (mod 9663676416), clock 30, endpoint 110746892 + 129140163 z. -/
def route744 : Chain :=
  ⟨⟨8287291090, 9663676416⟩, 30, [], 30⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8287291090 9663676416 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 7194406 (mod 8388608): B = 8287955794 (mod 9663676416), clock 30, endpoint 110755775 + 129140163 z. -/
def route745 : Chain :=
  ⟨⟨8287955794, 9663676416⟩, 30, [], 30⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8287955794 9663676416 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 7194678 (mod 8388608): B = 8288269138 (mod 9663676416), clock 30, endpoint 332279885 + 387420489 z. -/
def route746 : Chain :=
  ⟨⟨8288269138, 9663676416⟩, 30, [], 30⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8288269138 9663676416 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 7194872 (mod 8388608): B = 8288492626 (mod 9663676416), clock 30, endpoint 996866534 + 1162261467 z. -/
def route747 : Chain :=
  ⟨⟨8288492626, 9663676416⟩, 30, [], 30⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8288492626 9663676416 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 7194893 (mod 8388608): B = 8288516818 (mod 9663676416), clock 30, endpoint 110763272 + 129140163 z. -/
def route748 : Chain :=
  ⟨⟨8288516818, 9663676416⟩, 30, [], 30⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8288516818 9663676416 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 7195096 (mod 8388608): B = 8288750674 (mod 9663676416), clock 30, endpoint 332299190 + 387420489 z. -/
def route749 : Chain :=
  ⟨⟨8288750674, 9663676416⟩, 30, [], 30⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8288750674 9663676416 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 7195366 (mod 8388608): B = 8289061714 (mod 9663676416), clock 30, endpoint 996934979 + 1162261467 z. -/
def route750 : Chain :=
  ⟨⟨8289061714, 9663676416⟩, 30, [], 30⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8289061714 9663676416 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 7195590 (mod 8388608): B = 8289319762 (mod 9663676416), clock 30, endpoint 332322005 + 387420489 z. -/
def route751 : Chain :=
  ⟨⟨8289319762, 9663676416⟩, 30, [], 30⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8289319762 9663676416 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 7195640 (mod 8388608): B = 8289377362 (mod 9663676416), clock 30, endpoint 8972756471 + 10460353203 z. -/
def route752 : Chain :=
  ⟨⟨8289377362, 9663676416⟩, 30, [], 30⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8289377362 9663676416 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 7195655 (mod 8388608): B = 8289394642 (mod 9663676416), clock 30, endpoint 996975020 + 1162261467 z. -/
def route753 : Chain :=
  ⟨⟨8289394642, 9663676416⟩, 30, [], 30⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8289394642 9663676416 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 7195919 (mod 8388608): B = 8289698770 (mod 9663676416), clock 30, endpoint 110779067 + 129140163 z. -/
def route754 : Chain :=
  ⟨⟨8289698770, 9663676416⟩, 30, [], 30⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8289698770 9663676416 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 7196166 (mod 8388608): B = 8289983314 (mod 9663676416), clock 30, endpoint 332348609 + 387420489 z. -/
def route755 : Chain :=
  ⟨⟨8289983314, 9663676416⟩, 30, [], 30⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8289983314 9663676416 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 7196405 (mod 8388608): B = 8290258642 (mod 9663676416), clock 30, endpoint 12309617 + 14348907 z. -/
def route756 : Chain :=
  ⟨⟨8290258642, 9663676416⟩, 30, [], 30⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8290258642 9663676416 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 7197155 (mod 8388608): B = 8291122642 (mod 9663676416), clock 30, endpoint 36932699 + 43046721 z. -/
def route757 : Chain :=
  ⟨⟨8291122642, 9663676416⟩, 30, [], 30⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8291122642 9663676416 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 7197669 (mod 8388608): B = 8291714770 (mod 9663676416), clock 30, endpoint 997254065 + 1162261467 z. -/
def route758 : Chain :=
  ⟨⟨8291714770, 9663676416⟩, 30, [], 30⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8291714770 9663676416 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 7198192 (mod 8388608): B = 8292317266 (mod 9663676416), clock 30, endpoint 110814059 + 129140163 z. -/
def route759 : Chain :=
  ⟨⟨8292317266, 9663676416⟩, 30, [], 30⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8292317266 9663676416 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 7198566 (mod 8388608): B = 8292748114 (mod 9663676416), clock 30, endpoint 997378346 + 1162261467 z. -/
def route760 : Chain :=
  ⟨⟨8292748114, 9663676416⟩, 30, [], 30⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8292748114 9663676416 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 7198582 (mod 8388608): B = 8292766546 (mod 9663676416), clock 30, endpoint 332460188 + 387420489 z. -/
def route761 : Chain :=
  ⟨⟨8292766546, 9663676416⟩, 30, [], 30⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8292766546 9663676416 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 7198670 (mod 8388608): B = 8292867922 (mod 9663676416), clock 30, endpoint 997392755 + 1162261467 z. -/
def route762 : Chain :=
  ⟨⟨8292867922, 9663676416⟩, 30, [], 30⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8292867922 9663676416 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 7199056 (mod 8388608): B = 8293312594 (mod 9663676416), clock 30, endpoint 332482079 + 387420489 z. -/
def route763 : Chain :=
  ⟨⟨8293312594, 9663676416⟩, 30, [], 30⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8293312594 9663676416 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 7199126 (mod 8388608): B = 8293393234 (mod 9663676416), clock 30, endpoint 997455935 + 1162261467 z. -/
def route764 : Chain :=
  ⟨⟨8293393234, 9663676416⟩, 30, [], 30⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8293393234 9663676416 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 7199146 (mod 8388608): B = 8293416274 (mod 9663676416), clock 30, endpoint 2992376117 + 3486784401 z. -/
def route765 : Chain :=
  ⟨⟨8293416274, 9663676416⟩, 30, [], 30⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8293416274 9663676416 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 7199159 (mod 8388608): B = 8293431250 (mod 9663676416), clock 30, endpoint 8977144565 + 10460353203 z. -/
def route766 : Chain :=
  ⟨⟨8293431250, 9663676416⟩, 30, [], 30⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8293431250 9663676416 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 7199284 (mod 8388608): B = 8293575250 (mod 9663676416), clock 30, endpoint 332492609 + 387420489 z. -/
def route767 : Chain :=
  ⟨⟨8293575250, 9663676416⟩, 30, [], 30⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8293575250 9663676416 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 7199337 (mod 8388608): B = 8293636306 (mod 9663676416), clock 30, endpoint 332495057 + 387420489 z. -/
def route768 : Chain :=
  ⟨⟨8293636306, 9663676416⟩, 30, [], 30⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8293636306 9663676416 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 7199376 (mod 8388608): B = 8293681234 (mod 9663676416), clock 30, endpoint 997490573 + 1162261467 z. -/
def route769 : Chain :=
  ⟨⟨8293681234, 9663676416⟩, 30, [], 30⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8293681234 9663676416 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 7199686 (mod 8388608): B = 8294038354 (mod 9663676416), clock 30, endpoint 332511176 + 387420489 z. -/
def route770 : Chain :=
  ⟨⟨8294038354, 9663676416⟩, 30, [], 30⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8294038354 9663676416 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 7199750 (mod 8388608): B = 8294112082 (mod 9663676416), clock 30, endpoint 110838044 + 129140163 z. -/
def route771 : Chain :=
  ⟨⟨8294112082, 9663676416⟩, 30, [], 30⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8294112082 9663676416 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 7199864 (mod 8388608): B = 8294243410 (mod 9663676416), clock 30, endpoint 110839799 + 129140163 z. -/
def route772 : Chain :=
  ⟨⟨8294243410, 9663676416⟩, 30, [], 30⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8294243410 9663676416 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 7200875 (mod 8388608): B = 8295408082 (mod 9663676416), clock 30, endpoint 36951788 + 43046721 z. -/
def route773 : Chain :=
  ⟨⟨8295408082, 9663676416⟩, 30, [], 30⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8295408082 9663676416 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 7200926 (mod 8388608): B = 8295466834 (mod 9663676416), clock 30, endpoint 2993115989 + 3486784401 z. -/
def route774 : Chain :=
  ⟨⟨8295466834, 9663676416⟩, 30, [], 30⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8295466834 9663676416 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 7201093 (mod 8388608): B = 8295659218 (mod 9663676416), clock 30, endpoint 12317636 + 14348907 z. -/
def route775 : Chain :=
  ⟨⟨8295659218, 9663676416⟩, 30, [], 30⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8295659218 9663676416 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 7202879 (mod 8388608): B = 8297716690 (mod 9663676416), clock 30, endpoint 332658641 + 387420489 z. -/
def route776 : Chain :=
  ⟨⟨8297716690, 9663676416⟩, 30, [], 30⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8297716690 9663676416 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 7202917 (mod 8388608): B = 8297760466 (mod 9663676416), clock 30, endpoint 332660396 + 387420489 z. -/
def route777 : Chain :=
  ⟨⟨8297760466, 9663676416⟩, 30, [], 30⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8297760466 9663676416 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 7203269 (mod 8388608): B = 8298165970 (mod 9663676416), clock 30, endpoint 36964073 + 43046721 z. -/
def route778 : Chain :=
  ⟨⟨8298165970, 9663676416⟩, 30, [], 30⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8298165970 9663676416 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 7203301 (mod 8388608): B = 8298202834 (mod 9663676416), clock 30, endpoint 998034392 + 1162261467 z. -/
def route779 : Chain :=
  ⟨⟨8298202834, 9663676416⟩, 30, [], 30⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8298202834 9663676416 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 7203846 (mod 8388608): B = 8298830674 (mod 9663676416), clock 30, endpoint 36967034 + 43046721 z. -/
def route780 : Chain :=
  ⟨⟨8298830674, 9663676416⟩, 30, [], 30⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8298830674 9663676416 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 7203894 (mod 8388608): B = 8298885970 (mod 9663676416), clock 30, endpoint 998116553 + 1162261467 z. -/
def route781 : Chain :=
  ⟨⟨8298885970, 9663676416⟩, 30, [], 30⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8298885970 9663676416 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 7204046 (mod 8388608): B = 8299061074 (mod 9663676416), clock 30, endpoint 998137613 + 1162261467 z. -/
def route782 : Chain :=
  ⟨⟨8299061074, 9663676416⟩, 30, [], 30⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8299061074 9663676416 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 7204067 (mod 8388608): B = 8299085266 (mod 9663676416), clock 30, endpoint 36968168 + 43046721 z. -/
def route783 : Chain :=
  ⟨⟨8299085266, 9663676416⟩, 30, [], 30⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8299085266 9663676416 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 7204251 (mod 8388608): B = 8299297234 (mod 9663676416), clock 30, endpoint 998166017 + 1162261467 z. -/
def route784 : Chain :=
  ⟨⟨8299297234, 9663676416⟩, 30, [], 30⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8299297234 9663676416 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 7204627 (mod 8388608): B = 8299730386 (mod 9663676416), clock 30, endpoint 332739371 + 387420489 z. -/
def route785 : Chain :=
  ⟨⟨8299730386, 9663676416⟩, 30, [], 30⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8299730386 9663676416 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 7205214 (mod 8388608): B = 8300406610 (mod 9663676416), clock 30, endpoint 998299442 + 1162261467 z. -/
def route786 : Chain :=
  ⟨⟨8300406610, 9663676416⟩, 30, [], 30⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8300406610 9663676416 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 7205455 (mod 8388608): B = 8300684242 (mod 9663676416), clock 30, endpoint 332777612 + 387420489 z. -/
def route787 : Chain :=
  ⟨⟨8300684242, 9663676416⟩, 30, [], 30⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8300684242 9663676416 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 7205767 (mod 8388608): B = 8301043666 (mod 9663676416), clock 30, endpoint 332792021 + 387420489 z. -/
def route788 : Chain :=
  ⟨⟨8301043666, 9663676416⟩, 30, [], 30⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8301043666 9663676416 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 7205777 (mod 8388608): B = 8301055186 (mod 9663676416), clock 30, endpoint 36976943 + 43046721 z. -/
def route789 : Chain :=
  ⟨⟨8301055186, 9663676416⟩, 30, [], 30⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8301055186 9663676416 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 7205946 (mod 8388608): B = 8301249874 (mod 9663676416), clock 30, endpoint 2995202585 + 3486784401 z. -/
def route790 : Chain :=
  ⟨⟨8301249874, 9663676416⟩, 30, [], 30⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8301249874 9663676416 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 7206296 (mod 8388608): B = 8301653074 (mod 9663676416), clock 30, endpoint 8986044197 + 10460353203 z. -/
def route791 : Chain :=
  ⟨⟨8301653074, 9663676416⟩, 30, [], 30⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8301653074 9663676416 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 7206825 (mod 8388608): B = 8302262482 (mod 9663676416), clock 30, endpoint 110946962 + 129140163 z. -/
def route792 : Chain :=
  ⟨⟨8302262482, 9663676416⟩, 30, [], 30⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8302262482 9663676416 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 7206904 (mod 8388608): B = 8302353490 (mod 9663676416), clock 30, endpoint 8986802357 + 10460353203 z. -/
def route793 : Chain :=
  ⟨⟨8302353490, 9663676416⟩, 30, [], 30⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8302353490 9663676416 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 7207191 (mod 8388608): B = 8302684114 (mod 9663676416), clock 30, endpoint 110952596 + 129140163 z. -/
def route794 : Chain :=
  ⟨⟨8302684114, 9663676416⟩, 30, [], 30⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8302684114 9663676416 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 7207607 (mod 8388608): B = 8303163346 (mod 9663676416), clock 30, endpoint 2995892993 + 3486784401 z. -/
def route795 : Chain :=
  ⟨⟨8303163346, 9663676416⟩, 30, [], 30⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8303163346 9663676416 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 7208293 (mod 8388608): B = 8303953618 (mod 9663676416), clock 30, endpoint 110969561 + 129140163 z. -/
def route796 : Chain :=
  ⟨⟨8303953618, 9663676416⟩, 30, [], 30⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8303953618 9663676416 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 7208787 (mod 8388608): B = 8304522706 (mod 9663676416), clock 30, endpoint 110977166 + 129140163 z. -/
def route797 : Chain :=
  ⟨⟨8304522706, 9663676416⟩, 30, [], 30⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8304522706 9663676416 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 7208868 (mod 8388608): B = 8304616018 (mod 9663676416), clock 30, endpoint 332935238 + 387420489 z. -/
def route798 : Chain :=
  ⟨⟨8304616018, 9663676416⟩, 30, [], 30⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8304616018 9663676416 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 7208937 (mod 8388608): B = 8304695506 (mod 9663676416), clock 30, endpoint 2996445818 + 3486784401 z. -/
def route799 : Chain :=
  ⟨⟨8304695506, 9663676416⟩, 30, [], 30⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8304695506 9663676416 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 7209195 (mod 8388608): B = 8304992722 (mod 9663676416), clock 30, endpoint 332950340 + 387420489 z. -/
def route800 : Chain :=
  ⟨⟨8304992722, 9663676416⟩, 30, [], 30⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8304992722 9663676416 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 7209319 (mod 8388608): B = 8305135570 (mod 9663676416), clock 30, endpoint 110985356 + 129140163 z. -/
def route801 : Chain :=
  ⟨⟨8305135570, 9663676416⟩, 30, [], 30⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8305135570 9663676416 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 7209630 (mod 8388608): B = 8305493842 (mod 9663676416), clock 30, endpoint 998911289 + 1162261467 z. -/
def route802 : Chain :=
  ⟨⟨8305493842, 9663676416⟩, 30, [], 30⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8305493842 9663676416 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 7209689 (mod 8388608): B = 8305561810 (mod 9663676416), clock 30, endpoint 332973155 + 387420489 z. -/
def route803 : Chain :=
  ⟨⟨8305561810, 9663676416⟩, 30, [], 30⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8305561810 9663676416 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 7210510 (mod 8388608): B = 8306507602 (mod 9663676416), clock 30, endpoint 333011072 + 387420489 z. -/
def route804 : Chain :=
  ⟨⟨8306507602, 9663676416⟩, 30, [], 30⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8306507602 9663676416 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 7210552 (mod 8388608): B = 8306555986 (mod 9663676416), clock 30, endpoint 999039035 + 1162261467 z. -/
def route805 : Chain :=
  ⟨⟨8306555986, 9663676416⟩, 30, [], 30⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8306555986 9663676416 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 7210669 (mod 8388608): B = 8306690770 (mod 9663676416), clock 30, endpoint 333018416 + 387420489 z. -/
def route806 : Chain :=
  ⟨⟨8306690770, 9663676416⟩, 30, [], 30⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8306690770 9663676416 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 7210806 (mod 8388608): B = 8306848594 (mod 9663676416), clock 30, endpoint 333024743 + 387420489 z. -/
def route807 : Chain :=
  ⟨⟨8306848594, 9663676416⟩, 30, [], 30⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8306848594 9663676416 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 7210808 (mod 8388608): B = 8306850898 (mod 9663676416), clock 30, endpoint 999074504 + 1162261467 z. -/
def route808 : Chain :=
  ⟨⟨8306850898, 9663676416⟩, 30, [], 30⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8306850898 9663676416 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 7210890 (mod 8388608): B = 8306945362 (mod 9663676416), clock 30, endpoint 333028622 + 387420489 z. -/
def route809 : Chain :=
  ⟨⟨8306945362, 9663676416⟩, 30, [], 30⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8306945362 9663676416 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 7211046 (mod 8388608): B = 8307125074 (mod 9663676416), clock 30, endpoint 999107480 + 1162261467 z. -/
def route810 : Chain :=
  ⟨⟨8307125074, 9663676416⟩, 30, [], 30⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8307125074 9663676416 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 7211870 (mod 8388608): B = 8308074322 (mod 9663676416), clock 30, endpoint 333073883 + 387420489 z. -/
def route811 : Chain :=
  ⟨⟨8308074322, 9663676416⟩, 30, [], 30⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8308074322 9663676416 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 7212034 (mod 8388608): B = 8308263250 (mod 9663676416), clock 30, endpoint 999244370 + 1162261467 z. -/
def route812 : Chain :=
  ⟨⟨8308263250, 9663676416⟩, 30, [], 30⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8308263250 9663676416 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 7212174 (mod 8388608): B = 8308424530 (mod 9663676416), clock 30, endpoint 333087923 + 387420489 z. -/
def route813 : Chain :=
  ⟨⟨8308424530, 9663676416⟩, 30, [], 30⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8308424530 9663676416 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 7212638 (mod 8388608): B = 8308959058 (mod 9663676416), clock 30, endpoint 333109352 + 387420489 z. -/
def route814 : Chain :=
  ⟨⟨8308959058, 9663676416⟩, 30, [], 30⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8308959058 9663676416 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 7213111 (mod 8388608): B = 8309503954 (mod 9663676416), clock 30, endpoint 999393590 + 1162261467 z. -/
def route815 : Chain :=
  ⟨⟨8309503954, 9663676416⟩, 30, [], 30⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8309503954 9663676416 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 7213410 (mod 8388608): B = 8309848402 (mod 9663676416), clock 30, endpoint 999435017 + 1162261467 z. -/
def route816 : Chain :=
  ⟨⟨8309848402, 9663676416⟩, 30, [], 30⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8309848402 9663676416 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 7213425 (mod 8388608): B = 8309865682 (mod 9663676416), clock 30, endpoint 999437096 + 1162261467 z. -/
def route817 : Chain :=
  ⟨⟨8309865682, 9663676416⟩, 30, [], 30⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8309865682 9663676416 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 7213986 (mod 8388608): B = 8310511954 (mod 9663676416), clock 30, endpoint 111057203 + 129140163 z. -/
def route818 : Chain :=
  ⟨⟨8310511954, 9663676416⟩, 30, [], 30⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8310511954 9663676416 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 7214136 (mod 8388608): B = 8310684754 (mod 9663676416), clock 30, endpoint 26987461355 + 31381059609 z. -/
def route819 : Chain :=
  ⟨⟨8310684754, 9663676416⟩, 30, [], 30⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8310684754 9663676416 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 7214200 (mod 8388608): B = 8310758482 (mod 9663676416), clock 30, endpoint 999544475 + 1162261467 z. -/
def route820 : Chain :=
  ⟨⟨8310758482, 9663676416⟩, 30, [], 30⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8310758482 9663676416 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 7214482 (mod 8388608): B = 8311083346 (mod 9663676416), clock 30, endpoint 2998750634 + 3486784401 z. -/
def route821 : Chain :=
  ⟨⟨8311083346, 9663676416⟩, 30, [], 30⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8311083346 9663676416 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 7214578 (mod 8388608): B = 8311193938 (mod 9663676416), clock 30, endpoint 999596846 + 1162261467 z. -/
def route822 : Chain :=
  ⟨⟨8311193938, 9663676416⟩, 30, [], 30⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8311193938 9663676416 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 7214594 (mod 8388608): B = 8311212370 (mod 9663676416), clock 30, endpoint 111066563 + 129140163 z. -/
def route823 : Chain :=
  ⟨⟨8311212370, 9663676416⟩, 30, [], 30⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8311212370 9663676416 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 7214616 (mod 8388608): B = 8311237714 (mod 9663676416), clock 30, endpoint 999602111 + 1162261467 z. -/
def route824 : Chain :=
  ⟨⟨8311237714, 9663676416⟩, 30, [], 30⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8311237714 9663676416 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 7214958 (mod 8388608): B = 8311631698 (mod 9663676416), clock 30, endpoint 999649496 + 1162261467 z. -/
def route825 : Chain :=
  ⟨⟨8311631698, 9663676416⟩, 30, [], 30⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8311631698 9663676416 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 7215055 (mod 8388608): B = 8311743442 (mod 9663676416), clock 30, endpoint 2998988813 + 3486784401 z. -/
def route826 : Chain :=
  ⟨⟨8311743442, 9663676416⟩, 30, [], 30⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8311743442 9663676416 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 7215219 (mod 8388608): B = 8311932370 (mod 9663676416), clock 30, endpoint 8997170924 + 10460353203 z. -/
def route827 : Chain :=
  ⟨⟨8311932370, 9663676416⟩, 30, [], 30⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8311932370 9663676416 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 7215898 (mod 8388608): B = 8312714578 (mod 9663676416), clock 30, endpoint 999779735 + 1162261467 z. -/
def route828 : Chain :=
  ⟨⟨8312714578, 9663676416⟩, 30, [], 30⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8312714578 9663676416 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 7216304 (mod 8388608): B = 8313182290 (mod 9663676416), clock 30, endpoint 111092888 + 129140163 z. -/
def route829 : Chain :=
  ⟨⟨8313182290, 9663676416⟩, 30, [], 30⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8313182290 9663676416 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 7217709 (mod 8388608): B = 8314800850 (mod 9663676416), clock 30, endpoint 12346058 + 14348907 z. -/
def route830 : Chain :=
  ⟨⟨8314800850, 9663676416⟩, 30, [], 30⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8314800850 9663676416 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 7217753 (mod 8388608): B = 8314851538 (mod 9663676416), clock 30, endpoint 333345584 + 387420489 z. -/
def route831 : Chain :=
  ⟨⟨8314851538, 9663676416⟩, 30, [], 30⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8314851538 9663676416 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 7217831 (mod 8388608): B = 8314941394 (mod 9663676416), clock 30, endpoint 1000047557 + 1162261467 z. -/
def route832 : Chain :=
  ⟨⟨8314941394, 9663676416⟩, 30, [], 30⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8314941394 9663676416 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 7217882 (mod 8388608): B = 8315000146 (mod 9663676416), clock 30, endpoint 3000163868 + 3486784401 z. -/
def route833 : Chain :=
  ⟨⟨8315000146, 9663676416⟩, 30, [], 30⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8315000146 9663676416 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 7218014 (mod 8388608): B = 8315152210 (mod 9663676416), clock 30, endpoint 111119213 + 129140163 z. -/
def route834 : Chain :=
  ⟨⟨8315152210, 9663676416⟩, 30, [], 30⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8315152210 9663676416 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 7218323 (mod 8388608): B = 8315508178 (mod 9663676416), clock 30, endpoint 333371909 + 387420489 z. -/
def route835 : Chain :=
  ⟨⟨8315508178, 9663676416⟩, 30, [], 30⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8315508178 9663676416 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 7218369 (mod 8388608): B = 8315561170 (mod 9663676416), clock 30, endpoint 333374033 + 387420489 z. -/
def route836 : Chain :=
  ⟨⟨8315561170, 9663676416⟩, 30, [], 30⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8315561170 9663676416 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 7219156 (mod 8388608): B = 8316467794 (mod 9663676416), clock 30, endpoint 1000231139 + 1162261467 z. -/
def route837 : Chain :=
  ⟨⟨8316467794, 9663676416⟩, 30, [], 30⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8316467794 9663676416 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 7219334 (mod 8388608): B = 8316672850 (mod 9663676416), clock 30, endpoint 333418601 + 387420489 z. -/
def route838 : Chain :=
  ⟨⟨8316672850, 9663676416⟩, 30, [], 30⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8316672850 9663676416 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 7219557 (mod 8388608): B = 8316929746 (mod 9663676416), clock 30, endpoint 37047656 + 43046721 z. -/
def route839 : Chain :=
  ⟨⟨8316929746, 9663676416⟩, 30, [], 30⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8316929746 9663676416 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 7219667 (mod 8388608): B = 8317056466 (mod 9663676416), clock 30, endpoint 1000301939 + 1162261467 z. -/
def route840 : Chain :=
  ⟨⟨8317056466, 9663676416⟩, 30, [], 30⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8317056466 9663676416 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 7219726 (mod 8388608): B = 8317124434 (mod 9663676416), clock 30, endpoint 1000310114 + 1162261467 z. -/
def route841 : Chain :=
  ⟨⟨8317124434, 9663676416⟩, 30, [], 30⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8317124434 9663676416 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 7220231 (mod 8388608): B = 8317706194 (mod 9663676416), clock 30, endpoint 333460028 + 387420489 z. -/
def route842 : Chain :=
  ⟨⟨8317706194, 9663676416⟩, 30, [], 30⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8317706194 9663676416 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 7220672 (mod 8388608): B = 8318214226 (mod 9663676416), clock 30, endpoint 333480395 + 387420489 z. -/
def route843 : Chain :=
  ⟨⟨8318214226, 9663676416⟩, 30, [], 30⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8318214226 9663676416 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 7220786 (mod 8388608): B = 8318345554 (mod 9663676416), clock 30, endpoint 333485660 + 387420489 z. -/
def route844 : Chain :=
  ⟨⟨8318345554, 9663676416⟩, 30, [], 30⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8318345554 9663676416 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 7220824 (mod 8388608): B = 8318389330 (mod 9663676416), clock 30, endpoint 333487415 + 387420489 z. -/
def route845 : Chain :=
  ⟨⟨8318389330, 9663676416⟩, 30, [], 30⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8318389330 9663676416 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 7220894 (mod 8388608): B = 8318469970 (mod 9663676416), clock 30, endpoint 1000471943 + 1162261467 z. -/
def route846 : Chain :=
  ⟨⟨8318469970, 9663676416⟩, 30, [], 30⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8318469970 9663676416 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 7220915 (mod 8388608): B = 8318494162 (mod 9663676416), clock 30, endpoint 333491618 + 387420489 z. -/
def route847 : Chain :=
  ⟨⟨8318494162, 9663676416⟩, 30, [], 30⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8318494162 9663676416 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 7221295 (mod 8388608): B = 8318931922 (mod 9663676416), clock 30, endpoint 333509168 + 387420489 z. -/
def route848 : Chain :=
  ⟨⟨8318931922, 9663676416⟩, 30, [], 30⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8318931922 9663676416 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 7221631 (mod 8388608): B = 8319318994 (mod 9663676416), clock 30, endpoint 111174896 + 129140163 z. -/
def route849 : Chain :=
  ⟨⟨8319318994, 9663676416⟩, 30, [], 30⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8319318994 9663676416 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 7221751 (mod 8388608): B = 8319457234 (mod 9663676416), clock 30, endpoint 333530228 + 387420489 z. -/
def route850 : Chain :=
  ⟨⟨8319457234, 9663676416⟩, 30, [], 30⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8319457234 9663676416 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 7221849 (mod 8388608): B = 8319570130 (mod 9663676416), clock 30, endpoint 1000604261 + 1162261467 z. -/
def route851 : Chain :=
  ⟨⟨8319570130, 9663676416⟩, 30, [], 30⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8319570130 9663676416 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 7222211 (mod 8388608): B = 8319987154 (mod 9663676416), clock 30, endpoint 1000654418 + 1162261467 z. -/
def route852 : Chain :=
  ⟨⟨8319987154, 9663676416⟩, 30, [], 30⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8319987154 9663676416 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 7222339 (mod 8388608): B = 8320134610 (mod 9663676416), clock 30, endpoint 111185795 + 129140163 z. -/
def route853 : Chain :=
  ⟨⟨8320134610, 9663676416⟩, 30, [], 30⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8320134610 9663676416 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 7222549 (mod 8388608): B = 8320376530 (mod 9663676416), clock 30, endpoint 333567083 + 387420489 z. -/
def route854 : Chain :=
  ⟨⟨8320376530, 9663676416⟩, 30, [], 30⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8320376530 9663676416 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 7222939 (mod 8388608): B = 8320825810 (mod 9663676416), clock 30, endpoint 12355004 + 14348907 z. -/
def route855 : Chain :=
  ⟨⟨8320825810, 9663676416⟩, 30, [], 30⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8320825810 9663676416 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 7223023 (mod 8388608): B = 8320922578 (mod 9663676416), clock 30, endpoint 111196325 + 129140163 z. -/
def route856 : Chain :=
  ⟨⟨8320922578, 9663676416⟩, 30, [], 30⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8320922578 9663676416 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 7223534 (mod 8388608): B = 8321511250 (mod 9663676416), clock 30, endpoint 9007539491 + 10460353203 z. -/
def route857 : Chain :=
  ⟨⟨8321511250, 9663676416⟩, 30, [], 30⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8321511250 9663676416 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 7223743 (mod 8388608): B = 8321752018 (mod 9663676416), clock 30, endpoint 3002600036 + 3486784401 z. -/
def route858 : Chain :=
  ⟨⟨8321752018, 9663676416⟩, 30, [], 30⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8321752018 9663676416 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 7223935 (mod 8388608): B = 8321973202 (mod 9663676416), clock 30, endpoint 111210365 + 129140163 z. -/
def route859 : Chain :=
  ⟨⟨8321973202, 9663676416⟩, 30, [], 30⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8321973202 9663676416 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 7224396 (mod 8388608): B = 8322504274 (mod 9663676416), clock 30, endpoint 333652385 + 387420489 z. -/
def route860 : Chain :=
  ⟨⟨8322504274, 9663676416⟩, 30, [], 30⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8322504274 9663676416 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 7225087 (mod 8388608): B = 8323300306 (mod 9663676416), clock 30, endpoint 333684299 + 387420489 z. -/
def route861 : Chain :=
  ⟨⟨8323300306, 9663676416⟩, 30, [], 30⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8323300306 9663676416 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 7225218 (mod 8388608): B = 8323451218 (mod 9663676416), clock 30, endpoint 1001071043 + 1162261467 z. -/
def route862 : Chain :=
  ⟨⟨8323451218, 9663676416⟩, 30, [], 30⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8323451218 9663676416 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 7225257 (mod 8388608): B = 8323496146 (mod 9663676416), clock 30, endpoint 37076906 + 43046721 z. -/
def route863 : Chain :=
  ⟨⟨8323496146, 9663676416⟩, 30, [], 30⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8323496146 9663676416 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 7225864 (mod 8388608): B = 8324195410 (mod 9663676416), clock 30, endpoint 1001160548 + 1162261467 z. -/
def route864 : Chain :=
  ⟨⟨8324195410, 9663676416⟩, 30, [], 30⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8324195410 9663676416 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 7226014 (mod 8388608): B = 8324368210 (mod 9663676416), clock 30, endpoint 3003543992 + 3486784401 z. -/
def route865 : Chain :=
  ⟨⟨8324368210, 9663676416⟩, 30, [], 30⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8324368210 9663676416 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 7226182 (mod 8388608): B = 8324561746 (mod 9663676416), clock 30, endpoint 333734870 + 387420489 z. -/
def route866 : Chain :=
  ⟨⟨8324561746, 9663676416⟩, 30, [], 30⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8324561746 9663676416 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 7226228 (mod 8388608): B = 8324614738 (mod 9663676416), clock 30, endpoint 333736994 + 387420489 z. -/
def route867 : Chain :=
  ⟨⟨8324614738, 9663676416⟩, 30, [], 30⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8324614738 9663676416 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 7226341 (mod 8388608): B = 8324744914 (mod 9663676416), clock 30, endpoint 333742214 + 387420489 z. -/
def route868 : Chain :=
  ⟨⟨8324744914, 9663676416⟩, 30, [], 30⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8324744914 9663676416 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 7226821 (mod 8388608): B = 8325297874 (mod 9663676416), clock 30, endpoint 3003879431 + 3486784401 z. -/
def route869 : Chain :=
  ⟨⟨8325297874, 9663676416⟩, 30, [], 30⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8325297874 9663676416 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 7226836 (mod 8388608): B = 8325315154 (mod 9663676416), clock 30, endpoint 333765074 + 387420489 z. -/
def route870 : Chain :=
  ⟨⟨8325315154, 9663676416⟩, 30, [], 30⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8325315154 9663676416 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 7226982 (mod 8388608): B = 8325483346 (mod 9663676416), clock 30, endpoint 111257273 + 129140163 z. -/
def route871 : Chain :=
  ⟨⟨8325483346, 9663676416⟩, 30, [], 30⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8325483346 9663676416 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 7227188 (mod 8388608): B = 8325720658 (mod 9663676416), clock 30, endpoint 37086815 + 43046721 z. -/
def route872 : Chain :=
  ⟨⟨8325720658, 9663676416⟩, 30, [], 30⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8325720658 9663676416 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 7227542 (mod 8388608): B = 8326128466 (mod 9663676416), clock 30, endpoint 1001393039 + 1162261467 z. -/
def route873 : Chain :=
  ⟨⟨8326128466, 9663676416⟩, 30, [], 30⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8326128466 9663676416 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 7227558 (mod 8388608): B = 8326146898 (mod 9663676416), clock 30, endpoint 333798419 + 387420489 z. -/
def route874 : Chain :=
  ⟨⟨8326146898, 9663676416⟩, 30, [], 30⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8326146898 9663676416 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 7227585 (mod 8388608): B = 8326178002 (mod 9663676416), clock 30, endpoint 1001398997 + 1162261467 z. -/
def route875 : Chain :=
  ⟨⟨8326178002, 9663676416⟩, 30, [], 30⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8326178002 9663676416 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 7227780 (mod 8388608): B = 8326402642 (mod 9663676416), clock 30, endpoint 111269558 + 129140163 z. -/
def route876 : Chain :=
  ⟨⟨8326402642, 9663676416⟩, 30, [], 30⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8326402642 9663676416 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 7227786 (mod 8388608): B = 8326409554 (mod 9663676416), clock 30, endpoint 333808949 + 387420489 z. -/
def route877 : Chain :=
  ⟨⟨8326409554, 9663676416⟩, 30, [], 30⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8326409554 9663676416 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 7228470 (mod 8388608): B = 8327197522 (mod 9663676416), clock 30, endpoint 333840539 + 387420489 z. -/
def route878 : Chain :=
  ⟨⟨8327197522, 9663676416⟩, 30, [], 30⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8327197522 9663676416 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 7228837 (mod 8388608): B = 8327620306 (mod 9663676416), clock 30, endpoint 111285830 + 129140163 z. -/
def route879 : Chain :=
  ⟨⟨8327620306, 9663676416⟩, 30, [], 30⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8327620306 9663676416 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 7229223 (mod 8388608): B = 8328064978 (mod 9663676416), clock 30, endpoint 3004877837 + 3486784401 z. -/
def route880 : Chain :=
  ⟨⟨8328064978, 9663676416⟩, 30, [], 30⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8328064978 9663676416 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 7229402 (mod 8388608): B = 8328271186 (mod 9663676416), clock 30, endpoint 9014856713 + 10460353203 z. -/
def route881 : Chain :=
  ⟨⟨8328271186, 9663676416⟩, 30, [], 30⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8328271186 9663676416 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 7230260 (mod 8388608): B = 8329259602 (mod 9663676416), clock 30, endpoint 1001769626 + 1162261467 z. -/
def route882 : Chain :=
  ⟨⟨8329259602, 9663676416⟩, 30, [], 30⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8329259602 9663676416 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 7230312 (mod 8388608): B = 8329319506 (mod 9663676416), clock 30, endpoint 111308537 + 129140163 z. -/
def route883 : Chain :=
  ⟨⟨8329319506, 9663676416⟩, 30, [], 30⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8329319506 9663676416 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 7230410 (mod 8388608): B = 8329432402 (mod 9663676416), clock 30, endpoint 1001790407 + 1162261467 z. -/
def route884 : Chain :=
  ⟨⟨8329432402, 9663676416⟩, 30, [], 30⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8329432402 9663676416 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 7230535 (mod 8388608): B = 8329576402 (mod 9663676416), clock 30, endpoint 333935909 + 387420489 z. -/
def route885 : Chain :=
  ⟨⟨8329576402, 9663676416⟩, 30, [], 30⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8329576402 9663676416 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 7230547 (mod 8388608): B = 8329590226 (mod 9663676416), clock 30, endpoint 111312155 + 129140163 z. -/
def route886 : Chain :=
  ⟨⟨8329590226, 9663676416⟩, 30, [], 30⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8329590226 9663676416 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 7230676 (mod 8388608): B = 8329738834 (mod 9663676416), clock 30, endpoint 1001827262 + 1162261467 z. -/
def route887 : Chain :=
  ⟨⟨8329738834, 9663676416⟩, 30, [], 30⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8329738834 9663676416 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 7231000 (mod 8388608): B = 8330112082 (mod 9663676416), clock 30, endpoint 3005616458 + 3486784401 z. -/
def route888 : Chain :=
  ⟨⟨8330112082, 9663676416⟩, 30, [], 30⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8330112082 9663676416 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 7231507 (mod 8388608): B = 8330696146 (mod 9663676416), clock 30, endpoint 9017481593 + 10460353203 z. -/
def route889 : Chain :=
  ⟨⟨8330696146, 9663676416⟩, 30, [], 30⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8330696146 9663676416 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 7232238 (mod 8388608): B = 8331538258 (mod 9663676416), clock 30, endpoint 3006131042 + 3486784401 z. -/
def route890 : Chain :=
  ⟨⟨8331538258, 9663676416⟩, 30, [], 30⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8331538258 9663676416 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 7232895 (mod 8388608): B = 8332295122 (mod 9663676416), clock 30, endpoint 37116101 + 43046721 z. -/
def route891 : Chain :=
  ⟨⟨8332295122, 9663676416⟩, 30, [], 30⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8332295122 9663676416 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 7233162 (mod 8388608): B = 8332602706 (mod 9663676416), clock 30, endpoint 111352412 + 129140163 z. -/
def route892 : Chain :=
  ⟨⟨8332602706, 9663676416⟩, 30, [], 30⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8332602706 9663676416 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 7233181 (mod 8388608): B = 8332624594 (mod 9663676416), clock 30, endpoint 334058114 + 387420489 z. -/
def route893 : Chain :=
  ⟨⟨8332624594, 9663676416⟩, 30, [], 30⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8332624594 9663676416 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 7233395 (mod 8388608): B = 8332871122 (mod 9663676416), clock 30, endpoint 334067996 + 387420489 z. -/
def route894 : Chain :=
  ⟨⟨8332871122, 9663676416⟩, 30, [], 30⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8332871122 9663676416 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 7233976 (mod 8388608): B = 8333540434 (mod 9663676416), clock 30, endpoint 3006853454 + 3486784401 z. -/
def route895 : Chain :=
  ⟨⟨8333540434, 9663676416⟩, 30, [], 30⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8333540434 9663676416 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 7234043 (mod 8388608): B = 8333617618 (mod 9663676416), clock 30, endpoint 111365975 + 129140163 z. -/
def route896 : Chain :=
  ⟨⟨8333617618, 9663676416⟩, 30, [], 30⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8333617618 9663676416 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 7234627 (mod 8388608): B = 8334290386 (mod 9663676416), clock 30, endpoint 3007124048 + 3486784401 z. -/
def route897 : Chain :=
  ⟨⟨8334290386, 9663676416⟩, 30, [], 30⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8334290386 9663676416 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 7234727 (mod 8388608): B = 8334405586 (mod 9663676416), clock 30, endpoint 1002388538 + 1162261467 z. -/
def route898 : Chain :=
  ⟨⟨8334405586, 9663676416⟩, 30, [], 30⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8334405586 9663676416 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 7234839 (mod 8388608): B = 8334534610 (mod 9663676416), clock 30, endpoint 334134686 + 387420489 z. -/
def route899 : Chain :=
  ⟨⟨8334534610, 9663676416⟩, 30, [], 30⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8334534610 9663676416 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 7234923 (mod 8388608): B = 8334631378 (mod 9663676416), clock 30, endpoint 334138565 + 387420489 z. -/
def route900 : Chain :=
  ⟨⟨8334631378, 9663676416⟩, 30, [], 30⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8334631378 9663676416 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 7235064 (mod 8388608): B = 8334793810 (mod 9663676416), clock 30, endpoint 1002435230 + 1162261467 z. -/
def route901 : Chain :=
  ⟨⟨8334793810, 9663676416⟩, 30, [], 30⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8334793810 9663676416 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 7235151 (mod 8388608): B = 8334894034 (mod 9663676416), clock 30, endpoint 334149095 + 387420489 z. -/
def route902 : Chain :=
  ⟨⟨8334894034, 9663676416⟩, 30, [], 30⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8334894034 9663676416 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 7235214 (mod 8388608): B = 8334966610 (mod 9663676416), clock 30, endpoint 111384002 + 129140163 z. -/
def route903 : Chain :=
  ⟨⟨8334966610, 9663676416⟩, 30, [], 30⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8334966610 9663676416 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 7235311 (mod 8388608): B = 8335078354 (mod 9663676416), clock 30, endpoint 3007408358 + 3486784401 z. -/
def route904 : Chain :=
  ⟨⟨8335078354, 9663676416⟩, 30, [], 30⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8335078354 9663676416 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 7235330 (mod 8388608): B = 8335100242 (mod 9663676416), clock 30, endpoint 1002472085 + 1162261467 z. -/
def route905 : Chain :=
  ⟨⟨8335100242, 9663676416⟩, 30, [], 30⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8335100242 9663676416 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 7235607 (mod 8388608): B = 8335419346 (mod 9663676416), clock 30, endpoint 334170155 + 387420489 z. -/
def route906 : Chain :=
  ⟨⟨8335419346, 9663676416⟩, 30, [], 30⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8335419346 9663676416 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 7235672 (mod 8388608): B = 8335494226 (mod 9663676416), clock 30, endpoint 1002519470 + 1162261467 z. -/
def route907 : Chain :=
  ⟨⟨8335494226, 9663676416⟩, 30, [], 30⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8335494226 9663676416 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 7235798 (mod 8388608): B = 8335639378 (mod 9663676416), clock 30, endpoint 1002536927 + 1162261467 z. -/
def route908 : Chain :=
  ⟨⟨8335639378, 9663676416⟩, 30, [], 30⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8335639378 9663676416 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 7235857 (mod 8388608): B = 8335707346 (mod 9663676416), clock 30, endpoint 1002545102 + 1162261467 z. -/
def route909 : Chain :=
  ⟨⟨8335707346, 9663676416⟩, 30, [], 30⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8335707346 9663676416 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 7235896 (mod 8388608): B = 8335752274 (mod 9663676416), clock 30, endpoint 3007651520 + 3486784401 z. -/
def route910 : Chain :=
  ⟨⟨8335752274, 9663676416⟩, 30, [], 30⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8335752274 9663676416 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 7235911 (mod 8388608): B = 8335769554 (mod 9663676416), clock 30, endpoint 334184195 + 387420489 z. -/
def route911 : Chain :=
  ⟨⟨8335769554, 9663676416⟩, 30, [], 30⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8335769554 9663676416 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 7236352 (mod 8388608): B = 8336277586 (mod 9663676416), clock 30, endpoint 334204562 + 387420489 z. -/
def route912 : Chain :=
  ⟨⟨8336277586, 9663676416⟩, 30, [], 30⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8336277586 9663676416 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 7236504 (mod 8388608): B = 8336452690 (mod 9663676416), clock 30, endpoint 334211582 + 387420489 z. -/
def route913 : Chain :=
  ⟨⟨8336452690, 9663676416⟩, 30, [], 30⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8336452690 9663676416 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 7237074 (mod 8388608): B = 8337109330 (mod 9663676416), clock 30, endpoint 334237907 + 387420489 z. -/
def route914 : Chain :=
  ⟨⟨8337109330, 9663676416⟩, 30, [], 30⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8337109330 9663676416 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 7238302 (mod 8388608): B = 8338523986 (mod 9663676416), clock 30, endpoint 9025954760 + 10460353203 z. -/
def route915 : Chain :=
  ⟨⟨8338523986, 9663676416⟩, 30, [], 30⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8338523986 9663676416 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 7239089 (mod 8388608): B = 8339430610 (mod 9663676416), clock 30, endpoint 1002992903 + 1162261467 z. -/
def route916 : Chain :=
  ⟨⟨8339430610, 9663676416⟩, 30, [], 30⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8339430610 9663676416 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 7239219 (mod 8388608): B = 8339580370 (mod 9663676416), clock 30, endpoint 1003010915 + 1162261467 z. -/
def route917 : Chain :=
  ⟨⟨8339580370, 9663676416⟩, 30, [], 30⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8339580370 9663676416 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 7239701 (mod 8388608): B = 8340135634 (mod 9663676416), clock 30, endpoint 334359233 + 387420489 z. -/
def route918 : Chain :=
  ⟨⟨8340135634, 9663676416⟩, 30, [], 30⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8340135634 9663676416 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 7239734 (mod 8388608): B = 8340173650 (mod 9663676416), clock 30, endpoint 334360757 + 387420489 z. -/
def route919 : Chain :=
  ⟨⟨8340173650, 9663676416⟩, 30, [], 30⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8340173650 9663676416 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 7239767 (mod 8388608): B = 8340211666 (mod 9663676416), clock 30, endpoint 111454094 + 129140163 z. -/
def route920 : Chain :=
  ⟨⟨8340211666, 9663676416⟩, 30, [], 30⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8340211666 9663676416 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 7240297 (mod 8388608): B = 8340822226 (mod 9663676416), clock 30, endpoint 3009480824 + 3486784401 z. -/
def route921 : Chain :=
  ⟨⟨8340822226, 9663676416⟩, 30, [], 30⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8340822226 9663676416 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 7240983 (mod 8388608): B = 8341612498 (mod 9663676416), clock 30, endpoint 111472814 + 129140163 z. -/
def route922 : Chain :=
  ⟨⟨8341612498, 9663676416⟩, 30, [], 30⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8341612498 9663676416 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 7241135 (mod 8388608): B = 8341787602 (mod 9663676416), clock 30, endpoint 111475154 + 129140163 z. -/
def route923 : Chain :=
  ⟨⟨8341787602, 9663676416⟩, 30, [], 30⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8341787602 9663676416 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 7241543 (mod 8388608): B = 8342257618 (mod 9663676416), clock 30, endpoint 334444304 + 387420489 z. -/
def route924 : Chain :=
  ⟨⟨8342257618, 9663676416⟩, 30, [], 30⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8342257618 9663676416 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 7241618 (mod 8388608): B = 8342344018 (mod 9663676416), clock 30, endpoint 3010029905 + 3486784401 z. -/
def route925 : Chain :=
  ⟨⟨8342344018, 9663676416⟩, 30, [], 30⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8342344018 9663676416 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 7242242 (mod 8388608): B = 8343062866 (mod 9663676416), clock 30, endpoint 334476587 + 387420489 z. -/
def route926 : Chain :=
  ⟨⟨8343062866, 9663676416⟩, 30, [], 30⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8343062866 9663676416 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 7242287 (mod 8388608): B = 8343114706 (mod 9663676416), clock 30, endpoint 334478666 + 387420489 z. -/
def route927 : Chain :=
  ⟨⟨8343114706, 9663676416⟩, 30, [], 30⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8343114706 9663676416 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 7242387 (mod 8388608): B = 8343229906 (mod 9663676416), clock 30, endpoint 3010349549 + 3486784401 z. -/
def route928 : Chain :=
  ⟨⟨8343229906, 9663676416⟩, 30, [], 30⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8343229906 9663676416 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 7242584 (mod 8388608): B = 8343456850 (mod 9663676416), clock 30, endpoint 334492382 + 387420489 z. -/
def route929 : Chain :=
  ⟨⟨8343456850, 9663676416⟩, 30, [], 30⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8343456850 9663676416 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 7243134 (mod 8388608): B = 8344090450 (mod 9663676416), clock 30, endpoint 37168643 + 43046721 z. -/
def route930 : Chain :=
  ⟨⟨8344090450, 9663676416⟩, 30, [], 30⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8344090450 9663676416 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 7243187 (mod 8388608): B = 8344151506 (mod 9663676416), clock 30, endpoint 111506744 + 129140163 z. -/
def route931 : Chain :=
  ⟨⟨8344151506, 9663676416⟩, 30, [], 30⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8344151506 9663676416 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 7243379 (mod 8388608): B = 8344372690 (mod 9663676416), clock 30, endpoint 1003587293 + 1162261467 z. -/
def route932 : Chain :=
  ⟨⟨8344372690, 9663676416⟩, 30, [], 30⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8344372690 9663676416 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 7243922 (mod 8388608): B = 8344998226 (mod 9663676416), clock 30, endpoint 334554176 + 387420489 z. -/
def route933 : Chain :=
  ⟨⟨8344998226, 9663676416⟩, 30, [], 30⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8344998226 9663676416 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 7244295 (mod 8388608): B = 8345427922 (mod 9663676416), clock 30, endpoint 3011142620 + 3486784401 z. -/
def route934 : Chain :=
  ⟨⟨8345427922, 9663676416⟩, 30, [], 30⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8345427922 9663676416 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 7244530 (mod 8388608): B = 8345698642 (mod 9663676416), clock 30, endpoint 334582256 + 387420489 z. -/
def route935 : Chain :=
  ⟨⟨8345698642, 9663676416⟩, 30, [], 30⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8345698642 9663676416 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 7245834 (mod 8388608): B = 8347200850 (mod 9663676416), clock 30, endpoint 1003927439 + 1162261467 z. -/
def route936 : Chain :=
  ⟨⟨8347200850, 9663676416⟩, 30, [], 30⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8347200850 9663676416 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 7245916 (mod 8388608): B = 8347295314 (mod 9663676416), clock 30, endpoint 111548756 + 129140163 z. -/
def route937 : Chain :=
  ⟨⟨8347295314, 9663676416⟩, 30, [], 30⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8347295314 9663676416 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 7246062 (mod 8388608): B = 8347463506 (mod 9663676416), clock 30, endpoint 1003959029 + 1162261467 z. -/
def route938 : Chain :=
  ⟨⟨8347463506, 9663676416⟩, 30, [], 30⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8347463506 9663676416 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 7246144 (mod 8388608): B = 8347557970 (mod 9663676416), clock 30, endpoint 111552266 + 129140163 z. -/
def route939 : Chain :=
  ⟨⟨8347557970, 9663676416⟩, 30, [], 30⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8347557970 9663676416 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 7246530 (mod 8388608): B = 8348002642 (mod 9663676416), clock 30, endpoint 1004023871 + 1162261467 z. -/
def route940 : Chain :=
  ⟨⟨8348002642, 9663676416⟩, 30, [], 30⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8348002642 9663676416 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 7246799 (mod 8388608): B = 8348312530 (mod 9663676416), clock 30, endpoint 1004061143 + 1162261467 z. -/
def route941 : Chain :=
  ⟨⟨8348312530, 9663676416⟩, 30, [], 30⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8348312530 9663676416 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 7246826 (mod 8388608): B = 8348343634 (mod 9663676416), clock 30, endpoint 3012194648 + 3486784401 z. -/
def route942 : Chain :=
  ⟨⟨8348343634, 9663676416⟩, 30, [], 30⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8348343634 9663676416 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 7246964 (mod 8388608): B = 8348502610 (mod 9663676416), clock 30, endpoint 1004084003 + 1162261467 z. -/
def route943 : Chain :=
  ⟨⟨8348502610, 9663676416⟩, 30, [], 30⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8348502610 9663676416 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 7247170 (mod 8388608): B = 8348739922 (mod 9663676416), clock 30, endpoint 111568061 + 129140163 z. -/
def route944 : Chain :=
  ⟨⟨8348739922, 9663676416⟩, 30, [], 30⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8348739922 9663676416 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 7247320 (mod 8388608): B = 8348912722 (mod 9663676416), clock 30, endpoint 3012399983 + 3486784401 z. -/
def route945 : Chain :=
  ⟨⟨8348912722, 9663676416⟩, 30, [], 30⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8348912722 9663676416 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 7247358 (mod 8388608): B = 8348956498 (mod 9663676416), clock 30, endpoint 3012415778 + 3486784401 z. -/
def route946 : Chain :=
  ⟨⟨8348956498, 9663676416⟩, 30, [], 30⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8348956498 9663676416 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 7247795 (mod 8388608): B = 8349459922 (mod 9663676416), clock 30, endpoint 9037792262 + 10460353203 z. -/
def route947 : Chain :=
  ⟨⟨8349459922, 9663676416⟩, 30, [], 30⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8349459922 9663676416 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 7248143 (mod 8388608): B = 8349860818 (mod 9663676416), clock 30, endpoint 37194347 + 43046721 z. -/
def route948 : Chain :=
  ⟨⟨8349860818, 9663676416⟩, 30, [], 30⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8349860818 9663676416 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 7248386 (mod 8388608): B = 8350140754 (mod 9663676416), clock 30, endpoint 111586781 + 129140163 z. -/
def route949 : Chain :=
  ⟨⟨8350140754, 9663676416⟩, 30, [], 30⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8350140754 9663676416 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 7248847 (mod 8388608): B = 8350671826 (mod 9663676416), clock 30, endpoint 334781633 + 387420489 z. -/
def route950 : Chain :=
  ⟨⟨8350671826, 9663676416⟩, 30, [], 30⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8350671826 9663676416 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 7248880 (mod 8388608): B = 8350709842 (mod 9663676416), clock 30, endpoint 111594386 + 129140163 z. -/
def route951 : Chain :=
  ⟨⟨8350709842, 9663676416⟩, 30, [], 30⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8350709842 9663676416 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 7249222 (mod 8388608): B = 8351103826 (mod 9663676416), clock 30, endpoint 111599651 + 129140163 z. -/
def route952 : Chain :=
  ⟨⟨8351103826, 9663676416⟩, 30, [], 30⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8351103826 9663676416 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 7249678 (mod 8388608): B = 8351629138 (mod 9663676416), clock 30, endpoint 111606671 + 129140163 z. -/
def route953 : Chain :=
  ⟨⟨8351629138, 9663676416⟩, 30, [], 30⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8351629138 9663676416 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 7249815 (mod 8388608): B = 8351786962 (mod 9663676416), clock 30, endpoint 12400976 + 14348907 z. -/
def route954 : Chain :=
  ⟨⟨8351786962, 9663676416⟩, 30, [], 30⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8351786962 9663676416 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 7250603 (mod 8388608): B = 8352694738 (mod 9663676416), clock 30, endpoint 334862732 + 387420489 z. -/
def route955 : Chain :=
  ⟨⟨8352694738, 9663676416⟩, 30, [], 30⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8352694738 9663676416 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 7251086 (mod 8388608): B = 8353251154 (mod 9663676416), clock 30, endpoint 1004655116 + 1162261467 z. -/
def route956 : Chain :=
  ⟨⟨8353251154, 9663676416⟩, 30, [], 30⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8353251154 9663676416 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 7251357 (mod 8388608): B = 8353563346 (mod 9663676416), clock 30, endpoint 111632519 + 129140163 z. -/
def route957 : Chain :=
  ⟨⟨8353563346, 9663676416⟩, 30, [], 30⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8353563346 9663676416 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 7251390 (mod 8388608): B = 8353601362 (mod 9663676416), clock 30, endpoint 1004697236 + 1162261467 z. -/
def route958 : Chain :=
  ⟨⟨8353601362, 9663676416⟩, 30, [], 30⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8353601362 9663676416 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 7251546 (mod 8388608): B = 8353781074 (mod 9663676416), clock 30, endpoint 3014156549 + 3486784401 z. -/
def route959 : Chain :=
  ⟨⟨8353781074, 9663676416⟩, 30, [], 30⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8353781074 9663676416 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 7251674 (mod 8388608): B = 8353928530 (mod 9663676416), clock 30, endpoint 9042629258 + 10460353203 z. -/
def route960 : Chain :=
  ⟨⟨8353928530, 9663676416⟩, 30, [], 30⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8353928530 9663676416 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 7252382 (mod 8388608): B = 8354744146 (mod 9663676416), clock 30, endpoint 3014504039 + 3486784401 z. -/
def route961 : Chain :=
  ⟨⟨8354744146, 9663676416⟩, 30, [], 30⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8354744146 9663676416 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 7252625 (mod 8388608): B = 8355024082 (mod 9663676416), clock 30, endpoint 111652040 + 129140163 z. -/
def route962 : Chain :=
  ⟨⟨8355024082, 9663676416⟩, 30, [], 30⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8355024082 9663676416 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 7253906 (mod 8388608): B = 8356499794 (mod 9663676416), clock 30, endpoint 9045412499 + 10460353203 z. -/
def route963 : Chain :=
  ⟨⟨8356499794, 9663676416⟩, 30, [], 30⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8356499794 9663676416 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 7253965 (mod 8388608): B = 8356567762 (mod 9663676416), clock 30, endpoint 111672668 + 129140163 z. -/
def route964 : Chain :=
  ⟨⟨8356567762, 9663676416⟩, 30, [], 30⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8356567762 9663676416 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 7254008 (mod 8388608): B = 8356617298 (mod 9663676416), clock 30, endpoint 335019989 + 387420489 z. -/
def route965 : Chain :=
  ⟨⟨8356617298, 9663676416⟩, 30, [], 30⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8356617298 9663676416 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 7254076 (mod 8388608): B = 8356695634 (mod 9663676416), clock 30, endpoint 335023130 + 387420489 z. -/
def route966 : Chain :=
  ⟨⟨8356695634, 9663676416⟩, 30, [], 30⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8356695634 9663676416 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 7254654 (mod 8388608): B = 8357361490 (mod 9663676416), clock 30, endpoint 335049824 + 387420489 z. -/
def route967 : Chain :=
  ⟨⟨8357361490, 9663676416⟩, 30, [], 30⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8357361490 9663676416 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 7254677 (mod 8388608): B = 8357387986 (mod 9663676416), clock 30, endpoint 111683630 + 129140163 z. -/
def route968 : Chain :=
  ⟨⟨8357387986, 9663676416⟩, 30, [], 30⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8357387986 9663676416 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 7255110 (mod 8388608): B = 8357886802 (mod 9663676416), clock 30, endpoint 335070884 + 387420489 z. -/
def route969 : Chain :=
  ⟨⟨8357886802, 9663676416⟩, 30, [], 30⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8357886802 9663676416 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 7255566 (mod 8388608): B = 8358412114 (mod 9663676416), clock 30, endpoint 335091944 + 387420489 z. -/
def route970 : Chain :=
  ⟨⟨8358412114, 9663676416⟩, 30, [], 30⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8358412114 9663676416 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 7256177 (mod 8388608): B = 8359115986 (mod 9663676416), clock 30, endpoint 3016081457 + 3486784401 z. -/
def route971 : Chain :=
  ⟨⟨8359115986, 9663676416⟩, 30, [], 30⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8359115986 9663676416 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 7256277 (mod 8388608): B = 8359231186 (mod 9663676416), clock 30, endpoint 1005374342 + 1162261467 z. -/
def route972 : Chain :=
  ⟨⟨8359231186, 9663676416⟩, 30, [], 30⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8359231186 9663676416 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 7256341 (mod 8388608): B = 8359304914 (mod 9663676416), clock 30, endpoint 335127737 + 387420489 z. -/
def route973 : Chain :=
  ⟨⟨8359304914, 9663676416⟩, 30, [], 30⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8359304914 9663676416 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 7256519 (mod 8388608): B = 8359509970 (mod 9663676416), clock 30, endpoint 3016223612 + 3486784401 z. -/
def route974 : Chain :=
  ⟨⟨8359509970, 9663676416⟩, 30, [], 30⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8359509970 9663676416 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 7256561 (mod 8388608): B = 8359558354 (mod 9663676416), clock 30, endpoint 1005413690 + 1162261467 z. -/
def route975 : Chain :=
  ⟨⟨8359558354, 9663676416⟩, 30, [], 30⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8359558354 9663676416 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 7256630 (mod 8388608): B = 8359637842 (mod 9663676416), clock 30, endpoint 335141084 + 387420489 z. -/
def route976 : Chain :=
  ⟨⟨8359637842, 9663676416⟩, 30, [], 30⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8359637842 9663676416 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 7256934 (mod 8388608): B = 8359988050 (mod 9663676416), clock 30, endpoint 335155124 + 387420489 z. -/
def route977 : Chain :=
  ⟨⟨8359988050, 9663676416⟩, 30, [], 30⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8359988050 9663676416 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 7256967 (mod 8388608): B = 8360026066 (mod 9663676416), clock 30, endpoint 111718883 + 129140163 z. -/
def route978 : Chain :=
  ⟨⟨8360026066, 9663676416⟩, 30, [], 30⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8360026066 9663676416 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 7257048 (mod 8388608): B = 8360119378 (mod 9663676416), clock 30, endpoint 335160389 + 387420489 z. -/
def route979 : Chain :=
  ⟨⟨8360119378, 9663676416⟩, 30, [], 30⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8360119378 9663676416 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 7257171 (mod 8388608): B = 8360261074 (mod 9663676416), clock 30, endpoint 111722024 + 129140163 z. -/
def route980 : Chain :=
  ⟨⟨8360261074, 9663676416⟩, 30, [], 30⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8360261074 9663676416 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 7257413 (mod 8388608): B = 8360539858 (mod 9663676416), clock 30, endpoint 111725750 + 129140163 z. -/
def route981 : Chain :=
  ⟨⟨8360539858, 9663676416⟩, 30, [], 30⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8360539858 9663676416 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 7257535 (mod 8388608): B = 8360680402 (mod 9663676416), clock 30, endpoint 3016645922 + 3486784401 z. -/
def route982 : Chain :=
  ⟨⟨8360680402, 9663676416⟩, 30, [], 30⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8360680402 9663676416 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 7257630 (mod 8388608): B = 8360789842 (mod 9663676416), clock 30, endpoint 1005561803 + 1162261467 z. -/
def route983 : Chain :=
  ⟨⟨8360789842, 9663676416⟩, 30, [], 30⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8360789842 9663676416 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 7257664 (mod 8388608): B = 8360829010 (mod 9663676416), clock 30, endpoint 335188838 + 387420489 z. -/
def route984 : Chain :=
  ⟨⟨8360829010, 9663676416⟩, 30, [], 30⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8360829010 9663676416 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 7257841 (mod 8388608): B = 8361032914 (mod 9663676416), clock 30, endpoint 111732338 + 129140163 z. -/
def route985 : Chain :=
  ⟨⟨8361032914, 9663676416⟩, 30, [], 30⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8361032914 9663676416 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 7257886 (mod 8388608): B = 8361084754 (mod 9663676416), clock 30, endpoint 1005597272 + 1162261467 z. -/
def route986 : Chain :=
  ⟨⟨8361084754, 9663676416⟩, 30, [], 30⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8361084754 9663676416 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 7258500 (mod 8388608): B = 8361792082 (mod 9663676416), clock 30, endpoint 335227448 + 387420489 z. -/
def route987 : Chain :=
  ⟨⟨8361792082, 9663676416⟩, 30, [], 30⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8361792082 9663676416 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 7258522 (mod 8388608): B = 8361817426 (mod 9663676416), clock 30, endpoint 1005685391 + 1162261467 z. -/
def route988 : Chain :=
  ⟨⟨8361817426, 9663676416⟩, 30, [], 30⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8361817426 9663676416 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 7258574 (mod 8388608): B = 8361877330 (mod 9663676416), clock 30, endpoint 3017077787 + 3486784401 z. -/
def route989 : Chain :=
  ⟨⟨8361877330, 9663676416⟩, 30, [], 30⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8361877330 9663676416 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 7258880 (mod 8388608): B = 8362229842 (mod 9663676416), clock 30, endpoint 335244998 + 387420489 z. -/
def route990 : Chain :=
  ⟨⟨8362229842, 9663676416⟩, 30, [], 30⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8362229842 9663676416 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 7258918 (mod 8388608): B = 8362273618 (mod 9663676416), clock 30, endpoint 335246753 + 387420489 z. -/
def route991 : Chain :=
  ⟨⟨8362273618, 9663676416⟩, 30, [], 30⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8362273618 9663676416 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 7259678 (mod 8388608): B = 8363149138 (mod 9663676416), clock 30, endpoint 335281853 + 387420489 z. -/
def route992 : Chain :=
  ⟨⟨8363149138, 9663676416⟩, 30, [], 30⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8363149138 9663676416 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 7259792 (mod 8388608): B = 8363280466 (mod 9663676416), clock 30, endpoint 335287118 + 387420489 z. -/
def route993 : Chain :=
  ⟨⟨8363280466, 9663676416⟩, 30, [], 30⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8363280466 9663676416 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 7260127 (mod 8388608): B = 8363666386 (mod 9663676416), clock 30, endpoint 3017723303 + 3486784401 z. -/
def route994 : Chain :=
  ⟨⟨8363666386, 9663676416⟩, 30, [], 30⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8363666386 9663676416 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 7260389 (mod 8388608): B = 8363968210 (mod 9663676416), clock 30, endpoint 1005944069 + 1162261467 z. -/
def route995 : Chain :=
  ⟨⟨8363968210, 9663676416⟩, 30, [], 30⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8363968210 9663676416 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 7260958 (mod 8388608): B = 8364623698 (mod 9663676416), clock 30, endpoint 3018068714 + 3486784401 z. -/
def route996 : Chain :=
  ⟨⟨8364623698, 9663676416⟩, 30, [], 30⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8364623698 9663676416 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 7261186 (mod 8388608): B = 8364886354 (mod 9663676416), clock 30, endpoint 3018163484 + 3486784401 z. -/
def route997 : Chain :=
  ⟨⟨8364886354, 9663676416⟩, 30, [], 30⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8364886354 9663676416 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 7261335 (mod 8388608): B = 8365058002 (mod 9663676416), clock 30, endpoint 335358380 + 387420489 z. -/
def route998 : Chain :=
  ⟨⟨8365058002, 9663676416⟩, 30, [], 30⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8365058002 9663676416 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 7261509 (mod 8388608): B = 8365258450 (mod 9663676416), clock 30, endpoint 37262936 + 43046721 z. -/
def route999 : Chain :=
  ⟨⟨8365258450, 9663676416⟩, 30, [], 30⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8365258450 9663676416 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 7261529 (mod 8388608): B = 8365281490 (mod 9663676416), clock 30, endpoint 1006102019 + 1162261467 z. -/
def route1000 : Chain :=
  ⟨⟨8365281490, 9663676416⟩, 30, [], 30⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8365281490 9663676416 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 7262264 (mod 8388608): B = 8366128210 (mod 9663676416), clock 30, endpoint 1006203854 + 1162261467 z. -/
def route1001 : Chain :=
  ⟨⟨8366128210, 9663676416⟩, 30, [], 30⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8366128210 9663676416 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 7262888 (mod 8388608): B = 8366847058 (mod 9663676416), clock 30, endpoint 111810035 + 129140163 z. -/
def route1002 : Chain :=
  ⟨⟨8366847058, 9663676416⟩, 30, [], 30⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8366847058 9663676416 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 7263014 (mod 8388608): B = 8366992210 (mod 9663676416), clock 30, endpoint 335435924 + 387420489 z. -/
def route1003 : Chain :=
  ⟨⟨8366992210, 9663676416⟩, 30, [], 30⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8366992210 9663676416 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 7263190 (mod 8388608): B = 8367194962 (mod 9663676416), clock 30, endpoint 3018996461 + 3486784401 z. -/
def route1004 : Chain :=
  ⟨⟨8367194962, 9663676416⟩, 30, [], 30⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8367194962 9663676416 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 7263425 (mod 8388608): B = 8367465682 (mod 9663676416), clock 30, endpoint 335454905 + 387420489 z. -/
def route1005 : Chain :=
  ⟨⟨8367465682, 9663676416⟩, 30, [], 30⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8367465682 9663676416 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 7263470 (mod 8388608): B = 8367517522 (mod 9663676416), clock 30, endpoint 335456984 + 387420489 z. -/
def route1006 : Chain :=
  ⟨⟨8367517522, 9663676416⟩, 30, [], 30⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8367517522 9663676416 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 7264206 (mod 8388608): B = 8368365394 (mod 9663676416), clock 30, endpoint 3019418768 + 3486784401 z. -/
def route1007 : Chain :=
  ⟨⟨8368365394, 9663676416⟩, 30, [], 30⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8368365394 9663676416 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 7264554 (mod 8388608): B = 8368766290 (mod 9663676416), clock 30, endpoint 3019563416 + 3486784401 z. -/
def route1008 : Chain :=
  ⟨⟨8368766290, 9663676416⟩, 30, [], 30⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8368766290 9663676416 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 7265187 (mod 8388608): B = 8369495506 (mod 9663676416), clock 30, endpoint 335536283 + 387420489 z. -/
def route1009 : Chain :=
  ⟨⟨8369495506, 9663676416⟩, 30, [], 30⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8369495506 9663676416 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 7265522 (mod 8388608): B = 8369881426 (mod 9663676416), clock 30, endpoint 335551754 + 387420489 z. -/
def route1010 : Chain :=
  ⟨⟨8369881426, 9663676416⟩, 30, [], 30⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8369881426 9663676416 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 7265935 (mod 8388608): B = 8370357202 (mod 9663676416), clock 30, endpoint 111856943 + 129140163 z. -/
def route1011 : Chain :=
  ⟨⟨8370357202, 9663676416⟩, 30, [], 30⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8370357202 9663676416 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 7266815 (mod 8388608): B = 8371370962 (mod 9663676416), clock 30, endpoint 335611469 + 387420489 z. -/
def route1012 : Chain :=
  ⟨⟨8371370962, 9663676416⟩, 30, [], 30⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8371370962 9663676416 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 7266847 (mod 8388608): B = 8371407826 (mod 9663676416), clock 30, endpoint 111870983 + 129140163 z. -/
def route1013 : Chain :=
  ⟨⟨8371407826, 9663676416⟩, 30, [], 30⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8371407826 9663676416 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 7266994 (mod 8388608): B = 8371577170 (mod 9663676416), clock 30, endpoint 1006859207 + 1162261467 z. -/
def route1014 : Chain :=
  ⟨⟨8371577170, 9663676416⟩, 30, [], 30⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8371577170 9663676416 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 7267187 (mod 8388608): B = 8371799506 (mod 9663676416), clock 30, endpoint 335628650 + 387420489 z. -/
def route1015 : Chain :=
  ⟨⟨8371799506, 9663676416⟩, 30, [], 30⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8371799506 9663676416 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 7267678 (mod 8388608): B = 8372365138 (mod 9663676416), clock 30, endpoint 1006953977 + 1162261467 z. -/
def route1016 : Chain :=
  ⟨⟨8372365138, 9663676416⟩, 30, [], 30⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8372365138 9663676416 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 7267823 (mod 8388608): B = 8372532178 (mod 9663676416), clock 30, endpoint 335658026 + 387420489 z. -/
def route1017 : Chain :=
  ⟨⟨8372532178, 9663676416⟩, 30, [], 30⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8372532178 9663676416 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 7267949 (mod 8388608): B = 8372677330 (mod 9663676416), clock 30, endpoint 37295984 + 43046721 z. -/
def route1018 : Chain :=
  ⟨⟨8372677330, 9663676416⟩, 30, [], 30⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8372677330 9663676416 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 7268183 (mod 8388608): B = 8372946898 (mod 9663676416), clock 30, endpoint 335674649 + 387420489 z. -/
def route1019 : Chain :=
  ⟨⟨8372946898, 9663676416⟩, 30, [], 30⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8372946898 9663676416 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 7268662 (mod 8388608): B = 8373498706 (mod 9663676416), clock 30, endpoint 335696771 + 387420489 z. -/
def route1020 : Chain :=
  ⟨⟨8373498706, 9663676416⟩, 30, [], 30⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8373498706 9663676416 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 7268950 (mod 8388608): B = 8373830482 (mod 9663676416), clock 30, endpoint 1007130215 + 1162261467 z. -/
def route1021 : Chain :=
  ⟨⟨8373830482, 9663676416⟩, 30, [], 30⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8373830482 9663676416 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 7269112 (mod 8388608): B = 8374017106 (mod 9663676416), clock 30, endpoint 1007152661 + 1162261467 z. -/
def route1022 : Chain :=
  ⟨⟨8374017106, 9663676416⟩, 30, [], 30⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8374017106 9663676416 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 7269966 (mod 8388608): B = 8375000914 (mod 9663676416), clock 30, endpoint 9065438858 + 10460353203 z. -/
def route1023 : Chain :=
  ⟨⟨8375000914, 9663676416⟩, 30, [], 30⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8375000914 9663676416 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 7270323 (mod 8388608): B = 8375412178 (mod 9663676416), clock 30, endpoint 1007320448 + 1162261467 z. -/
def route1024 : Chain :=
  ⟨⟨8375412178, 9663676416⟩, 30, [], 30⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8375412178 9663676416 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 7270405 (mod 8388608): B = 8375506642 (mod 9663676416), clock 30, endpoint 111925757 + 129140163 z. -/
def route1025 : Chain :=
  ⟨⟨8375506642, 9663676416⟩, 30, [], 30⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8375506642 9663676416 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 7270509 (mod 8388608): B = 8375626450 (mod 9663676416), clock 30, endpoint 111927359 + 129140163 z. -/
def route1026 : Chain :=
  ⟨⟨8375626450, 9663676416⟩, 30, [], 30⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8375626450 9663676416 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 7271179 (mod 8388608): B = 8376398290 (mod 9663676416), clock 30, endpoint 111937673 + 129140163 z. -/
def route1027 : Chain :=
  ⟨⟨8376398290, 9663676416⟩, 30, [], 30⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8376398290 9663676416 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 7271365 (mod 8388608): B = 8376612562 (mod 9663676416), clock 30, endpoint 335821607 + 387420489 z. -/
def route1028 : Chain :=
  ⟨⟨8376612562, 9663676416⟩, 30, [], 30⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8376612562 9663676416 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 7272056 (mod 8388608): B = 8377408594 (mod 9663676416), clock 30, endpoint 9068045033 + 10460353203 z. -/
def route1029 : Chain :=
  ⟨⟨8377408594, 9663676416⟩, 30, [], 30⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8377408594 9663676416 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 7272196 (mod 8388608): B = 8377569874 (mod 9663676416), clock 30, endpoint 335859986 + 387420489 z. -/
def route1030 : Chain :=
  ⟨⟨8377569874, 9663676416⟩, 30, [], 30⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8377569874 9663676416 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 7272229 (mod 8388608): B = 8377607890 (mod 9663676416), clock 30, endpoint 111953837 + 129140163 z. -/
def route1031 : Chain :=
  ⟨⟨8377607890, 9663676416⟩, 30, [], 30⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8377607890 9663676416 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 7272303 (mod 8388608): B = 8377693138 (mod 9663676416), clock 30, endpoint 3022784345 + 3486784401 z. -/
def route1032 : Chain :=
  ⟨⟨8377693138, 9663676416⟩, 30, [], 30⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8377693138 9663676416 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 7272583 (mod 8388608): B = 8378015698 (mod 9663676416), clock 30, endpoint 335877860 + 387420489 z. -/
def route1033 : Chain :=
  ⟨⟨8378015698, 9663676416⟩, 30, [], 30⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8378015698 9663676416 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 7273495 (mod 8388608): B = 8379066322 (mod 9663676416), clock 30, endpoint 335919980 + 387420489 z. -/
def route1034 : Chain :=
  ⟨⟨8379066322, 9663676416⟩, 30, [], 30⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8379066322 9663676416 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 7273528 (mod 8388608): B = 8379104338 (mod 9663676416), clock 30, endpoint 1007764508 + 1162261467 z. -/
def route1035 : Chain :=
  ⟨⟨8379104338, 9663676416⟩, 30, [], 30⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8379104338 9663676416 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 7273686 (mod 8388608): B = 8379286354 (mod 9663676416), clock 30, endpoint 335928800 + 387420489 z. -/
def route1036 : Chain :=
  ⟨⟨8379286354, 9663676416⟩, 30, [], 30⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8379286354 9663676416 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 7273915 (mod 8388608): B = 8379550162 (mod 9663676416), clock 30, endpoint 111979793 + 129140163 z. -/
def route1037 : Chain :=
  ⟨⟨8379550162, 9663676416⟩, 30, [], 30⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8379550162 9663676416 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 7274222 (mod 8388608): B = 8379903826 (mod 9663676416), clock 30, endpoint 1007860664 + 1162261467 z. -/
def route1038 : Chain :=
  ⟨⟨8379903826, 9663676416⟩, 30, [], 30⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8379903826 9663676416 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 7274235 (mod 8388608): B = 8379918802 (mod 9663676416), clock 30, endpoint 37328240 + 43046721 z. -/
def route1039 : Chain :=
  ⟨⟨8379918802, 9663676416⟩, 30, [], 30⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8379918802 9663676416 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 7274458 (mod 8388608): B = 8380175698 (mod 9663676416), clock 30, endpoint 9071040251 + 10460353203 z. -/
def route1040 : Chain :=
  ⟨⟨8380175698, 9663676416⟩, 30, [], 30⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8380175698 9663676416 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 7274560 (mod 8388608): B = 8380293202 (mod 9663676416), clock 30, endpoint 335969165 + 387420489 z. -/
def route1041 : Chain :=
  ⟨⟨8380293202, 9663676416⟩, 30, [], 30⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8380293202 9663676416 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 7274590 (mod 8388608): B = 8380327762 (mod 9663676416), clock 30, endpoint 335970551 + 387420489 z. -/
def route1042 : Chain :=
  ⟨⟨8380327762, 9663676416⟩, 30, [], 30⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8380327762 9663676416 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 7274927 (mod 8388608): B = 8380715986 (mod 9663676416), clock 30, endpoint 3023875028 + 3486784401 z. -/
def route1043 : Chain :=
  ⟨⟨8380715986, 9663676416⟩, 30, [], 30⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8380715986 9663676416 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 7274965 (mod 8388608): B = 8380759762 (mod 9663676416), clock 30, endpoint 111995957 + 129140163 z. -/
def route1044 : Chain :=
  ⟨⟨8380759762, 9663676416⟩, 30, [], 30⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8380759762 9663676416 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 7275038 (mod 8388608): B = 8380843858 (mod 9663676416), clock 30, endpoint 1007973722 + 1162261467 z. -/
def route1045 : Chain :=
  ⟨⟨8380843858, 9663676416⟩, 30, [], 30⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8380843858 9663676416 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 7275358 (mod 8388608): B = 8381212498 (mod 9663676416), clock 30, endpoint 336006020 + 387420489 z. -/
def route1046 : Chain :=
  ⟨⟨8381212498, 9663676416⟩, 30, [], 30⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8381212498 9663676416 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 7275589 (mod 8388608): B = 8381478610 (mod 9663676416), clock 30, endpoint 336016694 + 387420489 z. -/
def route1047 : Chain :=
  ⟨⟨8381478610, 9663676416⟩, 30, [], 30⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8381478610 9663676416 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 7275877 (mod 8388608): B = 8381810386 (mod 9663676416), clock 30, endpoint 112009997 + 129140163 z. -/
def route1048 : Chain :=
  ⟨⟨8381810386, 9663676416⟩, 30, [], 30⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8381810386 9663676416 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 7275939 (mod 8388608): B = 8381881810 (mod 9663676416), clock 30, endpoint 1008098561 + 1162261467 z. -/
def route1049 : Chain :=
  ⟨⟨8381881810, 9663676416⟩, 30, [], 30⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8381881810 9663676416 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 7276418 (mod 8388608): B = 8382433618 (mod 9663676416), clock 30, endpoint 1008164924 + 1162261467 z. -/
def route1050 : Chain :=
  ⟨⟨8382433618, 9663676416⟩, 30, [], 30⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8382433618 9663676416 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 7276623 (mod 8388608): B = 8382669778 (mod 9663676416), clock 30, endpoint 1008193331 + 1162261467 z. -/
def route1051 : Chain :=
  ⟨⟨8382669778, 9663676416⟩, 30, [], 30⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8382669778 9663676416 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 7276677 (mod 8388608): B = 8382731986 (mod 9663676416), clock 30, endpoint 1008200810 + 1162261467 z. -/
def route1052 : Chain :=
  ⟨⟨8382731986, 9663676416⟩, 30, [], 30⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8382731986 9663676416 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 7276749 (mod 8388608): B = 8382814930 (mod 9663676416), clock 30, endpoint 336070262 + 387420489 z. -/
def route1053 : Chain :=
  ⟨⟨8382814930, 9663676416⟩, 30, [], 30⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8382814930 9663676416 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 7277216 (mod 8388608): B = 8383352914 (mod 9663676416), clock 30, endpoint 1008275489 + 1162261467 z. -/
def route1054 : Chain :=
  ⟨⟨8383352914, 9663676416⟩, 30, [], 30⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8383352914 9663676416 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 7277359 (mod 8388608): B = 8383517650 (mod 9663676416), clock 30, endpoint 112032812 + 129140163 z. -/
def route1055 : Chain :=
  ⟨⟨8383517650, 9663676416⟩, 30, [], 30⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8383517650 9663676416 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 7277414 (mod 8388608): B = 8383581010 (mod 9663676416), clock 30, endpoint 1008302924 + 1162261467 z. -/
def route1056 : Chain :=
  ⟨⟨8383581010, 9663676416⟩, 30, [], 30⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8383581010 9663676416 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 7277754 (mod 8388608): B = 8383972690 (mod 9663676416), clock 30, endpoint 1008350030 + 1162261467 z. -/
def route1057 : Chain :=
  ⟨⟨8383972690, 9663676416⟩, 30, [], 30⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8383972690 9663676416 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 7278440 (mod 8388608): B = 8384762962 (mod 9663676416), clock 30, endpoint 1008445079 + 1162261467 z. -/
def route1058 : Chain :=
  ⟨⟨8384762962, 9663676416⟩, 30, [], 30⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8384762962 9663676416 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 7278514 (mod 8388608): B = 8384848210 (mod 9663676416), clock 30, endpoint 1008455330 + 1162261467 z. -/
def route1059 : Chain :=
  ⟨⟨8384848210, 9663676416⟩, 30, [], 30⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8384848210 9663676416 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 7278590 (mod 8388608): B = 8384935762 (mod 9663676416), clock 30, endpoint 1008465860 + 1162261467 z. -/
def route1060 : Chain :=
  ⟨⟨8384935762, 9663676416⟩, 30, [], 30⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8384935762 9663676416 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 7278840 (mod 8388608): B = 8385223762 (mod 9663676416), clock 30, endpoint 1008500498 + 1162261467 z. -/
def route1061 : Chain :=
  ⟨⟨8385223762, 9663676416⟩, 30, [], 30⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8385223762 9663676416 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 7279807 (mod 8388608): B = 8386337746 (mod 9663676416), clock 30, endpoint 37356833 + 43046721 z. -/
def route1062 : Chain :=
  ⟨⟨8386337746, 9663676416⟩, 30, [], 30⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8386337746 9663676416 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 7279986 (mod 8388608): B = 8386543954 (mod 9663676416), clock 30, endpoint 336219761 + 387420489 z. -/
def route1063 : Chain :=
  ⟨⟨8386543954, 9663676416⟩, 30, [], 30⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8386543954 9663676416 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 7280149 (mod 8388608): B = 8386731730 (mod 9663676416), clock 30, endpoint 37358588 + 43046721 z. -/
def route1064 : Chain :=
  ⟨⟨8386731730, 9663676416⟩, 30, [], 30⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8386731730 9663676416 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 7280690 (mod 8388608): B = 8387354962 (mod 9663676416), clock 30, endpoint 3026270459 + 3486784401 z. -/
def route1065 : Chain :=
  ⟨⟨8387354962, 9663676416⟩, 30, [], 30⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8387354962 9663676416 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 7281349 (mod 8388608): B = 8388114130 (mod 9663676416), clock 30, endpoint 112094237 + 129140163 z. -/
def route1066 : Chain :=
  ⟨⟨8388114130, 9663676416⟩, 30, [], 30⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8388114130 9663676416 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 7281403 (mod 8388608): B = 8388176338 (mod 9663676416), clock 30, endpoint 37365023 + 43046721 z. -/
def route1067 : Chain :=
  ⟨⟨8388176338, 9663676416⟩, 30, [], 30⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8388176338 9663676416 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 7281682 (mod 8388608): B = 8388497746 (mod 9663676416), clock 30, endpoint 3026682794 + 3486784401 z. -/
def route1068 : Chain :=
  ⟨⟨8388497746, 9663676416⟩, 30, [], 30⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8388497746 9663676416 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 7281713 (mod 8388608): B = 8388533458 (mod 9663676416), clock 30, endpoint 1008898559 + 1162261467 z. -/
def route1069 : Chain :=
  ⟨⟨8388533458, 9663676416⟩, 30, [], 30⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8388533458 9663676416 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 7281843 (mod 8388608): B = 8388683218 (mod 9663676416), clock 30, endpoint 1008916571 + 1162261467 z. -/
def route1070 : Chain :=
  ⟨⟨8388683218, 9663676416⟩, 30, [], 30⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8388683218 9663676416 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 7282335 (mod 8388608): B = 8389250002 (mod 9663676416), clock 30, endpoint 336328247 + 387420489 z. -/
def route1071 : Chain :=
  ⟨⟨8389250002, 9663676416⟩, 30, [], 30⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8389250002 9663676416 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 7282347 (mod 8388608): B = 8389263826 (mod 9663676416), clock 30, endpoint 1008986402 + 1162261467 z. -/
def route1072 : Chain :=
  ⟨⟨8389263826, 9663676416⟩, 30, [], 30⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8389263826 9663676416 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 7282712 (mod 8388608): B = 8389684306 (mod 9663676416), clock 30, endpoint 1009036973 + 1162261467 z. -/
def route1073 : Chain :=
  ⟨⟨8389684306, 9663676416⟩, 30, [], 30⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8389684306 9663676416 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 7282783 (mod 8388608): B = 8389766098 (mod 9663676416), clock 30, endpoint 1009046810 + 1162261467 z. -/
def route1074 : Chain :=
  ⟨⟨8389766098, 9663676416⟩, 30, [], 30⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8389766098 9663676416 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 7282815 (mod 8388608): B = 8389802962 (mod 9663676416), clock 30, endpoint 1009051244 + 1162261467 z. -/
def route1075 : Chain :=
  ⟨⟨8389802962, 9663676416⟩, 30, [], 30⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8389802962 9663676416 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 7282917 (mod 8388608): B = 8389920466 (mod 9663676416), clock 30, endpoint 1009065377 + 1162261467 z. -/
def route1076 : Chain :=
  ⟨⟨8389920466, 9663676416⟩, 30, [], 30⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8389920466 9663676416 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 7282943 (mod 8388608): B = 8389950418 (mod 9663676416), clock 30, endpoint 336356327 + 387420489 z. -/
def route1077 : Chain :=
  ⟨⟨8389950418, 9663676416⟩, 30, [], 30⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8389950418 9663676416 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 7283064 (mod 8388608): B = 8390089810 (mod 9663676416), clock 30, endpoint 336361916 + 387420489 z. -/
def route1078 : Chain :=
  ⟨⟨8390089810, 9663676416⟩, 30, [], 30⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8390089810 9663676416 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 7283510 (mod 8388608): B = 8390603602 (mod 9663676416), clock 30, endpoint 1009147538 + 1162261467 z. -/
def route1079 : Chain :=
  ⟨⟨8390603602, 9663676416⟩, 30, [], 30⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8390603602 9663676416 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 7283703 (mod 8388608): B = 8390825938 (mod 9663676416), clock 30, endpoint 336391427 + 387420489 z. -/
def route1080 : Chain :=
  ⟨⟨8390825938, 9663676416⟩, 30, [], 30⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8390825938 9663676416 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 7283930 (mod 8388608): B = 8391087442 (mod 9663676416), clock 30, endpoint 9082851563 + 10460353203 z. -/
def route1081 : Chain :=
  ⟨⟨8391087442, 9663676416⟩, 30, [], 30⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8391087442 9663676416 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 7283966 (mod 8388608): B = 8391128914 (mod 9663676416), clock 30, endpoint 1009210718 + 1162261467 z. -/
def route1082 : Chain :=
  ⟨⟨8391128914, 9663676416⟩, 30, [], 30⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8391128914 9663676416 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 7284199 (mod 8388608): B = 8391397330 (mod 9663676416), clock 30, endpoint 12459791 + 14348907 z. -/
def route1083 : Chain :=
  ⟨⟨8391397330, 9663676416⟩, 30, [], 30⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8391397330 9663676416 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 7284501 (mod 8388608): B = 8391745234 (mod 9663676416), clock 30, endpoint 336428282 + 387420489 z. -/
def route1084 : Chain :=
  ⟨⟨8391745234, 9663676416⟩, 30, [], 30⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8391745234 9663676416 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 7284654 (mod 8388608): B = 8391921490 (mod 9663676416), clock 30, endpoint 3027918125 + 3486784401 z. -/
def route1085 : Chain :=
  ⟨⟨8391921490, 9663676416⟩, 30, [], 30⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8391921490 9663676416 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 7285063 (mod 8388608): B = 8392392658 (mod 9663676416), clock 30, endpoint 1009362710 + 1162261467 z. -/
def route1086 : Chain :=
  ⟨⟨8392392658, 9663676416⟩, 30, [], 30⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8392392658 9663676416 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 7285143 (mod 8388608): B = 8392484818 (mod 9663676416), clock 30, endpoint 3028121381 + 3486784401 z. -/
def route1087 : Chain :=
  ⟨⟨8392484818, 9663676416⟩, 30, [], 30⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8392484818 9663676416 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 7285165 (mod 8388608): B = 8392510162 (mod 9663676416), clock 30, endpoint 37384328 + 43046721 z. -/
def route1088 : Chain :=
  ⟨⟨8392510162, 9663676416⟩, 30, [], 30⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8392510162 9663676416 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 7285182 (mod 8388608): B = 8392529746 (mod 9663676416), clock 30, endpoint 1009379198 + 1162261467 z. -/
def route1089 : Chain :=
  ⟨⟨8392529746, 9663676416⟩, 30, [], 30⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8392529746 9663676416 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 7285337 (mod 8388608): B = 8392708306 (mod 9663676416), clock 30, endpoint 336466892 + 387420489 z. -/
def route1090 : Chain :=
  ⟨⟨8392708306, 9663676416⟩, 30, [], 30⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8392708306 9663676416 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 7285515 (mod 8388608): B = 8392913362 (mod 9663676416), clock 30, endpoint 112158371 + 129140163 z. -/
def route1091 : Chain :=
  ⟨⟨8392913362, 9663676416⟩, 30, [], 30⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8392913362 9663676416 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 7285649 (mod 8388608): B = 8393067730 (mod 9663676416), clock 30, endpoint 37386812 + 43046721 z. -/
def route1092 : Chain :=
  ⟨⟨8393067730, 9663676416⟩, 30, [], 30⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8393067730 9663676416 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 7285999 (mod 8388608): B = 8393470930 (mod 9663676416), clock 30, endpoint 112165823 + 129140163 z. -/
def route1093 : Chain :=
  ⟨⟨8393470930, 9663676416⟩, 30, [], 30⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8393470930 9663676416 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 7286318 (mod 8388608): B = 8393838418 (mod 9663676416), clock 30, endpoint 336512198 + 387420489 z. -/
def route1094 : Chain :=
  ⟨⟨8393838418, 9663676416⟩, 30, [], 30⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8393838418 9663676416 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 7286533 (mod 8388608): B = 8394086098 (mod 9663676416), clock 30, endpoint 37391348 + 43046721 z. -/
def route1095 : Chain :=
  ⟨⟨8394086098, 9663676416⟩, 30, [], 30⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8394086098 9663676416 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 7286997 (mod 8388608): B = 8394620626 (mod 9663676416), clock 30, endpoint 112181186 + 129140163 z. -/
def route1096 : Chain :=
  ⟨⟨8394620626, 9663676416⟩, 30, [], 30⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8394620626 9663676416 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 7287011 (mod 8388608): B = 8394636754 (mod 9663676416), clock 30, endpoint 112181402 + 129140163 z. -/
def route1097 : Chain :=
  ⟨⟨8394636754, 9663676416⟩, 30, [], 30⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8394636754 9663676416 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 7287731 (mod 8388608): B = 8395466194 (mod 9663676416), clock 30, endpoint 336577457 + 387420489 z. -/
def route1098 : Chain :=
  ⟨⟨8395466194, 9663676416⟩, 30, [], 30⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8395466194 9663676416 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 7287793 (mod 8388608): B = 8395537618 (mod 9663676416), clock 30, endpoint 3029222873 + 3486784401 z. -/
def route1099 : Chain :=
  ⟨⟨8395537618, 9663676416⟩, 30, [], 30⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8395537618 9663676416 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 7288479 (mod 8388608): B = 8396327890 (mod 9663676416), clock 30, endpoint 112204001 + 129140163 z. -/
def route1100 : Chain :=
  ⟨⟨8396327890, 9663676416⟩, 30, [], 30⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8396327890 9663676416 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 7288681 (mod 8388608): B = 8396560594 (mod 9663676416), clock 30, endpoint 1009863992 + 1162261467 z. -/
def route1101 : Chain :=
  ⟨⟨8396560594, 9663676416⟩, 30, [], 30⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8396560594 9663676416 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 7288699 (mod 8388608): B = 8396581330 (mod 9663676416), clock 30, endpoint 37402463 + 43046721 z. -/
def route1102 : Chain :=
  ⟨⟨8396581330, 9663676416⟩, 30, [], 30⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8396581330 9663676416 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 7288745 (mod 8388608): B = 8396634322 (mod 9663676416), clock 30, endpoint 112208096 + 129140163 z. -/
def route1103 : Chain :=
  ⟨⟨8396634322, 9663676416⟩, 30, [], 30⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8396634322 9663676416 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 7288973 (mod 8388608): B = 8396896978 (mod 9663676416), clock 30, endpoint 112211606 + 129140163 z. -/
def route1104 : Chain :=
  ⟨⟨8396896978, 9663676416⟩, 30, [], 30⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8396896978 9663676416 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 7289087 (mod 8388608): B = 8397028306 (mod 9663676416), clock 30, endpoint 112213361 + 129140163 z. -/
def route1105 : Chain :=
  ⟨⟨8397028306, 9663676416⟩, 30, [], 30⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8397028306 9663676416 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 7289199 (mod 8388608): B = 8397157330 (mod 9663676416), clock 30, endpoint 3029807288 + 3486784401 z. -/
def route1106 : Chain :=
  ⟨⟨8397157330, 9663676416⟩, 30, [], 30⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8397157330 9663676416 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 7289315 (mod 8388608): B = 8397290962 (mod 9663676416), clock 30, endpoint 112216871 + 129140163 z. -/
def route1107 : Chain :=
  ⟨⟨8397290962, 9663676416⟩, 30, [], 30⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8397290962 9663676416 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 7289832 (mod 8388608): B = 8397886546 (mod 9663676416), clock 30, endpoint 37408277 + 43046721 z. -/
def route1108 : Chain :=
  ⟨⟨8397886546, 9663676416⟩, 30, [], 30⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8397886546 9663676416 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 7290164 (mod 8388608): B = 8398269010 (mod 9663676416), clock 30, endpoint 336689822 + 387420489 z. -/
def route1109 : Chain :=
  ⟨⟨8398269010, 9663676416⟩, 30, [], 30⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8398269010 9663676416 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 7290462 (mod 8388608): B = 8398612306 (mod 9663676416), clock 30, endpoint 1010110754 + 1162261467 z. -/
def route1110 : Chain :=
  ⟨⟨8398612306, 9663676416⟩, 30, [], 30⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8398612306 9663676416 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 7290506 (mod 8388608): B = 8398662994 (mod 9663676416), clock 30, endpoint 336705617 + 387420489 z. -/
def route1111 : Chain :=
  ⟨⟨8398662994, 9663676416⟩, 30, [], 30⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8398662994 9663676416 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 7290734 (mod 8388608): B = 8398925650 (mod 9663676416), clock 30, endpoint 336716147 + 387420489 z. -/
def route1112 : Chain :=
  ⟨⟨8398925650, 9663676416⟩, 30, [], 30⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8398925650 9663676416 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 7290795 (mod 8388608): B = 8398995922 (mod 9663676416), clock 30, endpoint 3030470678 + 3486784401 z. -/
def route1113 : Chain :=
  ⟨⟨8398995922, 9663676416⟩, 30, [], 30⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8398995922 9663676416 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 7291000 (mod 8388608): B = 8399232082 (mod 9663676416), clock 30, endpoint 336728432 + 387420489 z. -/
def route1114 : Chain :=
  ⟨⟨8399232082, 9663676416⟩, 30, [], 30⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8399232082 9663676416 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 7291103 (mod 8388608): B = 8399350738 (mod 9663676416), clock 30, endpoint 1010199566 + 1162261467 z. -/
def route1115 : Chain :=
  ⟨⟨8399350738, 9663676416⟩, 30, [], 30⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8399350738 9663676416 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 7291334 (mod 8388608): B = 8399616850 (mod 9663676416), clock 30, endpoint 336743858 + 387420489 z. -/
def route1116 : Chain :=
  ⟨⟨8399616850, 9663676416⟩, 30, [], 30⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8399616850 9663676416 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 7291367 (mod 8388608): B = 8399654866 (mod 9663676416), clock 30, endpoint 112248461 + 129140163 z. -/
def route1117 : Chain :=
  ⟨⟨8399654866, 9663676416⟩, 30, [], 30⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8399654866 9663676416 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 7291646 (mod 8388608): B = 8399976274 (mod 9663676416), clock 30, endpoint 336758267 + 387420489 z. -/
def route1118 : Chain :=
  ⟨⟨8399976274, 9663676416⟩, 30, [], 30⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8399976274 9663676416 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 7291825 (mod 8388608): B = 8400182482 (mod 9663676416), clock 30, endpoint 1010299601 + 1162261467 z. -/
def route1119 : Chain :=
  ⟨⟨8400182482, 9663676416⟩, 30, [], 30⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8400182482 9663676416 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 7292551 (mod 8388608): B = 8401018834 (mod 9663676416), clock 30, endpoint 3031200569 + 3486784401 z. -/
def route1120 : Chain :=
  ⟨⟨8401018834, 9663676416⟩, 30, [], 30⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8401018834 9663676416 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 7292847 (mod 8388608): B = 8401359826 (mod 9663676416), clock 30, endpoint 3031323608 + 3486784401 z. -/
def route1121 : Chain :=
  ⟨⟨8401359826, 9663676416⟩, 30, [], 30⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8401359826 9663676416 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 7293459 (mod 8388608): B = 8402064850 (mod 9663676416), clock 30, endpoint 1010525996 + 1162261467 z. -/
def route1122 : Chain :=
  ⟨⟨8402064850, 9663676416⟩, 30, [], 30⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8402064850 9663676416 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 7293523 (mod 8388608): B = 8402138578 (mod 9663676416), clock 30, endpoint 112281653 + 129140163 z. -/
def route1123 : Chain :=
  ⟨⟨8402138578, 9663676416⟩, 30, [], 30⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8402138578 9663676416 :=
  path (face J) hinv route1123 (by decide +kernel)

/-- n = 7293823 (mod 8388608): B = 8402484178 (mod 9663676416), clock 30, endpoint 1010576432 + 1162261467 z. -/
def route1124 : Chain :=
  ⟨⟨8402484178, 9663676416⟩, 30, [], 30⟩

theorem line1124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8402484178 9663676416 :=
  path (face J) hinv route1124 (by decide +kernel)

/-- n = 7294272 (mod 8388608): B = 8403001426 (mod 9663676416), clock 30, endpoint 1010638640 + 1162261467 z. -/
def route1125 : Chain :=
  ⟨⟨8403001426, 9663676416⟩, 30, [], 30⟩

theorem line1125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8403001426 9663676416 :=
  path (face J) hinv route1125 (by decide +kernel)

/-- n = 7294346 (mod 8388608): B = 8403086674 (mod 9663676416), clock 30, endpoint 1010648891 + 1162261467 z. -/
def route1126 : Chain :=
  ⟨⟨8403086674, 9663676416⟩, 30, [], 30⟩

theorem line1126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8403086674 9663676416 :=
  path (face J) hinv route1126 (by decide +kernel)

/-- n = 7294422 (mod 8388608): B = 8403174226 (mod 9663676416), clock 30, endpoint 1010659421 + 1162261467 z. -/
def route1127 : Chain :=
  ⟨⟨8403174226, 9663676416⟩, 30, [], 30⟩

theorem line1127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8403174226 9663676416 :=
  path (face J) hinv route1127 (by decide +kernel)

/-- n = 7294741 (mod 8388608): B = 8403541714 (mod 9663676416), clock 30, endpoint 37433468 + 43046721 z. -/
def route1128 : Chain :=
  ⟨⟨8403541714, 9663676416⟩, 30, [], 30⟩

theorem line1128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8403541714 9663676416 :=
  path (face J) hinv route1128 (by decide +kernel)

/-- n = 7294759 (mod 8388608): B = 8403562450 (mod 9663676416), clock 30, endpoint 9096355019 + 10460353203 z. -/
def route1129 : Chain :=
  ⟨⟨8403562450, 9663676416⟩, 30, [], 30⟩

theorem line1129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8403562450 9663676416 :=
  path (face J) hinv route1129 (by decide +kernel)

/-- n = 7294802 (mod 8388608): B = 8403611986 (mod 9663676416), clock 30, endpoint 1010712071 + 1162261467 z. -/
def route1130 : Chain :=
  ⟨⟨8403611986, 9663676416⟩, 30, [], 30⟩

theorem line1130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8403611986 9663676416 :=
  path (face J) hinv route1130 (by decide +kernel)

/-- n = 7295070 (mod 8388608): B = 8403920722 (mod 9663676416), clock 30, endpoint 1010749205 + 1162261467 z. -/
def route1131 : Chain :=
  ⟨⟨8403920722, 9663676416⟩, 30, [], 30⟩

theorem line1131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8403920722 9663676416 :=
  path (face J) hinv route1131 (by decide +kernel)

/-- n = 7295122 (mod 8388608): B = 8403980626 (mod 9663676416), clock 30, endpoint 112306268 + 129140163 z. -/
def route1132 : Chain :=
  ⟨⟨8403980626, 9663676416⟩, 30, [], 30⟩

theorem line1132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8403980626 9663676416 :=
  path (face J) hinv route1132 (by decide +kernel)

/-- n = 7296008 (mod 8388608): B = 8405001298 (mod 9663676416), clock 30, endpoint 1010879165 + 1162261467 z. -/
def route1133 : Chain :=
  ⟨⟨8405001298, 9663676416⟩, 30, [], 30⟩

theorem line1133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8405001298 9663676416 :=
  path (face J) hinv route1133 (by decide +kernel)

/-- n = 7296212 (mod 8388608): B = 8405236306 (mod 9663676416), clock 30, endpoint 3032722289 + 3486784401 z. -/
def route1134 : Chain :=
  ⟨⟨8405236306, 9663676416⟩, 30, [], 30⟩

theorem line1134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8405236306 9663676416 :=
  path (face J) hinv route1134 (by decide +kernel)

/-- n = 7296376 (mod 8388608): B = 8405425234 (mod 9663676416), clock 30, endpoint 112325573 + 129140163 z. -/
def route1135 : Chain :=
  ⟨⟨8405425234, 9663676416⟩, 30, [], 30⟩

theorem line1135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8405425234 9663676416 :=
  path (face J) hinv route1135 (by decide +kernel)

/-- n = 7297235 (mod 8388608): B = 8406414802 (mod 9663676416), clock 30, endpoint 37446266 + 43046721 z. -/
def route1136 : Chain :=
  ⟨⟨8406414802, 9663676416⟩, 30, [], 30⟩

theorem line1136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8406414802 9663676416 :=
  path (face J) hinv route1136 (by decide +kernel)

/-- n = 7297447 (mod 8388608): B = 8406659026 (mod 9663676416), clock 30, endpoint 1011078542 + 1162261467 z. -/
def route1137 : Chain :=
  ⟨⟨8406659026, 9663676416⟩, 30, [], 30⟩

theorem line1137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8406659026 9663676416 :=
  path (face J) hinv route1137 (by decide +kernel)

/-- n = 7297495 (mod 8388608): B = 8406714322 (mod 9663676416), clock 30, endpoint 1011085193 + 1162261467 z. -/
def route1138 : Chain :=
  ⟨⟨8406714322, 9663676416⟩, 30, [], 30⟩

theorem line1138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8406714322 9663676416 :=
  path (face J) hinv route1138 (by decide +kernel)

/-- n = 7297806 (mod 8388608): B = 8407072594 (mod 9663676416), clock 30, endpoint 1011128285 + 1162261467 z. -/
def route1139 : Chain :=
  ⟨⟨8407072594, 9663676416⟩, 30, [], 30⟩

theorem line1139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8407072594 9663676416 :=
  path (face J) hinv route1139 (by decide +kernel)

/-- n = 7298261 (mod 8388608): B = 8407596754 (mod 9663676416), clock 30, endpoint 37451531 + 43046721 z. -/
def route1140 : Chain :=
  ⟨⟨8407596754, 9663676416⟩, 30, [], 30⟩

theorem line1140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8407596754 9663676416 :=
  path (face J) hinv route1140 (by decide +kernel)

/-- n = 7298658 (mod 8388608): B = 8408054098 (mod 9663676416), clock 30, endpoint 1011246329 + 1162261467 z. -/
def route1141 : Chain :=
  ⟨⟨8408054098, 9663676416⟩, 30, [], 30⟩

theorem line1141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8408054098 9663676416 :=
  path (face J) hinv route1141 (by decide +kernel)

/-- n = 7298717 (mod 8388608): B = 8408122066 (mod 9663676416), clock 30, endpoint 37453871 + 43046721 z. -/
def route1142 : Chain :=
  ⟨⟨8408122066, 9663676416⟩, 30, [], 30⟩

theorem line1142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8408122066 9663676416 :=
  path (face J) hinv route1142 (by decide +kernel)

/-- n = 7298981 (mod 8388608): B = 8408426194 (mod 9663676416), clock 30, endpoint 3033873245 + 3486784401 z. -/
def route1143 : Chain :=
  ⟨⟨8408426194, 9663676416⟩, 30, [], 30⟩

theorem line1143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8408426194 9663676416 :=
  path (face J) hinv route1143 (by decide +kernel)

/-- n = 7299000 (mod 8388608): B = 8408448082 (mod 9663676416), clock 30, endpoint 1011293714 + 1162261467 z. -/
def route1144 : Chain :=
  ⟨⟨8408448082, 9663676416⟩, 30, [], 30⟩

theorem line1144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8408448082 9663676416 :=
  path (face J) hinv route1144 (by decide +kernel)

/-- n = 7299011 (mod 8388608): B = 8408460754 (mod 9663676416), clock 30, endpoint 337098413 + 387420489 z. -/
def route1145 : Chain :=
  ⟨⟨8408460754, 9663676416⟩, 30, [], 30⟩

theorem line1145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8408460754 9663676416 :=
  path (face J) hinv route1145 (by decide +kernel)

/-- n = 7299205 (mod 8388608): B = 8408684242 (mod 9663676416), clock 30, endpoint 1011322118 + 1162261467 z. -/
def route1146 : Chain :=
  ⟨⟨8408684242, 9663676416⟩, 30, [], 30⟩

theorem line1146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8408684242 9663676416 :=
  path (face J) hinv route1146 (by decide +kernel)

/-- n = 7299304 (mod 8388608): B = 8408798290 (mod 9663676416), clock 30, endpoint 1011335834 + 1162261467 z. -/
def route1147 : Chain :=
  ⟨⟨8408798290, 9663676416⟩, 30, [], 30⟩

theorem line1147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8408798290 9663676416 :=
  path (face J) hinv route1147 (by decide +kernel)

/-- n = 7299315 (mod 8388608): B = 8408810962 (mod 9663676416), clock 30, endpoint 337112453 + 387420489 z. -/
def route1148 : Chain :=
  ⟨⟨8408810962, 9663676416⟩, 30, [], 30⟩

theorem line1148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8408810962 9663676416 :=
  path (face J) hinv route1148 (by decide +kernel)

/-- n = 7299454 (mod 8388608): B = 8408971090 (mod 9663676416), clock 30, endpoint 112372958 + 129140163 z. -/
def route1149 : Chain :=
  ⟨⟨8408971090, 9663676416⟩, 30, [], 30⟩

theorem line1149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8408971090 9663676416 :=
  path (face J) hinv route1149 (by decide +kernel)

/-- n = 7299623 (mod 8388608): B = 8409165778 (mod 9663676416), clock 30, endpoint 1011380033 + 1162261467 z. -/
def route1150 : Chain :=
  ⟨⟨8409165778, 9663676416⟩, 30, [], 30⟩

theorem line1150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8409165778 9663676416 :=
  path (face J) hinv route1150 (by decide +kernel)

/-- n = 7299722 (mod 8388608): B = 8409279826 (mod 9663676416), clock 30, endpoint 1011393749 + 1162261467 z. -/
def route1151 : Chain :=
  ⟨⟨8409279826, 9663676416⟩, 30, [], 30⟩

theorem line1151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8409279826 9663676416 :=
  path (face J) hinv route1151 (by decide +kernel)

/-- n = 7299798 (mod 8388608): B = 8409367378 (mod 9663676416), clock 30, endpoint 1011404279 + 1162261467 z. -/
def route1152 : Chain :=
  ⟨⟨8409367378, 9663676416⟩, 30, [], 30⟩

theorem line1152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8409367378 9663676416 :=
  path (face J) hinv route1152 (by decide +kernel)

/-- n = 7299847 (mod 8388608): B = 8409423826 (mod 9663676416), clock 30, endpoint 337137023 + 387420489 z. -/
def route1153 : Chain :=
  ⟨⟨8409423826, 9663676416⟩, 30, [], 30⟩

theorem line1153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8409423826 9663676416 :=
  path (face J) hinv route1153 (by decide +kernel)

/-- n = 7300136 (mod 8388608): B = 8409756754 (mod 9663676416), clock 30, endpoint 337150370 + 387420489 z. -/
def route1154 : Chain :=
  ⟨⟨8409756754, 9663676416⟩, 30, [], 30⟩

theorem line1154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8409756754 9663676416 :=
  path (face J) hinv route1154 (by decide +kernel)

/-- n = 7300455 (mod 8388608): B = 8410124242 (mod 9663676416), clock 30, endpoint 337165103 + 387420489 z. -/
def route1155 : Chain :=
  ⟨⟨8410124242, 9663676416⟩, 30, [], 30⟩

theorem line1155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8410124242 9663676416 :=
  path (face J) hinv route1155 (by decide +kernel)

/-- n = 7300485 (mod 8388608): B = 8410158802 (mod 9663676416), clock 30, endpoint 337166489 + 387420489 z. -/
def route1156 : Chain :=
  ⟨⟨8410158802, 9663676416⟩, 30, [], 30⟩

theorem line1156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8410158802 9663676416 :=
  path (face J) hinv route1156 (by decide +kernel)

/-- n = 7300531 (mod 8388608): B = 8410211794 (mod 9663676416), clock 30, endpoint 337168613 + 387420489 z. -/
def route1157 : Chain :=
  ⟨⟨8410211794, 9663676416⟩, 30, [], 30⟩

theorem line1157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8410211794 9663676416 :=
  path (face J) hinv route1157 (by decide +kernel)

/-- n = 7300738 (mod 8388608): B = 8410450258 (mod 9663676416), clock 30, endpoint 1011534518 + 1162261467 z. -/
def route1158 : Chain :=
  ⟨⟨8410450258, 9663676416⟩, 30, [], 30⟩

theorem line1158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8410450258 9663676416 :=
  path (face J) hinv route1158 (by decide +kernel)

/-- n = 7300759 (mod 8388608): B = 8410474450 (mod 9663676416), clock 30, endpoint 337179143 + 387420489 z. -/
def route1159 : Chain :=
  ⟨⟨8410474450, 9663676416⟩, 30, [], 30⟩

theorem line1159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8410474450 9663676416 :=
  path (face J) hinv route1159 (by decide +kernel)

/-- n = 7301139 (mod 8388608): B = 8410912210 (mod 9663676416), clock 30, endpoint 337196693 + 387420489 z. -/
def route1160 : Chain :=
  ⟨⟨8410912210, 9663676416⟩, 30, [], 30⟩

theorem line1160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8410912210 9663676416 :=
  path (face J) hinv route1160 (by decide +kernel)

/-- n = 7302623 (mod 8388608): B = 8412621778 (mod 9663676416), clock 30, endpoint 1011795689 + 1162261467 z. -/
def route1161 : Chain :=
  ⟨⟨8412621778, 9663676416⟩, 30, [], 30⟩

theorem line1161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8412621778 9663676416 :=
  path (face J) hinv route1161 (by decide +kernel)

/-- n = 7302705 (mod 8388608): B = 8412716242 (mod 9663676416), clock 30, endpoint 337269017 + 387420489 z. -/
def route1162 : Chain :=
  ⟨⟨8412716242, 9663676416⟩, 30, [], 30⟩

theorem line1162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8412716242 9663676416 :=
  path (face J) hinv route1162 (by decide +kernel)

/-- n = 7303095 (mod 8388608): B = 8413165522 (mod 9663676416), clock 30, endpoint 112429010 + 129140163 z. -/
def route1163 : Chain :=
  ⟨⟨8413165522, 9663676416⟩, 30, [], 30⟩

theorem line1163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8413165522 9663676416 :=
  path (face J) hinv route1163 (by decide +kernel)

/-- n = 7303107 (mod 8388608): B = 8413179346 (mod 9663676416), clock 30, endpoint 337287584 + 387420489 z. -/
def route1164 : Chain :=
  ⟨⟨8413179346, 9663676416⟩, 30, [], 30⟩

theorem line1164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8413179346 9663676416 :=
  path (face J) hinv route1164 (by decide +kernel)

/-- n = 7303175 (mod 8388608): B = 8413257682 (mod 9663676416), clock 30, endpoint 3035616509 + 3486784401 z. -/
def route1165 : Chain :=
  ⟨⟨8413257682, 9663676416⟩, 30, [], 30⟩

theorem line1165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8413257682 9663676416 :=
  path (face J) hinv route1165 (by decide +kernel)

/-- n = 7303231 (mod 8388608): B = 8413322194 (mod 9663676416), clock 30, endpoint 1011879929 + 1162261467 z. -/
def route1166 : Chain :=
  ⟨⟨8413322194, 9663676416⟩, 30, [], 30⟩

theorem line1166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8413322194 9663676416 :=
  path (face J) hinv route1166 (by decide +kernel)

/-- n = 7303283 (mod 8388608): B = 8413382098 (mod 9663676416), clock 30, endpoint 3035661401 + 3486784401 z. -/
def route1167 : Chain :=
  ⟨⟨8413382098, 9663676416⟩, 30, [], 30⟩

theorem line1167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8413382098 9663676416 :=
  path (face J) hinv route1167 (by decide +kernel)

/-- n = 7303727 (mod 8388608): B = 8413893586 (mod 9663676416), clock 30, endpoint 1011948653 + 1162261467 z. -/
def route1168 : Chain :=
  ⟨⟨8413893586, 9663676416⟩, 30, [], 30⟩

theorem line1168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8413893586 9663676416 :=
  path (face J) hinv route1168 (by decide +kernel)

/-- n = 7303779 (mod 8388608): B = 8413953490 (mod 9663676416), clock 30, endpoint 112439540 + 129140163 z. -/
def route1169 : Chain :=
  ⟨⟨8413953490, 9663676416⟩, 30, [], 30⟩

theorem line1169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8413953490 9663676416 :=
  path (face J) hinv route1169 (by decide +kernel)

/-- n = 7303791 (mod 8388608): B = 8413967314 (mod 9663676416), clock 30, endpoint 337319174 + 387420489 z. -/
def route1170 : Chain :=
  ⟨⟨8413967314, 9663676416⟩, 30, [], 30⟩

theorem line1170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8413967314 9663676416 :=
  path (face J) hinv route1170 (by decide +kernel)

/-- n = 7303912 (mod 8388608): B = 8414106706 (mod 9663676416), clock 30, endpoint 337324763 + 387420489 z. -/
def route1171 : Chain :=
  ⟨⟨8414106706, 9663676416⟩, 30, [], 30⟩

theorem line1171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8414106706 9663676416 :=
  path (face J) hinv route1171 (by decide +kernel)

/-- n = 7304095 (mod 8388608): B = 8414317522 (mod 9663676416), clock 30, endpoint 1011999638 + 1162261467 z. -/
def route1172 : Chain :=
  ⟨⟨8414317522, 9663676416⟩, 30, [], 30⟩

theorem line1172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8414317522 9663676416 :=
  path (face J) hinv route1172 (by decide +kernel)

/-- n = 7304121 (mod 8388608): B = 8414347474 (mod 9663676416), clock 30, endpoint 112444805 + 129140163 z. -/
def route1173 : Chain :=
  ⟨⟨8414347474, 9663676416⟩, 30, [], 30⟩

theorem line1173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8414347474 9663676416 :=
  path (face J) hinv route1173 (by decide +kernel)

/-- n = 7304254 (mod 8388608): B = 8414500690 (mod 9663676416), clock 30, endpoint 337340558 + 387420489 z. -/
def route1174 : Chain :=
  ⟨⟨8414500690, 9663676416⟩, 30, [], 30⟩

theorem line1174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8414500690 9663676416 :=
  path (face J) hinv route1174 (by decide +kernel)

/-- n = 7305215 (mod 8388608): B = 8415607762 (mod 9663676416), clock 30, endpoint 37487216 + 43046721 z. -/
def route1175 : Chain :=
  ⟨⟨8415607762, 9663676416⟩, 30, [], 30⟩

theorem line1175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8415607762 9663676416 :=
  path (face J) hinv route1175 (by decide +kernel)

/-- n = 7305273 (mod 8388608): B = 8415674578 (mod 9663676416), clock 30, endpoint 337387619 + 387420489 z. -/
def route1176 : Chain :=
  ⟨⟨8415674578, 9663676416⟩, 30, [], 30⟩

theorem line1176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8415674578 9663676416 :=
  path (face J) hinv route1176 (by decide +kernel)

/-- n = 7305326 (mod 8388608): B = 8415735634 (mod 9663676416), clock 30, endpoint 3036510587 + 3486784401 z. -/
def route1177 : Chain :=
  ⟨⟨8415735634, 9663676416⟩, 30, [], 30⟩

theorem line1177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8415735634 9663676416 :=
  path (face J) hinv route1177 (by decide +kernel)

/-- n = 7305443 (mod 8388608): B = 8415870418 (mod 9663676416), clock 30, endpoint 37488386 + 43046721 z. -/
def route1178 : Chain :=
  ⟨⟨8415870418, 9663676416⟩, 30, [], 30⟩

theorem line1178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8415870418 9663676416 :=
  path (face J) hinv route1178 (by decide +kernel)

/-- n = 7306222 (mod 8388608): B = 8416767826 (mod 9663676416), clock 30, endpoint 3036883016 + 3486784401 z. -/
def route1179 : Chain :=
  ⟨⟨8416767826, 9663676416⟩, 30, [], 30⟩

theorem line1179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8416767826 9663676416 :=
  path (face J) hinv route1179 (by decide +kernel)

/-- n = 7306322 (mod 8388608): B = 8416883026 (mod 9663676416), clock 30, endpoint 1012308194 + 1162261467 z. -/
def route1180 : Chain :=
  ⟨⟨8416883026, 9663676416⟩, 30, [], 30⟩

theorem line1180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8416883026 9663676416 :=
  path (face J) hinv route1180 (by decide +kernel)

/-- n = 7306376 (mod 8388608): B = 8416945234 (mod 9663676416), clock 30, endpoint 337438559 + 387420489 z. -/
def route1181 : Chain :=
  ⟨⟨8416945234, 9663676416⟩, 30, [], 30⟩

theorem line1181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8416945234 9663676416 :=
  path (face J) hinv route1181 (by decide +kernel)

/-- n = 7306629 (mod 8388608): B = 8417236690 (mod 9663676416), clock 30, endpoint 112483415 + 129140163 z. -/
def route1182 : Chain :=
  ⟨⟨8417236690, 9663676416⟩, 30, [], 30⟩

theorem line1182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8417236690 9663676416 :=
  path (face J) hinv route1182 (by decide +kernel)

/-- n = 7306702 (mod 8388608): B = 8417320786 (mod 9663676416), clock 30, endpoint 1012360844 + 1162261467 z. -/
def route1183 : Chain :=
  ⟨⟨8417320786, 9663676416⟩, 30, [], 30⟩

theorem line1183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8417320786 9663676416 :=
  path (face J) hinv route1183 (by decide +kernel)

/-- n = 7306857 (mod 8388608): B = 8417499346 (mod 9663676416), clock 30, endpoint 112486925 + 129140163 z. -/
def route1184 : Chain :=
  ⟨⟨8417499346, 9663676416⟩, 30, [], 30⟩

theorem line1184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8417499346 9663676416 :=
  path (face J) hinv route1184 (by decide +kernel)

/-- n = 7307166 (mod 8388608): B = 8417855314 (mod 9663676416), clock 30, endpoint 337475045 + 387420489 z. -/
def route1185 : Chain :=
  ⟨⟨8417855314, 9663676416⟩, 30, [], 30⟩

theorem line1185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8417855314 9663676416 :=
  path (face J) hinv route1185 (by decide +kernel)

/-- n = 7307212 (mod 8388608): B = 8417908306 (mod 9663676416), clock 30, endpoint 337477169 + 387420489 z. -/
def route1186 : Chain :=
  ⟨⟨8417908306, 9663676416⟩, 30, [], 30⟩

theorem line1186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8417908306 9663676416 :=
  path (face J) hinv route1186 (by decide +kernel)

/-- n = 7307250 (mod 8388608): B = 8417952082 (mod 9663676416), clock 30, endpoint 337478924 + 387420489 z. -/
def route1187 : Chain :=
  ⟨⟨8417952082, 9663676416⟩, 30, [], 30⟩

theorem line1187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8417952082 9663676416 :=
  path (face J) hinv route1187 (by decide +kernel)

/-- n = 7307315 (mod 8388608): B = 8418026962 (mod 9663676416), clock 30, endpoint 1012445777 + 1162261467 z. -/
def route1188 : Chain :=
  ⟨⟨8418026962, 9663676416⟩, 30, [], 30⟩

theorem line1188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8418026962 9663676416 :=
  path (face J) hinv route1188 (by decide +kernel)

/-- n = 7307541 (mod 8388608): B = 8418287314 (mod 9663676416), clock 30, endpoint 112497455 + 129140163 z. -/
def route1189 : Chain :=
  ⟨⟨8418287314, 9663676416⟩, 30, [], 30⟩

theorem line1189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8418287314 9663676416 :=
  path (face J) hinv route1189 (by decide +kernel)

/-- n = 7307653 (mod 8388608): B = 8418416338 (mod 9663676416), clock 30, endpoint 3037477826 + 3486784401 z. -/
def route1190 : Chain :=
  ⟨⟨8418416338, 9663676416⟩, 30, [], 30⟩

theorem line1190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8418416338 9663676416 :=
  path (face J) hinv route1190 (by decide +kernel)

/-- n = 7307655 (mod 8388608): B = 8418418642 (mod 9663676416), clock 30, endpoint 112499210 + 129140163 z. -/
def route1191 : Chain :=
  ⟨⟨8418418642, 9663676416⟩, 30, [], 30⟩

theorem line1191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8418418642 9663676416 :=
  path (face J) hinv route1191 (by decide +kernel)

/-- n = 7307667 (mod 8388608): B = 8418432466 (mod 9663676416), clock 30, endpoint 337498184 + 387420489 z. -/
def route1192 : Chain :=
  ⟨⟨8418432466, 9663676416⟩, 30, [], 30⟩

theorem line1192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8418432466 9663676416 :=
  path (face J) hinv route1192 (by decide +kernel)

/-- n = 7307951 (mod 8388608): B = 8418759634 (mod 9663676416), clock 30, endpoint 37501256 + 43046721 z. -/
def route1193 : Chain :=
  ⟨⟨8418759634, 9663676416⟩, 30, [], 30⟩

theorem line1193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8418759634 9663676416 :=
  path (face J) hinv route1193 (by decide +kernel)

/-- n = 7308016 (mod 8388608): B = 8418834514 (mod 9663676416), clock 30, endpoint 337514303 + 387420489 z. -/
def route1194 : Chain :=
  ⟨⟨8418834514, 9663676416⟩, 30, [], 30⟩

theorem line1194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8418834514 9663676416 :=
  path (face J) hinv route1194 (by decide +kernel)

/-- n = 7308550 (mod 8388608): B = 8419449682 (mod 9663676416), clock 30, endpoint 112512989 + 129140163 z. -/
def route1195 : Chain :=
  ⟨⟨8419449682, 9663676416⟩, 30, [], 30⟩

theorem line1195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8419449682 9663676416 :=
  path (face J) hinv route1195 (by decide +kernel)

/-- n = 7308679 (mod 8388608): B = 8419598290 (mod 9663676416), clock 30, endpoint 3037904291 + 3486784401 z. -/
def route1196 : Chain :=
  ⟨⟨8419598290, 9663676416⟩, 30, [], 30⟩

theorem line1196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8419598290 9663676416 :=
  path (face J) hinv route1196 (by decide +kernel)

/-- n = 7308915 (mod 8388608): B = 8419870162 (mod 9663676416), clock 30, endpoint 3038002382 + 3486784401 z. -/
def route1197 : Chain :=
  ⟨⟨8419870162, 9663676416⟩, 30, [], 30⟩

theorem line1197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8419870162 9663676416 :=
  path (face J) hinv route1197 (by decide +kernel)

/-- n = 7309063 (mod 8388608): B = 8420040658 (mod 9663676416), clock 30, endpoint 1012687967 + 1162261467 z. -/
def route1198 : Chain :=
  ⟨⟨8420040658, 9663676416⟩, 30, [], 30⟩

theorem line1198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8420040658 9663676416 :=
  path (face J) hinv route1198 (by decide +kernel)

/-- n = 7309874 (mod 8388608): B = 8420974930 (mod 9663676416), clock 30, endpoint 1012800332 + 1162261467 z. -/
def route1199 : Chain :=
  ⟨⟨8420974930, 9663676416⟩, 30, [], 30⟩

theorem line1199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8420974930 9663676416 :=
  path (face J) hinv route1199 (by decide +kernel)

/-- n = 7310254 (mod 8388608): B = 8421412690 (mod 9663676416), clock 30, endpoint 1012852982 + 1162261467 z. -/
def route1200 : Chain :=
  ⟨⟨8421412690, 9663676416⟩, 30, [], 30⟩

theorem line1200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8421412690 9663676416 :=
  path (face J) hinv route1200 (by decide +kernel)

/-- n = 7310574 (mod 8388608): B = 8421781330 (mod 9663676416), clock 30, endpoint 112544147 + 129140163 z. -/
def route1201 : Chain :=
  ⟨⟨8421781330, 9663676416⟩, 30, [], 30⟩

theorem line1201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8421781330 9663676416 :=
  path (face J) hinv route1201 (by decide +kernel)

/-- n = 7310730 (mod 8388608): B = 8421961042 (mod 9663676416), clock 30, endpoint 3038756798 + 3486784401 z. -/
def route1202 : Chain :=
  ⟨⟨8421961042, 9663676416⟩, 30, [], 30⟩

theorem line1202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8421961042 9663676416 :=
  path (face J) hinv route1202 (by decide +kernel)

/-- n = 7310966 (mod 8388608): B = 8422232914 (mod 9663676416), clock 30, endpoint 337650545 + 387420489 z. -/
def route1203 : Chain :=
  ⟨⟨8422232914, 9663676416⟩, 30, [], 30⟩

theorem line1203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8422232914 9663676416 :=
  path (face J) hinv route1203 (by decide +kernel)

/-- n = 7311429 (mod 8388608): B = 8422766290 (mod 9663676416), clock 30, endpoint 337671929 + 387420489 z. -/
def route1204 : Chain :=
  ⟨⟨8422766290, 9663676416⟩, 30, [], 30⟩

theorem line1204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8422766290 9663676416 :=
  path (face J) hinv route1204 (by decide +kernel)

/-- n = 7312144 (mod 8388608): B = 8423589970 (mod 9663676416), clock 30, endpoint 1013114846 + 1162261467 z. -/
def route1205 : Chain :=
  ⟨⟨8423589970, 9663676416⟩, 30, [], 30⟩

theorem line1205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8423589970 9663676416 :=
  path (face J) hinv route1205 (by decide +kernel)

/-- n = 7312302 (mod 8388608): B = 8423771986 (mod 9663676416), clock 30, endpoint 9118230632 + 10460353203 z. -/
def route1206 : Chain :=
  ⟨⟨8423771986, 9663676416⟩, 30, [], 30⟩

theorem line1206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8423771986 9663676416 :=
  path (face J) hinv route1206 (by decide +kernel)

/-- n = 7312434 (mod 8388608): B = 8423924050 (mod 9663676416), clock 30, endpoint 3039465080 + 3486784401 z. -/
def route1207 : Chain :=
  ⟨⟨8423924050, 9663676416⟩, 30, [], 30⟩

theorem line1207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8423924050 9663676416 :=
  path (face J) hinv route1207 (by decide +kernel)

/-- n = 7312970 (mod 8388608): B = 8424541522 (mod 9663676416), clock 30, endpoint 1013229290 + 1162261467 z. -/
def route1208 : Chain :=
  ⟨⟨8424541522, 9663676416⟩, 30, [], 30⟩

theorem line1208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8424541522 9663676416 :=
  path (face J) hinv route1208 (by decide +kernel)

/-- n = 7313315 (mod 8388608): B = 8424938962 (mod 9663676416), clock 30, endpoint 337759031 + 387420489 z. -/
def route1209 : Chain :=
  ⟨⟨8424938962, 9663676416⟩, 30, [], 30⟩

theorem line1209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8424938962 9663676416 :=
  path (face J) hinv route1209 (by decide +kernel)

/-- n = 7313554 (mod 8388608): B = 8425214290 (mod 9663676416), clock 30, endpoint 3039930614 + 3486784401 z. -/
def route1210 : Chain :=
  ⟨⟨8425214290, 9663676416⟩, 30, [], 30⟩

theorem line1210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8425214290 9663676416 :=
  path (face J) hinv route1210 (by decide +kernel)

/-- n = 7313751 (mod 8388608): B = 8425441234 (mod 9663676416), clock 30, endpoint 37531019 + 43046721 z. -/
def route1211 : Chain :=
  ⟨⟨8425441234, 9663676416⟩, 30, [], 30⟩

theorem line1211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8425441234 9663676416 :=
  path (face J) hinv route1211 (by decide +kernel)

/-- n = 7313771 (mod 8388608): B = 8425464274 (mod 9663676416), clock 30, endpoint 337780091 + 387420489 z. -/
def route1212 : Chain :=
  ⟨⟨8425464274, 9663676416⟩, 30, [], 30⟩

theorem line1212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8425464274 9663676416 :=
  path (face J) hinv route1212 (by decide +kernel)

/-- n = 7313779 (mod 8388608): B = 8425473490 (mod 9663676416), clock 30, endpoint 337780460 + 387420489 z. -/
def route1213 : Chain :=
  ⟨⟨8425473490, 9663676416⟩, 30, [], 30⟩

theorem line1213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8425473490 9663676416 :=
  path (face J) hinv route1213 (by decide +kernel)

/-- n = 7313897 (mod 8388608): B = 8425609426 (mod 9663676416), clock 30, endpoint 1013357729 + 1162261467 z. -/
def route1214 : Chain :=
  ⟨⟨8425609426, 9663676416⟩, 30, [], 30⟩

theorem line1214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8425609426 9663676416 :=
  path (face J) hinv route1214 (by decide +kernel)

/-- n = 7314463 (mod 8388608): B = 8426261458 (mod 9663676416), clock 30, endpoint 337812050 + 387420489 z. -/
def route1215 : Chain :=
  ⟨⟨8426261458, 9663676416⟩, 30, [], 30⟩

theorem line1215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8426261458 9663676416 :=
  path (face J) hinv route1215 (by decide +kernel)

/-- n = 7314545 (mod 8388608): B = 8426355922 (mod 9663676416), clock 30, endpoint 1013447510 + 1162261467 z. -/
def route1216 : Chain :=
  ⟨⟨8426355922, 9663676416⟩, 30, [], 30⟩

theorem line1216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8426355922 9663676416 :=
  path (face J) hinv route1216 (by decide +kernel)

/-- n = 7314642 (mod 8388608): B = 8426467666 (mod 9663676416), clock 30, endpoint 1013460950 + 1162261467 z. -/
def route1217 : Chain :=
  ⟨⟨8426467666, 9663676416⟩, 30, [], 30⟩

theorem line1217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8426467666 9663676416 :=
  path (face J) hinv route1217 (by decide +kernel)

/-- n = 7314695 (mod 8388608): B = 8426528722 (mod 9663676416), clock 30, endpoint 1013468294 + 1162261467 z. -/
def route1218 : Chain :=
  ⟨⟨8426528722, 9663676416⟩, 30, [], 30⟩

theorem line1218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8426528722 9663676416 :=
  path (face J) hinv route1218 (by decide +kernel)

/-- n = 7314767 (mod 8388608): B = 8426611666 (mod 9663676416), clock 30, endpoint 337826090 + 387420489 z. -/
def route1219 : Chain :=
  ⟨⟨8426611666, 9663676416⟩, 30, [], 30⟩

theorem line1219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8426611666 9663676416 :=
  path (face J) hinv route1219 (by decide +kernel)

/-- n = 7314794 (mod 8388608): B = 8426642770 (mod 9663676416), clock 30, endpoint 1013482010 + 1162261467 z. -/
def route1220 : Chain :=
  ⟨⟨8426642770, 9663676416⟩, 30, [], 30⟩

theorem line1220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8426642770 9663676416 :=
  path (face J) hinv route1220 (by decide +kernel)

/-- n = 7314995 (mod 8388608): B = 8426874322 (mod 9663676416), clock 30, endpoint 337836620 + 387420489 z. -/
def route1221 : Chain :=
  ⟨⟨8426874322, 9663676416⟩, 30, [], 30⟩

theorem line1221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8426874322 9663676416 :=
  path (face J) hinv route1221 (by decide +kernel)

/-- n = 7315098 (mod 8388608): B = 8426992978 (mod 9663676416), clock 30, endpoint 1013524130 + 1162261467 z. -/
def route1222 : Chain :=
  ⟨⟨8426992978, 9663676416⟩, 30, [], 30⟩

theorem line1222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8426992978 9663676416 :=
  path (face J) hinv route1222 (by decide +kernel)

/-- n = 7315119 (mod 8388608): B = 8427017170 (mod 9663676416), clock 30, endpoint 37538039 + 43046721 z. -/
def route1223 : Chain :=
  ⟨⟨8427017170, 9663676416⟩, 30, [], 30⟩

theorem line1223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8427017170 9663676416 :=
  path (face J) hinv route1223 (by decide +kernel)

/-- n = 7315413 (mod 8388608): B = 8427355858 (mod 9663676416), clock 30, endpoint 337855925 + 387420489 z. -/
def route1224 : Chain :=
  ⟨⟨8427355858, 9663676416⟩, 30, [], 30⟩

theorem line1224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8427355858 9663676416 :=
  path (face J) hinv route1224 (by decide +kernel)

/-- n = 7315419 (mod 8388608): B = 8427362770 (mod 9663676416), clock 30, endpoint 337856204 + 387420489 z. -/
def route1225 : Chain :=
  ⟨⟨8427362770, 9663676416⟩, 30, [], 30⟩

theorem line1225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8427362770 9663676416 :=
  path (face J) hinv route1225 (by decide +kernel)

/-- n = 7315603 (mod 8388608): B = 8427574738 (mod 9663676416), clock 30, endpoint 337864700 + 387420489 z. -/
def route1226 : Chain :=
  ⟨⟨8427574738, 9663676416⟩, 30, [], 30⟩

theorem line1226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8427574738 9663676416 :=
  path (face J) hinv route1226 (by decide +kernel)

/-- n = 7316014 (mod 8388608): B = 8428048210 (mod 9663676416), clock 30, endpoint 3040953131 + 3486784401 z. -/
def route1227 : Chain :=
  ⟨⟨8428048210, 9663676416⟩, 30, [], 30⟩

theorem line1227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8428048210 9663676416 :=
  path (face J) hinv route1227 (by decide +kernel)

/-- n = 7316496 (mod 8388608): B = 8428603474 (mod 9663676416), clock 30, endpoint 3041153477 + 3486784401 z. -/
def route1228 : Chain :=
  ⟨⟨8428603474, 9663676416⟩, 30, [], 30⟩

theorem line1228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8428603474 9663676416 :=
  path (face J) hinv route1228 (by decide +kernel)

/-- n = 7316515 (mod 8388608): B = 8428625362 (mod 9663676416), clock 30, endpoint 337906820 + 387420489 z. -/
def route1229 : Chain :=
  ⟨⟨8428625362, 9663676416⟩, 30, [], 30⟩

theorem line1229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8428625362 9663676416 :=
  path (face J) hinv route1229 (by decide +kernel)

/-- n = 7316609 (mod 8388608): B = 8428733650 (mod 9663676416), clock 30, endpoint 112637054 + 129140163 z. -/
def route1230 : Chain :=
  ⟨⟨8428733650, 9663676416⟩, 30, [], 30⟩

theorem line1230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8428733650 9663676416 :=
  path (face J) hinv route1230 (by decide +kernel)

/-- n = 7316618 (mod 8388608): B = 8428744018 (mod 9663676416), clock 30, endpoint 1013734730 + 1162261467 z. -/
def route1231 : Chain :=
  ⟨⟨8428744018, 9663676416⟩, 30, [], 30⟩

theorem line1231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8428744018 9663676416 :=
  path (face J) hinv route1231 (by decide +kernel)

/-- n = 7316878 (mod 8388608): B = 8429043538 (mod 9663676416), clock 30, endpoint 3041312258 + 3486784401 z. -/
def route1232 : Chain :=
  ⟨⟨8429043538, 9663676416⟩, 30, [], 30⟩

theorem line1232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8429043538 9663676416 :=
  path (face J) hinv route1232 (by decide +kernel)

/-- n = 7317095 (mod 8388608): B = 8429293522 (mod 9663676416), clock 30, endpoint 3041402456 + 3486784401 z. -/
def route1233 : Chain :=
  ⟨⟨8429293522, 9663676416⟩, 30, [], 30⟩

theorem line1233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8429293522 9663676416 :=
  path (face J) hinv route1233 (by decide +kernel)

/-- n = 7318015 (mod 8388608): B = 8430353362 (mod 9663676416), clock 30, endpoint 112658699 + 129140163 z. -/
def route1234 : Chain :=
  ⟨⟨8430353362, 9663676416⟩, 30, [], 30⟩

theorem line1234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8430353362 9663676416 :=
  path (face J) hinv route1234 (by decide +kernel)

/-- n = 7318105 (mod 8388608): B = 8430457042 (mod 9663676416), clock 30, endpoint 112660085 + 129140163 z. -/
def route1235 : Chain :=
  ⟨⟨8430457042, 9663676416⟩, 30, [], 30⟩

theorem line1235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8430457042 9663676416 :=
  path (face J) hinv route1235 (by decide +kernel)

/-- n = 7318957 (mod 8388608): B = 8431438546 (mod 9663676416), clock 30, endpoint 12519245 + 14348907 z. -/
def route1236 : Chain :=
  ⟨⟨8431438546, 9663676416⟩, 30, [], 30⟩

theorem line1236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8431438546 9663676416 :=
  path (face J) hinv route1236 (by decide +kernel)

/-- n = 7319007 (mod 8388608): B = 8431496146 (mod 9663676416), clock 30, endpoint 3042197192 + 3486784401 z. -/
def route1237 : Chain :=
  ⟨⟨8431496146, 9663676416⟩, 30, [], 30⟩

theorem line1237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8431496146 9663676416 :=
  path (face J) hinv route1237 (by decide +kernel)

/-- n = 7319571 (mod 8388608): B = 8432145874 (mod 9663676416), clock 30, endpoint 3042431624 + 3486784401 z. -/
def route1238 : Chain :=
  ⟨⟨8432145874, 9663676416⟩, 30, [], 30⟩

theorem line1238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8432145874 9663676416 :=
  path (face J) hinv route1238 (by decide +kernel)

/-- n = 7319701 (mod 8388608): B = 8432295634 (mod 9663676416), clock 30, endpoint 112684655 + 129140163 z. -/
def route1239 : Chain :=
  ⟨⟨8432295634, 9663676416⟩, 30, [], 30⟩

theorem line1239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8432295634 9663676416 :=
  path (face J) hinv route1239 (by decide +kernel)

/-- n = 7319996 (mod 8388608): B = 8432635474 (mod 9663676416), clock 30, endpoint 338067587 + 387420489 z. -/
def route1240 : Chain :=
  ⟨⟨8432635474, 9663676416⟩, 30, [], 30⟩

theorem line1240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8432635474 9663676416 :=
  path (face J) hinv route1240 (by decide +kernel)

/-- n = 7320072 (mod 8388608): B = 8432723026 (mod 9663676416), clock 30, endpoint 338071097 + 387420489 z. -/
def route1241 : Chain :=
  ⟨⟨8432723026, 9663676416⟩, 30, [], 30⟩

theorem line1241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8432723026 9663676416 :=
  path (face J) hinv route1241 (by decide +kernel)

/-- n = 7320143 (mod 8388608): B = 8432804818 (mod 9663676416), clock 30, endpoint 112691459 + 129140163 z. -/
def route1242 : Chain :=
  ⟨⟨8432804818, 9663676416⟩, 30, [], 30⟩

theorem line1242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8432804818 9663676416 :=
  path (face J) hinv route1242 (by decide +kernel)

/-- n = 7320146 (mod 8388608): B = 8432808274 (mod 9663676416), clock 30, endpoint 3042670625 + 3486784401 z. -/
def route1243 : Chain :=
  ⟨⟨8432808274, 9663676416⟩, 30, [], 30⟩

theorem line1243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8432808274 9663676416 :=
  path (face J) hinv route1243 (by decide +kernel)

/-- n = 7320485 (mod 8388608): B = 8433198802 (mod 9663676416), clock 30, endpoint 112696724 + 129140163 z. -/
def route1244 : Chain :=
  ⟨⟨8433198802, 9663676416⟩, 30, [], 30⟩

theorem line1244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8433198802 9663676416 :=
  path (face J) hinv route1244 (by decide +kernel)

/-- n = 7320642 (mod 8388608): B = 8433379666 (mod 9663676416), clock 30, endpoint 338097422 + 387420489 z. -/
def route1245 : Chain :=
  ⟨⟨8433379666, 9663676416⟩, 30, [], 30⟩

theorem line1245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8433379666 9663676416 :=
  path (face J) hinv route1245 (by decide +kernel)

/-- n = 7320703 (mod 8388608): B = 8433449938 (mod 9663676416), clock 30, endpoint 338100239 + 387420489 z. -/
def route1246 : Chain :=
  ⟨⟨8433449938, 9663676416⟩, 30, [], 30⟩

theorem line1246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8433449938 9663676416 :=
  path (face J) hinv route1246 (by decide +kernel)

/-- n = 7320979 (mod 8388608): B = 8433767890 (mod 9663676416), clock 30, endpoint 112704329 + 129140163 z. -/
def route1247 : Chain :=
  ⟨⟨8433767890, 9663676416⟩, 30, [], 30⟩

theorem line1247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8433767890 9663676416 :=
  path (face J) hinv route1247 (by decide +kernel)

/-- n = 7321334 (mod 8388608): B = 8434176850 (mod 9663676416), clock 30, endpoint 338129381 + 387420489 z. -/
def route1248 : Chain :=
  ⟨⟨8434176850, 9663676416⟩, 30, [], 30⟩

theorem line1248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8434176850 9663676416 :=
  path (face J) hinv route1248 (by decide +kernel)

/-- n = 7321410 (mod 8388608): B = 8434264402 (mod 9663676416), clock 30, endpoint 338132891 + 387420489 z. -/
def route1249 : Chain :=
  ⟨⟨8434264402, 9663676416⟩, 30, [], 30⟩

theorem line1249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8434264402 9663676416 :=
  path (face J) hinv route1249 (by decide +kernel)

/-- n = 7321813 (mod 8388608): B = 8434728658 (mod 9663676416), clock 30, endpoint 3043363529 + 3486784401 z. -/
def route1250 : Chain :=
  ⟨⟨8434728658, 9663676416⟩, 30, [], 30⟩

theorem line1250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8434728658 9663676416 :=
  path (face J) hinv route1250 (by decide +kernel)

/-- n = 7322154 (mod 8388608): B = 8435121490 (mod 9663676416), clock 30, endpoint 1014501755 + 1162261467 z. -/
def route1251 : Chain :=
  ⟨⟨8435121490, 9663676416⟩, 30, [], 30⟩

theorem line1251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8435121490 9663676416 :=
  path (face J) hinv route1251 (by decide +kernel)

/-- n = 7322968 (mod 8388608): B = 8436059218 (mod 9663676416), clock 30, endpoint 338204846 + 387420489 z. -/
def route1252 : Chain :=
  ⟨⟨8436059218, 9663676416⟩, 30, [], 30⟩

theorem line1252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8436059218 9663676416 :=
  path (face J) hinv route1252 (by decide +kernel)

/-- n = 7322995 (mod 8388608): B = 8436090322 (mod 9663676416), clock 30, endpoint 1014618278 + 1162261467 z. -/
def route1253 : Chain :=
  ⟨⟨8436090322, 9663676416⟩, 30, [], 30⟩

theorem line1253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8436090322 9663676416 :=
  path (face J) hinv route1253 (by decide +kernel)

/-- n = 7323082 (mod 8388608): B = 8436190546 (mod 9663676416), clock 30, endpoint 338210111 + 387420489 z. -/
def route1254 : Chain :=
  ⟨⟨8436190546, 9663676416⟩, 30, [], 30⟩

theorem line1254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8436190546 9663676416 :=
  path (face J) hinv route1254 (by decide +kernel)

/-- n = 7324264 (mod 8388608): B = 8437552210 (mod 9663676416), clock 30, endpoint 1014794102 + 1162261467 z. -/
def route1255 : Chain :=
  ⟨⟨8437552210, 9663676416⟩, 30, [], 30⟩

theorem line1255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8437552210 9663676416 :=
  path (face J) hinv route1255 (by decide +kernel)

/-- n = 7324591 (mod 8388608): B = 8437928914 (mod 9663676416), clock 30, endpoint 1014839408 + 1162261467 z. -/
def route1256 : Chain :=
  ⟨⟨8437928914, 9663676416⟩, 30, [], 30⟩

theorem line1256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8437928914 9663676416 :=
  path (face J) hinv route1256 (by decide +kernel)

/-- n = 7325418 (mod 8388608): B = 8438881618 (mod 9663676416), clock 30, endpoint 112772666 + 129140163 z. -/
def route1257 : Chain :=
  ⟨⟨8438881618, 9663676416⟩, 30, [], 30⟩

theorem line1257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8438881618 9663676416 :=
  path (face J) hinv route1257 (by decide +kernel)

/-- n = 7325592 (mod 8388608): B = 8439082066 (mod 9663676416), clock 30, endpoint 1014978098 + 1162261467 z. -/
def route1258 : Chain :=
  ⟨⟨8439082066, 9663676416⟩, 30, [], 30⟩

theorem line1258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8439082066 9663676416 :=
  path (face J) hinv route1258 (by decide +kernel)

/-- n = 7325896 (mod 8388608): B = 8439432274 (mod 9663676416), clock 30, endpoint 1015020218 + 1162261467 z. -/
def route1259 : Chain :=
  ⟨⟨8439432274, 9663676416⟩, 30, [], 30⟩

theorem line1259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8439432274 9663676416 :=
  path (face J) hinv route1259 (by decide +kernel)

/-- n = 7326162 (mod 8388608): B = 8439738706 (mod 9663676416), clock 30, endpoint 1015057073 + 1162261467 z. -/
def route1260 : Chain :=
  ⟨⟨8439738706, 9663676416⟩, 30, [], 30⟩

theorem line1260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8439738706 9663676416 :=
  path (face J) hinv route1260 (by decide +kernel)

/-- n = 7326405 (mod 8388608): B = 8440018642 (mod 9663676416), clock 30, endpoint 37595954 + 43046721 z. -/
def route1261 : Chain :=
  ⟨⟨8440018642, 9663676416⟩, 30, [], 30⟩

theorem line1261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8440018642 9663676416 :=
  path (face J) hinv route1261 (by decide +kernel)

/-- n = 7326862 (mod 8388608): B = 8440545106 (mod 9663676416), clock 30, endpoint 112794896 + 129140163 z. -/
def route1262 : Chain :=
  ⟨⟨8440545106, 9663676416⟩, 30, [], 30⟩

theorem line1262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8440545106 9663676416 :=
  path (face J) hinv route1262 (by decide +kernel)

/-- n = 7326962 (mod 8388608): B = 8440660306 (mod 9663676416), clock 30, endpoint 1015167917 + 1162261467 z. -/
def route1263 : Chain :=
  ⟨⟨8440660306, 9663676416⟩, 30, [], 30⟩

theorem line1263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8440660306 9663676416 :=
  path (face J) hinv route1263 (by decide +kernel)

/-- n = 7327203 (mod 8388608): B = 8440937938 (mod 9663676416), clock 30, endpoint 37600049 + 43046721 z. -/
def route1264 : Chain :=
  ⟨⟨8440937938, 9663676416⟩, 30, [], 30⟩

theorem line1264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8440937938 9663676416 :=
  path (face J) hinv route1264 (by decide +kernel)

/-- n = 7327306 (mod 8388608): B = 8441056594 (mod 9663676416), clock 30, endpoint 3045646730 + 3486784401 z. -/
def route1265 : Chain :=
  ⟨⟨8441056594, 9663676416⟩, 30, [], 30⟩

theorem line1265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8441056594 9663676416 :=
  path (face J) hinv route1265 (by decide +kernel)

/-- n = 7328338 (mod 8388608): B = 8442245458 (mod 9663676416), clock 30, endpoint 3046075688 + 3486784401 z. -/
def route1266 : Chain :=
  ⟨⟨8442245458, 9663676416⟩, 30, [], 30⟩

theorem line1266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8442245458 9663676416 :=
  path (face J) hinv route1266 (by decide +kernel)

/-- n = 7329541 (mod 8388608): B = 8443631314 (mod 9663676416), clock 30, endpoint 338508416 + 387420489 z. -/
def route1267 : Chain :=
  ⟨⟨8443631314, 9663676416⟩, 30, [], 30⟩

theorem line1267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8443631314 9663676416 :=
  path (face J) hinv route1267 (by decide +kernel)

/-- n = 7329603 (mod 8388608): B = 8443702738 (mod 9663676416), clock 30, endpoint 338511278 + 387420489 z. -/
def route1268 : Chain :=
  ⟨⟨8443702738, 9663676416⟩, 30, [], 30⟩

theorem line1268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8443702738 9663676416 :=
  path (face J) hinv route1268 (by decide +kernel)

/-- n = 7330275 (mod 8388608): B = 8444476882 (mod 9663676416), clock 30, endpoint 1015626944 + 1162261467 z. -/
def route1269 : Chain :=
  ⟨⟨8444476882, 9663676416⟩, 30, [], 30⟩

theorem line1269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8444476882 9663676416 :=
  path (face J) hinv route1269 (by decide +kernel)

/-- n = 7330303 (mod 8388608): B = 8444509138 (mod 9663676416), clock 30, endpoint 3046892456 + 3486784401 z. -/
def route1270 : Chain :=
  ⟨⟨8444509138, 9663676416⟩, 30, [], 30⟩

theorem line1270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8444509138 9663676416 :=
  path (face J) hinv route1270 (by decide +kernel)

/-- n = 7330439 (mod 8388608): B = 8444665810 (mod 9663676416), clock 30, endpoint 338549888 + 387420489 z. -/
def route1271 : Chain :=
  ⟨⟨8444665810, 9663676416⟩, 30, [], 30⟩

theorem line1271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8444665810 9663676416 :=
  path (face J) hinv route1271 (by decide +kernel)

/-- n = 7330527 (mod 8388608): B = 8444767186 (mod 9663676416), clock 30, endpoint 1015661855 + 1162261467 z. -/
def route1272 : Chain :=
  ⟨⟨8444767186, 9663676416⟩, 30, [], 30⟩

theorem line1272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8444767186 9663676416 :=
  path (face J) hinv route1272 (by decide +kernel)

/-- n = 7330723 (mod 8388608): B = 8444992978 (mod 9663676416), clock 30, endpoint 37618112 + 43046721 z. -/
def route1273 : Chain :=
  ⟨⟨8444992978, 9663676416⟩, 30, [], 30⟩

theorem line1273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8444992978 9663676416 :=
  path (face J) hinv route1273 (by decide +kernel)

/-- n = 7330983 (mod 8388608): B = 8445292498 (mod 9663676416), clock 30, endpoint 1015725035 + 1162261467 z. -/
def route1274 : Chain :=
  ⟨⟨8445292498, 9663676416⟩, 30, [], 30⟩

theorem line1274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8445292498 9663676416 :=
  path (face J) hinv route1274 (by decide +kernel)

/-- n = 7331615 (mod 8388608): B = 8446020562 (mod 9663676416), clock 30, endpoint 338604200 + 387420489 z. -/
def route1275 : Chain :=
  ⟨⟨8446020562, 9663676416⟩, 30, [], 30⟩

theorem line1275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8446020562 9663676416 :=
  path (face J) hinv route1275 (by decide +kernel)

/-- n = 7331738 (mod 8388608): B = 8446162258 (mod 9663676416), clock 30, endpoint 3047488922 + 3486784401 z. -/
def route1276 : Chain :=
  ⟨⟨8446162258, 9663676416⟩, 30, [], 30⟩

theorem line1276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8446162258 9663676416 :=
  path (face J) hinv route1276 (by decide +kernel)

/-- n = 7331842 (mod 8388608): B = 8446282066 (mod 9663676416), clock 30, endpoint 1015844051 + 1162261467 z. -/
def route1277 : Chain :=
  ⟨⟨8446282066, 9663676416⟩, 30, [], 30⟩

theorem line1277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8446282066 9663676416 :=
  path (face J) hinv route1277 (by decide +kernel)

/-- n = 7331951 (mod 8388608): B = 8446407634 (mod 9663676416), clock 30, endpoint 1015859153 + 1162261467 z. -/
def route1278 : Chain :=
  ⟨⟨8446407634, 9663676416⟩, 30, [], 30⟩

theorem line1278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8446407634 9663676416 :=
  path (face J) hinv route1278 (by decide +kernel)

/-- n = 7332426 (mod 8388608): B = 8446954834 (mod 9663676416), clock 30, endpoint 3047774894 + 3486784401 z. -/
def route1279 : Chain :=
  ⟨⟨8446954834, 9663676416⟩, 30, [], 30⟩

theorem line1279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8446954834 9663676416 :=
  path (face J) hinv route1279 (by decide +kernel)

/-- n = 7332440 (mod 8388608): B = 8446970962 (mod 9663676416), clock 30, endpoint 1015926905 + 1162261467 z. -/
def route1280 : Chain :=
  ⟨⟨8446970962, 9663676416⟩, 30, [], 30⟩

theorem line1280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8446970962 9663676416 :=
  path (face J) hinv route1280 (by decide +kernel)

/-- n = 7332973 (mod 8388608): B = 8447584978 (mod 9663676416), clock 30, endpoint 112888973 + 129140163 z. -/
def route1281 : Chain :=
  ⟨⟨8447584978, 9663676416⟩, 30, [], 30⟩

theorem line1281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8447584978 9663676416 :=
  path (face J) hinv route1281 (by decide +kernel)

/-- n = 7332983 (mod 8388608): B = 8447596498 (mod 9663676416), clock 30, endpoint 338667380 + 387420489 z. -/
def route1282 : Chain :=
  ⟨⟨8447596498, 9663676416⟩, 30, [], 30⟩

theorem line1282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8447596498 9663676416 :=
  path (face J) hinv route1282 (by decide +kernel)

/-- n = 7333139 (mod 8388608): B = 8447776210 (mod 9663676416), clock 30, endpoint 112891529 + 129140163 z. -/
def route1283 : Chain :=
  ⟨⟨8447776210, 9663676416⟩, 30, [], 30⟩

theorem line1283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8447776210 9663676416 :=
  path (face J) hinv route1283 (by decide +kernel)

/-- n = 7333221 (mod 8388608): B = 8447870674 (mod 9663676416), clock 30, endpoint 338678372 + 387420489 z. -/
def route1284 : Chain :=
  ⟨⟨8447870674, 9663676416⟩, 30, [], 30⟩

theorem line1284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8447870674 9663676416 :=
  path (face J) hinv route1284 (by decide +kernel)

/-- n = 7333359 (mod 8388608): B = 8448029650 (mod 9663676416), clock 30, endpoint 37631639 + 43046721 z. -/
def route1285 : Chain :=
  ⟨⟨8448029650, 9663676416⟩, 30, [], 30⟩

theorem line1285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8448029650 9663676416 :=
  path (face J) hinv route1285 (by decide +kernel)

/-- n = 7333586 (mod 8388608): B = 8448291154 (mod 9663676416), clock 30, endpoint 338695229 + 387420489 z. -/
def route1286 : Chain :=
  ⟨⟨8448291154, 9663676416⟩, 30, [], 30⟩

theorem line1286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8448291154 9663676416 :=
  path (face J) hinv route1286 (by decide +kernel)

/-- n = 7333993 (mod 8388608): B = 8448760018 (mod 9663676416), clock 30, endpoint 1016142077 + 1162261467 z. -/
def route1287 : Chain :=
  ⟨⟨8448760018, 9663676416⟩, 30, [], 30⟩

theorem line1287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8448760018 9663676416 :=
  path (face J) hinv route1287 (by decide +kernel)

/-- n = 7334029 (mod 8388608): B = 8448801490 (mod 9663676416), clock 30, endpoint 37635077 + 43046721 z. -/
def route1288 : Chain :=
  ⟨⟨8448801490, 9663676416⟩, 30, [], 30⟩

theorem line1288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8448801490 9663676416 :=
  path (face J) hinv route1288 (by decide +kernel)

/-- n = 7334507 (mod 8388608): B = 8449352146 (mod 9663676416), clock 30, endpoint 112912589 + 129140163 z. -/
def route1289 : Chain :=
  ⟨⟨8449352146, 9663676416⟩, 30, [], 30⟩

theorem line1289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8449352146 9663676416 :=
  path (face J) hinv route1289 (by decide +kernel)

/-- n = 7334515 (mod 8388608): B = 8449361362 (mod 9663676416), clock 30, endpoint 1016214401 + 1162261467 z. -/
def route1290 : Chain :=
  ⟨⟨8449361362, 9663676416⟩, 30, [], 30⟩

theorem line1290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8449361362 9663676416 :=
  path (face J) hinv route1290 (by decide +kernel)

/-- n = 7334835 (mod 8388608): B = 8449730002 (mod 9663676416), clock 30, endpoint 112917638 + 129140163 z. -/
def route1291 : Chain :=
  ⟨⟨8449730002, 9663676416⟩, 30, [], 30⟩

theorem line1291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8449730002 9663676416 :=
  path (face J) hinv route1291 (by decide +kernel)

/-- n = 7335547 (mod 8388608): B = 8450550226 (mod 9663676416), clock 30, endpoint 112928600 + 129140163 z. -/
def route1292 : Chain :=
  ⟨⟨8450550226, 9663676416⟩, 30, [], 30⟩

theorem line1292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8450550226 9663676416 :=
  path (face J) hinv route1292 (by decide +kernel)

/-- n = 7335581 (mod 8388608): B = 8450589394 (mod 9663676416), clock 30, endpoint 1016362100 + 1162261467 z. -/
def route1293 : Chain :=
  ⟨⟨8450589394, 9663676416⟩, 30, [], 30⟩

theorem line1293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8450589394 9663676416 :=
  path (face J) hinv route1293 (by decide +kernel)

/-- n = 7335793 (mod 8388608): B = 8450833618 (mod 9663676416), clock 30, endpoint 3049174412 + 3486784401 z. -/
def route1294 : Chain :=
  ⟨⟨8450833618, 9663676416⟩, 30, [], 30⟩

theorem line1294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8450833618 9663676416 :=
  path (face J) hinv route1294 (by decide +kernel)

/-- n = 7335851 (mod 8388608): B = 8450900434 (mod 9663676416), clock 30, endpoint 338799836 + 387420489 z. -/
def route1295 : Chain :=
  ⟨⟨8450900434, 9663676416⟩, 30, [], 30⟩

theorem line1295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8450900434 9663676416 :=
  path (face J) hinv route1295 (by decide +kernel)

/-- n = 7335955 (mod 8388608): B = 8451020242 (mod 9663676416), clock 30, endpoint 9147725246 + 10460353203 z. -/
def route1296 : Chain :=
  ⟨⟨8451020242, 9663676416⟩, 30, [], 30⟩

theorem line1296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8451020242 9663676416 :=
  path (face J) hinv route1296 (by decide +kernel)

/-- n = 7335978 (mod 8388608): B = 8451046738 (mod 9663676416), clock 30, endpoint 3049251308 + 3486784401 z. -/
def route1297 : Chain :=
  ⟨⟨8451046738, 9663676416⟩, 30, [], 30⟩

theorem line1297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8451046738 9663676416 :=
  path (face J) hinv route1297 (by decide +kernel)

/-- n = 7336087 (mod 8388608): B = 8451172306 (mod 9663676416), clock 30, endpoint 3049296617 + 3486784401 z. -/
def route1298 : Chain :=
  ⟨⟨8451172306, 9663676416⟩, 30, [], 30⟩

theorem line1298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8451172306 9663676416 :=
  path (face J) hinv route1298 (by decide +kernel)

/-- n = 7336704 (mod 8388608): B = 8451883090 (mod 9663676416), clock 30, endpoint 1016517692 + 1162261467 z. -/
def route1299 : Chain :=
  ⟨⟨8451883090, 9663676416⟩, 30, [], 30⟩

theorem line1299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8451883090 9663676416 :=
  path (face J) hinv route1299 (by decide +kernel)

/-- n = 7336747 (mod 8388608): B = 8451932626 (mod 9663676416), clock 30, endpoint 1016523650 + 1162261467 z. -/
def route1300 : Chain :=
  ⟨⟨8451932626, 9663676416⟩, 30, [], 30⟩

theorem line1300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8451932626 9663676416 :=
  path (face J) hinv route1300 (by decide +kernel)

/-- n = 7336811 (mod 8388608): B = 8452006354 (mod 9663676416), clock 30, endpoint 112948058 + 129140163 z. -/
def route1301 : Chain :=
  ⟨⟨8452006354, 9663676416⟩, 30, [], 30⟩

theorem line1301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8452006354 9663676416 :=
  path (face J) hinv route1301 (by decide +kernel)

/-- n = 7336976 (mod 8388608): B = 8452196434 (mod 9663676416), clock 30, endpoint 338851793 + 387420489 z. -/
def route1302 : Chain :=
  ⟨⟨8452196434, 9663676416⟩, 30, [], 30⟩

theorem line1302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8452196434 9663676416 :=
  path (face J) hinv route1302 (by decide +kernel)

/-- n = 7337410 (mod 8388608): B = 8452696402 (mod 9663676416), clock 30, endpoint 1016615510 + 1162261467 z. -/
def route1303 : Chain :=
  ⟨⟨8452696402, 9663676416⟩, 30, [], 30⟩

theorem line1303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8452696402 9663676416 :=
  path (face J) hinv route1303 (by decide +kernel)

/-- n = 7337502 (mod 8388608): B = 8452802386 (mod 9663676416), clock 30, endpoint 1016628257 + 1162261467 z. -/
def route1304 : Chain :=
  ⟨⟨8452802386, 9663676416⟩, 30, [], 30⟩

theorem line1304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8452802386 9663676416 :=
  path (face J) hinv route1304 (by decide +kernel)

/-- n = 7337557 (mod 8388608): B = 8452865746 (mod 9663676416), clock 30, endpoint 1016635880 + 1162261467 z. -/
def route1305 : Chain :=
  ⟨⟨8452865746, 9663676416⟩, 30, [], 30⟩

theorem line1305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8452865746 9663676416 :=
  path (face J) hinv route1305 (by decide +kernel)

/-- n = 7337778 (mod 8388608): B = 8453120338 (mod 9663676416), clock 30, endpoint 1016666498 + 1162261467 z. -/
def route1306 : Chain :=
  ⟨⟨8453120338, 9663676416⟩, 30, [], 30⟩

theorem line1306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8453120338 9663676416 :=
  path (face J) hinv route1306 (by decide +kernel)

/-- n = 7337899 (mod 8388608): B = 8453259730 (mod 9663676416), clock 30, endpoint 1016683265 + 1162261467 z. -/
def route1307 : Chain :=
  ⟨⟨8453259730, 9663676416⟩, 30, [], 30⟩

theorem line1307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8453259730 9663676416 :=
  path (face J) hinv route1307 (by decide +kernel)

/-- n = 7337918 (mod 8388608): B = 8453281618 (mod 9663676416), clock 30, endpoint 338895299 + 387420489 z. -/
def route1308 : Chain :=
  ⟨⟨8453281618, 9663676416⟩, 30, [], 30⟩

theorem line1308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8453281618 9663676416 :=
  path (face J) hinv route1308 (by decide +kernel)

/-- n = 7338138 (mod 8388608): B = 8453535058 (mod 9663676416), clock 30, endpoint 1016716376 + 1162261467 z. -/
def route1309 : Chain :=
  ⟨⟨8453535058, 9663676416⟩, 30, [], 30⟩

theorem line1309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8453535058 9663676416 :=
  path (face J) hinv route1309 (by decide +kernel)

/-- n = 7338176 (mod 8388608): B = 8453578834 (mod 9663676416), clock 30, endpoint 1016721641 + 1162261467 z. -/
def route1310 : Chain :=
  ⟨⟨8453578834, 9663676416⟩, 30, [], 30⟩

theorem line1310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8453578834 9663676416 :=
  path (face J) hinv route1310 (by decide +kernel)

/-- n = 7338272 (mod 8388608): B = 8453689426 (mod 9663676416), clock 30, endpoint 1016734943 + 1162261467 z. -/
def route1311 : Chain :=
  ⟨⟨8453689426, 9663676416⟩, 30, [], 30⟩

theorem line1311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8453689426 9663676416 :=
  path (face J) hinv route1311 (by decide +kernel)

/-- n = 7338305 (mod 8388608): B = 8453727442 (mod 9663676416), clock 30, endpoint 338913173 + 387420489 z. -/
def route1312 : Chain :=
  ⟨⟨8453727442, 9663676416⟩, 30, [], 30⟩

theorem line1312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8453727442 9663676416 :=
  path (face J) hinv route1312 (by decide +kernel)

/-- n = 7338306 (mod 8388608): B = 8453728594 (mod 9663676416), clock 30, endpoint 338913218 + 387420489 z. -/
def route1313 : Chain :=
  ⟨⟨8453728594, 9663676416⟩, 30, [], 30⟩

theorem line1313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8453728594 9663676416 :=
  path (face J) hinv route1313 (by decide +kernel)

/-- n = 7338714 (mod 8388608): B = 8454198610 (mod 9663676416), clock 30, endpoint 9151165637 + 10460353203 z. -/
def route1314 : Chain :=
  ⟨⟨8454198610, 9663676416⟩, 30, [], 30⟩

theorem line1314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8454198610 9663676416 :=
  path (face J) hinv route1314 (by decide +kernel)

/-- n = 7339643 (mod 8388608): B = 8455268818 (mod 9663676416), clock 30, endpoint 37663886 + 43046721 z. -/
def route1315 : Chain :=
  ⟨⟨8455268818, 9663676416⟩, 30, [], 30⟩

theorem line1315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8455268818 9663676416 :=
  path (face J) hinv route1315 (by decide +kernel)

/-- n = 7339891 (mod 8388608): B = 8455554514 (mod 9663676416), clock 30, endpoint 1016959259 + 1162261467 z. -/
def route1316 : Chain :=
  ⟨⟨8455554514, 9663676416⟩, 30, [], 30⟩

theorem line1316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8455554514 9663676416 :=
  path (face J) hinv route1316 (by decide +kernel)

/-- n = 7340005 (mod 8388608): B = 8455685842 (mod 9663676416), clock 30, endpoint 1016975054 + 1162261467 z. -/
def route1317 : Chain :=
  ⟨⟨8455685842, 9663676416⟩, 30, [], 30⟩

theorem line1317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8455685842 9663676416 :=
  path (face J) hinv route1317 (by decide +kernel)

/-- n = 7340214 (mod 8388608): B = 8455926610 (mod 9663676416), clock 30, endpoint 113000447 + 129140163 z. -/
def route1318 : Chain :=
  ⟨⟨8455926610, 9663676416⟩, 30, [], 30⟩

theorem line1318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8455926610 9663676416 :=
  path (face J) hinv route1318 (by decide +kernel)

/-- n = 7341103 (mod 8388608): B = 8456950738 (mod 9663676416), clock 30, endpoint 339042395 + 387420489 z. -/
def route1319 : Chain :=
  ⟨⟨8456950738, 9663676416⟩, 30, [], 30⟩

theorem line1319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8456950738 9663676416 :=
  path (face J) hinv route1319 (by decide +kernel)

/-- n = 7341574 (mod 8388608): B = 8457493330 (mod 9663676416), clock 30, endpoint 37673795 + 43046721 z. -/
def route1320 : Chain :=
  ⟨⟨8457493330, 9663676416⟩, 30, [], 30⟩

theorem line1320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8457493330 9663676416 :=
  path (face J) hinv route1320 (by decide +kernel)

/-- n = 7342168 (mod 8388608): B = 8458177618 (mod 9663676416), clock 30, endpoint 1017274742 + 1162261467 z. -/
def route1321 : Chain :=
  ⟨⟨8458177618, 9663676416⟩, 30, [], 30⟩

theorem line1321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8458177618 9663676416 :=
  path (face J) hinv route1321 (by decide +kernel)

/-- n = 7342184 (mod 8388608): B = 8458196050 (mod 9663676416), clock 30, endpoint 1017276959 + 1162261467 z. -/
def route1322 : Chain :=
  ⟨⟨8458196050, 9663676416⟩, 30, [], 30⟩

theorem line1322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8458196050 9663676416 :=
  path (face J) hinv route1322 (by decide +kernel)

/-- n = 7342546 (mod 8388608): B = 8458613074 (mod 9663676416), clock 30, endpoint 3051981344 + 3486784401 z. -/
def route1323 : Chain :=
  ⟨⟨8458613074, 9663676416⟩, 30, [], 30⟩

theorem line1323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8458613074 9663676416 :=
  path (face J) hinv route1323 (by decide +kernel)

/-- n = 7342858 (mod 8388608): B = 8458972498 (mod 9663676416), clock 30, endpoint 339123449 + 387420489 z. -/
def route1324 : Chain :=
  ⟨⟨8458972498, 9663676416⟩, 30, [], 30⟩

theorem line1324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8458972498 9663676416 :=
  path (face J) hinv route1324 (by decide +kernel)

/-- n = 7344105 (mod 8388608): B = 8460409042 (mod 9663676416), clock 30, endpoint 339181040 + 387420489 z. -/
def route1325 : Chain :=
  ⟨⟨8460409042, 9663676416⟩, 30, [], 30⟩

theorem line1325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8460409042 9663676416 :=
  path (face J) hinv route1325 (by decide +kernel)

/-- n = 7344170 (mod 8388608): B = 8460483922 (mod 9663676416), clock 30, endpoint 3052656371 + 3486784401 z. -/
def route1326 : Chain :=
  ⟨⟨8460483922, 9663676416⟩, 30, [], 30⟩

theorem line1326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8460483922 9663676416 :=
  path (face J) hinv route1326 (by decide +kernel)

/-- n = 7344389 (mod 8388608): B = 8460736210 (mod 9663676416), clock 30, endpoint 37688240 + 43046721 z. -/
def route1327 : Chain :=
  ⟨⟨8460736210, 9663676416⟩, 30, [], 30⟩

theorem line1327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8460736210 9663676416 :=
  path (face J) hinv route1327 (by decide +kernel)

/-- n = 7344440 (mod 8388608): B = 8460794962 (mod 9663676416), clock 30, endpoint 3052768601 + 3486784401 z. -/
def route1328 : Chain :=
  ⟨⟨8460794962, 9663676416⟩, 30, [], 30⟩

theorem line1328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8460794962 9663676416 :=
  path (face J) hinv route1328 (by decide +kernel)

/-- n = 7344675 (mod 8388608): B = 8461065682 (mod 9663676416), clock 30, endpoint 339207365 + 387420489 z. -/
def route1329 : Chain :=
  ⟨⟨8461065682, 9663676416⟩, 30, [], 30⟩

theorem line1329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8461065682 9663676416 :=
  path (face J) hinv route1329 (by decide +kernel)

/-- n = 7344782 (mod 8388608): B = 8461188946 (mod 9663676416), clock 30, endpoint 3052910756 + 3486784401 z. -/
def route1330 : Chain :=
  ⟨⟨8461188946, 9663676416⟩, 30, [], 30⟩

theorem line1330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8461188946 9663676416 :=
  path (face J) hinv route1330 (by decide +kernel)

/-- n = 7345587 (mod 8388608): B = 8462116306 (mod 9663676416), clock 30, endpoint 339249485 + 387420489 z. -/
def route1331 : Chain :=
  ⟨⟨8462116306, 9663676416⟩, 30, [], 30⟩

theorem line1331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8462116306 9663676416 :=
  path (face J) hinv route1331 (by decide +kernel)

/-- n = 7345810 (mod 8388608): B = 8462373202 (mod 9663676416), clock 30, endpoint 3053338049 + 3486784401 z. -/
def route1332 : Chain :=
  ⟨⟨8462373202, 9663676416⟩, 30, [], 30⟩

theorem line1332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8462373202 9663676416 :=
  path (face J) hinv route1332 (by decide +kernel)

/-- n = 7346005 (mod 8388608): B = 8462597842 (mod 9663676416), clock 30, endpoint 339268790 + 387420489 z. -/
def route1333 : Chain :=
  ⟨⟨8462597842, 9663676416⟩, 30, [], 30⟩

theorem line1333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8462597842 9663676416 :=
  path (face J) hinv route1333 (by decide +kernel)

/-- n = 7346038 (mod 8388608): B = 8462635858 (mod 9663676416), clock 30, endpoint 113090105 + 129140163 z. -/
def route1334 : Chain :=
  ⟨⟨8462635858, 9663676416⟩, 30, [], 30⟩

theorem line1334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8462635858 9663676416 :=
  path (face J) hinv route1334 (by decide +kernel)

/-- n = 7346154 (mod 8388608): B = 8462769490 (mod 9663676416), clock 30, endpoint 1017827012 + 1162261467 z. -/
def route1335 : Chain :=
  ⟨⟨8462769490, 9663676416⟩, 30, [], 30⟩

theorem line1335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8462769490 9663676416 :=
  path (face J) hinv route1335 (by decide +kernel)

/-- n = 7346431 (mod 8388608): B = 8463088594 (mod 9663676416), clock 30, endpoint 339288464 + 387420489 z. -/
def route1336 : Chain :=
  ⟨⟨8463088594, 9663676416⟩, 30, [], 30⟩

theorem line1336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8463088594 9663676416 :=
  path (face J) hinv route1336 (by decide +kernel)

/-- n = 7346610 (mod 8388608): B = 8463294802 (mod 9663676416), clock 30, endpoint 1017890192 + 1162261467 z. -/
def route1337 : Chain :=
  ⟨⟨8463294802, 9663676416⟩, 30, [], 30⟩

theorem line1337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8463294802 9663676416 :=
  path (face J) hinv route1337 (by decide +kernel)

/-- n = 7346686 (mod 8388608): B = 8463382354 (mod 9663676416), clock 30, endpoint 1017900722 + 1162261467 z. -/
def route1338 : Chain :=
  ⟨⟨8463382354, 9663676416⟩, 30, [], 30⟩

theorem line1338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8463382354 9663676416 :=
  path (face J) hinv route1338 (by decide +kernel)

/-- n = 7346735 (mod 8388608): B = 8463438802 (mod 9663676416), clock 30, endpoint 339302504 + 387420489 z. -/
def route1339 : Chain :=
  ⟨⟨8463438802, 9663676416⟩, 30, [], 30⟩

theorem line1339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8463438802 9663676416 :=
  path (face J) hinv route1339 (by decide +kernel)

/-- n = 7346929 (mod 8388608): B = 8463662290 (mod 9663676416), clock 30, endpoint 1017934391 + 1162261467 z. -/
def route1340 : Chain :=
  ⟨⟨8463662290, 9663676416⟩, 30, [], 30⟩

theorem line1340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8463662290 9663676416 :=
  path (face J) hinv route1340 (by decide +kernel)

/-- n = 7347305 (mod 8388608): B = 8464095442 (mod 9663676416), clock 30, endpoint 339328829 + 387420489 z. -/
def route1341 : Chain :=
  ⟨⟨8464095442, 9663676416⟩, 30, [], 30⟩

theorem line1341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8464095442 9663676416 :=
  path (face J) hinv route1341 (by decide +kernel)

/-- n = 7347373 (mod 8388608): B = 8464173778 (mod 9663676416), clock 30, endpoint 339331970 + 387420489 z. -/
def route1342 : Chain :=
  ⟨⟨8464173778, 9663676416⟩, 30, [], 30⟩

theorem line1342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8464173778 9663676416 :=
  path (face J) hinv route1342 (by decide +kernel)

/-- n = 7347602 (mod 8388608): B = 8464437586 (mod 9663676416), clock 30, endpoint 3054082907 + 3486784401 z. -/
def route1343 : Chain :=
  ⟨⟨8464437586, 9663676416⟩, 30, [], 30⟩

theorem line1343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8464437586 9663676416 :=
  path (face J) hinv route1343 (by decide +kernel)

/-- n = 7348069 (mod 8388608): B = 8464975570 (mod 9663676416), clock 30, endpoint 1018092341 + 1162261467 z. -/
def route1344 : Chain :=
  ⟨⟨8464975570, 9663676416⟩, 30, [], 30⟩

theorem line1344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8464975570 9663676416 :=
  path (face J) hinv route1344 (by decide +kernel)

/-- n = 7348504 (mod 8388608): B = 8465476690 (mod 9663676416), clock 30, endpoint 3054457829 + 3486784401 z. -/
def route1345 : Chain :=
  ⟨⟨8465476690, 9663676416⟩, 30, [], 30⟩

theorem line1345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8465476690 9663676416 :=
  path (face J) hinv route1345 (by decide +kernel)

/-- n = 7348775 (mod 8388608): B = 8465788882 (mod 9663676416), clock 30, endpoint 3054570473 + 3486784401 z. -/
def route1346 : Chain :=
  ⟨⟨8465788882, 9663676416⟩, 30, [], 30⟩

theorem line1346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8465788882 9663676416 :=
  path (face J) hinv route1346 (by decide +kernel)

/-- n = 7349315 (mod 8388608): B = 8466410962 (mod 9663676416), clock 30, endpoint 1018264976 + 1162261467 z. -/
def route1347 : Chain :=
  ⟨⟨8466410962, 9663676416⟩, 30, [], 30⟩

theorem line1347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8466410962 9663676416 :=
  path (face J) hinv route1347 (by decide +kernel)

/-- n = 7349893 (mod 8388608): B = 8467076818 (mod 9663676416), clock 30, endpoint 1018345061 + 1162261467 z. -/
def route1348 : Chain :=
  ⟨⟨8467076818, 9663676416⟩, 30, [], 30⟩

theorem line1348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8467076818 9663676416 :=
  path (face J) hinv route1348 (by decide +kernel)

/-- n = 7349999 (mod 8388608): B = 8467198930 (mod 9663676416), clock 30, endpoint 1018359746 + 1162261467 z. -/
def route1349 : Chain :=
  ⟨⟨8467198930, 9663676416⟩, 30, [], 30⟩

theorem line1349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8467198930 9663676416 :=
  path (face J) hinv route1349 (by decide +kernel)

/-- n = 7350190 (mod 8388608): B = 8467418962 (mod 9663676416), clock 30, endpoint 9165475883 + 10460353203 z. -/
def route1350 : Chain :=
  ⟨⟨8467418962, 9663676416⟩, 30, [], 30⟩

theorem line1350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8467418962 9663676416 :=
  path (face J) hinv route1350 (by decide +kernel)

/-- n = 7350385 (mod 8388608): B = 8467643602 (mod 9663676416), clock 30, endpoint 1018413227 + 1162261467 z. -/
def route1351 : Chain :=
  ⟨⟨8467643602, 9663676416⟩, 30, [], 30⟩

theorem line1351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8467643602 9663676416 :=
  path (face J) hinv route1351 (by decide +kernel)

/-- n = 7350418 (mod 8388608): B = 8467681618 (mod 9663676416), clock 30, endpoint 9165760193 + 10460353203 z. -/
def route1352 : Chain :=
  ⟨⟨8467681618, 9663676416⟩, 30, [], 30⟩

theorem line1352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8467681618 9663676416 :=
  path (face J) hinv route1352 (by decide +kernel)

/-- n = 7350727 (mod 8388608): B = 8468037586 (mod 9663676416), clock 30, endpoint 1018460612 + 1162261467 z. -/
def route1353 : Chain :=
  ⟨⟨8468037586, 9663676416⟩, 30, [], 30⟩

theorem line1353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8468037586 9663676416 :=
  path (face J) hinv route1353 (by decide +kernel)

/-- n = 7350888 (mod 8388608): B = 8468223058 (mod 9663676416), clock 30, endpoint 3055448756 + 3486784401 z. -/
def route1354 : Chain :=
  ⟨⟨8468223058, 9663676416⟩, 30, [], 30⟩

theorem line1354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8468223058 9663676416 :=
  path (face J) hinv route1354 (by decide +kernel)

/-- n = 7351108 (mod 8388608): B = 8468476498 (mod 9663676416), clock 30, endpoint 37722719 + 43046721 z. -/
def route1355 : Chain :=
  ⟨⟨8468476498, 9663676416⟩, 30, [], 30⟩

theorem line1355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8468476498 9663676416 :=
  path (face J) hinv route1355 (by decide +kernel)

/-- n = 7351145 (mod 8388608): B = 8468519122 (mod 9663676416), clock 30, endpoint 1018518527 + 1162261467 z. -/
def route1356 : Chain :=
  ⟨⟨8468519122, 9663676416⟩, 30, [], 30⟩

theorem line1356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8468519122 9663676416 :=
  path (face J) hinv route1356 (by decide +kernel)

/-- n = 7351463 (mod 8388608): B = 8468885458 (mod 9663676416), clock 30, endpoint 3055687760 + 3486784401 z. -/
def route1357 : Chain :=
  ⟨⟨8468885458, 9663676416⟩, 30, [], 30⟩

theorem line1357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8468885458 9663676416 :=
  path (face J) hinv route1357 (by decide +kernel)

/-- n = 7351639 (mod 8388608): B = 8469088210 (mod 9663676416), clock 30, endpoint 1018586972 + 1162261467 z. -/
def route1358 : Chain :=
  ⟨⟨8469088210, 9663676416⟩, 30, [], 30⟩

theorem line1358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8469088210 9663676416 :=
  path (face J) hinv route1358 (by decide +kernel)

/-- n = 7351792 (mod 8388608): B = 8469264466 (mod 9663676416), clock 30, endpoint 37726229 + 43046721 z. -/
def route1359 : Chain :=
  ⟨⟨8469264466, 9663676416⟩, 30, [], 30⟩

theorem line1359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8469264466 9663676416 :=
  path (face J) hinv route1359 (by decide +kernel)

/-- n = 7351959 (mod 8388608): B = 8469456850 (mod 9663676416), clock 30, endpoint 113181257 + 129140163 z. -/
def route1360 : Chain :=
  ⟨⟨8469456850, 9663676416⟩, 30, [], 30⟩

theorem line1360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8469456850 9663676416 :=
  path (face J) hinv route1360 (by decide +kernel)

/-- n = 7352194 (mod 8388608): B = 8469727570 (mod 9663676416), clock 30, endpoint 1018663868 + 1162261467 z. -/
def route1361 : Chain :=
  ⟨⟨8469727570, 9663676416⟩, 30, [], 30⟩

theorem line1361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8469727570 9663676416 :=
  path (face J) hinv route1361 (by decide +kernel)

/-- n = 7352375 (mod 8388608): B = 8469936082 (mod 9663676416), clock 30, endpoint 3056066840 + 3486784401 z. -/
def route1362 : Chain :=
  ⟨⟨8469936082, 9663676416⟩, 30, [], 30⟩

theorem line1362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8469936082 9663676416 :=
  path (face J) hinv route1362 (by decide +kernel)

/-- n = 7352384 (mod 8388608): B = 8469946450 (mod 9663676416), clock 30, endpoint 1018690193 + 1162261467 z. -/
def route1363 : Chain :=
  ⟨⟨8469946450, 9663676416⟩, 30, [], 30⟩

theorem line1363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8469946450 9663676416 :=
  path (face J) hinv route1363 (by decide +kernel)

/-- n = 7352420 (mod 8388608): B = 8469987922 (mod 9663676416), clock 30, endpoint 339565061 + 387420489 z. -/
def route1364 : Chain :=
  ⟨⟨8469987922, 9663676416⟩, 30, [], 30⟩

theorem line1364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8469987922 9663676416 :=
  path (face J) hinv route1364 (by decide +kernel)

/-- n = 7352579 (mod 8388608): B = 8470171090 (mod 9663676416), clock 30, endpoint 1018717211 + 1162261467 z. -/
def route1365 : Chain :=
  ⟨⟨8470171090, 9663676416⟩, 30, [], 30⟩

theorem line1365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8470171090 9663676416 :=
  path (face J) hinv route1365 (by decide +kernel)

/-- n = 7352709 (mod 8388608): B = 8470320850 (mod 9663676416), clock 30, endpoint 339578408 + 387420489 z. -/
def route1366 : Chain :=
  ⟨⟨8470320850, 9663676416⟩, 30, [], 30⟩

theorem line1366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8470320850 9663676416 :=
  path (face J) hinv route1366 (by decide +kernel)

/-- n = 7352939 (mod 8388608): B = 8470585810 (mod 9663676416), clock 30, endpoint 37732115 + 43046721 z. -/
def route1367 : Chain :=
  ⟨⟨8470585810, 9663676416⟩, 30, [], 30⟩

theorem line1367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8470585810 9663676416 :=
  path (face J) hinv route1367 (by decide +kernel)

/-- n = 7353042 (mod 8388608): B = 8470704466 (mod 9663676416), clock 30, endpoint 9169032242 + 10460353203 z. -/
def route1368 : Chain :=
  ⟨⟨8470704466, 9663676416⟩, 30, [], 30⟩

theorem line1368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8470704466 9663676416 :=
  path (face J) hinv route1368 (by decide +kernel)

/-- n = 7353081 (mod 8388608): B = 8470749394 (mod 9663676416), clock 30, endpoint 37732844 + 43046721 z. -/
def route1369 : Chain :=
  ⟨⟨8470749394, 9663676416⟩, 30, [], 30⟩

theorem line1369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8470749394 9663676416 :=
  path (face J) hinv route1369 (by decide +kernel)

/-- n = 7353099 (mod 8388608): B = 8470770130 (mod 9663676416), clock 30, endpoint 113198807 + 129140163 z. -/
def route1370 : Chain :=
  ⟨⟨8470770130, 9663676416⟩, 30, [], 30⟩

theorem line1370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8470770130 9663676416 :=
  path (face J) hinv route1370 (by decide +kernel)

/-- n = 7353139 (mod 8388608): B = 8470816210 (mod 9663676416), clock 30, endpoint 1018794800 + 1162261467 z. -/
def route1371 : Chain :=
  ⟨⟨8470816210, 9663676416⟩, 30, [], 30⟩

theorem line1371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8470816210 9663676416 :=
  path (face J) hinv route1371 (by decide +kernel)

/-- n = 7353378 (mod 8388608): B = 8471091538 (mod 9663676416), clock 30, endpoint 339609305 + 387420489 z. -/
def route1372 : Chain :=
  ⟨⟨8471091538, 9663676416⟩, 30, [], 30⟩

theorem line1372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8471091538 9663676416 :=
  path (face J) hinv route1372 (by decide +kernel)

/-- n = 7353669 (mod 8388608): B = 8471426770 (mod 9663676416), clock 30, endpoint 113207582 + 129140163 z. -/
def route1373 : Chain :=
  ⟨⟨8471426770, 9663676416⟩, 30, [], 30⟩

theorem line1373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8471426770 9663676416 :=
  path (face J) hinv route1373 (by decide +kernel)

/-- n = 7354107 (mod 8388608): B = 8471931346 (mod 9663676416), clock 30, endpoint 37738109 + 43046721 z. -/
def route1374 : Chain :=
  ⟨⟨8471931346, 9663676416⟩, 30, [], 30⟩

theorem line1374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8471931346 9663676416 :=
  path (face J) hinv route1374 (by decide +kernel)

/-- n = 7354421 (mod 8388608): B = 8472293074 (mod 9663676416), clock 30, endpoint 37739720 + 43046721 z. -/
def route1375 : Chain :=
  ⟨⟨8472293074, 9663676416⟩, 30, [], 30⟩

theorem line1375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8472293074 9663676416 :=
  path (face J) hinv route1375 (by decide +kernel)

/-- n = 7354708 (mod 8388608): B = 8472623698 (mod 9663676416), clock 30, endpoint 339670730 + 387420489 z. -/
def route1376 : Chain :=
  ⟨⟨8472623698, 9663676416⟩, 30, [], 30⟩

theorem line1376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8472623698 9663676416 :=
  path (face J) hinv route1376 (by decide +kernel)

/-- n = 7354757 (mod 8388608): B = 8472680146 (mod 9663676416), clock 30, endpoint 1019018981 + 1162261467 z. -/
def route1377 : Chain :=
  ⟨⟨8472680146, 9663676416⟩, 30, [], 30⟩

theorem line1377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8472680146 9663676416 :=
  path (face J) hinv route1377 (by decide +kernel)

/-- n = 7354974 (mod 8388608): B = 8472930130 (mod 9663676416), clock 30, endpoint 339683015 + 387420489 z. -/
def route1378 : Chain :=
  ⟨⟨8472930130, 9663676416⟩, 30, [], 30⟩

theorem line1378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8472930130 9663676416 :=
  path (face J) hinv route1378 (by decide +kernel)

/-- n = 7355647 (mod 8388608): B = 8473705426 (mod 9663676416), clock 30, endpoint 1019142290 + 1162261467 z. -/
def route1379 : Chain :=
  ⟨⟨8473705426, 9663676416⟩, 30, [], 30⟩

theorem line1379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8473705426 9663676416 :=
  path (face J) hinv route1379 (by decide +kernel)

/-- n = 7355835 (mod 8388608): B = 8473922002 (mod 9663676416), clock 30, endpoint 113240927 + 129140163 z. -/
def route1380 : Chain :=
  ⟨⟨8473922002, 9663676416⟩, 30, [], 30⟩

theorem line1380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8473922002 9663676416 :=
  path (face J) hinv route1380 (by decide +kernel)

/-- n = 7355951 (mod 8388608): B = 8474055634 (mod 9663676416), clock 30, endpoint 1019184410 + 1162261467 z. -/
def route1381 : Chain :=
  ⟨⟨8474055634, 9663676416⟩, 30, [], 30⟩

theorem line1381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8474055634 9663676416 :=
  path (face J) hinv route1381 (by decide +kernel)

/-- n = 7355999 (mod 8388608): B = 8474110930 (mod 9663676416), clock 30, endpoint 3057573179 + 3486784401 z. -/
def route1382 : Chain :=
  ⟨⟨8474110930, 9663676416⟩, 30, [], 30⟩

theorem line1382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8474110930 9663676416 :=
  path (face J) hinv route1382 (by decide +kernel)

/-- n = 7356152 (mod 8388608): B = 8474287186 (mod 9663676416), clock 30, endpoint 339737420 + 387420489 z. -/
def route1383 : Chain :=
  ⟨⟨8474287186, 9663676416⟩, 30, [], 30⟩

theorem line1383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8474287186 9663676416 :=
  path (face J) hinv route1383 (by decide +kernel)

/-- n = 7356153 (mod 8388608): B = 8474288338 (mod 9663676416), clock 30, endpoint 113245823 + 129140163 z. -/
def route1384 : Chain :=
  ⟨⟨8474288338, 9663676416⟩, 30, [], 30⟩

theorem line1384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8474288338 9663676416 :=
  path (face J) hinv route1384 (by decide +kernel)

/-- n = 7357424 (mod 8388608): B = 8475752530 (mod 9663676416), clock 30, endpoint 113265389 + 129140163 z. -/
def route1385 : Chain :=
  ⟨⟨8475752530, 9663676416⟩, 30, [], 30⟩

theorem line1385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8475752530 9663676416 :=
  path (face J) hinv route1385 (by decide +kernel)

/-- n = 7357847 (mod 8388608): B = 8476239826 (mod 9663676416), clock 30, endpoint 339815702 + 387420489 z. -/
def route1386 : Chain :=
  ⟨⟨8476239826, 9663676416⟩, 30, [], 30⟩

theorem line1386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8476239826 9663676416 :=
  path (face J) hinv route1386 (by decide +kernel)

/-- n = 7358016 (mod 8388608): B = 8476434514 (mod 9663676416), clock 30, endpoint 1019470520 + 1162261467 z. -/
def route1387 : Chain :=
  ⟨⟨8476434514, 9663676416⟩, 30, [], 30⟩

theorem line1387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8476434514 9663676416 :=
  path (face J) hinv route1387 (by decide +kernel)

/-- n = 7358120 (mod 8388608): B = 8476554322 (mod 9663676416), clock 30, endpoint 339828311 + 387420489 z. -/
def route1388 : Chain :=
  ⟨⟨8476554322, 9663676416⟩, 30, [], 30⟩

theorem line1388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8476554322 9663676416 :=
  path (face J) hinv route1388 (by decide +kernel)

/-- n = 7359552 (mod 8388608): B = 8478203986 (mod 9663676416), clock 30, endpoint 113298149 + 129140163 z. -/
def route1389 : Chain :=
  ⟨⟨8478203986, 9663676416⟩, 30, [], 30⟩

theorem line1389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8478203986 9663676416 :=
  path (face J) hinv route1389 (by decide +kernel)

/-- n = 7359785 (mod 8388608): B = 8478472402 (mod 9663676416), clock 30, endpoint 339905207 + 387420489 z. -/
def route1390 : Chain :=
  ⟨⟨8478472402, 9663676416⟩, 30, [], 30⟩

theorem line1390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8478472402 9663676416 :=
  path (face J) hinv route1390 (by decide +kernel)

/-- n = 7360089 (mod 8388608): B = 8478822610 (mod 9663676416), clock 30, endpoint 339919247 + 387420489 z. -/
def route1391 : Chain :=
  ⟨⟨8478822610, 9663676416⟩, 30, [], 30⟩

theorem line1391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8478822610 9663676416 :=
  path (face J) hinv route1391 (by decide +kernel)

/-- n = 7361431 (mod 8388608): B = 8480368594 (mod 9663676416), clock 30, endpoint 1019943677 + 1162261467 z. -/
def route1392 : Chain :=
  ⟨⟨8480368594, 9663676416⟩, 30, [], 30⟩

theorem line1392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8480368594 9663676416 :=
  path (face J) hinv route1392 (by decide +kernel)

/-- n = 7361495 (mod 8388608): B = 8480442322 (mod 9663676416), clock 30, endpoint 339984182 + 387420489 z. -/
def route1393 : Chain :=
  ⟨⟨8480442322, 9663676416⟩, 30, [], 30⟩

theorem line1393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8480442322 9663676416 :=
  path (face J) hinv route1393 (by decide +kernel)

/-- n = 7361921 (mod 8388608): B = 8480933074 (mod 9663676416), clock 30, endpoint 340003856 + 387420489 z. -/
def route1394 : Chain :=
  ⟨⟨8480933074, 9663676416⟩, 30, [], 30⟩

theorem line1394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8480933074 9663676416 :=
  path (face J) hinv route1394 (by decide +kernel)

/-- n = 7362442 (mod 8388608): B = 8481533266 (mod 9663676416), clock 30, endpoint 1020083753 + 1162261467 z. -/
def route1395 : Chain :=
  ⟨⟨8481533266, 9663676416⟩, 30, [], 30⟩

theorem line1395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8481533266 9663676416 :=
  path (face J) hinv route1395 (by decide +kernel)

/-- n = 7362518 (mod 8388608): B = 8481620818 (mod 9663676416), clock 30, endpoint 1020094283 + 1162261467 z. -/
def route1396 : Chain :=
  ⟨⟨8481620818, 9663676416⟩, 30, [], 30⟩

theorem line1396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8481620818 9663676416 :=
  path (face J) hinv route1396 (by decide +kernel)

/-- n = 7362566 (mod 8388608): B = 8481676114 (mod 9663676416), clock 30, endpoint 340033646 + 387420489 z. -/
def route1397 : Chain :=
  ⟨⟨8481676114, 9663676416⟩, 30, [], 30⟩

theorem line1397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8481676114 9663676416 :=
  path (face J) hinv route1397 (by decide +kernel)

/-- n = 7362926 (mod 8388608): B = 8482090834 (mod 9663676416), clock 30, endpoint 1020150812 + 1162261467 z. -/
def route1398 : Chain :=
  ⟨⟨8482090834, 9663676416⟩, 30, [], 30⟩

theorem line1398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8482090834 9663676416 :=
  path (face J) hinv route1398 (by decide +kernel)

/-- n = 7362974 (mod 8388608): B = 8482146130 (mod 9663676416), clock 30, endpoint 1020157463 + 1162261467 z. -/
def route1399 : Chain :=
  ⟨⟨8482146130, 9663676416⟩, 30, [], 30⟩

theorem line1399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8482146130 9663676416 :=
  path (face J) hinv route1399 (by decide +kernel)

/-- n = 7363126 (mod 8388608): B = 8482321234 (mod 9663676416), clock 30, endpoint 1020178523 + 1162261467 z. -/
def route1400 : Chain :=
  ⟨⟨8482321234, 9663676416⟩, 30, [], 30⟩

theorem line1400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8482321234 9663676416 :=
  path (face J) hinv route1400 (by decide +kernel)

/-- n = 7363175 (mod 8388608): B = 8482377682 (mod 9663676416), clock 30, endpoint 340061771 + 387420489 z. -/
def route1401 : Chain :=
  ⟨⟨8482377682, 9663676416⟩, 30, [], 30⟩

theorem line1401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8482377682 9663676416 :=
  path (face J) hinv route1401 (by decide +kernel)

/-- n = 7363230 (mod 8388608): B = 8482441042 (mod 9663676416), clock 30, endpoint 1020192932 + 1162261467 z. -/
def route1402 : Chain :=
  ⟨⟨8482441042, 9663676416⟩, 30, [], 30⟩

theorem line1402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8482441042 9663676416 :=
  path (face J) hinv route1402 (by decide +kernel)

/-- n = 7363327 (mod 8388608): B = 8482552786 (mod 9663676416), clock 30, endpoint 340068791 + 387420489 z. -/
def route1403 : Chain :=
  ⟨⟨8482552786, 9663676416⟩, 30, [], 30⟩

theorem line1403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8482552786 9663676416 :=
  path (face J) hinv route1403 (by decide +kernel)

/-- n = 7363407 (mod 8388608): B = 8482644946 (mod 9663676416), clock 30, endpoint 9181957115 + 10460353203 z. -/
def route1404 : Chain :=
  ⟨⟨8482644946, 9663676416⟩, 30, [], 30⟩

theorem line1404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8482644946 9663676416 :=
  path (face J) hinv route1404 (by decide +kernel)

/-- n = 7363768 (mod 8388608): B = 8483060818 (mod 9663676416), clock 30, endpoint 340089158 + 387420489 z. -/
def route1405 : Chain :=
  ⟨⟨8483060818, 9663676416⟩, 30, [], 30⟩

theorem line1405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8483060818 9663676416 :=
  path (face J) hinv route1405 (by decide +kernel)

/-- n = 7363813 (mod 8388608): B = 8483112658 (mod 9663676416), clock 30, endpoint 340091237 + 387420489 z. -/
def route1406 : Chain :=
  ⟨⟨8483112658, 9663676416⟩, 30, [], 30⟩

theorem line1406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8483112658 9663676416 :=
  path (face J) hinv route1406 (by decide +kernel)

/-- n = 7363882 (mod 8388608): B = 8483192146 (mod 9663676416), clock 30, endpoint 340094423 + 387420489 z. -/
def route1407 : Chain :=
  ⟨⟨8483192146, 9663676416⟩, 30, [], 30⟩

theorem line1407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8483192146 9663676416 :=
  path (face J) hinv route1407 (by decide +kernel)

/-- n = 7364201 (mod 8388608): B = 8483559634 (mod 9663676416), clock 30, endpoint 340109156 + 387420489 z. -/
def route1408 : Chain :=
  ⟨⟨8483559634, 9663676416⟩, 30, [], 30⟩

theorem line1408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8483559634 9663676416 :=
  path (face J) hinv route1408 (by decide +kernel)

/-- n = 7364338 (mod 8388608): B = 8483717458 (mod 9663676416), clock 30, endpoint 340115483 + 387420489 z. -/
def route1409 : Chain :=
  ⟨⟨8483717458, 9663676416⟩, 30, [], 30⟩

theorem line1409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8483717458 9663676416 :=
  path (face J) hinv route1409 (by decide +kernel)

/-- n = 7364565 (mod 8388608): B = 8483978962 (mod 9663676416), clock 30, endpoint 1020377900 + 1162261467 z. -/
def route1410 : Chain :=
  ⟨⟨8483978962, 9663676416⟩, 30, [], 30⟩

theorem line1410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8483978962 9663676416 :=
  path (face J) hinv route1410 (by decide +kernel)

/-- n = 7364581 (mod 8388608): B = 8483997394 (mod 9663676416), clock 30, endpoint 340126706 + 387420489 z. -/
def route1411 : Chain :=
  ⟨⟨8483997394, 9663676416⟩, 30, [], 30⟩

theorem line1411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8483997394 9663676416 :=
  path (face J) hinv route1411 (by decide +kernel)

/-- n = 7365250 (mod 8388608): B = 8484768082 (mod 9663676416), clock 30, endpoint 340157603 + 387420489 z. -/
def route1412 : Chain :=
  ⟨⟨8484768082, 9663676416⟩, 30, [], 30⟩

theorem line1412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8484768082 9663676416 :=
  path (face J) hinv route1412 (by decide +kernel)

/-- n = 7365497 (mod 8388608): B = 8485052626 (mod 9663676416), clock 30, endpoint 4199618 + 4782969 z. -/
def route1413 : Chain :=
  ⟨⟨8485052626, 9663676416⟩, 30, [], 30⟩

theorem line1413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8485052626 9663676416 :=
  path (face J) hinv route1413 (by decide +kernel)

/-- n = 7365592 (mod 8388608): B = 8485162066 (mod 9663676416), clock 30, endpoint 340173398 + 387420489 z. -/
def route1414 : Chain :=
  ⟨⟨8485162066, 9663676416⟩, 30, [], 30⟩

theorem line1414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8485162066 9663676416 :=
  path (face J) hinv route1414 (by decide +kernel)

/-- n = 7366357 (mod 8388608): B = 8486043346 (mod 9663676416), clock 30, endpoint 340208729 + 387420489 z. -/
def route1415 : Chain :=
  ⟨⟨8486043346, 9663676416⟩, 30, [], 30⟩

theorem line1415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8486043346 9663676416 :=
  path (face J) hinv route1415 (by decide +kernel)

/-- n = 7366651 (mod 8388608): B = 8486382034 (mod 9663676416), clock 30, endpoint 113407436 + 129140163 z. -/
def route1416 : Chain :=
  ⟨⟨8486382034, 9663676416⟩, 30, [], 30⟩

theorem line1416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8486382034 9663676416 :=
  path (face J) hinv route1416 (by decide +kernel)

/-- n = 7366891 (mod 8388608): B = 8486658514 (mod 9663676416), clock 30, endpoint 340233392 + 387420489 z. -/
def route1417 : Chain :=
  ⟨⟨8486658514, 9663676416⟩, 30, [], 30⟩

theorem line1417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8486658514 9663676416 :=
  path (face J) hinv route1417 (by decide +kernel)

/-- n = 7367401 (mod 8388608): B = 8487246034 (mod 9663676416), clock 30, endpoint 340256945 + 387420489 z. -/
def route1418 : Chain :=
  ⟨⟨8487246034, 9663676416⟩, 30, [], 30⟩

theorem line1418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8487246034 9663676416 :=
  path (face J) hinv route1418 (by decide +kernel)

/-- n = 7368133 (mod 8388608): B = 8488089298 (mod 9663676416), clock 30, endpoint 113430251 + 129140163 z. -/
def route1419 : Chain :=
  ⟨⟨8488089298, 9663676416⟩, 30, [], 30⟩

theorem line1419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8488089298 9663676416 :=
  path (face J) hinv route1419 (by decide +kernel)

/-- n = 7368534 (mod 8388608): B = 8488551250 (mod 9663676416), clock 30, endpoint 3062783441 + 3486784401 z. -/
def route1420 : Chain :=
  ⟨⟨8488551250, 9663676416⟩, 30, [], 30⟩

theorem line1420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8488551250 9663676416 :=
  path (face J) hinv route1420 (by decide +kernel)

/-- n = 7368815 (mod 8388608): B = 8488874962 (mod 9663676416), clock 30, endpoint 3062900243 + 3486784401 z. -/
def route1421 : Chain :=
  ⟨⟨8488874962, 9663676416⟩, 30, [], 30⟩

theorem line1421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8488874962 9663676416 :=
  path (face J) hinv route1421 (by decide +kernel)

/-- n = 7369058 (mod 8388608): B = 8489154898 (mod 9663676416), clock 30, endpoint 340333472 + 387420489 z. -/
def route1422 : Chain :=
  ⟨⟨8489154898, 9663676416⟩, 30, [], 30⟩

theorem line1422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8489154898 9663676416 :=
  path (face J) hinv route1422 (by decide +kernel)

/-- n = 7369366 (mod 8388608): B = 8489509714 (mod 9663676416), clock 30, endpoint 1021043090 + 1162261467 z. -/
def route1423 : Chain :=
  ⟨⟨8489509714, 9663676416⟩, 30, [], 30⟩

theorem line1423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8489509714 9663676416 :=
  path (face J) hinv route1423 (by decide +kernel)

/-- n = 7369448 (mod 8388608): B = 8489604178 (mod 9663676416), clock 30, endpoint 37816832 + 43046721 z. -/
def route1424 : Chain :=
  ⟨⟨8489604178, 9663676416⟩, 30, [], 30⟩

theorem line1424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8489604178 9663676416 :=
  path (face J) hinv route1424 (by decide +kernel)

/-- n = 7369790 (mod 8388608): B = 8489998162 (mod 9663676416), clock 30, endpoint 37818587 + 43046721 z. -/
def route1425 : Chain :=
  ⟨⟨8489998162, 9663676416⟩, 30, [], 30⟩

theorem line1425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8489998162 9663676416 :=
  path (face J) hinv route1425 (by decide +kernel)

/-- n = 7369970 (mod 8388608): B = 8490205522 (mod 9663676416), clock 30, endpoint 340375592 + 387420489 z. -/
def route1426 : Chain :=
  ⟨⟨8490205522, 9663676416⟩, 30, [], 30⟩

theorem line1426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8490205522 9663676416 :=
  path (face J) hinv route1426 (by decide +kernel)

/-- n = 7370050 (mod 8388608): B = 8490297682 (mod 9663676416), clock 30, endpoint 1021137860 + 1162261467 z. -/
def route1427 : Chain :=
  ⟨⟨8490297682, 9663676416⟩, 30, [], 30⟩

theorem line1427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8490297682 9663676416 :=
  path (face J) hinv route1427 (by decide +kernel)

/-- n = 7370225 (mod 8388608): B = 8490499282 (mod 9663676416), clock 30, endpoint 1021162106 + 1162261467 z. -/
def route1428 : Chain :=
  ⟨⟨8490499282, 9663676416⟩, 30, [], 30⟩

theorem line1428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8490499282 9663676416 :=
  path (face J) hinv route1428 (by decide +kernel)

/-- n = 7370350 (mod 8388608): B = 8490643282 (mod 9663676416), clock 30, endpoint 340393142 + 387420489 z. -/
def route1429 : Chain :=
  ⟨⟨8490643282, 9663676416⟩, 30, [], 30⟩

theorem line1429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8490643282 9663676416 :=
  path (face J) hinv route1429 (by decide +kernel)

/-- n = 7370356 (mod 8388608): B = 8490650194 (mod 9663676416), clock 30, endpoint 1021180256 + 1162261467 z. -/
def route1430 : Chain :=
  ⟨⟨8490650194, 9663676416⟩, 30, [], 30⟩

theorem line1430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8490650194 9663676416 :=
  path (face J) hinv route1430 (by decide +kernel)

/-- n = 7370494 (mod 8388608): B = 8490809170 (mod 9663676416), clock 30, endpoint 340399793 + 387420489 z. -/
def route1431 : Chain :=
  ⟨⟨8490809170, 9663676416⟩, 30, [], 30⟩

theorem line1431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8490809170 9663676416 :=
  path (face J) hinv route1431 (by decide +kernel)

/-- n = 7371038 (mod 8388608): B = 8491435858 (mod 9663676416), clock 30, endpoint 1021274750 + 1162261467 z. -/
def route1432 : Chain :=
  ⟨⟨8491435858, 9663676416⟩, 30, [], 30⟩

theorem line1432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8491435858 9663676416 :=
  path (face J) hinv route1432 (by decide +kernel)

/-- n = 7371190 (mod 8388608): B = 8491610962 (mod 9663676416), clock 30, endpoint 1021295810 + 1162261467 z. -/
def route1433 : Chain :=
  ⟨⟨8491610962, 9663676416⟩, 30, [], 30⟩

theorem line1433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8491610962 9663676416 :=
  path (face J) hinv route1433 (by decide +kernel)

/-- n = 7371277 (mod 8388608): B = 8491711186 (mod 9663676416), clock 30, endpoint 340435955 + 387420489 z. -/
def route1434 : Chain :=
  ⟨⟨8491711186, 9663676416⟩, 30, [], 30⟩

theorem line1434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8491711186 9663676416 :=
  path (face J) hinv route1434 (by decide +kernel)

/-- n = 7371555 (mod 8388608): B = 8492031442 (mod 9663676416), clock 30, endpoint 1021346381 + 1162261467 z. -/
def route1435 : Chain :=
  ⟨⟨8492031442, 9663676416⟩, 30, [], 30⟩

theorem line1435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8492031442 9663676416 :=
  path (face J) hinv route1435 (by decide +kernel)

/-- n = 7371559 (mod 8388608): B = 8492036050 (mod 9663676416), clock 30, endpoint 3064040804 + 3486784401 z. -/
def route1436 : Chain :=
  ⟨⟨8492036050, 9663676416⟩, 30, [], 30⟩

theorem line1436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8492036050 9663676416 :=
  path (face J) hinv route1436 (by decide +kernel)

/-- n = 7371870 (mod 8388608): B = 8492394322 (mod 9663676416), clock 30, endpoint 340463342 + 387420489 z. -/
def route1437 : Chain :=
  ⟨⟨8492394322, 9663676416⟩, 30, [], 30⟩

theorem line1437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8492394322 9663676416 :=
  path (face J) hinv route1437 (by decide +kernel)

/-- n = 7372083 (mod 8388608): B = 8492639698 (mod 9663676416), clock 30, endpoint 340473179 + 387420489 z. -/
def route1438 : Chain :=
  ⟨⟨8492639698, 9663676416⟩, 30, [], 30⟩

theorem line1438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8492639698 9663676416 :=
  path (face J) hinv route1438 (by decide +kernel)

/-- n = 7372391 (mod 8388608): B = 8492994514 (mod 9663676416), clock 30, endpoint 1021462211 + 1162261467 z. -/
def route1439 : Chain :=
  ⟨⟨8492994514, 9663676416⟩, 30, [], 30⟩

theorem line1439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8492994514 9663676416 :=
  path (face J) hinv route1439 (by decide +kernel)

/-- n = 7372748 (mod 8388608): B = 8493405778 (mod 9663676416), clock 30, endpoint 1021511675 + 1162261467 z. -/
def route1440 : Chain :=
  ⟨⟨8493405778, 9663676416⟩, 30, [], 30⟩

theorem line1440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8493405778 9663676416 :=
  path (face J) hinv route1440 (by decide +kernel)

/-- n = 7373552 (mod 8388608): B = 8494331986 (mod 9663676416), clock 30, endpoint 37837892 + 43046721 z. -/
def route1441 : Chain :=
  ⟨⟨8494331986, 9663676416⟩, 30, [], 30⟩

theorem line1441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8494331986 9663676416 :=
  path (face J) hinv route1441 (by decide +kernel)

/-- n = 7373810 (mod 8388608): B = 8494629202 (mod 9663676416), clock 30, endpoint 1021658816 + 1162261467 z. -/
def route1442 : Chain :=
  ⟨⟨8494629202, 9663676416⟩, 30, [], 30⟩

theorem line1442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8494629202 9663676416 :=
  path (face J) hinv route1442 (by decide +kernel)

/-- n = 7374168 (mod 8388608): B = 8495041618 (mod 9663676416), clock 30, endpoint 113523158 + 129140163 z. -/
def route1443 : Chain :=
  ⟨⟨8495041618, 9663676416⟩, 30, [], 30⟩

theorem line1443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8495041618 9663676416 :=
  path (face J) hinv route1443 (by decide +kernel)

/-- n = 7374318 (mod 8388608): B = 8495214418 (mod 9663676416), clock 30, endpoint 3065187602 + 3486784401 z. -/
def route1444 : Chain :=
  ⟨⟨8495214418, 9663676416⟩, 30, [], 30⟩

theorem line1444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8495214418 9663676416 :=
  path (face J) hinv route1444 (by decide +kernel)

/-- n = 7374807 (mod 8388608): B = 8495777746 (mod 9663676416), clock 30, endpoint 3065390858 + 3486784401 z. -/
def route1445 : Chain :=
  ⟨⟨8495777746, 9663676416⟩, 30, [], 30⟩

theorem line1445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8495777746 9663676416 :=
  path (face J) hinv route1445 (by decide +kernel)

/-- n = 7375410 (mod 8388608): B = 8496472402 (mod 9663676416), clock 30, endpoint 3065641499 + 3486784401 z. -/
def route1446 : Chain :=
  ⟨⟨8496472402, 9663676416⟩, 30, [], 30⟩

theorem line1446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8496472402 9663676416 :=
  path (face J) hinv route1446 (by decide +kernel)

/-- n = 7375878 (mod 8388608): B = 8497011538 (mod 9663676416), clock 30, endpoint 113549483 + 129140163 z. -/
def route1447 : Chain :=
  ⟨⟨8497011538, 9663676416⟩, 30, [], 30⟩

theorem line1447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8497011538 9663676416 :=
  path (face J) hinv route1447 (by decide +kernel)

/-- n = 7376104 (mod 8388608): B = 8497271890 (mod 9663676416), clock 30, endpoint 3065929967 + 3486784401 z. -/
def route1448 : Chain :=
  ⟨⟨8497271890, 9663676416⟩, 30, [], 30⟩

theorem line1448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8497271890 9663676416 :=
  path (face J) hinv route1448 (by decide +kernel)

/-- n = 7377023 (mod 8388608): B = 8498330578 (mod 9663676416), clock 30, endpoint 340701329 + 387420489 z. -/
def route1449 : Chain :=
  ⟨⟨8498330578, 9663676416⟩, 30, [], 30⟩

theorem line1449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8498330578 9663676416 :=
  path (face J) hinv route1449 (by decide +kernel)

/-- n = 7377037 (mod 8388608): B = 8498346706 (mod 9663676416), clock 30, endpoint 340701977 + 387420489 z. -/
def route1450 : Chain :=
  ⟨⟨8498346706, 9663676416⟩, 30, [], 30⟩

theorem line1450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8498346706 9663676416 :=
  path (face J) hinv route1450 (by decide +kernel)

/-- n = 7377343 (mod 8388608): B = 8498699218 (mod 9663676416), clock 30, endpoint 3066444965 + 3486784401 z. -/
def route1451 : Chain :=
  ⟨⟨8498699218, 9663676416⟩, 30, [], 30⟩

theorem line1451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8498699218 9663676416 :=
  path (face J) hinv route1451 (by decide +kernel)

/-- n = 7377669 (mod 8388608): B = 8499074770 (mod 9663676416), clock 30, endpoint 340731164 + 387420489 z. -/
def route1452 : Chain :=
  ⟨⟨8499074770, 9663676416⟩, 30, [], 30⟩

theorem line1452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8499074770 9663676416 :=
  path (face J) hinv route1452 (by decide +kernel)

/-- n = 7378479 (mod 8388608): B = 8500007890 (mod 9663676416), clock 30, endpoint 1022305718 + 1162261467 z. -/
def route1453 : Chain :=
  ⟨⟨8500007890, 9663676416⟩, 30, [], 30⟩

theorem line1453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8500007890 9663676416 :=
  path (face J) hinv route1453 (by decide +kernel)

/-- n = 7378834 (mod 8388608): B = 8500416850 (mod 9663676416), clock 30, endpoint 1022354903 + 1162261467 z. -/
def route1454 : Chain :=
  ⟨⟨8500416850, 9663676416⟩, 30, [], 30⟩

theorem line1454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8500416850 9663676416 :=
  path (face J) hinv route1454 (by decide +kernel)

/-- n = 7379049 (mod 8388608): B = 8500664530 (mod 9663676416), clock 30, endpoint 1022384693 + 1162261467 z. -/
def route1455 : Chain :=
  ⟨⟨8500664530, 9663676416⟩, 30, [], 30⟩

theorem line1455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8500664530 9663676416 :=
  path (face J) hinv route1455 (by decide +kernel)

/-- n = 7379110 (mod 8388608): B = 8500734802 (mod 9663676416), clock 30, endpoint 1022393144 + 1162261467 z. -/
def route1456 : Chain :=
  ⟨⟨8500734802, 9663676416⟩, 30, [], 30⟩

theorem line1456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8500734802 9663676416 :=
  path (face J) hinv route1456 (by decide +kernel)

/-- n = 7379186 (mod 8388608): B = 8500822354 (mod 9663676416), clock 30, endpoint 1022403674 + 1162261467 z. -/
def route1457 : Chain :=
  ⟨⟨8500822354, 9663676416⟩, 30, [], 30⟩

theorem line1457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8500822354 9663676416 :=
  path (face J) hinv route1457 (by decide +kernel)

/-- n = 7379338 (mod 8388608): B = 8500997458 (mod 9663676416), clock 30, endpoint 1022424734 + 1162261467 z. -/
def route1458 : Chain :=
  ⟨⟨8500997458, 9663676416⟩, 30, [], 30⟩

theorem line1458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8500997458 9663676416 :=
  path (face J) hinv route1458 (by decide +kernel)

/-- n = 7379379 (mod 8388608): B = 8501044690 (mod 9663676416), clock 30, endpoint 340810139 + 387420489 z. -/
def route1459 : Chain :=
  ⟨⟨8501044690, 9663676416⟩, 30, [], 30⟩

theorem line1459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8501044690 9663676416 :=
  path (face J) hinv route1459 (by decide +kernel)

/-- n = 7379607 (mod 8388608): B = 8501307346 (mod 9663676416), clock 30, endpoint 340820669 + 387420489 z. -/
def route1460 : Chain :=
  ⟨⟨8501307346, 9663676416⟩, 30, [], 30⟩

theorem line1460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8501307346 9663676416 :=
  path (face J) hinv route1460 (by decide +kernel)

/-- n = 7379608 (mod 8388608): B = 8501308498 (mod 9663676416), clock 30, endpoint 3067386428 + 3486784401 z. -/
def route1461 : Chain :=
  ⟨⟨8501308498, 9663676416⟩, 30, [], 30⟩

theorem line1461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8501308498 9663676416 :=
  path (face J) hinv route1461 (by decide +kernel)

/-- n = 7379790 (mod 8388608): B = 8501518162 (mod 9663676416), clock 30, endpoint 340829120 + 387420489 z. -/
def route1462 : Chain :=
  ⟨⟨8501518162, 9663676416⟩, 30, [], 30⟩

theorem line1462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8501518162 9663676416 :=
  path (face J) hinv route1462 (by decide +kernel)

/-- n = 7380056 (mod 8388608): B = 8501824594 (mod 9663676416), clock 30, endpoint 340841405 + 387420489 z. -/
def route1463 : Chain :=
  ⟨⟨8501824594, 9663676416⟩, 30, [], 30⟩

theorem line1463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8501824594 9663676416 :=
  path (face J) hinv route1463 (by decide +kernel)

/-- n = 7380170 (mod 8388608): B = 8501955922 (mod 9663676416), clock 30, endpoint 340846670 + 387420489 z. -/
def route1464 : Chain :=
  ⟨⟨8501955922, 9663676416⟩, 30, [], 30⟩

theorem line1464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8501955922 9663676416 :=
  path (face J) hinv route1464 (by decide +kernel)

/-- n = 7380439 (mod 8388608): B = 8502265810 (mod 9663676416), clock 30, endpoint 3067731839 + 3486784401 z. -/
def route1465 : Chain :=
  ⟨⟨8502265810, 9663676416⟩, 30, [], 30⟩

theorem line1465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8502265810 9663676416 :=
  path (face J) hinv route1465 (by decide +kernel)

/-- n = 7380734 (mod 8388608): B = 8502605650 (mod 9663676416), clock 30, endpoint 1022618153 + 1162261467 z. -/
def route1466 : Chain :=
  ⟨⟨8502605650, 9663676416⟩, 30, [], 30⟩

theorem line1466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8502605650 9663676416 :=
  path (face J) hinv route1466 (by decide +kernel)

/-- n = 7380955 (mod 8388608): B = 8502860242 (mod 9663676416), clock 30, endpoint 37875881 + 43046721 z. -/
def route1467 : Chain :=
  ⟨⟨8502860242, 9663676416⟩, 30, [], 30⟩

theorem line1467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8502860242 9663676416 :=
  path (face J) hinv route1467 (by decide +kernel)

/-- n = 7381162 (mod 8388608): B = 8503098706 (mod 9663676416), clock 30, endpoint 3068032358 + 3486784401 z. -/
def route1468 : Chain :=
  ⟨⟨8503098706, 9663676416⟩, 30, [], 30⟩

theorem line1468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8503098706 9663676416 :=
  path (face J) hinv route1468 (by decide +kernel)

/-- n = 7381550 (mod 8388608): B = 8503545682 (mod 9663676416), clock 30, endpoint 9204580901 + 10460353203 z. -/
def route1469 : Chain :=
  ⟨⟨8503545682, 9663676416⟩, 30, [], 30⟩

theorem line1469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8503545682 9663676416 :=
  path (face J) hinv route1469 (by decide +kernel)

/-- n = 7382189 (mod 8388608): B = 8504281810 (mod 9663676416), clock 30, endpoint 340939916 + 387420489 z. -/
def route1470 : Chain :=
  ⟨⟨8504281810, 9663676416⟩, 30, [], 30⟩

theorem line1470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8504281810 9663676416 :=
  path (face J) hinv route1470 (by decide +kernel)

/-- n = 7382408 (mod 8388608): B = 8504534098 (mod 9663676416), clock 30, endpoint 1022850089 + 1162261467 z. -/
def route1471 : Chain :=
  ⟨⟨8504534098, 9663676416⟩, 30, [], 30⟩

theorem line1471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8504534098 9663676416 :=
  path (face J) hinv route1471 (by decide +kernel)

/-- n = 7382887 (mod 8388608): B = 8505085906 (mod 9663676416), clock 30, endpoint 1022916458 + 1162261467 z. -/
def route1472 : Chain :=
  ⟨⟨8505085906, 9663676416⟩, 30, [], 30⟩

theorem line1472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8505085906 9663676416 :=
  path (face J) hinv route1472 (by decide +kernel)

/-- n = 7383407 (mod 8388608): B = 8505684946 (mod 9663676416), clock 30, endpoint 340996169 + 387420489 z. -/
def route1473 : Chain :=
  ⟨⟨8505684946, 9663676416⟩, 30, [], 30⟩

theorem line1473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8505684946 9663676416 :=
  path (face J) hinv route1473 (by decide +kernel)

/-- n = 7383412 (mod 8388608): B = 8505690706 (mod 9663676416), clock 30, endpoint 1022989196 + 1162261467 z. -/
def route1474 : Chain :=
  ⟨⟨8505690706, 9663676416⟩, 30, [], 30⟩

theorem line1474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8505690706 9663676416 :=
  path (face J) hinv route1474 (by decide +kernel)

/-- n = 7383827 (mod 8388608): B = 8506168786 (mod 9663676416), clock 30, endpoint 113671856 + 129140163 z. -/
def route1475 : Chain :=
  ⟨⟨8506168786, 9663676416⟩, 30, [], 30⟩

theorem line1475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8506168786 9663676416 :=
  path (face J) hinv route1475 (by decide +kernel)

/-- n = 7383982 (mod 8388608): B = 8506347346 (mod 9663676416), clock 30, endpoint 1023068171 + 1162261467 z. -/
def route1476 : Chain :=
  ⟨⟨8506347346, 9663676416⟩, 30, [], 30⟩

theorem line1476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8506347346 9663676416 :=
  path (face J) hinv route1476 (by decide +kernel)

/-- n = 7384200 (mod 8388608): B = 8506598482 (mod 9663676416), clock 30, endpoint 1023098375 + 1162261467 z. -/
def route1477 : Chain :=
  ⟨⟨8506598482, 9663676416⟩, 30, [], 30⟩

theorem line1477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8506598482 9663676416 :=
  path (face J) hinv route1477 (by decide +kernel)

/-- n = 7384312 (mod 8388608): B = 8506727506 (mod 9663676416), clock 30, endpoint 341037965 + 387420489 z. -/
def route1478 : Chain :=
  ⟨⟨8506727506, 9663676416⟩, 30, [], 30⟩

theorem line1478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8506727506 9663676416 :=
  path (face J) hinv route1478 (by decide +kernel)

/-- n = 7384411 (mod 8388608): B = 8506841554 (mod 9663676416), clock 30, endpoint 113680847 + 129140163 z. -/
def route1479 : Chain :=
  ⟨⟨8506841554, 9663676416⟩, 30, [], 30⟩

theorem line1479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8506841554 9663676416 :=
  path (face J) hinv route1479 (by decide +kernel)

/-- n = 7384440 (mod 8388608): B = 8506874962 (mod 9663676416), clock 30, endpoint 341043878 + 387420489 z. -/
def route1480 : Chain :=
  ⟨⟨8506874962, 9663676416⟩, 30, [], 30⟩

theorem line1480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8506874962 9663676416 :=
  path (face J) hinv route1480 (by decide +kernel)

/-- n = 7384466 (mod 8388608): B = 8506904914 (mod 9663676416), clock 30, endpoint 1023135230 + 1162261467 z. -/
def route1481 : Chain :=
  ⟨⟨8506904914, 9663676416⟩, 30, [], 30⟩

theorem line1481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8506904914 9663676416 :=
  path (face J) hinv route1481 (by decide +kernel)

/-- n = 7384723 (mod 8388608): B = 8507200978 (mod 9663676416), clock 30, endpoint 3069512516 + 3486784401 z. -/
def route1482 : Chain :=
  ⟨⟨8507200978, 9663676416⟩, 30, [], 30⟩

theorem line1482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8507200978 9663676416 :=
  path (face J) hinv route1482 (by decide +kernel)

/-- n = 7384898 (mod 8388608): B = 8507402578 (mod 9663676416), clock 30, endpoint 3069585254 + 3486784401 z. -/
def route1483 : Chain :=
  ⟨⟨8507402578, 9663676416⟩, 30, [], 30⟩

theorem line1483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8507402578 9663676416 :=
  path (face J) hinv route1483 (by decide +kernel)

/-- n = 7384970 (mod 8388608): B = 8507485522 (mod 9663676416), clock 30, endpoint 1023205061 + 1162261467 z. -/
def route1484 : Chain :=
  ⟨⟨8507485522, 9663676416⟩, 30, [], 30⟩

theorem line1484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8507485522 9663676416 :=
  path (face J) hinv route1484 (by decide +kernel)

/-- n = 7385072 (mod 8388608): B = 8507603026 (mod 9663676416), clock 30, endpoint 341073065 + 387420489 z. -/
def route1485 : Chain :=
  ⟨⟨8507603026, 9663676416⟩, 30, [], 30⟩

theorem line1485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8507603026 9663676416 :=
  path (face J) hinv route1485 (by decide +kernel)

/-- n = 7385559 (mod 8388608): B = 8508164050 (mod 9663676416), clock 30, endpoint 3069860006 + 3486784401 z. -/
def route1486 : Chain :=
  ⟨⟨8508164050, 9663676416⟩, 30, [], 30⟩

theorem line1486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8508164050 9663676416 :=
  path (face J) hinv route1486 (by decide +kernel)

/-- n = 7385802 (mod 8388608): B = 8508443986 (mod 9663676416), clock 30, endpoint 341106779 + 387420489 z. -/
def route1487 : Chain :=
  ⟨⟨8508443986, 9663676416⟩, 30, [], 30⟩

theorem line1487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8508443986 9663676416 :=
  path (face J) hinv route1487 (by decide +kernel)

/-- n = 7386131 (mod 8388608): B = 8508822994 (mod 9663676416), clock 30, endpoint 113707325 + 129140163 z. -/
def route1488 : Chain :=
  ⟨⟨8508822994, 9663676416⟩, 30, [], 30⟩

theorem line1488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8508822994 9663676416 :=
  path (face J) hinv route1488 (by decide +kernel)

/-- n = 7386359 (mod 8388608): B = 8509085650 (mod 9663676416), clock 30, endpoint 113710835 + 129140163 z. -/
def route1489 : Chain :=
  ⟨⟨8509085650, 9663676416⟩, 30, [], 30⟩

theorem line1489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8509085650 9663676416 :=
  path (face J) hinv route1489 (by decide +kernel)

/-- n = 7386562 (mod 8388608): B = 8509319506 (mod 9663676416), clock 30, endpoint 341141879 + 387420489 z. -/
def route1490 : Chain :=
  ⟨⟨8509319506, 9663676416⟩, 30, [], 30⟩

theorem line1490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8509319506 9663676416 :=
  path (face J) hinv route1490 (by decide +kernel)

/-- n = 7387157 (mod 8388608): B = 8510004946 (mod 9663676416), clock 30, endpoint 113723120 + 129140163 z. -/
def route1491 : Chain :=
  ⟨⟨8510004946, 9663676416⟩, 30, [], 30⟩

theorem line1491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8510004946 9663676416 :=
  path (face J) hinv route1491 (by decide +kernel)

/-- n = 7387159 (mod 8388608): B = 8510007250 (mod 9663676416), clock 30, endpoint 1023508352 + 1162261467 z. -/
def route1492 : Chain :=
  ⟨⟨8510007250, 9663676416⟩, 30, [], 30⟩

theorem line1492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8510007250 9663676416 :=
  path (face J) hinv route1492 (by decide +kernel)

/-- n = 7387187 (mod 8388608): B = 8510039506 (mod 9663676416), clock 30, endpoint 1023512231 + 1162261467 z. -/
def route1493 : Chain :=
  ⟨⟨8510039506, 9663676416⟩, 30, [], 30⟩

theorem line1493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8510039506 9663676416 :=
  path (face J) hinv route1493 (by decide +kernel)

/-- n = 7387518 (mod 8388608): B = 8510420818 (mod 9663676416), clock 30, endpoint 341186033 + 387420489 z. -/
def route1494 : Chain :=
  ⟨⟨8510420818, 9663676416⟩, 30, [], 30⟩

theorem line1494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8510420818 9663676416 :=
  path (face J) hinv route1494 (by decide +kernel)

/-- n = 7387543 (mod 8388608): B = 8510449618 (mod 9663676416), clock 30, endpoint 3070684667 + 3486784401 z. -/
def route1495 : Chain :=
  ⟨⟨8510449618, 9663676416⟩, 30, [], 30⟩

theorem line1495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8510449618 9663676416 :=
  path (face J) hinv route1495 (by decide +kernel)

/-- n = 7387727 (mod 8388608): B = 8510661586 (mod 9663676416), clock 30, endpoint 113731895 + 129140163 z. -/
def route1496 : Chain :=
  ⟨⟨8510661586, 9663676416⟩, 30, [], 30⟩

theorem line1496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8510661586 9663676416 :=
  path (face J) hinv route1496 (by decide +kernel)

/-- n = 7387823 (mod 8388608): B = 8510772178 (mod 9663676416), clock 30, endpoint 37911125 + 43046721 z. -/
def route1497 : Chain :=
  ⟨⟨8510772178, 9663676416⟩, 30, [], 30⟩

theorem line1497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8510772178 9663676416 :=
  path (face J) hinv route1497 (by decide +kernel)

/-- n = 7388375 (mod 8388608): B = 8511408082 (mod 9663676416), clock 30, endpoint 1023676832 + 1162261467 z. -/
def route1498 : Chain :=
  ⟨⟨8511408082, 9663676416⟩, 30, [], 30⟩

theorem line1498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8511408082 9663676416 :=
  path (face J) hinv route1498 (by decide +kernel)

/-- n = 7388479 (mod 8388608): B = 8511527890 (mod 9663676416), clock 30, endpoint 1023691241 + 1162261467 z. -/
def route1499 : Chain :=
  ⟨⟨8511527890, 9663676416⟩, 30, [], 30⟩

theorem line1499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8511527890 9663676416 :=
  path (face J) hinv route1499 (by decide +kernel)

/-- n = 7388515 (mod 8388608): B = 8511569362 (mod 9663676416), clock 30, endpoint 113744027 + 129140163 z. -/
def route1500 : Chain :=
  ⟨⟨8511569362, 9663676416⟩, 30, [], 30⟩

theorem line1500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8511569362 9663676416 :=
  path (face J) hinv route1500 (by decide +kernel)

/-- n = 7388552 (mod 8388608): B = 8511611986 (mod 9663676416), clock 30, endpoint 3071104064 + 3486784401 z. -/
def route1501 : Chain :=
  ⟨⟨8511611986, 9663676416⟩, 30, [], 30⟩

theorem line1501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8511611986 9663676416 :=
  path (face J) hinv route1501 (by decide +kernel)

/-- n = 7389262 (mod 8388608): B = 8512429906 (mod 9663676416), clock 30, endpoint 1023799727 + 1162261467 z. -/
def route1502 : Chain :=
  ⟨⟨8512429906, 9663676416⟩, 30, [], 30⟩

theorem line1502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8512429906 9663676416 :=
  path (face J) hinv route1502 (by decide +kernel)

/-- n = 7389642 (mod 8388608): B = 8512867666 (mod 9663676416), clock 30, endpoint 1023852377 + 1162261467 z. -/
def route1503 : Chain :=
  ⟨⟨8512867666, 9663676416⟩, 30, [], 30⟩

theorem line1503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8512867666 9663676416 :=
  path (face J) hinv route1503 (by decide +kernel)

/-- n = 7389869 (mod 8388608): B = 8513129170 (mod 9663676416), clock 30, endpoint 113764871 + 129140163 z. -/
def route1504 : Chain :=
  ⟨⟨8513129170, 9663676416⟩, 30, [], 30⟩

theorem line1504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8513129170 9663676416 :=
  path (face J) hinv route1504 (by decide +kernel)

/-- n = 7389908 (mod 8388608): B = 8513174098 (mod 9663676416), clock 30, endpoint 1023889232 + 1162261467 z. -/
def route1505 : Chain :=
  ⟨⟨8513174098, 9663676416⟩, 30, [], 30⟩

theorem line1505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8513174098 9663676416 :=
  path (face J) hinv route1505 (by decide +kernel)

/-- n = 7390342 (mod 8388608): B = 8513674066 (mod 9663676416), clock 30, endpoint 113772152 + 129140163 z. -/
def route1506 : Chain :=
  ⟨⟨8513674066, 9663676416⟩, 30, [], 30⟩

theorem line1506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8513674066 9663676416 :=
  path (face J) hinv route1506 (by decide +kernel)

/-- n = 7390468 (mod 8388608): B = 8513819218 (mod 9663676416), clock 30, endpoint 341322275 + 387420489 z. -/
def route1507 : Chain :=
  ⟨⟨8513819218, 9663676416⟩, 30, [], 30⟩

theorem line1507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8513819218 9663676416 :=
  path (face J) hinv route1507 (by decide +kernel)

/-- n = 7390872 (mod 8388608): B = 8514284626 (mod 9663676416), clock 30, endpoint 3072068390 + 3486784401 z. -/
def route1508 : Chain :=
  ⟨⟨8514284626, 9663676416⟩, 30, [], 30⟩

theorem line1508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8514284626 9663676416 :=
  path (face J) hinv route1508 (by decide +kernel)

/-- n = 7391432 (mod 8388608): B = 8514929746 (mod 9663676416), clock 30, endpoint 3072301157 + 3486784401 z. -/
def route1509 : Chain :=
  ⟨⟨8514929746, 9663676416⟩, 30, [], 30⟩

theorem line1509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8514929746 9663676416 :=
  path (face J) hinv route1509 (by decide +kernel)

/-- n = 7391501 (mod 8388608): B = 8515009234 (mod 9663676416), clock 30, endpoint 341369984 + 387420489 z. -/
def route1510 : Chain :=
  ⟨⟨8515009234, 9663676416⟩, 30, [], 30⟩

theorem line1510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8515009234 9663676416 :=
  path (face J) hinv route1510 (by decide +kernel)

/-- n = 7391557 (mod 8388608): B = 8515073746 (mod 9663676416), clock 30, endpoint 37930286 + 43046721 z. -/
def route1511 : Chain :=
  ⟨⟨8515073746, 9663676416⟩, 30, [], 30⟩

theorem line1511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8515073746 9663676416 :=
  path (face J) hinv route1511 (by decide +kernel)

/-- n = 7391604 (mod 8388608): B = 8515127890 (mod 9663676416), clock 30, endpoint 3072372650 + 3486784401 z. -/
def route1512 : Chain :=
  ⟨⟨8515127890, 9663676416⟩, 30, [], 30⟩

theorem line1512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8515127890 9663676416 :=
  path (face J) hinv route1512 (by decide +kernel)

/-- n = 7391885 (mod 8388608): B = 8515451602 (mod 9663676416), clock 30, endpoint 37931969 + 43046721 z. -/
def route1513 : Chain :=
  ⟨⟨8515451602, 9663676416⟩, 30, [], 30⟩

theorem line1513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8515451602 9663676416 :=
  path (face J) hinv route1513 (by decide +kernel)

/-- n = 7392052 (mod 8388608): B = 8515643986 (mod 9663676416), clock 30, endpoint 113798477 + 129140163 z. -/
def route1514 : Chain :=
  ⟨⟨8515643986, 9663676416⟩, 30, [], 30⟩

theorem line1514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8515643986 9663676416 :=
  path (face J) hinv route1514 (by decide +kernel)

/-- n = 7392171 (mod 8388608): B = 8515781074 (mod 9663676416), clock 30, endpoint 341400926 + 387420489 z. -/
def route1515 : Chain :=
  ⟨⟨8515781074, 9663676416⟩, 30, [], 30⟩

theorem line1515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8515781074 9663676416 :=
  path (face J) hinv route1515 (by decide +kernel)

/-- n = 7392527 (mod 8388608): B = 8516191186 (mod 9663676416), clock 30, endpoint 341417369 + 387420489 z. -/
def route1516 : Chain :=
  ⟨⟨8516191186, 9663676416⟩, 30, [], 30⟩

theorem line1516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8516191186 9663676416 :=
  path (face J) hinv route1516 (by decide +kernel)

/-- n = 7393805 (mod 8388608): B = 8517663442 (mod 9663676416), clock 30, endpoint 341476391 + 387420489 z. -/
def route1517 : Chain :=
  ⟨⟨8517663442, 9663676416⟩, 30, [], 30⟩

theorem line1517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8517663442 9663676416 :=
  path (face J) hinv route1517 (by decide +kernel)

/-- n = 7394104 (mod 8388608): B = 8518007890 (mod 9663676416), clock 30, endpoint 113830067 + 129140163 z. -/
def route1518 : Chain :=
  ⟨⟨8518007890, 9663676416⟩, 30, [], 30⟩

theorem line1518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8518007890 9663676416 :=
  path (face J) hinv route1518 (by decide +kernel)

/-- n = 7394161 (mod 8388608): B = 8518073554 (mod 9663676416), clock 30, endpoint 1024478495 + 1162261467 z. -/
def route1519 : Chain :=
  ⟨⟨8518073554, 9663676416⟩, 30, [], 30⟩

theorem line1519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8518073554 9663676416 :=
  path (face J) hinv route1519 (by decide +kernel)

/-- n = 7394216 (mod 8388608): B = 8518136914 (mod 9663676416), clock 30, endpoint 3073458350 + 3486784401 z. -/
def route1520 : Chain :=
  ⟨⟨8518136914, 9663676416⟩, 30, [], 30⟩

theorem line1520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8518136914 9663676416 :=
  path (face J) hinv route1520 (by decide +kernel)

/-- n = 7394258 (mod 8388608): B = 8518185298 (mod 9663676416), clock 30, endpoint 1024491935 + 1162261467 z. -/
def route1521 : Chain :=
  ⟨⟨8518185298, 9663676416⟩, 30, [], 30⟩

theorem line1521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8518185298 9663676416 :=
  path (face J) hinv route1521 (by decide +kernel)

/-- n = 7394362 (mod 8388608): B = 8518305106 (mod 9663676416), clock 30, endpoint 1024506344 + 1162261467 z. -/
def route1522 : Chain :=
  ⟨⟨8518305106, 9663676416⟩, 30, [], 30⟩

theorem line1522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8518305106 9663676416 :=
  path (face J) hinv route1522 (by decide +kernel)

/-- n = 7394558 (mod 8388608): B = 8518530898 (mod 9663676416), clock 30, endpoint 3073600505 + 3486784401 z. -/
def route1523 : Chain :=
  ⟨⟨8518530898, 9663676416⟩, 30, [], 30⟩

theorem line1523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8518530898 9663676416 :=
  path (face J) hinv route1523 (by decide +kernel)

/-- n = 7394562 (mod 8388608): B = 8518535506 (mod 9663676416), clock 30, endpoint 1024534055 + 1162261467 z. -/
def route1524 : Chain :=
  ⟨⟨8518535506, 9663676416⟩, 30, [], 30⟩

theorem line1524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8518535506 9663676416 :=
  path (face J) hinv route1524 (by decide +kernel)

/-- n = 7394579 (mod 8388608): B = 8518555090 (mod 9663676416), clock 30, endpoint 341512139 + 387420489 z. -/
def route1525 : Chain :=
  ⟨⟨8518555090, 9663676416⟩, 30, [], 30⟩

theorem line1525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8518555090 9663676416 :=
  path (face J) hinv route1525 (by decide +kernel)

/-- n = 7394629 (mod 8388608): B = 8518612690 (mod 9663676416), clock 30, endpoint 1024543343 + 1162261467 z. -/
def route1526 : Chain :=
  ⟨⟨8518612690, 9663676416⟩, 30, [], 30⟩

theorem line1526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8518612690 9663676416 :=
  path (face J) hinv route1526 (by decide +kernel)

/-- n = 7394755 (mod 8388608): B = 8518757842 (mod 9663676416), clock 30, endpoint 341520266 + 387420489 z. -/
def route1527 : Chain :=
  ⟨⟨8518757842, 9663676416⟩, 30, [], 30⟩

theorem line1527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8518757842 9663676416 :=
  path (face J) hinv route1527 (by decide +kernel)

/-- n = 7394871 (mod 8388608): B = 8518891474 (mod 9663676416), clock 30, endpoint 113841875 + 129140163 z. -/
def route1528 : Chain :=
  ⟨⟨8518891474, 9663676416⟩, 30, [], 30⟩

theorem line1528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8518891474 9663676416 :=
  path (face J) hinv route1528 (by decide +kernel)

/-- n = 7394921 (mod 8388608): B = 8518949074 (mod 9663676416), clock 30, endpoint 341527934 + 387420489 z. -/
def route1529 : Chain :=
  ⟨⟨8518949074, 9663676416⟩, 30, [], 30⟩

theorem line1529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8518949074 9663676416 :=
  path (face J) hinv route1529 (by decide +kernel)

/-- n = 7394942 (mod 8388608): B = 8518973266 (mod 9663676416), clock 30, endpoint 1024586705 + 1162261467 z. -/
def route1530 : Chain :=
  ⟨⟨8518973266, 9663676416⟩, 30, [], 30⟩

theorem line1530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8518973266 9663676416 :=
  path (face J) hinv route1530 (by decide +kernel)

/-- n = 7395026 (mod 8388608): B = 8519070034 (mod 9663676416), clock 30, endpoint 3073795028 + 3486784401 z. -/
def route1531 : Chain :=
  ⟨⟨8519070034, 9663676416⟩, 30, [], 30⟩

theorem line1531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8519070034 9663676416 :=
  path (face J) hinv route1531 (by decide +kernel)

/-- n = 7395077 (mod 8388608): B = 8519128786 (mod 9663676416), clock 30, endpoint 37948349 + 43046721 z. -/
def route1532 : Chain :=
  ⟨⟨8519128786, 9663676416⟩, 30, [], 30⟩

theorem line1532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8519128786 9663676416 :=
  path (face J) hinv route1532 (by decide +kernel)

/-- n = 7395285 (mod 8388608): B = 8519368402 (mod 9663676416), clock 30, endpoint 341544743 + 387420489 z. -/
def route1533 : Chain :=
  ⟨⟨8519368402, 9663676416⟩, 30, [], 30⟩

theorem line1533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8519368402 9663676416 :=
  path (face J) hinv route1533 (by decide +kernel)

/-- n = 7395555 (mod 8388608): B = 8519679442 (mod 9663676416), clock 30, endpoint 113852405 + 129140163 z. -/
def route1534 : Chain :=
  ⟨⟨8519679442, 9663676416⟩, 30, [], 30⟩

theorem line1534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8519679442 9663676416 :=
  path (face J) hinv route1534 (by decide +kernel)

/-- n = 7395730 (mod 8388608): B = 8519881042 (mod 9663676416), clock 30, endpoint 1024695884 + 1162261467 z. -/
def route1535 : Chain :=
  ⟨⟨8519881042, 9663676416⟩, 30, [], 30⟩

theorem line1535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8519881042 9663676416 :=
  path (face J) hinv route1535 (by decide +kernel)

/-- n = 7395849 (mod 8388608): B = 8520018130 (mod 9663676416), clock 30, endpoint 1024712372 + 1162261467 z. -/
def route1536 : Chain :=
  ⟨⟨8520018130, 9663676416⟩, 30, [], 30⟩

theorem line1536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8520018130 9663676416 :=
  path (face J) hinv route1536 (by decide +kernel)

/-- n = 7395850 (mod 8388608): B = 8520019282 (mod 9663676416), clock 30, endpoint 341570837 + 387420489 z. -/
def route1537 : Chain :=
  ⟨⟨8520019282, 9663676416⟩, 30, [], 30⟩

theorem line1537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8520019282 9663676416 :=
  path (face J) hinv route1537 (by decide +kernel)

/-- n = 7395895 (mod 8388608): B = 8520071122 (mod 9663676416), clock 30, endpoint 341572916 + 387420489 z. -/
def route1538 : Chain :=
  ⟨⟨8520071122, 9663676416⟩, 30, [], 30⟩

theorem line1538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8520071122 9663676416 :=
  path (face J) hinv route1538 (by decide +kernel)

/-- n = 7397137 (mod 8388608): B = 8521501906 (mod 9663676416), clock 30, endpoint 113876759 + 129140163 z. -/
def route1539 : Chain :=
  ⟨⟨8521501906, 9663676416⟩, 30, [], 30⟩

theorem line1539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8521501906 9663676416 :=
  path (face J) hinv route1539 (by decide +kernel)

/-- n = 7397337 (mod 8388608): B = 8521732306 (mod 9663676416), clock 30, endpoint 341639513 + 387420489 z. -/
def route1540 : Chain :=
  ⟨⟨8521732306, 9663676416⟩, 30, [], 30⟩

theorem line1540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8521732306 9663676416 :=
  path (face J) hinv route1540 (by decide +kernel)

/-- n = 7397499 (mod 8388608): B = 8521918930 (mod 9663676416), clock 30, endpoint 37960778 + 43046721 z. -/
def route1541 : Chain :=
  ⟨⟨8521918930, 9663676416⟩, 30, [], 30⟩

theorem line1541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8521918930 9663676416 :=
  path (face J) hinv route1541 (by decide +kernel)

/-- n = 7397598 (mod 8388608): B = 8522032978 (mod 9663676416), clock 30, endpoint 341651567 + 387420489 z. -/
def route1542 : Chain :=
  ⟨⟨8522032978, 9663676416⟩, 30, [], 30⟩

theorem line1542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8522032978 9663676416 :=
  path (face J) hinv route1542 (by decide +kernel)

/-- n = 7398035 (mod 8388608): B = 8522536402 (mod 9663676416), clock 30, endpoint 1025015249 + 1162261467 z. -/
def route1543 : Chain :=
  ⟨⟨8522536402, 9663676416⟩, 30, [], 30⟩

theorem line1543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8522536402 9663676416 :=
  path (face J) hinv route1543 (by decide +kernel)

/-- n = 7398321 (mod 8388608): B = 8522865874 (mod 9663676416), clock 30, endpoint 1025054873 + 1162261467 z. -/
def route1544 : Chain :=
  ⟨⟨8522865874, 9663676416⟩, 30, [], 30⟩

theorem line1544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8522865874 9663676416 :=
  path (face J) hinv route1544 (by decide +kernel)

/-- n = 7398383 (mod 8388608): B = 8522937298 (mod 9663676416), clock 30, endpoint 37965314 + 43046721 z. -/
def route1545 : Chain :=
  ⟨⟨8522937298, 9663676416⟩, 30, [], 30⟩

theorem line1545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8522937298 9663676416 :=
  path (face J) hinv route1545 (by decide +kernel)

/-- n = 7398641 (mod 8388608): B = 8523234514 (mod 9663676416), clock 30, endpoint 1025099210 + 1162261467 z. -/
def route1546 : Chain :=
  ⟨⟨8523234514, 9663676416⟩, 30, [], 30⟩

theorem line1546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8523234514 9663676416 :=
  path (face J) hinv route1546 (by decide +kernel)

/-- n = 7398712 (mod 8388608): B = 8523316306 (mod 9663676416), clock 30, endpoint 9225981425 + 10460353203 z. -/
def route1547 : Chain :=
  ⟨⟨8523316306, 9663676416⟩, 30, [], 30⟩

theorem line1547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8523316306 9663676416 :=
  path (face J) hinv route1547 (by decide +kernel)

/-- n = 7399109 (mod 8388608): B = 8523773650 (mod 9663676416), clock 30, endpoint 37969040 + 43046721 z. -/
def route1548 : Chain :=
  ⟨⟨8523773650, 9663676416⟩, 30, [], 30⟩

theorem line1548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8523773650 9663676416 :=
  path (face J) hinv route1548 (by decide +kernel)

/-- n = 7399130 (mod 8388608): B = 8523797842 (mod 9663676416), clock 30, endpoint 1025166962 + 1162261467 z. -/
def route1549 : Chain :=
  ⟨⟨8523797842, 9663676416⟩, 30, [], 30⟩

theorem line1549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8523797842 9663676416 :=
  path (face J) hinv route1549 (by decide +kernel)

/-- n = 7399189 (mod 8388608): B = 8523865810 (mod 9663676416), clock 30, endpoint 113908349 + 129140163 z. -/
def route1550 : Chain :=
  ⟨⟨8523865810, 9663676416⟩, 30, [], 30⟩

theorem line1550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8523865810 9663676416 :=
  path (face J) hinv route1550 (by decide +kernel)

/-- n = 7400151 (mod 8388608): B = 8524974034 (mod 9663676416), clock 30, endpoint 341769476 + 387420489 z. -/
def route1551 : Chain :=
  ⟨⟨8524974034, 9663676416⟩, 30, [], 30⟩

theorem line1551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8524974034 9663676416 :=
  path (face J) hinv route1551 (by decide +kernel)

/-- n = 7400258 (mod 8388608): B = 8525097298 (mod 9663676416), clock 30, endpoint 341774417 + 387420489 z. -/
def route1552 : Chain :=
  ⟨⟨8525097298, 9663676416⟩, 30, [], 30⟩

theorem line1552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8525097298 9663676416 :=
  path (face J) hinv route1552 (by decide +kernel)

/-- n = 7400303 (mod 8388608): B = 8525149138 (mod 9663676416), clock 30, endpoint 1025329484 + 1162261467 z. -/
def route1553 : Chain :=
  ⟨⟨8525149138, 9663676416⟩, 30, [], 30⟩

theorem line1553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8525149138 9663676416 :=
  path (face J) hinv route1553 (by decide +kernel)

/-- n = 7400850 (mod 8388608): B = 8525779282 (mod 9663676416), clock 30, endpoint 3076215815 + 3486784401 z. -/
def route1554 : Chain :=
  ⟨⟨8525779282, 9663676416⟩, 30, [], 30⟩

theorem line1554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8525779282 9663676416 :=
  path (face J) hinv route1554 (by decide +kernel)

/-- n = 7400891 (mod 8388608): B = 8525826514 (mod 9663676416), clock 30, endpoint 37978184 + 43046721 z. -/
def route1555 : Chain :=
  ⟨⟨8525826514, 9663676416⟩, 30, [], 30⟩

theorem line1555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8525826514 9663676416 :=
  path (face J) hinv route1555 (by decide +kernel)

/-- n = 7401588 (mod 8388608): B = 8526629458 (mod 9663676416), clock 30, endpoint 341835842 + 387420489 z. -/
def route1556 : Chain :=
  ⟨⟨8526629458, 9663676416⟩, 30, [], 30⟩

theorem line1556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8526629458 9663676416 :=
  path (face J) hinv route1556 (by decide +kernel)

/-- n = 7401714 (mod 8388608): B = 8526774610 (mod 9663676416), clock 30, endpoint 1025524982 + 1162261467 z. -/
def route1557 : Chain :=
  ⟨⟨8526774610, 9663676416⟩, 30, [], 30⟩

theorem line1557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8526774610 9663676416 :=
  path (face J) hinv route1557 (by decide +kernel)

/-- n = 7401816 (mod 8388608): B = 8526892114 (mod 9663676416), clock 30, endpoint 341846372 + 387420489 z. -/
def route1558 : Chain :=
  ⟨⟨8526892114, 9663676416⟩, 30, [], 30⟩

theorem line1558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8526892114 9663676416 :=
  path (face J) hinv route1558 (by decide +kernel)

/-- n = 7401862 (mod 8388608): B = 8526945106 (mod 9663676416), clock 30, endpoint 341848496 + 387420489 z. -/
def route1559 : Chain :=
  ⟨⟨8526945106, 9663676416⟩, 30, [], 30⟩

theorem line1559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8526945106 9663676416 :=
  path (face J) hinv route1559 (by decide +kernel)

/-- n = 7402014 (mod 8388608): B = 8527120210 (mod 9663676416), clock 30, endpoint 341855516 + 387420489 z. -/
def route1560 : Chain :=
  ⟨⟨8527120210, 9663676416⟩, 30, [], 30⟩

theorem line1560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8527120210 9663676416 :=
  path (face J) hinv route1560 (by decide +kernel)

/-- n = 7402240 (mod 8388608): B = 8527380562 (mod 9663676416), clock 30, endpoint 3076793579 + 3486784401 z. -/
def route1561 : Chain :=
  ⟨⟨8527380562, 9663676416⟩, 30, [], 30⟩

theorem line1561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8527380562 9663676416 :=
  path (face J) hinv route1561 (by decide +kernel)

/-- n = 7402482 (mod 8388608): B = 8527659346 (mod 9663676416), clock 30, endpoint 9230682503 + 10460353203 z. -/
def route1562 : Chain :=
  ⟨⟨8527659346, 9663676416⟩, 30, [], 30⟩

theorem line1562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8527659346 9663676416 :=
  path (face J) hinv route1562 (by decide +kernel)

/-- n = 7402611 (mod 8388608): B = 8527807954 (mod 9663676416), clock 30, endpoint 1025649263 + 1162261467 z. -/
def route1563 : Chain :=
  ⟨⟨8527807954, 9663676416⟩, 30, [], 30⟩

theorem line1563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8527807954 9663676416 :=
  path (face J) hinv route1563 (by decide +kernel)

/-- n = 7403219 (mod 8388608): B = 8528508370 (mod 9663676416), clock 30, endpoint 1025733503 + 1162261467 z. -/
def route1564 : Chain :=
  ⟨⟨8528508370, 9663676416⟩, 30, [], 30⟩

theorem line1564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8528508370 9663676416 :=
  path (face J) hinv route1564 (by decide +kernel)

/-- n = 7403285 (mod 8388608): B = 8528584402 (mod 9663676416), clock 30, endpoint 37990469 + 43046721 z. -/
def route1565 : Chain :=
  ⟨⟨8528584402, 9663676416⟩, 30, [], 30⟩

theorem line1565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8528584402 9663676416 :=
  path (face J) hinv route1565 (by decide +kernel)

/-- n = 7403527 (mod 8388608): B = 8528863186 (mod 9663676416), clock 30, endpoint 3077328530 + 3486784401 z. -/
def route1566 : Chain :=
  ⟨⟨8528863186, 9663676416⟩, 30, [], 30⟩

theorem line1566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8528863186 9663676416 :=
  path (face J) hinv route1566 (by decide +kernel)

/-- n = 7403720 (mod 8388608): B = 8529085522 (mod 9663676416), clock 30, endpoint 1025802917 + 1162261467 z. -/
def route1567 : Chain :=
  ⟨⟨8529085522, 9663676416⟩, 30, [], 30⟩

theorem line1567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8529085522 9663676416 :=
  path (face J) hinv route1567 (by decide +kernel)

/-- n = 7404070 (mod 8388608): B = 8529488722 (mod 9663676416), clock 30, endpoint 1025851412 + 1162261467 z. -/
def route1568 : Chain :=
  ⟨⟨8529488722, 9663676416⟩, 30, [], 30⟩

theorem line1568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8529488722 9663676416 :=
  path (face J) hinv route1568 (by decide +kernel)

/-- n = 7404647 (mod 8388608): B = 8530153426 (mod 9663676416), clock 30, endpoint 1025931359 + 1162261467 z. -/
def route1569 : Chain :=
  ⟨⟨8530153426, 9663676416⟩, 30, [], 30⟩

theorem line1569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8530153426 9663676416 :=
  path (face J) hinv route1569 (by decide +kernel)

/-- n = 7405208 (mod 8388608): B = 8530799698 (mod 9663676416), clock 30, endpoint 1026009083 + 1162261467 z. -/
def route1570 : Chain :=
  ⟨⟨8530799698, 9663676416⟩, 30, [], 30⟩

theorem line1570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8530799698 9663676416 :=
  path (face J) hinv route1570 (by decide +kernel)

/-- n = 7405958 (mod 8388608): B = 8531663698 (mod 9663676416), clock 30, endpoint 342037667 + 387420489 z. -/
def route1571 : Chain :=
  ⟨⟨8531663698, 9663676416⟩, 30, [], 30⟩

theorem line1571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8531663698 9663676416 :=
  path (face J) hinv route1571 (by decide +kernel)

/-- n = 7406004 (mod 8388608): B = 8531716690 (mod 9663676416), clock 30, endpoint 342039791 + 387420489 z. -/
def route1572 : Chain :=
  ⟨⟨8531716690, 9663676416⟩, 30, [], 30⟩

theorem line1572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8531716690 9663676416 :=
  path (face J) hinv route1572 (by decide +kernel)

/-- n = 7406022 (mod 8388608): B = 8531737426 (mod 9663676416), clock 30, endpoint 114013541 + 129140163 z. -/
def route1573 : Chain :=
  ⟨⟨8531737426, 9663676416⟩, 30, [], 30⟩

theorem line1573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8531737426 9663676416 :=
  path (face J) hinv route1573 (by decide +kernel)

/-- n = 7406343 (mod 8388608): B = 8532107218 (mod 9663676416), clock 30, endpoint 9235497062 + 10460353203 z. -/
def route1574 : Chain :=
  ⟨⟨8532107218, 9663676416⟩, 30, [], 30⟩

theorem line1574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8532107218 9663676416 :=
  path (face J) hinv route1574 (by decide +kernel)

/-- n = 7406775 (mod 8388608): B = 8532604882 (mod 9663676416), clock 30, endpoint 3078678584 + 3486784401 z. -/
def route1575 : Chain :=
  ⟨⟨8532604882, 9663676416⟩, 30, [], 30⟩

theorem line1575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8532604882 9663676416 :=
  path (face J) hinv route1575 (by decide +kernel)

/-- n = 7407075 (mod 8388608): B = 8532950482 (mod 9663676416), clock 30, endpoint 38009918 + 43046721 z. -/
def route1576 : Chain :=
  ⟨⟨8532950482, 9663676416⟩, 30, [], 30⟩

theorem line1576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8532950482 9663676416 :=
  path (face J) hinv route1576 (by decide +kernel)

/-- n = 7407152 (mod 8388608): B = 8533039186 (mod 9663676416), clock 30, endpoint 342092810 + 387420489 z. -/
def route1577 : Chain :=
  ⟨⟨8533039186, 9663676416⟩, 30, [], 30⟩

theorem line1577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8533039186 9663676416 :=
  path (face J) hinv route1577 (by decide +kernel)

/-- n = 7407266 (mod 8388608): B = 8533170514 (mod 9663676416), clock 30, endpoint 342098075 + 387420489 z. -/
def route1578 : Chain :=
  ⟨⟨8533170514, 9663676416⟩, 30, [], 30⟩

theorem line1578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8533170514 9663676416 :=
  path (face J) hinv route1578 (by decide +kernel)

/-- n = 7407428 (mod 8388608): B = 8533357138 (mod 9663676416), clock 30, endpoint 114035186 + 129140163 z. -/
def route1579 : Chain :=
  ⟨⟨8533357138, 9663676416⟩, 30, [], 30⟩

theorem line1579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8533357138 9663676416 :=
  path (face J) hinv route1579 (by decide +kernel)

/-- n = 7407504 (mod 8388608): B = 8533444690 (mod 9663676416), clock 30, endpoint 114036356 + 129140163 z. -/
def route1580 : Chain :=
  ⟨⟨8533444690, 9663676416⟩, 30, [], 30⟩

theorem line1580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8533444690 9663676416 :=
  path (face J) hinv route1580 (by decide +kernel)

/-- n = 7407542 (mod 8388608): B = 8533488466 (mod 9663676416), clock 30, endpoint 114036941 + 129140163 z. -/
def route1581 : Chain :=
  ⟨⟨8533488466, 9663676416⟩, 30, [], 30⟩

theorem line1581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8533488466 9663676416 :=
  path (face J) hinv route1581 (by decide +kernel)

/-- n = 7407720 (mod 8388608): B = 8533693522 (mod 9663676416), clock 30, endpoint 3079071380 + 3486784401 z. -/
def route1582 : Chain :=
  ⟨⟨8533693522, 9663676416⟩, 30, [], 30⟩

theorem line1582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8533693522 9663676416 :=
  path (face J) hinv route1582 (by decide +kernel)

/-- n = 7407732 (mod 8388608): B = 8533707346 (mod 9663676416), clock 30, endpoint 114039866 + 129140163 z. -/
def route1583 : Chain :=
  ⟨⟨8533707346, 9663676416⟩, 30, [], 30⟩

theorem line1583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8533707346 9663676416 :=
  path (face J) hinv route1583 (by decide +kernel)

/-- n = 7409221 (mod 8388608): B = 8535422674 (mod 9663676416), clock 30, endpoint 114062789 + 129140163 z. -/
def route1584 : Chain :=
  ⟨⟨8535422674, 9663676416⟩, 30, [], 30⟩

theorem line1584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8535422674 9663676416 :=
  path (face J) hinv route1584 (by decide +kernel)

/-- n = 7409345 (mod 8388608): B = 8535565522 (mod 9663676416), clock 30, endpoint 1026582275 + 1162261467 z. -/
def route1585 : Chain :=
  ⟨⟨8535565522, 9663676416⟩, 30, [], 30⟩

theorem line1585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8535565522 9663676416 :=
  path (face J) hinv route1585 (by decide +kernel)

/-- n = 7409606 (mod 8388608): B = 8535866194 (mod 9663676416), clock 30, endpoint 342206147 + 387420489 z. -/
def route1586 : Chain :=
  ⟨⟨8535866194, 9663676416⟩, 30, [], 30⟩

theorem line1586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8535866194 9663676416 :=
  path (face J) hinv route1586 (by decide +kernel)

/-- n = 7409607 (mod 8388608): B = 8535867346 (mod 9663676416), clock 30, endpoint 342206192 + 387420489 z. -/
def route1587 : Chain :=
  ⟨⟨8535867346, 9663676416⟩, 30, [], 30⟩

theorem line1587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8535867346 9663676416 :=
  path (face J) hinv route1587 (by decide +kernel)

/-- n = 7409822 (mod 8388608): B = 8536115026 (mod 9663676416), clock 30, endpoint 3079945091 + 3486784401 z. -/
def route1588 : Chain :=
  ⟨⟨8536115026, 9663676416⟩, 30, [], 30⟩

theorem line1588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8536115026 9663676416 :=
  path (face J) hinv route1588 (by decide +kernel)

/-- n = 7410599 (mod 8388608): B = 8537010130 (mod 9663676416), clock 30, endpoint 1026756020 + 1162261467 z. -/
def route1589 : Chain :=
  ⟨⟨8537010130, 9663676416⟩, 30, [], 30⟩

theorem line1589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8537010130 9663676416 :=
  path (face J) hinv route1589 (by decide +kernel)

/-- n = 7410823 (mod 8388608): B = 8537268178 (mod 9663676416), clock 30, endpoint 342262352 + 387420489 z. -/
def route1590 : Chain :=
  ⟨⟨8537268178, 9663676416⟩, 30, [], 30⟩

theorem line1590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8537268178 9663676416 :=
  path (face J) hinv route1590 (by decide +kernel)

/-- n = 7410888 (mod 8388608): B = 8537343058 (mod 9663676416), clock 30, endpoint 1026796061 + 1162261467 z. -/
def route1591 : Chain :=
  ⟨⟨8537343058, 9663676416⟩, 30, [], 30⟩

theorem line1591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8537343058 9663676416 :=
  path (face J) hinv route1591 (by decide +kernel)

/-- n = 7411127 (mod 8388608): B = 8537618386 (mod 9663676416), clock 30, endpoint 342276392 + 387420489 z. -/
def route1592 : Chain :=
  ⟨⟨8537618386, 9663676416⟩, 30, [], 30⟩

theorem line1592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8537618386 9663676416 :=
  path (face J) hinv route1592 (by decide +kernel)

/-- n = 7411230 (mod 8388608): B = 8537737042 (mod 9663676416), clock 30, endpoint 1026843446 + 1162261467 z. -/
def route1593 : Chain :=
  ⟨⟨8537737042, 9663676416⟩, 30, [], 30⟩

theorem line1593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8537737042 9663676416 :=
  path (face J) hinv route1593 (by decide +kernel)

/-- n = 7411279 (mod 8388608): B = 8537793490 (mod 9663676416), clock 30, endpoint 342283412 + 387420489 z. -/
def route1594 : Chain :=
  ⟨⟨8537793490, 9663676416⟩, 30, [], 30⟩

theorem line1594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8537793490 9663676416 :=
  path (face J) hinv route1594 (by decide +kernel)

/-- n = 7412056 (mod 8388608): B = 8538688594 (mod 9663676416), clock 30, endpoint 1026957890 + 1162261467 z. -/
def route1595 : Chain :=
  ⟨⟨8538688594, 9663676416⟩, 30, [], 30⟩

theorem line1595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8538688594 9663676416 :=
  path (face J) hinv route1595 (by decide +kernel)

/-- n = 7412841 (mod 8388608): B = 8539592914 (mod 9663676416), clock 30, endpoint 1027066655 + 1162261467 z. -/
def route1596 : Chain :=
  ⟨⟨8539592914, 9663676416⟩, 30, [], 30⟩

theorem line1596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8539592914 9663676416 :=
  path (face J) hinv route1596 (by decide +kernel)

/-- n = 7413138 (mod 8388608): B = 8539935058 (mod 9663676416), clock 30, endpoint 9243970229 + 10460353203 z. -/
def route1597 : Chain :=
  ⟨⟨8539935058, 9663676416⟩, 30, [], 30⟩

theorem line1597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8539935058 9663676416 :=
  path (face J) hinv route1597 (by decide +kernel)

/-- n = 7413202 (mod 8388608): B = 8540008786 (mod 9663676416), clock 30, endpoint 342372224 + 387420489 z. -/
def route1598 : Chain :=
  ⟨⟨8540008786, 9663676416⟩, 30, [], 30⟩

theorem line1598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8540008786 9663676416 :=
  path (face J) hinv route1598 (by decide +kernel)

/-- n = 7413470 (mod 8388608): B = 8540317522 (mod 9663676416), clock 30, endpoint 114128201 + 129140163 z. -/
def route1599 : Chain :=
  ⟨⟨8540317522, 9663676416⟩, 30, [], 30⟩

theorem line1599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8540317522 9663676416 :=
  path (face J) hinv route1599 (by decide +kernel)

/-- n = 7413746 (mod 8388608): B = 8540635474 (mod 9663676416), clock 30, endpoint 9244728389 + 10460353203 z. -/
def route1600 : Chain :=
  ⟨⟨8540635474, 9663676416⟩, 30, [], 30⟩

theorem line1600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8540635474 9663676416 :=
  path (face J) hinv route1600 (by decide +kernel)

/-- n = 7413995 (mod 8388608): B = 8540922322 (mod 9663676416), clock 30, endpoint 114136283 + 129140163 z. -/
def route1601 : Chain :=
  ⟨⟨8540922322, 9663676416⟩, 30, [], 30⟩

theorem line1601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8540922322 9663676416 :=
  path (face J) hinv route1601 (by decide +kernel)

/-- n = 7414323 (mod 8388608): B = 8541300178 (mod 9663676416), clock 30, endpoint 1027271990 + 1162261467 z. -/
def route1602 : Chain :=
  ⟨⟨8541300178, 9663676416⟩, 30, [], 30⟩

theorem line1602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8541300178 9663676416 :=
  path (face J) hinv route1602 (by decide +kernel)

/-- n = 7414791 (mod 8388608): B = 8541839314 (mod 9663676416), clock 30, endpoint 3082010492 + 3486784401 z. -/
def route1603 : Chain :=
  ⟨⟨8541839314, 9663676416⟩, 30, [], 30⟩

theorem line1603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8541839314 9663676416 :=
  path (face J) hinv route1603 (by decide +kernel)

/-- n = 7415287 (mod 8388608): B = 8542410706 (mod 9663676416), clock 30, endpoint 114156173 + 129140163 z. -/
def route1604 : Chain :=
  ⟨⟨8542410706, 9663676416⟩, 30, [], 30⟩

theorem line1604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8542410706 9663676416 :=
  path (face J) hinv route1604 (by decide +kernel)

/-- n = 7415462 (mod 8388608): B = 8542612306 (mod 9663676416), clock 30, endpoint 38052956 + 43046721 z. -/
def route1605 : Chain :=
  ⟨⟨8542612306, 9663676416⟩, 30, [], 30⟩

theorem line1605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8542612306 9663676416 :=
  path (face J) hinv route1605 (by decide +kernel)

/-- n = 7415515 (mod 8388608): B = 8542673362 (mod 9663676416), clock 30, endpoint 114159683 + 129140163 z. -/
def route1606 : Chain :=
  ⟨⟨8542673362, 9663676416⟩, 30, [], 30⟩

theorem line1606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8542673362 9663676416 :=
  path (face J) hinv route1606 (by decide +kernel)

/-- n = 7415793 (mod 8388608): B = 8542993618 (mod 9663676416), clock 30, endpoint 1027475660 + 1162261467 z. -/
def route1607 : Chain :=
  ⟨⟨8542993618, 9663676416⟩, 30, [], 30⟩

theorem line1607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8542993618 9663676416 :=
  path (face J) hinv route1607 (by decide +kernel)

/-- n = 7416655 (mod 8388608): B = 8543986642 (mod 9663676416), clock 30, endpoint 114177233 + 129140163 z. -/
def route1608 : Chain :=
  ⟨⟨8543986642, 9663676416⟩, 30, [], 30⟩

theorem line1608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8543986642 9663676416 :=
  path (face J) hinv route1608 (by decide +kernel)

/-- n = 7416774 (mod 8388608): B = 8544123730 (mod 9663676416), clock 30, endpoint 342537194 + 387420489 z. -/
def route1609 : Chain :=
  ⟨⟨8544123730, 9663676416⟩, 30, [], 30⟩

theorem line1609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8544123730 9663676416 :=
  path (face J) hinv route1609 (by decide +kernel)

/-- n = 7416838 (mod 8388608): B = 8544197458 (mod 9663676416), clock 30, endpoint 1027620452 + 1162261467 z. -/
def route1610 : Chain :=
  ⟨⟨8544197458, 9663676416⟩, 30, [], 30⟩

theorem line1610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8544197458 9663676416 :=
  path (face J) hinv route1610 (by decide +kernel)

/-- n = 7416862 (mod 8388608): B = 8544225106 (mod 9663676416), clock 30, endpoint 1027623773 + 1162261467 z. -/
def route1611 : Chain :=
  ⟨⟨8544225106, 9663676416⟩, 30, [], 30⟩

theorem line1611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8544225106 9663676416 :=
  path (face J) hinv route1611 (by decide +kernel)

/-- n = 7416866 (mod 8388608): B = 8544229714 (mod 9663676416), clock 30, endpoint 3082872980 + 3486784401 z. -/
def route1612 : Chain :=
  ⟨⟨8544229714, 9663676416⟩, 30, [], 30⟩

theorem line1612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8544229714 9663676416 :=
  path (face J) hinv route1612 (by decide +kernel)

/-- n = 7416966 (mod 8388608): B = 8544344914 (mod 9663676416), clock 30, endpoint 114182021 + 129140163 z. -/
def route1613 : Chain :=
  ⟨⟨8544344914, 9663676416⟩, 30, [], 30⟩

theorem line1613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8544344914 9663676416 :=
  path (face J) hinv route1613 (by decide +kernel)

/-- n = 7417230 (mod 8388608): B = 8544649042 (mod 9663676416), clock 30, endpoint 342558254 + 387420489 z. -/
def route1614 : Chain :=
  ⟨⟨8544649042, 9663676416⟩, 30, [], 30⟩

theorem line1614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8544649042 9663676416 :=
  path (face J) hinv route1614 (by decide +kernel)

/-- n = 7417280 (mod 8388608): B = 8544706642 (mod 9663676416), clock 30, endpoint 1027681688 + 1162261467 z. -/
def route1615 : Chain :=
  ⟨⟨8544706642, 9663676416⟩, 30, [], 30⟩

theorem line1615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8544706642 9663676416 :=
  path (face J) hinv route1615 (by decide +kernel)

/-- n = 7417352 (mod 8388608): B = 8544789586 (mod 9663676416), clock 30, endpoint 342563888 + 387420489 z. -/
def route1616 : Chain :=
  ⟨⟨8544789586, 9663676416⟩, 30, [], 30⟩

theorem line1616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8544789586 9663676416 :=
  path (face J) hinv route1616 (by decide +kernel)

/-- n = 7417394 (mod 8388608): B = 8544837970 (mod 9663676416), clock 30, endpoint 1027697483 + 1162261467 z. -/
def route1617 : Chain :=
  ⟨⟨8544837970, 9663676416⟩, 30, [], 30⟩

theorem line1617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8544837970 9663676416 :=
  path (face J) hinv route1617 (by decide +kernel)

/-- n = 7417482 (mod 8388608): B = 8544939346 (mod 9663676416), clock 30, endpoint 1027709675 + 1162261467 z. -/
def route1618 : Chain :=
  ⟨⟨8544939346, 9663676416⟩, 30, [], 30⟩

theorem line1618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8544939346 9663676416 :=
  path (face J) hinv route1618 (by decide +kernel)

/-- n = 7417732 (mod 8388608): B = 8545227346 (mod 9663676416), clock 30, endpoint 342581438 + 387420489 z. -/
def route1619 : Chain :=
  ⟨⟨8545227346, 9663676416⟩, 30, [], 30⟩

theorem line1619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8545227346 9663676416 :=
  path (face J) hinv route1619 (by decide +kernel)

/-- n = 7417846 (mod 8388608): B = 8545358674 (mod 9663676416), clock 30, endpoint 342586703 + 387420489 z. -/
def route1620 : Chain :=
  ⟨⟨8545358674, 9663676416⟩, 30, [], 30⟩

theorem line1620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8545358674 9663676416 :=
  path (face J) hinv route1620 (by decide +kernel)

/-- n = 7417888 (mod 8388608): B = 8545407058 (mod 9663676416), clock 30, endpoint 1027765928 + 1162261467 z. -/
def route1621 : Chain :=
  ⟨⟨8545407058, 9663676416⟩, 30, [], 30⟩

theorem line1621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8545407058 9663676416 :=
  path (face J) hinv route1621 (by decide +kernel)

/-- n = 7417920 (mod 8388608): B = 8545443922 (mod 9663676416), clock 30, endpoint 3083311082 + 3486784401 z. -/
def route1622 : Chain :=
  ⟨⟨8545443922, 9663676416⟩, 30, [], 30⟩

theorem line1622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8545443922 9663676416 :=
  path (face J) hinv route1622 (by decide +kernel)

/-- n = 7418314 (mod 8388608): B = 8545897810 (mod 9663676416), clock 30, endpoint 9250424552 + 10460353203 z. -/
def route1623 : Chain :=
  ⟨⟨8545897810, 9663676416⟩, 30, [], 30⟩

theorem line1623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8545897810 9663676416 :=
  path (face J) hinv route1623 (by decide +kernel)

/-- n = 7418479 (mod 8388608): B = 8546087890 (mod 9663676416), clock 30, endpoint 114205313 + 129140163 z. -/
def route1624 : Chain :=
  ⟨⟨8546087890, 9663676416⟩, 30, [], 30⟩

theorem line1624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8546087890 9663676416 :=
  path (face J) hinv route1624 (by decide +kernel)

/-- n = 7418676 (mod 8388608): B = 8546314834 (mod 9663676416), clock 30, endpoint 114208346 + 129140163 z. -/
def route1625 : Chain :=
  ⟨⟨8546314834, 9663676416⟩, 30, [], 30⟩

theorem line1625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8546314834 9663676416 :=
  path (face J) hinv route1625 (by decide +kernel)

/-- n = 7418821 (mod 8388608): B = 8546481874 (mod 9663676416), clock 30, endpoint 114210578 + 129140163 z. -/
def route1626 : Chain :=
  ⟨⟨8546481874, 9663676416⟩, 30, [], 30⟩

theorem line1626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8546481874 9663676416 :=
  path (face J) hinv route1626 (by decide +kernel)

/-- n = 7419431 (mod 8388608): B = 8547184594 (mod 9663676416), clock 30, endpoint 1027979714 + 1162261467 z. -/
def route1627 : Chain :=
  ⟨⟨8547184594, 9663676416⟩, 30, [], 30⟩

theorem line1627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8547184594 9663676416 :=
  path (face J) hinv route1627 (by decide +kernel)

/-- n = 7419514 (mod 8388608): B = 8547280210 (mod 9663676416), clock 30, endpoint 1027991213 + 1162261467 z. -/
def route1628 : Chain :=
  ⟨⟨8547280210, 9663676416⟩, 30, [], 30⟩

theorem line1628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8547280210 9663676416 :=
  path (face J) hinv route1628 (by decide +kernel)

/-- n = 7420027 (mod 8388608): B = 8547871186 (mod 9663676416), clock 30, endpoint 342687431 + 387420489 z. -/
def route1629 : Chain :=
  ⟨⟨8547871186, 9663676416⟩, 30, [], 30⟩

theorem line1629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8547871186 9663676416 :=
  path (face J) hinv route1629 (by decide +kernel)

/-- n = 7420114 (mod 8388608): B = 8547971410 (mod 9663676416), clock 30, endpoint 3084223034 + 3486784401 z. -/
def route1630 : Chain :=
  ⟨⟨8547971410, 9663676416⟩, 30, [], 30⟩

theorem line1630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8547971410 9663676416 :=
  path (face J) hinv route1630 (by decide +kernel)

/-- n = 7420244 (mod 8388608): B = 8548121170 (mod 9663676416), clock 30, endpoint 1028092358 + 1162261467 z. -/
def route1631 : Chain :=
  ⟨⟨8548121170, 9663676416⟩, 30, [], 30⟩

theorem line1631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8548121170 9663676416 :=
  path (face J) hinv route1631 (by decide +kernel)

/-- n = 7420372 (mod 8388608): B = 8548268626 (mod 9663676416), clock 30, endpoint 114234455 + 129140163 z. -/
def route1632 : Chain :=
  ⟨⟨8548268626, 9663676416⟩, 30, [], 30⟩

theorem line1632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8548268626 9663676416 :=
  path (face J) hinv route1632 (by decide +kernel)

/-- n = 7420978 (mod 8388608): B = 8548966738 (mod 9663676416), clock 30, endpoint 27761239451 + 31381059609 z. -/
def route1633 : Chain :=
  ⟨⟨8548966738, 9663676416⟩, 30, [], 30⟩

theorem line1633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8548966738 9663676416 :=
  path (face J) hinv route1633 (by decide +kernel)

/-- n = 7421230 (mod 8388608): B = 8549257042 (mod 9663676416), clock 30, endpoint 1028228969 + 1162261467 z. -/
def route1634 : Chain :=
  ⟨⟨8549257042, 9663676416⟩, 30, [], 30⟩

theorem line1634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8549257042 9663676416 :=
  path (face J) hinv route1634 (by decide +kernel)

/-- n = 7421240 (mod 8388608): B = 8549268562 (mod 9663676416), clock 30, endpoint 1028230355 + 1162261467 z. -/
def route1635 : Chain :=
  ⟨⟨8549268562, 9663676416⟩, 30, [], 30⟩

theorem line1635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8549268562 9663676416 :=
  path (face J) hinv route1635 (by decide +kernel)

/-- n = 7421582 (mod 8388608): B = 8549662546 (mod 9663676416), clock 30, endpoint 1028277740 + 1162261467 z. -/
def route1636 : Chain :=
  ⟨⟨8549662546, 9663676416⟩, 30, [], 30⟩

theorem line1636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8549662546 9663676416 :=
  path (face J) hinv route1636 (by decide +kernel)

/-- n = 7421762 (mod 8388608): B = 8549869906 (mod 9663676416), clock 30, endpoint 1028302679 + 1162261467 z. -/
def route1637 : Chain :=
  ⟨⟨8549869906, 9663676416⟩, 30, [], 30⟩

theorem line1637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8549869906 9663676416 :=
  path (face J) hinv route1637 (by decide +kernel)

/-- n = 7421854 (mod 8388608): B = 8549975890 (mod 9663676416), clock 30, endpoint 114257270 + 129140163 z. -/
def route1638 : Chain :=
  ⟨⟨8549975890, 9663676416⟩, 30, [], 30⟩

theorem line1638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8549975890 9663676416 :=
  path (face J) hinv route1638 (by decide +kernel)

/-- n = 7422296 (mod 8388608): B = 8550485074 (mod 9663676416), clock 30, endpoint 1028376668 + 1162261467 z. -/
def route1639 : Chain :=
  ⟨⟨8550485074, 9663676416⟩, 30, [], 30⟩

theorem line1639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8550485074 9663676416 :=
  path (face J) hinv route1639 (by decide +kernel)

/-- n = 7423549 (mod 8388608): B = 8551928530 (mod 9663676416), clock 30, endpoint 38094455 + 43046721 z. -/
def route1640 : Chain :=
  ⟨⟨8551928530, 9663676416⟩, 30, [], 30⟩

theorem line1640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8551928530 9663676416 :=
  path (face J) hinv route1640 (by decide +kernel)

/-- n = 7423552 (mod 8388608): B = 8551931986 (mod 9663676416), clock 30, endpoint 3085652063 + 3486784401 z. -/
def route1641 : Chain :=
  ⟨⟨8551931986, 9663676416⟩, 30, [], 30⟩

theorem line1641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8551931986 9663676416 :=
  path (face J) hinv route1641 (by decide +kernel)

/-- n = 7423786 (mod 8388608): B = 8552201554 (mod 9663676416), clock 30, endpoint 3085749326 + 3486784401 z. -/
def route1642 : Chain :=
  ⟨⟨8552201554, 9663676416⟩, 30, [], 30⟩

theorem line1642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8552201554 9663676416 :=
  path (face J) hinv route1642 (by decide +kernel)

/-- n = 7423806 (mod 8388608): B = 8552224594 (mod 9663676416), clock 30, endpoint 114287321 + 129140163 z. -/
def route1643 : Chain :=
  ⟨⟨8552224594, 9663676416⟩, 30, [], 30⟩

theorem line1643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8552224594 9663676416 :=
  path (face J) hinv route1643 (by decide +kernel)

/-- n = 7424063 (mod 8388608): B = 8552520658 (mod 9663676416), clock 30, endpoint 342873830 + 387420489 z. -/
def route1644 : Chain :=
  ⟨⟨8552520658, 9663676416⟩, 30, [], 30⟩

theorem line1644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8552520658 9663676416 :=
  path (face J) hinv route1644 (by decide +kernel)

/-- n = 7424856 (mod 8388608): B = 8553434194 (mod 9663676416), clock 30, endpoint 114303485 + 129140163 z. -/
def route1645 : Chain :=
  ⟨⟨8553434194, 9663676416⟩, 30, [], 30⟩

theorem line1645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8553434194 9663676416 :=
  path (face J) hinv route1645 (by decide +kernel)

/-- n = 7425063 (mod 8388608): B = 8553672658 (mod 9663676416), clock 30, endpoint 1028760041 + 1162261467 z. -/
def route1646 : Chain :=
  ⟨⟨8553672658, 9663676416⟩, 30, [], 30⟩

theorem line1646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8553672658 9663676416 :=
  path (face J) hinv route1646 (by decide +kernel)

/-- n = 7425431 (mod 8388608): B = 8554096594 (mod 9663676416), clock 30, endpoint 342937010 + 387420489 z. -/
def route1647 : Chain :=
  ⟨⟨8554096594, 9663676416⟩, 30, [], 30⟩

theorem line1647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8554096594 9663676416 :=
  path (face J) hinv route1647 (by decide +kernel)

/-- n = 7425943 (mod 8388608): B = 8554686418 (mod 9663676416), clock 30, endpoint 38106740 + 43046721 z. -/
def route1648 : Chain :=
  ⟨⟨8554686418, 9663676416⟩, 30, [], 30⟩

theorem line1648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8554686418 9663676416 :=
  path (face J) hinv route1648 (by decide +kernel)

/-- n = 7426378 (mod 8388608): B = 8555187538 (mod 9663676416), clock 30, endpoint 1028942237 + 1162261467 z. -/
def route1649 : Chain :=
  ⟨⟨8555187538, 9663676416⟩, 30, [], 30⟩

theorem line1649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8555187538 9663676416 :=
  path (face J) hinv route1649 (by decide +kernel)

/-- n = 7426419 (mod 8388608): B = 8555234770 (mod 9663676416), clock 30, endpoint 342982640 + 387420489 z. -/
def route1650 : Chain :=
  ⟨⟨8555234770, 9663676416⟩, 30, [], 30⟩

theorem line1650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8555234770 9663676416 :=
  path (face J) hinv route1650 (by decide +kernel)

/-- n = 7426568 (mod 8388608): B = 8555406418 (mod 9663676416), clock 30, endpoint 1028968562 + 1162261467 z. -/
def route1651 : Chain :=
  ⟨⟨8555406418, 9663676416⟩, 30, [], 30⟩

theorem line1651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8555406418 9663676416 :=
  path (face J) hinv route1651 (by decide +kernel)

/-- n = 7426693 (mod 8388608): B = 8555550418 (mod 9663676416), clock 30, endpoint 342995294 + 387420489 z. -/
def route1652 : Chain :=
  ⟨⟨8555550418, 9663676416⟩, 30, [], 30⟩

theorem line1652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8555550418 9663676416 :=
  path (face J) hinv route1652 (by decide +kernel)

/-- n = 7426776 (mod 8388608): B = 8555646034 (mod 9663676416), clock 30, endpoint 9260976422 + 10460353203 z. -/
def route1653 : Chain :=
  ⟨⟨8555646034, 9663676416⟩, 30, [], 30⟩

theorem line1653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8555646034 9663676416 :=
  path (face J) hinv route1653 (by decide +kernel)

/-- n = 7426989 (mod 8388608): B = 8555891410 (mod 9663676416), clock 30, endpoint 343008965 + 387420489 z. -/
def route1654 : Chain :=
  ⟨⟨8555891410, 9663676416⟩, 30, [], 30⟩

theorem line1654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8555891410 9663676416 :=
  path (face J) hinv route1654 (by decide +kernel)

/-- n = 7427138 (mod 8388608): B = 8556063058 (mod 9663676416), clock 30, endpoint 1029047537 + 1162261467 z. -/
def route1655 : Chain :=
  ⟨⟨8556063058, 9663676416⟩, 30, [], 30⟩

theorem line1655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8556063058 9663676416 :=
  path (face J) hinv route1655 (by decide +kernel)

/-- n = 7427803 (mod 8388608): B = 8556829138 (mod 9663676416), clock 30, endpoint 114348854 + 129140163 z. -/
def route1656 : Chain :=
  ⟨⟨8556829138, 9663676416⟩, 30, [], 30⟩

theorem line1656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8556829138 9663676416 :=
  path (face J) hinv route1656 (by decide +kernel)

/-- n = 7427934 (mod 8388608): B = 8556980050 (mod 9663676416), clock 30, endpoint 114350870 + 129140163 z. -/
def route1657 : Chain :=
  ⟨⟨8556980050, 9663676416⟩, 30, [], 30⟩

theorem line1657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8556980050 9663676416 :=
  path (face J) hinv route1657 (by decide +kernel)

/-- n = 7428296 (mod 8388608): B = 8557397074 (mod 9663676416), clock 30, endpoint 1029207980 + 1162261467 z. -/
def route1658 : Chain :=
  ⟨⟨8557397074, 9663676416⟩, 30, [], 30⟩

theorem line1658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8557397074 9663676416 :=
  path (face J) hinv route1658 (by decide +kernel)

/-- n = 7428350 (mod 8388608): B = 8557459282 (mod 9663676416), clock 30, endpoint 343071821 + 387420489 z. -/
def route1659 : Chain :=
  ⟨⟨8557459282, 9663676416⟩, 30, [], 30⟩

theorem line1659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8557459282 9663676416 :=
  path (face J) hinv route1659 (by decide +kernel)

/-- n = 7428459 (mod 8388608): B = 8557584850 (mod 9663676416), clock 30, endpoint 114358952 + 129140163 z. -/
def route1660 : Chain :=
  ⟨⟨8557584850, 9663676416⟩, 30, [], 30⟩

theorem line1660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8557584850 9663676416 :=
  path (face J) hinv route1660 (by decide +kernel)

/-- n = 7429262 (mod 8388608): B = 8558509906 (mod 9663676416), clock 30, endpoint 343113941 + 387420489 z. -/
def route1661 : Chain :=
  ⟨⟨8558509906, 9663676416⟩, 30, [], 30⟩

theorem line1661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8558509906 9663676416 :=
  path (face J) hinv route1661 (by decide +kernel)

/-- n = 7429499 (mod 8388608): B = 8558782930 (mod 9663676416), clock 30, endpoint 114374963 + 129140163 z. -/
def route1662 : Chain :=
  ⟨⟨8558782930, 9663676416⟩, 30, [], 30⟩

theorem line1662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8558782930 9663676416 :=
  path (face J) hinv route1662 (by decide +kernel)

/-- n = 7429578 (mod 8388608): B = 8558873938 (mod 9663676416), clock 30, endpoint 9264470438 + 10460353203 z. -/
def route1663 : Chain :=
  ⟨⟨8558873938, 9663676416⟩, 30, [], 30⟩

theorem line1663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8558873938 9663676416 :=
  path (face J) hinv route1663 (by decide +kernel)

/-- n = 7430001 (mod 8388608): B = 8559361234 (mod 9663676416), clock 30, endpoint 1029444212 + 1162261467 z. -/
def route1664 : Chain :=
  ⟨⟨8559361234, 9663676416⟩, 30, [], 30⟩

theorem line1664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8559361234 9663676416 :=
  path (face J) hinv route1664 (by decide +kernel)

/-- n = 7430162 (mod 8388608): B = 8559546706 (mod 9663676416), clock 30, endpoint 3088399556 + 3486784401 z. -/
def route1665 : Chain :=
  ⟨⟨8559546706, 9663676416⟩, 30, [], 30⟩

theorem line1665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8559546706 9663676416 :=
  path (face J) hinv route1665 (by decide +kernel)

/-- n = 7430383 (mod 8388608): B = 8559801298 (mod 9663676416), clock 30, endpoint 1029497141 + 1162261467 z. -/
def route1666 : Chain :=
  ⟨⟨8559801298, 9663676416⟩, 30, [], 30⟩

theorem line1666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8559801298 9663676416 :=
  path (face J) hinv route1666 (by decide +kernel)

/-- n = 7430761 (mod 8388608): B = 8560236754 (mod 9663676416), clock 30, endpoint 1029549512 + 1162261467 z. -/
def route1667 : Chain :=
  ⟨⟨8560236754, 9663676416⟩, 30, [], 30⟩

theorem line1667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8560236754 9663676416 :=
  path (face J) hinv route1667 (by decide +kernel)

/-- n = 7430789 (mod 8388608): B = 8560269010 (mod 9663676416), clock 30, endpoint 343184465 + 387420489 z. -/
def route1668 : Chain :=
  ⟨⟨8560269010, 9663676416⟩, 30, [], 30⟩

theorem line1668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8560269010 9663676416 :=
  path (face J) hinv route1668 (by decide +kernel)

/-- n = 7431504 (mod 8388608): B = 8561092690 (mod 9663676416), clock 30, endpoint 343217486 + 387420489 z. -/
def route1669 : Chain :=
  ⟨⟨8561092690, 9663676416⟩, 30, [], 30⟩

theorem line1669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8561092690 9663676416 :=
  path (face J) hinv route1669 (by decide +kernel)

/-- n = 7431551 (mod 8388608): B = 8561146834 (mod 9663676416), clock 30, endpoint 114406553 + 129140163 z. -/
def route1670 : Chain :=
  ⟨⟨8561146834, 9663676416⟩, 30, [], 30⟩

theorem line1670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8561146834 9663676416 :=
  path (face J) hinv route1670 (by decide +kernel)

/-- n = 7431587 (mod 8388608): B = 8561188306 (mod 9663676416), clock 30, endpoint 343221320 + 387420489 z. -/
def route1671 : Chain :=
  ⟨⟨8561188306, 9663676416⟩, 30, [], 30⟩

theorem line1671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8561188306 9663676416 :=
  path (face J) hinv route1671 (by decide +kernel)

/-- n = 7431803 (mod 8388608): B = 8561437138 (mod 9663676416), clock 30, endpoint 114410432 + 129140163 z. -/
def route1672 : Chain :=
  ⟨⟨8561437138, 9663676416⟩, 30, [], 30⟩

theorem line1672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8561437138 9663676416 :=
  path (face J) hinv route1672 (by decide +kernel)

/-- n = 7432505 (mod 8388608): B = 8562245842 (mod 9663676416), clock 30, endpoint 343263716 + 387420489 z. -/
def route1673 : Chain :=
  ⟨⟨8562245842, 9663676416⟩, 30, [], 30⟩

theorem line1673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8562245842 9663676416 :=
  path (face J) hinv route1673 (by decide +kernel)

/-- n = 7433112 (mod 8388608): B = 8562945106 (mod 9663676416), clock 30, endpoint 1029875249 + 1162261467 z. -/
def route1674 : Chain :=
  ⟨⟨8562945106, 9663676416⟩, 30, [], 30⟩

theorem line1674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8562945106 9663676416 :=
  path (face J) hinv route1674 (by decide +kernel)

/-- n = 7433171 (mod 8388608): B = 8563013074 (mod 9663676416), clock 30, endpoint 114431492 + 129140163 z. -/
def route1675 : Chain :=
  ⟨⟨8563013074, 9663676416⟩, 30, [], 30⟩

theorem line1675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8563013074 9663676416 :=
  path (face J) hinv route1675 (by decide +kernel)

/-- n = 7433176 (mod 8388608): B = 8563018834 (mod 9663676416), clock 30, endpoint 343294706 + 387420489 z. -/
def route1676 : Chain :=
  ⟨⟨8563018834, 9663676416⟩, 30, [], 30⟩

theorem line1676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8563018834 9663676416 :=
  path (face J) hinv route1676 (by decide +kernel)

/-- n = 7433261 (mod 8388608): B = 8563116754 (mod 9663676416), clock 30, endpoint 114432878 + 129140163 z. -/
def route1677 : Chain :=
  ⟨⟨8563116754, 9663676416⟩, 30, [], 30⟩

theorem line1677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8563116754 9663676416 :=
  path (face J) hinv route1677 (by decide +kernel)

/-- n = 7433268 (mod 8388608): B = 8563124818 (mod 9663676416), clock 30, endpoint 3089690588 + 3486784401 z. -/
def route1678 : Chain :=
  ⟨⟨8563124818, 9663676416⟩, 30, [], 30⟩

theorem line1678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8563124818 9663676416 :=
  path (face J) hinv route1678 (by decide +kernel)

/-- n = 7433678 (mod 8388608): B = 8563597138 (mod 9663676416), clock 30, endpoint 343317890 + 387420489 z. -/
def route1679 : Chain :=
  ⟨⟨8563597138, 9663676416⟩, 30, [], 30⟩

theorem line1679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8563597138 9663676416 :=
  path (face J) hinv route1679 (by decide +kernel)

/-- n = 7433682 (mod 8388608): B = 8563601746 (mod 9663676416), clock 30, endpoint 1029954224 + 1162261467 z. -/
def route1680 : Chain :=
  ⟨⟨8563601746, 9663676416⟩, 30, [], 30⟩

theorem line1680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8563601746 9663676416 :=
  path (face J) hinv route1680 (by decide +kernel)

/-- n = 7433716 (mod 8388608): B = 8563640914 (mod 9663676416), clock 30, endpoint 343319645 + 387420489 z. -/
def route1681 : Chain :=
  ⟨⟨8563640914, 9663676416⟩, 30, [], 30⟩

theorem line1681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8563640914 9663676416 :=
  path (face J) hinv route1681 (by decide +kernel)

/-- n = 7434164 (mod 8388608): B = 8564157010 (mod 9663676416), clock 30, endpoint 343340336 + 387420489 z. -/
def route1682 : Chain :=
  ⟨⟨8564157010, 9663676416⟩, 30, [], 30⟩

theorem line1682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8564157010 9663676416 :=
  path (face J) hinv route1682 (by decide +kernel)

/-- n = 7434278 (mod 8388608): B = 8564288338 (mod 9663676416), clock 30, endpoint 343345601 + 387420489 z. -/
def route1683 : Chain :=
  ⟨⟨8564288338, 9663676416⟩, 30, [], 30⟩

theorem line1683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8564288338 9663676416 :=
  path (face J) hinv route1683 (by decide +kernel)

/-- n = 7434286 (mod 8388608): B = 8564297554 (mod 9663676416), clock 30, endpoint 343345970 + 387420489 z. -/
def route1684 : Chain :=
  ⟨⟨8564297554, 9663676416⟩, 30, [], 30⟩

theorem line1684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8564297554 9663676416 :=
  path (face J) hinv route1684 (by decide +kernel)

/-- n = 7434311 (mod 8388608): B = 8564326354 (mod 9663676416), clock 30, endpoint 114449042 + 129140163 z. -/
def route1685 : Chain :=
  ⟨⟨8564326354, 9663676416⟩, 30, [], 30⟩

theorem line1685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8564326354 9663676416 :=
  path (face J) hinv route1685 (by decide +kernel)

/-- n = 7434622 (mod 8388608): B = 8564684626 (mod 9663676416), clock 30, endpoint 114453830 + 129140163 z. -/
def route1686 : Chain :=
  ⟨⟨8564684626, 9663676416⟩, 30, [], 30⟩

theorem line1686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8564684626 9663676416 :=
  path (face J) hinv route1686 (by decide +kernel)

/-- n = 7434655 (mod 8388608): B = 8564722642 (mod 9663676416), clock 30, endpoint 1030089035 + 1162261467 z. -/
def route1687 : Chain :=
  ⟨⟨8564722642, 9663676416⟩, 30, [], 30⟩

theorem line1687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8564722642 9663676416 :=
  path (face J) hinv route1687 (by decide +kernel)

/-- n = 7435285 (mod 8388608): B = 8565448402 (mod 9663676416), clock 30, endpoint 1030176326 + 1162261467 z. -/
def route1688 : Chain :=
  ⟨⟨8565448402, 9663676416⟩, 30, [], 30⟩

theorem line1688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8565448402 9663676416 :=
  path (face J) hinv route1688 (by decide +kernel)

/-- n = 7435601 (mod 8388608): B = 8565812434 (mod 9663676416), clock 30, endpoint 343406702 + 387420489 z. -/
def route1689 : Chain :=
  ⟨⟨8565812434, 9663676416⟩, 30, [], 30⟩

theorem line1689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8565812434 9663676416 :=
  path (face J) hinv route1689 (by decide +kernel)

/-- n = 7436095 (mod 8388608): B = 8566381522 (mod 9663676416), clock 30, endpoint 343429517 + 387420489 z. -/
def route1690 : Chain :=
  ⟨⟨8566381522, 9663676416⟩, 30, [], 30⟩

theorem line1690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8566381522 9663676416 :=
  path (face J) hinv route1690 (by decide +kernel)

/-- n = 7436380 (mod 8388608): B = 8566709842 (mod 9663676416), clock 30, endpoint 1030328039 + 1162261467 z. -/
def route1691 : Chain :=
  ⟨⟨8566709842, 9663676416⟩, 30, [], 30⟩

theorem line1691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8566709842 9663676416 :=
  path (face J) hinv route1691 (by decide +kernel)

/-- n = 7436870 (mod 8388608): B = 8567274322 (mod 9663676416), clock 30, endpoint 343465310 + 387420489 z. -/
def route1692 : Chain :=
  ⟨⟨8567274322, 9663676416⟩, 30, [], 30⟩

theorem line1692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8567274322 9663676416 :=
  path (face J) hinv route1692 (by decide +kernel)

/-- n = 7436986 (mod 8388608): B = 8567407954 (mod 9663676416), clock 30, endpoint 1030412000 + 1162261467 z. -/
def route1693 : Chain :=
  ⟨⟨8567407954, 9663676416⟩, 30, [], 30⟩

theorem line1693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8567407954 9663676416 :=
  path (face J) hinv route1693 (by decide +kernel)

/-- n = 7437072 (mod 8388608): B = 8567507026 (mod 9663676416), clock 30, endpoint 1030423916 + 1162261467 z. -/
def route1694 : Chain :=
  ⟨⟨8567507026, 9663676416⟩, 30, [], 30⟩

theorem line1694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8567507026 9663676416 :=
  path (face J) hinv route1694 (by decide +kernel)

/-- n = 7437268 (mod 8388608): B = 8567732818 (mod 9663676416), clock 30, endpoint 114494564 + 129140163 z. -/
def route1695 : Chain :=
  ⟨⟨8567732818, 9663676416⟩, 30, [], 30⟩

theorem line1695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8567732818 9663676416 :=
  path (face J) hinv route1695 (by decide +kernel)

/-- n = 7437422 (mod 8388608): B = 8567910226 (mod 9663676416), clock 30, endpoint 3091417226 + 3486784401 z. -/
def route1696 : Chain :=
  ⟨⟨8567910226, 9663676416⟩, 30, [], 30⟩

theorem line1696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8567910226 9663676416 :=
  path (face J) hinv route1696 (by decide +kernel)

/-- n = 7437518 (mod 8388608): B = 8568020818 (mod 9663676416), clock 30, endpoint 1030485710 + 1162261467 z. -/
def route1697 : Chain :=
  ⟨⟨8568020818, 9663676416⟩, 30, [], 30⟩

theorem line1697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8568020818 9663676416 :=
  path (face J) hinv route1697 (by decide +kernel)

/-- n = 7437660 (mod 8388608): B = 8568184402 (mod 9663676416), clock 30, endpoint 343501796 + 387420489 z. -/
def route1698 : Chain :=
  ⟨⟨8568184402, 9663676416⟩, 30, [], 30⟩

theorem line1698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8568184402 9663676416 :=
  path (face J) hinv route1698 (by decide +kernel)

/-- n = 7437950 (mod 8388608): B = 8568518482 (mod 9663676416), clock 30, endpoint 27824730248 + 31381059609 z. -/
def route1699 : Chain :=
  ⟨⟨8568518482, 9663676416⟩, 30, [], 30⟩

theorem line1699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8568518482 9663676416 :=
  path (face J) hinv route1699 (by decide +kernel)

/-- n = 7438073 (mod 8388608): B = 8568660178 (mod 9663676416), clock 30, endpoint 114506957 + 129140163 z. -/
def route1700 : Chain :=
  ⟨⟨8568660178, 9663676416⟩, 30, [], 30⟩

theorem line1700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8568660178 9663676416 :=
  path (face J) hinv route1700 (by decide +kernel)

/-- n = 7438164 (mod 8388608): B = 8568765010 (mod 9663676416), clock 30, endpoint 1030575215 + 1162261467 z. -/
def route1701 : Chain :=
  ⟨⟨8568765010, 9663676416⟩, 30, [], 30⟩

theorem line1701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8568765010 9663676416 :=
  path (face J) hinv route1701 (by decide +kernel)

/-- n = 7438216 (mod 8388608): B = 8568824914 (mod 9663676416), clock 30, endpoint 3091747259 + 3486784401 z. -/
def route1702 : Chain :=
  ⟨⟨8568824914, 9663676416⟩, 30, [], 30⟩

theorem line1702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8568824914 9663676416 :=
  path (face J) hinv route1702 (by decide +kernel)

/-- n = 7438482 (mod 8388608): B = 8569131346 (mod 9663676416), clock 30, endpoint 3091857824 + 3486784401 z. -/
def route1703 : Chain :=
  ⟨⟨8569131346, 9663676416⟩, 30, [], 30⟩

theorem line1703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8569131346 9663676416 :=
  path (face J) hinv route1703 (by decide +kernel)

/-- n = 7438648 (mod 8388608): B = 8569322578 (mod 9663676416), clock 30, endpoint 343547426 + 387420489 z. -/
def route1704 : Chain :=
  ⟨⟨8569322578, 9663676416⟩, 30, [], 30⟩

theorem line1704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8569322578 9663676416 :=
  path (face J) hinv route1704 (by decide +kernel)

/-- n = 7439272 (mod 8388608): B = 8570041426 (mod 9663676416), clock 30, endpoint 343576244 + 387420489 z. -/
def route1705 : Chain :=
  ⟨⟨8570041426, 9663676416⟩, 30, [], 30⟩

theorem line1705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8570041426 9663676416 :=
  path (face J) hinv route1705 (by decide +kernel)

/-- n = 7440997 (mod 8388608): B = 8572028626 (mod 9663676416), clock 30, endpoint 343655912 + 387420489 z. -/
def route1706 : Chain :=
  ⟨⟨8572028626, 9663676416⟩, 30, [], 30⟩

theorem line1706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8572028626 9663676416 :=
  path (face J) hinv route1706 (by decide +kernel)

/-- n = 7441320 (mod 8388608): B = 8572400722 (mod 9663676416), clock 30, endpoint 1031012489 + 1162261467 z. -/
def route1707 : Chain :=
  ⟨⟨8572400722, 9663676416⟩, 30, [], 30⟩

theorem line1707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8572400722 9663676416 :=
  path (face J) hinv route1707 (by decide +kernel)

/-- n = 7441391 (mod 8388608): B = 8572482514 (mod 9663676416), clock 30, endpoint 343674110 + 387420489 z. -/
def route1708 : Chain :=
  ⟨⟨8572482514, 9663676416⟩, 30, [], 30⟩

theorem line1708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8572482514 9663676416 :=
  path (face J) hinv route1708 (by decide +kernel)

/-- n = 7441662 (mod 8388608): B = 8572794706 (mod 9663676416), clock 30, endpoint 1031059874 + 1162261467 z. -/
def route1709 : Chain :=
  ⟨⟨8572794706, 9663676416⟩, 30, [], 30⟩

theorem line1709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8572794706 9663676416 :=
  path (face J) hinv route1709 (by decide +kernel)

/-- n = 7441743 (mod 8388608): B = 8572888018 (mod 9663676416), clock 30, endpoint 1031071094 + 1162261467 z. -/
def route1710 : Chain :=
  ⟨⟨8572888018, 9663676416⟩, 30, [], 30⟩

theorem line1710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8572888018 9663676416 :=
  path (face J) hinv route1710 (by decide +kernel)

/-- n = 7441906 (mod 8388608): B = 8573075794 (mod 9663676416), clock 30, endpoint 1031093678 + 1162261467 z. -/
def route1711 : Chain :=
  ⟨⟨8573075794, 9663676416⟩, 30, [], 30⟩

theorem line1711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8573075794 9663676416 :=
  path (face J) hinv route1711 (by decide +kernel)

/-- n = 7442149 (mod 8388608): B = 8573355730 (mod 9663676416), clock 30, endpoint 1031127347 + 1162261467 z. -/
def route1712 : Chain :=
  ⟨⟨8573355730, 9663676416⟩, 30, [], 30⟩

theorem line1712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8573355730 9663676416 :=
  path (face J) hinv route1712 (by decide +kernel)

/-- n = 7442206 (mod 8388608): B = 8573421394 (mod 9663676416), clock 30, endpoint 9280217189 + 10460353203 z. -/
def route1713 : Chain :=
  ⟨⟨8573421394, 9663676416⟩, 30, [], 30⟩

theorem line1713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8573421394 9663676416 :=
  path (face J) hinv route1713 (by decide +kernel)

/-- n = 7442249 (mod 8388608): B = 8573470930 (mod 9663676416), clock 30, endpoint 343713734 + 387420489 z. -/
def route1714 : Chain :=
  ⟨⟨8573470930, 9663676416⟩, 30, [], 30⟩

theorem line1714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8573470930 9663676416 :=
  path (face J) hinv route1714 (by decide +kernel)

/-- n = 7442411 (mod 8388608): B = 8573657554 (mod 9663676416), clock 30, endpoint 343721216 + 387420489 z. -/
def route1715 : Chain :=
  ⟨⟨8573657554, 9663676416⟩, 30, [], 30⟩

theorem line1715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8573657554 9663676416 :=
  path (face J) hinv route1715 (by decide +kernel)

/-- n = 7442487 (mod 8388608): B = 8573745106 (mod 9663676416), clock 30, endpoint 343724726 + 387420489 z. -/
def route1716 : Chain :=
  ⟨⟨8573745106, 9663676416⟩, 30, [], 30⟩

theorem line1716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8573745106 9663676416 :=
  path (face J) hinv route1716 (by decide +kernel)

/-- n = 7442573 (mod 8388608): B = 8573844178 (mod 9663676416), clock 30, endpoint 38192078 + 43046721 z. -/
def route1717 : Chain :=
  ⟨⟨8573844178, 9663676416⟩, 30, [], 30⟩

theorem line1717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8573844178 9663676416 :=
  path (face J) hinv route1717 (by decide +kernel)

/-- n = 7442643 (mod 8388608): B = 8573924818 (mod 9663676416), clock 30, endpoint 1031195792 + 1162261467 z. -/
def route1718 : Chain :=
  ⟨⟨8573924818, 9663676416⟩, 30, [], 30⟩

theorem line1718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8573924818 9663676416 :=
  path (face J) hinv route1718 (by decide +kernel)

/-- n = 7442742 (mod 8388608): B = 8574038866 (mod 9663676416), clock 30, endpoint 1031209508 + 1162261467 z. -/
def route1719 : Chain :=
  ⟨⟨8574038866, 9663676416⟩, 30, [], 30⟩

theorem line1719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8574038866 9663676416 :=
  path (face J) hinv route1719 (by decide +kernel)

/-- n = 7442753 (mod 8388608): B = 8574051538 (mod 9663676416), clock 30, endpoint 343737011 + 387420489 z. -/
def route1720 : Chain :=
  ⟨⟨8574051538, 9663676416⟩, 30, [], 30⟩

theorem line1720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8574051538 9663676416 :=
  path (face J) hinv route1720 (by decide +kernel)

/-- n = 7442791 (mod 8388608): B = 8574095314 (mod 9663676416), clock 30, endpoint 343738766 + 387420489 z. -/
def route1721 : Chain :=
  ⟨⟨8574095314, 9663676416⟩, 30, [], 30⟩

theorem line1721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8574095314 9663676416 :=
  path (face J) hinv route1721 (by decide +kernel)

/-- n = 7442894 (mod 8388608): B = 8574213970 (mod 9663676416), clock 30, endpoint 1031230568 + 1162261467 z. -/
def route1722 : Chain :=
  ⟨⟨8574213970, 9663676416⟩, 30, [], 30⟩

theorem line1722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8574213970 9663676416 :=
  path (face J) hinv route1722 (by decide +kernel)

/-- n = 7442935 (mod 8388608): B = 8574261202 (mod 9663676416), clock 30, endpoint 343745417 + 387420489 z. -/
def route1723 : Chain :=
  ⟨⟨8574261202, 9663676416⟩, 30, [], 30⟩

theorem line1723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8574261202 9663676416 :=
  path (face J) hinv route1723 (by decide +kernel)

/-- n = 7443051 (mod 8388608): B = 8574394834 (mod 9663676416), clock 30, endpoint 114583592 + 129140163 z. -/
def route1724 : Chain :=
  ⟨⟨8574394834, 9663676416⟩, 30, [], 30⟩

theorem line1724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8574394834 9663676416 :=
  path (face J) hinv route1724 (by decide +kernel)

/-- n = 7443279 (mod 8388608): B = 8574657490 (mod 9663676416), clock 30, endpoint 114587102 + 129140163 z. -/
def route1725 : Chain :=
  ⟨⟨8574657490, 9663676416⟩, 30, [], 30⟩

theorem line1725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8574657490 9663676416 :=
  path (face J) hinv route1725 (by decide +kernel)

/-- n = 7443886 (mod 8388608): B = 8575356754 (mod 9663676416), clock 30, endpoint 3094104035 + 3486784401 z. -/
def route1726 : Chain :=
  ⟨⟨8575356754, 9663676416⟩, 30, [], 30⟩

theorem line1726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8575356754 9663676416 :=
  path (face J) hinv route1726 (by decide +kernel)

/-- n = 7444291 (mod 8388608): B = 8575823314 (mod 9663676416), clock 30, endpoint 114602681 + 129140163 z. -/
def route1727 : Chain :=
  ⟨⟨8575823314, 9663676416⟩, 30, [], 30⟩

theorem line1727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8575823314 9663676416 :=
  path (face J) hinv route1727 (by decide +kernel)

/-- n = 7444498 (mod 8388608): B = 8576061778 (mod 9663676416), clock 30, endpoint 83547677225 + 94143178827 z. -/
def route1728 : Chain :=
  ⟨⟨8576061778, 9663676416⟩, 30, [], 30⟩

theorem line1728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8576061778 9663676416 :=
  path (face J) hinv route1728 (by decide +kernel)

/-- n = 7444638 (mod 8388608): B = 8576223058 (mod 9663676416), clock 30, endpoint 343824068 + 387420489 z. -/
def route1729 : Chain :=
  ⟨⟨8576223058, 9663676416⟩, 30, [], 30⟩

theorem line1729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8576223058 9663676416 :=
  path (face J) hinv route1729 (by decide +kernel)

/-- n = 7444817 (mod 8388608): B = 8576429266 (mod 9663676416), clock 30, endpoint 1031497004 + 1162261467 z. -/
def route1730 : Chain :=
  ⟨⟨8576429266, 9663676416⟩, 30, [], 30⟩

theorem line1730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8576429266 9663676416 :=
  path (face J) hinv route1730 (by decide +kernel)

/-- n = 7444991 (mod 8388608): B = 8576629714 (mod 9663676416), clock 30, endpoint 1031521112 + 1162261467 z. -/
def route1731 : Chain :=
  ⟨⟨8576629714, 9663676416⟩, 30, [], 30⟩

theorem line1731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8576629714 9663676416 :=
  path (face J) hinv route1731 (by decide +kernel)

/-- n = 7445071 (mod 8388608): B = 8576721874 (mod 9663676416), clock 30, endpoint 343844066 + 387420489 z. -/
def route1732 : Chain :=
  ⟨⟨8576721874, 9663676416⟩, 30, [], 30⟩

theorem line1732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8576721874 9663676416 :=
  path (face J) hinv route1732 (by decide +kernel)

/-- n = 7445144 (mod 8388608): B = 8576805970 (mod 9663676416), clock 30, endpoint 9283880792 + 10460353203 z. -/
def route1733 : Chain :=
  ⟨⟨8576805970, 9663676416⟩, 30, [], 30⟩

theorem line1733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8576805970 9663676416 :=
  path (face J) hinv route1733 (by decide +kernel)

/-- n = 7445331 (mod 8388608): B = 8577021394 (mod 9663676416), clock 30, endpoint 114618692 + 129140163 z. -/
def route1734 : Chain :=
  ⟨⟨8577021394, 9663676416⟩, 30, [], 30⟩

theorem line1734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8577021394 9663676416 :=
  path (face J) hinv route1734 (by decide +kernel)

/-- n = 7445709 (mod 8388608): B = 8577456850 (mod 9663676416), clock 30, endpoint 343873532 + 387420489 z. -/
def route1735 : Chain :=
  ⟨⟨8577456850, 9663676416⟩, 30, [], 30⟩

theorem line1735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8577456850 9663676416 :=
  path (face J) hinv route1735 (by decide +kernel)

/-- n = 7445801 (mod 8388608): B = 8577562834 (mod 9663676416), clock 30, endpoint 343877780 + 387420489 z. -/
def route1736 : Chain :=
  ⟨⟨8577562834, 9663676416⟩, 30, [], 30⟩

theorem line1736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8577562834 9663676416 :=
  path (face J) hinv route1736 (by decide +kernel)

/-- n = 7445843 (mod 8388608): B = 8577611218 (mod 9663676416), clock 30, endpoint 1031639159 + 1162261467 z. -/
def route1737 : Chain :=
  ⟨⟨8577611218, 9663676416⟩, 30, [], 30⟩

theorem line1737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8577611218 9663676416 :=
  path (face J) hinv route1737 (by decide +kernel)

/-- n = 7446023 (mod 8388608): B = 8577818578 (mod 9663676416), clock 30, endpoint 1031664098 + 1162261467 z. -/
def route1738 : Chain :=
  ⟨⟨8577818578, 9663676416⟩, 30, [], 30⟩

theorem line1738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8577818578 9663676416 :=
  path (face J) hinv route1738 (by decide +kernel)

/-- n = 7446343 (mod 8388608): B = 8578187218 (mod 9663676416), clock 30, endpoint 114634271 + 129140163 z. -/
def route1739 : Chain :=
  ⟨⟨8578187218, 9663676416⟩, 30, [], 30⟩

theorem line1739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8578187218 9663676416 :=
  path (face J) hinv route1739 (by decide +kernel)

/-- n = 7446543 (mod 8388608): B = 8578417618 (mod 9663676416), clock 30, endpoint 343912049 + 387420489 z. -/
def route1740 : Chain :=
  ⟨⟨8578417618, 9663676416⟩, 30, [], 30⟩

theorem line1740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8578417618 9663676416 :=
  path (face J) hinv route1740 (by decide +kernel)

/-- n = 7446898 (mod 8388608): B = 8578826578 (mod 9663676416), clock 30, endpoint 38214272 + 43046721 z. -/
def route1741 : Chain :=
  ⟨⟨8578826578, 9663676416⟩, 30, [], 30⟩

theorem line1741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8578826578 9663676416 :=
  path (face J) hinv route1741 (by decide +kernel)

/-- n = 7447179 (mod 8388608): B = 8579150290 (mod 9663676416), clock 30, endpoint 114647141 + 129140163 z. -/
def route1742 : Chain :=
  ⟨⟨8579150290, 9663676416⟩, 30, [], 30⟩

theorem line1742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8579150290 9663676416 :=
  path (face J) hinv route1742 (by decide +kernel)

/-- n = 7447336 (mod 8388608): B = 8579331154 (mod 9663676416), clock 30, endpoint 343948673 + 387420489 z. -/
def route1743 : Chain :=
  ⟨⟨8579331154, 9663676416⟩, 30, [], 30⟩

theorem line1743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8579331154 9663676416 :=
  path (face J) hinv route1743 (by decide +kernel)

/-- n = 7447412 (mod 8388608): B = 8579418706 (mod 9663676416), clock 30, endpoint 343952183 + 387420489 z. -/
def route1744 : Chain :=
  ⟨⟨8579418706, 9663676416⟩, 30, [], 30⟩

theorem line1744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8579418706 9663676416 :=
  path (face J) hinv route1744 (by decide +kernel)

/-- n = 7447754 (mod 8388608): B = 8579812690 (mod 9663676416), clock 30, endpoint 343967978 + 387420489 z. -/
def route1745 : Chain :=
  ⟨⟨8579812690, 9663676416⟩, 30, [], 30⟩

theorem line1745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8579812690 9663676416 :=
  path (face J) hinv route1745 (by decide +kernel)

/-- n = 7447913 (mod 8388608): B = 8579995858 (mod 9663676416), clock 30, endpoint 1031925962 + 1162261467 z. -/
def route1746 : Chain :=
  ⟨⟨8579995858, 9663676416⟩, 30, [], 30⟩

theorem line1746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8579995858 9663676416 :=
  path (face J) hinv route1746 (by decide +kernel)

/-- n = 7448674 (mod 8388608): B = 8580872530 (mod 9663676416), clock 30, endpoint 344010467 + 387420489 z. -/
def route1747 : Chain :=
  ⟨⟨8580872530, 9663676416⟩, 30, [], 30⟩

theorem line1747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8580872530 9663676416 :=
  path (face J) hinv route1747 (by decide +kernel)

/-- n = 7448742 (mod 8388608): B = 8580950866 (mod 9663676416), clock 30, endpoint 344013608 + 387420489 z. -/
def route1748 : Chain :=
  ⟨⟨8580950866, 9663676416⟩, 30, [], 30⟩

theorem line1748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8580950866 9663676416 :=
  path (face J) hinv route1748 (by decide +kernel)

/-- n = 7448787 (mod 8388608): B = 8581002706 (mod 9663676416), clock 30, endpoint 344015687 + 387420489 z. -/
def route1749 : Chain :=
  ⟨⟨8581002706, 9663676416⟩, 30, [], 30⟩

theorem line1749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8581002706 9663676416 :=
  path (face J) hinv route1749 (by decide +kernel)

/-- n = 7449418 (mod 8388608): B = 8581729618 (mod 9663676416), clock 30, endpoint 1032134483 + 1162261467 z. -/
def route1750 : Chain :=
  ⟨⟨8581729618, 9663676416⟩, 30, [], 30⟩

theorem line1750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8581729618 9663676416 :=
  path (face J) hinv route1750 (by decide +kernel)

/-- n = 7449426 (mod 8388608): B = 8581738834 (mod 9663676416), clock 30, endpoint 344045198 + 387420489 z. -/
def route1751 : Chain :=
  ⟨⟨8581738834, 9663676416⟩, 30, [], 30⟩

theorem line1751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8581738834 9663676416 :=
  path (face J) hinv route1751 (by decide +kernel)

/-- n = 7449657 (mod 8388608): B = 8582004946 (mod 9663676416), clock 30, endpoint 114685289 + 129140163 z. -/
def route1752 : Chain :=
  ⟨⟨8582004946, 9663676416⟩, 30, [], 30⟩

theorem line1752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8582004946 9663676416 :=
  path (face J) hinv route1752 (by decide +kernel)

/-- n = 7449736 (mod 8388608): B = 8582095954 (mod 9663676416), clock 30, endpoint 3096535628 + 3486784401 z. -/
def route1753 : Chain :=
  ⟨⟨8582095954, 9663676416⟩, 30, [], 30⟩

theorem line1753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8582095954 9663676416 :=
  path (face J) hinv route1753 (by decide +kernel)

/-- n = 7449966 (mod 8388608): B = 8582360914 (mod 9663676416), clock 30, endpoint 344070137 + 387420489 z. -/
def route1754 : Chain :=
  ⟨⟨8582360914, 9663676416⟩, 30, [], 30⟩

theorem line1754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8582360914 9663676416 :=
  path (face J) hinv route1754 (by decide +kernel)

/-- n = 7449976 (mod 8388608): B = 8582372434 (mod 9663676416), clock 30, endpoint 38230067 + 43046721 z. -/
def route1755 : Chain :=
  ⟨⟨8582372434, 9663676416⟩, 30, [], 30⟩

theorem line1755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8582372434 9663676416 :=
  path (face J) hinv route1755 (by decide +kernel)

/-- n = 7450216 (mod 8388608): B = 8582648914 (mod 9663676416), clock 30, endpoint 1032245048 + 1162261467 z. -/
def route1756 : Chain :=
  ⟨⟨8582648914, 9663676416⟩, 30, [], 30⟩

theorem line1756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8582648914 9663676416 :=
  path (face J) hinv route1756 (by decide +kernel)

/-- n = 7450654 (mod 8388608): B = 8583153490 (mod 9663676416), clock 30, endpoint 1032305735 + 1162261467 z. -/
def route1757 : Chain :=
  ⟨⟨8583153490, 9663676416⟩, 30, [], 30⟩

theorem line1757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8583153490 9663676416 :=
  path (face J) hinv route1757 (by decide +kernel)

/-- n = 7450867 (mod 8388608): B = 8583398866 (mod 9663676416), clock 30, endpoint 1032335246 + 1162261467 z. -/
def route1758 : Chain :=
  ⟨⟨8583398866, 9663676416⟩, 30, [], 30⟩

theorem line1758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8583398866 9663676416 :=
  path (face J) hinv route1758 (by decide +kernel)

/-- n = 7450943 (mod 8388608): B = 8583486418 (mod 9663676416), clock 30, endpoint 1032345776 + 1162261467 z. -/
def route1759 : Chain :=
  ⟨⟨8583486418, 9663676416⟩, 30, [], 30⟩

theorem line1759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8583486418 9663676416 :=
  path (face J) hinv route1759 (by decide +kernel)

/-- n = 7451262 (mod 8388608): B = 8583853906 (mod 9663676416), clock 30, endpoint 1032389975 + 1162261467 z. -/
def route1760 : Chain :=
  ⟨⟨8583853906, 9663676416⟩, 30, [], 30⟩

theorem line1760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8583853906 9663676416 :=
  path (face J) hinv route1760 (by decide +kernel)

/-- n = 7451448 (mod 8388608): B = 8584068178 (mod 9663676416), clock 30, endpoint 344138582 + 387420489 z. -/
def route1761 : Chain :=
  ⟨⟨8584068178, 9663676416⟩, 30, [], 30⟩

theorem line1761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8584068178 9663676416 :=
  path (face J) hinv route1761 (by decide +kernel)

/-- n = 7452339 (mod 8388608): B = 8585094610 (mod 9663676416), clock 30, endpoint 1032539195 + 1162261467 z. -/
def route1762 : Chain :=
  ⟨⟨8585094610, 9663676416⟩, 30, [], 30⟩

theorem line1762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8585094610 9663676416 :=
  path (face J) hinv route1762 (by decide +kernel)

/-- n = 7452719 (mod 8388608): B = 8585532370 (mod 9663676416), clock 30, endpoint 1032591845 + 1162261467 z. -/
def route1763 : Chain :=
  ⟨⟨8585532370, 9663676416⟩, 30, [], 30⟩

theorem line1763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8585532370 9663676416 :=
  path (face J) hinv route1763 (by decide +kernel)

/-- n = 7452869 (mod 8388608): B = 8585705170 (mod 9663676416), clock 30, endpoint 114734738 + 129140163 z. -/
def route1764 : Chain :=
  ⟨⟨8585705170, 9663676416⟩, 30, [], 30⟩

theorem line1764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8585705170 9663676416 :=
  path (face J) hinv route1764 (by decide +kernel)

/-- n = 7452904 (mod 8388608): B = 8585745490 (mod 9663676416), clock 30, endpoint 1032617477 + 1162261467 z. -/
def route1765 : Chain :=
  ⟨⟨8585745490, 9663676416⟩, 30, [], 30⟩

theorem line1765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8585745490 9663676416 :=
  path (face J) hinv route1765 (by decide +kernel)

/-- n = 7453054 (mod 8388608): B = 8585918290 (mod 9663676416), clock 30, endpoint 38245862 + 43046721 z. -/
def route1766 : Chain :=
  ⟨⟨8585918290, 9663676416⟩, 30, [], 30⟩

theorem line1766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8585918290 9663676416 :=
  path (face J) hinv route1766 (by decide +kernel)

/-- n = 7453274 (mod 8388608): B = 8586171730 (mod 9663676416), clock 30, endpoint 1032668741 + 1162261467 z. -/
def route1767 : Chain :=
  ⟨⟨8586171730, 9663676416⟩, 30, [], 30⟩

theorem line1767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8586171730 9663676416 :=
  path (face J) hinv route1767 (by decide +kernel)

/-- n = 7453654 (mod 8388608): B = 8586609490 (mod 9663676416), clock 30, endpoint 1032721391 + 1162261467 z. -/
def route1768 : Chain :=
  ⟨⟨8586609490, 9663676416⟩, 30, [], 30⟩

theorem line1768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8586609490 9663676416 :=
  path (face J) hinv route1768 (by decide +kernel)

/-- n = 7454200 (mod 8388608): B = 8587238482 (mod 9663676416), clock 30, endpoint 3098391122 + 3486784401 z. -/
def route1769 : Chain :=
  ⟨⟨8587238482, 9663676416⟩, 30, [], 30⟩

theorem line1769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8587238482 9663676416 :=
  path (face J) hinv route1769 (by decide +kernel)

/-- n = 7454566 (mod 8388608): B = 8587660114 (mod 9663676416), clock 30, endpoint 1032847751 + 1162261467 z. -/
def route1770 : Chain :=
  ⟨⟨8587660114, 9663676416⟩, 30, [], 30⟩

theorem line1770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8587660114 9663676416 :=
  path (face J) hinv route1770 (by decide +kernel)

/-- n = 7454846 (mod 8388608): B = 8587982674 (mod 9663676416), clock 30, endpoint 3098659637 + 3486784401 z. -/
def route1771 : Chain :=
  ⟨⟨8587982674, 9663676416⟩, 30, [], 30⟩

theorem line1771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8587982674 9663676416 :=
  path (face J) hinv route1771 (by decide +kernel)

/-- n = 7455038 (mod 8388608): B = 8588203858 (mod 9663676416), clock 30, endpoint 114768128 + 129140163 z. -/
def route1772 : Chain :=
  ⟨⟨8588203858, 9663676416⟩, 30, [], 30⟩

theorem line1772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8588203858 9663676416 :=
  path (face J) hinv route1772 (by decide +kernel)

/-- n = 7455104 (mod 8388608): B = 8588279890 (mod 9663676416), clock 30, endpoint 344307431 + 387420489 z. -/
def route1773 : Chain :=
  ⟨⟨8588279890, 9663676416⟩, 30, [], 30⟩

theorem line1773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8588279890 9663676416 :=
  path (face J) hinv route1773 (by decide +kernel)

/-- n = 7455444 (mod 8388608): B = 8588671570 (mod 9663676416), clock 30, endpoint 3098908199 + 3486784401 z. -/
def route1774 : Chain :=
  ⟨⟨8588671570, 9663676416⟩, 30, [], 30⟩

theorem line1774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8588671570 9663676416 :=
  path (face J) hinv route1774 (by decide +kernel)

/-- n = 7456601 (mod 8388608): B = 8590004434 (mod 9663676416), clock 30, endpoint 344376569 + 387420489 z. -/
def route1775 : Chain :=
  ⟨⟨8590004434, 9663676416⟩, 30, [], 30⟩

theorem line1775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8590004434 9663676416 :=
  path (face J) hinv route1775 (by decide +kernel)

/-- n = 7456717 (mod 8388608): B = 8590138066 (mod 9663676416), clock 30, endpoint 114793976 + 129140163 z. -/
def route1776 : Chain :=
  ⟨⟨8590138066, 9663676416⟩, 30, [], 30⟩

theorem line1776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8590138066 9663676416 :=
  path (face J) hinv route1776 (by decide +kernel)

/-- n = 7456727 (mod 8388608): B = 8590149586 (mod 9663676416), clock 30, endpoint 1033147163 + 1162261467 z. -/
def route1777 : Chain :=
  ⟨⟨8590149586, 9663676416⟩, 30, [], 30⟩

theorem line1777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8590149586 9663676416 :=
  path (face J) hinv route1777 (by decide +kernel)

/-- n = 7457546 (mod 8388608): B = 8591093074 (mod 9663676416), clock 30, endpoint 114806738 + 129140163 z. -/
def route1778 : Chain :=
  ⟨⟨8591093074, 9663676416⟩, 30, [], 30⟩

theorem line1778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8591093074 9663676416 :=
  path (face J) hinv route1778 (by decide +kernel)

/-- n = 7457607 (mod 8388608): B = 8591163346 (mod 9663676416), clock 30, endpoint 38269226 + 43046721 z. -/
def route1779 : Chain :=
  ⟨⟨8591163346, 9663676416⟩, 30, [], 30⟩

theorem line1779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8591163346 9663676416 :=
  path (face J) hinv route1779 (by decide +kernel)

/-- n = 7457738 (mod 8388608): B = 8591314258 (mod 9663676416), clock 30, endpoint 1033287239 + 1162261467 z. -/
def route1780 : Chain :=
  ⟨⟨8591314258, 9663676416⟩, 30, [], 30⟩

theorem line1780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8591314258 9663676416 :=
  path (face J) hinv route1780 (by decide +kernel)

/-- n = 7457939 (mod 8388608): B = 8591545810 (mod 9663676416), clock 30, endpoint 344438363 + 387420489 z. -/
def route1781 : Chain :=
  ⟨⟨8591545810, 9663676416⟩, 30, [], 30⟩

theorem line1781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8591545810 9663676416 :=
  path (face J) hinv route1781 (by decide +kernel)

/-- n = 7457943 (mod 8388608): B = 8591550418 (mod 9663676416), clock 30, endpoint 1033315643 + 1162261467 z. -/
def route1782 : Chain :=
  ⟨⟨8591550418, 9663676416⟩, 30, [], 30⟩

theorem line1782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8591550418 9663676416 :=
  path (face J) hinv route1782 (by decide +kernel)

/-- n = 7458004 (mod 8388608): B = 8591620690 (mod 9663676416), clock 30, endpoint 1033324094 + 1162261467 z. -/
def route1783 : Chain :=
  ⟨⟨8591620690, 9663676416⟩, 30, [], 30⟩

theorem line1783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8591620690 9663676416 :=
  path (face J) hinv route1783 (by decide +kernel)

/-- n = 7458095 (mod 8388608): B = 8591725522 (mod 9663676416), clock 30, endpoint 1033336703 + 1162261467 z. -/
def route1784 : Chain :=
  ⟨⟨8591725522, 9663676416⟩, 30, [], 30⟩

theorem line1784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8591725522 9663676416 :=
  path (face J) hinv route1784 (by decide +kernel)

/-- n = 7458232 (mod 8388608): B = 8591883346 (mod 9663676416), clock 30, endpoint 1033355684 + 1162261467 z. -/
def route1785 : Chain :=
  ⟨⟨8591883346, 9663676416⟩, 30, [], 30⟩

theorem line1785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8591883346 9663676416 :=
  path (face J) hinv route1785 (by decide +kernel)

/-- n = 7458726 (mod 8388608): B = 8592452434 (mod 9663676416), clock 30, endpoint 1033424129 + 1162261467 z. -/
def route1786 : Chain :=
  ⟨⟨8592452434, 9663676416⟩, 30, [], 30⟩

theorem line1786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8592452434 9663676416 :=
  path (face J) hinv route1786 (by decide +kernel)

/-- n = 7458767 (mod 8388608): B = 8592499666 (mod 9663676416), clock 30, endpoint 344476604 + 387420489 z. -/
def route1787 : Chain :=
  ⟨⟨8592499666, 9663676416⟩, 30, [], 30⟩

theorem line1787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8592499666 9663676416 :=
  path (face J) hinv route1787 (by decide +kernel)

/-- n = 7458775 (mod 8388608): B = 8592508882 (mod 9663676416), clock 30, endpoint 344476973 + 387420489 z. -/
def route1788 : Chain :=
  ⟨⟨8592508882, 9663676416⟩, 30, [], 30⟩

theorem line1788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8592508882 9663676416 :=
  path (face J) hinv route1788 (by decide +kernel)

/-- n = 7459155 (mod 8388608): B = 8592946642 (mod 9663676416), clock 30, endpoint 344494523 + 387420489 z. -/
def route1789 : Chain :=
  ⟨⟨8592946642, 9663676416⟩, 30, [], 30⟩

theorem line1789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8592946642 9663676416 :=
  path (face J) hinv route1789 (by decide +kernel)

/-- n = 7459463 (mod 8388608): B = 8593301458 (mod 9663676416), clock 30, endpoint 1033526243 + 1162261467 z. -/
def route1790 : Chain :=
  ⟨⟨8593301458, 9663676416⟩, 30, [], 30⟩

theorem line1790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8593301458 9663676416 :=
  path (face J) hinv route1790 (by decide +kernel)

/-- n = 7459634 (mod 8388608): B = 8593498450 (mod 9663676416), clock 30, endpoint 344516645 + 387420489 z. -/
def route1791 : Chain :=
  ⟨⟨8593498450, 9663676416⟩, 30, [], 30⟩

theorem line1791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8593498450 9663676416 :=
  path (face J) hinv route1791 (by decide +kernel)

/-- n = 7459898 (mod 8388608): B = 8593802578 (mod 9663676416), clock 30, endpoint 3100759535 + 3486784401 z. -/
def route1792 : Chain :=
  ⟨⟨8593802578, 9663676416⟩, 30, [], 30⟩

theorem line1792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8593802578 9663676416 :=
  path (face J) hinv route1792 (by decide +kernel)

/-- n = 7460032 (mod 8388608): B = 8593956946 (mod 9663676416), clock 30, endpoint 3100815233 + 3486784401 z. -/
def route1793 : Chain :=
  ⟨⟨8593956946, 9663676416⟩, 30, [], 30⟩

theorem line1793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8593956946 9663676416 :=
  path (face J) hinv route1793 (by decide +kernel)

/-- n = 7460115 (mod 8388608): B = 8594052562 (mod 9663676416), clock 30, endpoint 38282096 + 43046721 z. -/
def route1794 : Chain :=
  ⟨⟨8594052562, 9663676416⟩, 30, [], 30⟩

theorem line1794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8594052562 9663676416 :=
  path (face J) hinv route1794 (by decide +kernel)

/-- n = 7460177 (mod 8388608): B = 8594123986 (mod 9663676416), clock 30, endpoint 1033625168 + 1162261467 z. -/
def route1795 : Chain :=
  ⟨⟨8594123986, 9663676416⟩, 30, [], 30⟩

theorem line1795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8594123986 9663676416 :=
  path (face J) hinv route1795 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow1Depth23P
