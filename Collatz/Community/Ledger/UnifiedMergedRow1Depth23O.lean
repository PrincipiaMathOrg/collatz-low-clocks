import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,1) depth 23 O: 1796 of 32315 merged classes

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

namespace CollatzConjecture.UnifiedMergedRow1Depth23O
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 6555807 (mod 8388608): B = 7552289746 (mod 9663676416), clock 30, endpoint 2724967700 + 3486784401 z. -/
def route0 : Chain :=
  ⟨⟨7552289746, 9663676416⟩, 30, [], 30⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7552289746 9663676416 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 6555865 (mod 8388608): B = 7552356562 (mod 9663676416), clock 30, endpoint 302776868 + 387420489 z. -/
def route1 : Chain :=
  ⟨⟨7552356562, 9663676416⟩, 30, [], 30⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7552356562 9663676416 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 6555913 (mod 8388608): B = 7552411858 (mod 9663676416), clock 30, endpoint 100926362 + 129140163 z. -/
def route2 : Chain :=
  ⟨⟨7552411858, 9663676416⟩, 30, [], 30⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7552411858 9663676416 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 6556039 (mod 8388608): B = 7552557010 (mod 9663676416), clock 30, endpoint 302784905 + 387420489 z. -/
def route3 : Chain :=
  ⟨⟨7552557010, 9663676416⟩, 30, [], 30⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7552557010 9663676416 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 6556106 (mod 8388608): B = 7552634194 (mod 9663676416), clock 30, endpoint 2725091981 + 3486784401 z. -/
def route4 : Chain :=
  ⟨⟨7552634194, 9663676416⟩, 30, [], 30⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7552634194 9663676416 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 6557222 (mod 8388608): B = 7553919826 (mod 9663676416), clock 30, endpoint 8176667573 + 10460353203 z. -/
def route5 : Chain :=
  ⟨⟨7553919826, 9663676416⟩, 30, [], 30⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7553919826 9663676416 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 6557716 (mod 8388608): B = 7554488914 (mod 9663676416), clock 30, endpoint 908587064 + 1162261467 z. -/
def route6 : Chain :=
  ⟨⟨7554488914, 9663676416⟩, 30, [], 30⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7554488914 9663676416 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 6557735 (mod 8388608): B = 7554510802 (mod 9663676416), clock 30, endpoint 2725769090 + 3486784401 z. -/
def route7 : Chain :=
  ⟨⟨7554510802, 9663676416⟩, 30, [], 30⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7554510802 9663676416 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 6558016 (mod 8388608): B = 7554834514 (mod 9663676416), clock 30, endpoint 302876210 + 387420489 z. -/
def route8 : Chain :=
  ⟨⟨7554834514, 9663676416⟩, 30, [], 30⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7554834514 9663676416 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 6558130 (mod 8388608): B = 7554965842 (mod 9663676416), clock 30, endpoint 302881475 + 387420489 z. -/
def route9 : Chain :=
  ⟨⟨7554965842, 9663676416⟩, 30, [], 30⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7554965842 9663676416 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 6558307 (mod 8388608): B = 7555169746 (mod 9663676416), clock 30, endpoint 100963217 + 129140163 z. -/
def route10 : Chain :=
  ⟨⟨7555169746, 9663676416⟩, 30, [], 30⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7555169746 9663676416 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 6558438 (mod 8388608): B = 7555320658 (mod 9663676416), clock 30, endpoint 908687099 + 1162261467 z. -/
def route11 : Chain :=
  ⟨⟨7555320658, 9663676416⟩, 30, [], 30⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7555320658 9663676416 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 6558472 (mod 8388608): B = 7555359826 (mod 9663676416), clock 30, endpoint 302897270 + 387420489 z. -/
def route12 : Chain :=
  ⟨⟨7555359826, 9663676416⟩, 30, [], 30⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7555359826 9663676416 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 6558852 (mod 8388608): B = 7555797586 (mod 9663676416), clock 30, endpoint 302914820 + 387420489 z. -/
def route13 : Chain :=
  ⟨⟨7555797586, 9663676416⟩, 30, [], 30⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7555797586 9663676416 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 6558958 (mod 8388608): B = 7555919698 (mod 9663676416), clock 30, endpoint 302919716 + 387420489 z. -/
def route14 : Chain :=
  ⟨⟨7555919698, 9663676416⟩, 30, [], 30⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7555919698 9663676416 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 6558960 (mod 8388608): B = 7555922002 (mod 9663676416), clock 30, endpoint 100973270 + 129140163 z. -/
def route15 : Chain :=
  ⟨⟨7555922002, 9663676416⟩, 30, [], 30⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7555922002 9663676416 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 6559080 (mod 8388608): B = 7556060242 (mod 9663676416), clock 30, endpoint 302925350 + 387420489 z. -/
def route16 : Chain :=
  ⟨⟨7556060242, 9663676416⟩, 30, [], 30⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7556060242 9663676416 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 6559107 (mod 8388608): B = 7556091346 (mod 9663676416), clock 30, endpoint 908779790 + 1162261467 z. -/
def route17 : Chain :=
  ⟨⟨7556091346, 9663676416⟩, 30, [], 30⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7556091346 9663676416 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 6559429 (mod 8388608): B = 7556462290 (mod 9663676416), clock 30, endpoint 33660164 + 43046721 z. -/
def route18 : Chain :=
  ⟨⟨7556462290, 9663676416⟩, 30, [], 30⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7556462290 9663676416 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 6560175 (mod 8388608): B = 7557321682 (mod 9663676416), clock 30, endpoint 2726783291 + 3486784401 z. -/
def route19 : Chain :=
  ⟨⟨7557321682, 9663676416⟩, 30, [], 30⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7557321682 9663676416 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 6560216 (mod 8388608): B = 7557368914 (mod 9663676416), clock 30, endpoint 908933444 + 1162261467 z. -/
def route20 : Chain :=
  ⟨⟨7557368914, 9663676416⟩, 30, [], 30⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7557368914 9663676416 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 6560247 (mod 8388608): B = 7557404626 (mod 9663676416), clock 30, endpoint 908937740 + 1162261467 z. -/
def route21 : Chain :=
  ⟨⟨7557404626, 9663676416⟩, 30, [], 30⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7557404626 9663676416 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 6560471 (mod 8388608): B = 7557662674 (mod 9663676416), clock 30, endpoint 2726906330 + 3486784401 z. -/
def route22 : Chain :=
  ⟨⟨7557662674, 9663676416⟩, 30, [], 30⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7557662674 9663676416 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 6560623 (mod 8388608): B = 7557837778 (mod 9663676416), clock 30, endpoint 302996612 + 387420489 z. -/
def route23 : Chain :=
  ⟨⟨7557837778, 9663676416⟩, 30, [], 30⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7557837778 9663676416 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 6561147 (mod 8388608): B = 7558441426 (mod 9663676416), clock 30, endpoint 101006939 + 129140163 z. -/
def route24 : Chain :=
  ⟨⟨7558441426, 9663676416⟩, 30, [], 30⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7558441426 9663676416 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 6561235 (mod 8388608): B = 7558542802 (mod 9663676416), clock 30, endpoint 909074630 + 1162261467 z. -/
def route25 : Chain :=
  ⟨⟨7558542802, 9663676416⟩, 30, [], 30⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7558542802 9663676416 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 6561856 (mod 8388608): B = 7559258194 (mod 9663676416), clock 30, endpoint 909160670 + 1162261467 z. -/
def route26 : Chain :=
  ⟨⟨7559258194, 9663676416⟩, 30, [], 30⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7559258194 9663676416 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 6561871 (mod 8388608): B = 7559275474 (mod 9663676416), clock 30, endpoint 909162749 + 1162261467 z. -/
def route27 : Chain :=
  ⟨⟨7559275474, 9663676416⟩, 30, [], 30⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7559275474 9663676416 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 6561992 (mod 8388608): B = 7559414866 (mod 9663676416), clock 30, endpoint 909179513 + 1162261467 z. -/
def route28 : Chain :=
  ⟨⟨7559414866, 9663676416⟩, 30, [], 30⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7559414866 9663676416 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 6562198 (mod 8388608): B = 7559652178 (mod 9663676416), clock 30, endpoint 909208055 + 1162261467 z. -/
def route29 : Chain :=
  ⟨⟨7559652178, 9663676416⟩, 30, [], 30⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7559652178 9663676416 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 6562238 (mod 8388608): B = 7559698258 (mod 9663676416), clock 30, endpoint 909213599 + 1162261467 z. -/
def route30 : Chain :=
  ⟨⟨7559698258, 9663676416⟩, 30, [], 30⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7559698258 9663676416 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 6562296 (mod 8388608): B = 7559765074 (mod 9663676416), clock 30, endpoint 909221633 + 1162261467 z. -/
def route31 : Chain :=
  ⟨⟨7559765074, 9663676416⟩, 30, [], 30⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7559765074 9663676416 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 6562350 (mod 8388608): B = 7559827282 (mod 9663676416), clock 30, endpoint 909229115 + 1162261467 z. -/
def route32 : Chain :=
  ⟨⟨7559827282, 9663676416⟩, 30, [], 30⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7559827282 9663676416 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 6562501 (mod 8388608): B = 7560001234 (mod 9663676416), clock 30, endpoint 101027783 + 129140163 z. -/
def route33 : Chain :=
  ⟨⟨7560001234, 9663676416⟩, 30, [], 30⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7560001234 9663676416 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 6562706 (mod 8388608): B = 7560237394 (mod 9663676416), clock 30, endpoint 2727835319 + 3486784401 z. -/
def route34 : Chain :=
  ⟨⟨7560237394, 9663676416⟩, 30, [], 30⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7560237394 9663676416 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 6563967 (mod 8388608): B = 7561690066 (mod 9663676416), clock 30, endpoint 303151052 + 387420489 z. -/
def route35 : Chain :=
  ⟨⟨7561690066, 9663676416⟩, 30, [], 30⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7561690066 9663676416 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 6564043 (mod 8388608): B = 7561777618 (mod 9663676416), clock 30, endpoint 303154562 + 387420489 z. -/
def route36 : Chain :=
  ⟨⟨7561777618, 9663676416⟩, 30, [], 30⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7561777618 9663676416 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 6564298 (mod 8388608): B = 7562071378 (mod 9663676416), clock 30, endpoint 2728497044 + 3486784401 z. -/
def route37 : Chain :=
  ⟨⟨7562071378, 9663676416⟩, 30, [], 30⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7562071378 9663676416 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 6565335 (mod 8388608): B = 7563266002 (mod 9663676416), clock 30, endpoint 2728928081 + 3486784401 z. -/
def route38 : Chain :=
  ⟨⟨7563266002, 9663676416⟩, 30, [], 30⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7563266002 9663676416 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 6565337 (mod 8388608): B = 7563268306 (mod 9663676416), clock 30, endpoint 101071442 + 129140163 z. -/
def route39 : Chain :=
  ⟨⟨7563268306, 9663676416⟩, 30, [], 30⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7563268306 9663676416 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 6566179 (mod 8388608): B = 7564238290 (mod 9663676416), clock 30, endpoint 303253211 + 387420489 z. -/
def route40 : Chain :=
  ⟨⟨7564238290, 9663676416⟩, 30, [], 30⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7564238290 9663676416 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 6566259 (mod 8388608): B = 7564330450 (mod 9663676416), clock 30, endpoint 909770717 + 1162261467 z. -/
def route41 : Chain :=
  ⟨⟨7564330450, 9663676416⟩, 30, [], 30⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7564330450 9663676416 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 6566358 (mod 8388608): B = 7564444498 (mod 9663676416), clock 30, endpoint 909784433 + 1162261467 z. -/
def route42 : Chain :=
  ⟨⟨7564444498, 9663676416⟩, 30, [], 30⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7564444498 9663676416 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 6566520 (mod 8388608): B = 7564631122 (mod 9663676416), clock 30, endpoint 303268961 + 387420489 z. -/
def route43 : Chain :=
  ⟨⟨7564631122, 9663676416⟩, 30, [], 30⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7564631122 9663676416 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 6566559 (mod 8388608): B = 7564676050 (mod 9663676416), clock 30, endpoint 303270761 + 387420489 z. -/
def route44 : Chain :=
  ⟨⟨7564676050, 9663676416⟩, 30, [], 30⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7564676050 9663676416 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 6566586 (mod 8388608): B = 7564707154 (mod 9663676416), clock 30, endpoint 909816023 + 1162261467 z. -/
def route45 : Chain :=
  ⟨⟨7564707154, 9663676416⟩, 30, [], 30⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7564707154 9663676416 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 6566814 (mod 8388608): B = 7564969810 (mod 9663676416), clock 30, endpoint 909847613 + 1162261467 z. -/
def route46 : Chain :=
  ⟨⟨7564969810, 9663676416⟩, 30, [], 30⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7564969810 9663676416 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 6566891 (mod 8388608): B = 7565058514 (mod 9663676416), clock 30, endpoint 303286094 + 387420489 z. -/
def route47 : Chain :=
  ⟨⟨7565058514, 9663676416⟩, 30, [], 30⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7565058514 9663676416 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 6567159 (mod 8388608): B = 7565367250 (mod 9663676416), clock 30, endpoint 303298472 + 387420489 z. -/
def route48 : Chain :=
  ⟨⟨7565367250, 9663676416⟩, 30, [], 30⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7565367250 9663676416 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 6567232 (mod 8388608): B = 7565451346 (mod 9663676416), clock 30, endpoint 909905528 + 1162261467 z. -/
def route49 : Chain :=
  ⟨⟨7565451346, 9663676416⟩, 30, [], 30⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7565451346 9663676416 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 6567688 (mod 8388608): B = 7565976658 (mod 9663676416), clock 30, endpoint 909968708 + 1162261467 z. -/
def route50 : Chain :=
  ⟨⟨7565976658, 9663676416⟩, 30, [], 30⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7565976658 9663676416 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 6567954 (mod 8388608): B = 7566283090 (mod 9663676416), clock 30, endpoint 910005563 + 1162261467 z. -/
def route51 : Chain :=
  ⟨⟨7566283090, 9663676416⟩, 30, [], 30⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7566283090 9663676416 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 6567957 (mod 8388608): B = 7566286546 (mod 9663676416), clock 30, endpoint 303335327 + 387420489 z. -/
def route52 : Chain :=
  ⟨⟨7566286546, 9663676416⟩, 30, [], 30⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7566286546 9663676416 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 6568071 (mod 8388608): B = 7566417874 (mod 9663676416), clock 30, endpoint 303340592 + 387420489 z. -/
def route53 : Chain :=
  ⟨⟨7566417874, 9663676416⟩, 30, [], 30⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7566417874 9663676416 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 6568527 (mod 8388608): B = 7566943186 (mod 9663676416), clock 30, endpoint 303361652 + 387420489 z. -/
def route54 : Chain :=
  ⟨⟨7566943186, 9663676416⟩, 30, [], 30⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7566943186 9663676416 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 6568839 (mod 8388608): B = 7567302610 (mod 9663676416), clock 30, endpoint 303376061 + 387420489 z. -/
def route55 : Chain :=
  ⟨⟨7567302610, 9663676416⟩, 30, [], 30⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7567302610 9663676416 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 6570014 (mod 8388608): B = 7568656210 (mod 9663676416), clock 30, endpoint 8192618822 + 10460353203 z. -/
def route56 : Chain :=
  ⟨⟨7568656210, 9663676416⟩, 30, [], 30⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7568656210 9663676416 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 6570225 (mod 8388608): B = 7568899282 (mod 9663676416), clock 30, endpoint 101146691 + 129140163 z. -/
def route57 : Chain :=
  ⟨⟨7568899282, 9663676416⟩, 30, [], 30⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7568899282 9663676416 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 6570453 (mod 8388608): B = 7569161938 (mod 9663676416), clock 30, endpoint 101150201 + 129140163 z. -/
def route58 : Chain :=
  ⟨⟨7569161938, 9663676416⟩, 30, [], 30⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7569161938 9663676416 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 6570467 (mod 8388608): B = 7569178066 (mod 9663676416), clock 30, endpoint 101150417 + 129140163 z. -/
def route59 : Chain :=
  ⟨⟨7569178066, 9663676416⟩, 30, [], 30⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7569178066 9663676416 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 6570653 (mod 8388608): B = 7569392338 (mod 9663676416), clock 30, endpoint 303459839 + 387420489 z. -/
def route60 : Chain :=
  ⟨⟨7569392338, 9663676416⟩, 30, [], 30⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7569392338 9663676416 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 6570823 (mod 8388608): B = 7569588178 (mod 9663676416), clock 30, endpoint 101155898 + 129140163 z. -/
def route61 : Chain :=
  ⟨⟨7569588178, 9663676416⟩, 30, [], 30⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7569588178 9663676416 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 6571175 (mod 8388608): B = 7569993682 (mod 9663676416), clock 30, endpoint 101161316 + 129140163 z. -/
def route62 : Chain :=
  ⟨⟨7569993682, 9663676416⟩, 30, [], 30⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7569993682 9663676416 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 6571249 (mod 8388608): B = 7570078930 (mod 9663676416), clock 30, endpoint 2731386278 + 3486784401 z. -/
def route63 : Chain :=
  ⟨⟨7570078930, 9663676416⟩, 30, [], 30⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7570078930 9663676416 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 6571538 (mod 8388608): B = 7570411858 (mod 9663676416), clock 30, endpoint 24583557611 + 31381059609 z. -/
def route64 : Chain :=
  ⟨⟨7570411858, 9663676416⟩, 30, [], 30⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7570411858 9663676416 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 6572436 (mod 8388608): B = 7571446354 (mod 9663676416), clock 30, endpoint 910626554 + 1162261467 z. -/
def route65 : Chain :=
  ⟨⟨7571446354, 9663676416⟩, 30, [], 30⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7571446354 9663676416 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 6572503 (mod 8388608): B = 7571523538 (mod 9663676416), clock 30, endpoint 2731907513 + 3486784401 z. -/
def route66 : Chain :=
  ⟨⟨7571523538, 9663676416⟩, 30, [], 30⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7571523538 9663676416 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 6572519 (mod 8388608): B = 7571541970 (mod 9663676416), clock 30, endpoint 101182007 + 129140163 z. -/
def route67 : Chain :=
  ⟨⟨7571541970, 9663676416⟩, 30, [], 30⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7571541970 9663676416 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 6572852 (mod 8388608): B = 7571925586 (mod 9663676416), clock 30, endpoint 303561398 + 387420489 z. -/
def route68 : Chain :=
  ⟨⟨7571925586, 9663676416⟩, 30, [], 30⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7571925586 9663676416 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 6573391 (mod 8388608): B = 7572546514 (mod 9663676416), clock 30, endpoint 910758872 + 1162261467 z. -/
def route69 : Chain :=
  ⟨⟨7572546514, 9663676416⟩, 30, [], 30⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7572546514 9663676416 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 6573712 (mod 8388608): B = 7572916306 (mod 9663676416), clock 30, endpoint 910803347 + 1162261467 z. -/
def route70 : Chain :=
  ⟨⟨7572916306, 9663676416⟩, 30, [], 30⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7572916306 9663676416 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 6573809 (mod 8388608): B = 7573028050 (mod 9663676416), clock 30, endpoint 303605597 + 387420489 z. -/
def route71 : Chain :=
  ⟨⟨7573028050, 9663676416⟩, 30, [], 30⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7573028050 9663676416 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 6574086 (mod 8388608): B = 7573347154 (mod 9663676416), clock 30, endpoint 33735377 + 43046721 z. -/
def route72 : Chain :=
  ⟨⟨7573347154, 9663676416⟩, 30, [], 30⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7573347154 9663676416 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 6574118 (mod 8388608): B = 7573384018 (mod 9663676416), clock 30, endpoint 910859600 + 1162261467 z. -/
def route73 : Chain :=
  ⟨⟨7573384018, 9663676416⟩, 30, [], 30⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7573384018 9663676416 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 6574229 (mod 8388608): B = 7573511890 (mod 9663676416), clock 30, endpoint 101208332 + 129140163 z. -/
def route74 : Chain :=
  ⟨⟨7573511890, 9663676416⟩, 30, [], 30⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7573511890 9663676416 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 6574253 (mod 8388608): B = 7573539538 (mod 9663676416), clock 30, endpoint 101208701 + 129140163 z. -/
def route75 : Chain :=
  ⟨⟨7573539538, 9663676416⟩, 30, [], 30⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7573539538 9663676416 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 6574346 (mod 8388608): B = 7573646674 (mod 9663676416), clock 30, endpoint 910891190 + 1162261467 z. -/
def route76 : Chain :=
  ⟨⟨7573646674, 9663676416⟩, 30, [], 30⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7573646674 9663676416 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 6574450 (mod 8388608): B = 7573766482 (mod 9663676416), clock 30, endpoint 101211734 + 129140163 z. -/
def route77 : Chain :=
  ⟨⟨7573766482, 9663676416⟩, 30, [], 30⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7573766482 9663676416 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 6574559 (mod 8388608): B = 7573892050 (mod 9663676416), clock 30, endpoint 910920701 + 1162261467 z. -/
def route78 : Chain :=
  ⟨⟨7573892050, 9663676416⟩, 30, [], 30⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7573892050 9663676416 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 6574671 (mod 8388608): B = 7574021074 (mod 9663676416), clock 30, endpoint 101215136 + 129140163 z. -/
def route79 : Chain :=
  ⟨⟨7574021074, 9663676416⟩, 30, [], 30⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7574021074 9663676416 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 6574904 (mod 8388608): B = 7574289490 (mod 9663676416), clock 30, endpoint 303656168 + 387420489 z. -/
def route80 : Chain :=
  ⟨⟨7574289490, 9663676416⟩, 30, [], 30⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7574289490 9663676416 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 6574912 (mod 8388608): B = 7574298706 (mod 9663676416), clock 30, endpoint 303656537 + 387420489 z. -/
def route81 : Chain :=
  ⟨⟨7574298706, 9663676416⟩, 30, [], 30⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7574298706 9663676416 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 6575102 (mod 8388608): B = 7574517586 (mod 9663676416), clock 30, endpoint 303665312 + 387420489 z. -/
def route82 : Chain :=
  ⟨⟨7574517586, 9663676416⟩, 30, [], 30⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7574517586 9663676416 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 6575246 (mod 8388608): B = 7574683474 (mod 9663676416), clock 30, endpoint 303671963 + 387420489 z. -/
def route83 : Chain :=
  ⟨⟨7574683474, 9663676416⟩, 30, [], 30⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7574683474 9663676416 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 6575279 (mod 8388608): B = 7574721490 (mod 9663676416), clock 30, endpoint 101224496 + 129140163 z. -/
def route84 : Chain :=
  ⟨⟨7574721490, 9663676416⟩, 30, [], 30⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7574721490 9663676416 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 6575490 (mod 8388608): B = 7574964562 (mod 9663676416), clock 30, endpoint 2733149078 + 3486784401 z. -/
def route85 : Chain :=
  ⟨⟨7574964562, 9663676416⟩, 30, [], 30⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7574964562 9663676416 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 6575507 (mod 8388608): B = 7574984146 (mod 9663676416), clock 30, endpoint 101228006 + 129140163 z. -/
def route86 : Chain :=
  ⟨⟨7574984146, 9663676416⟩, 30, [], 30⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7574984146 9663676416 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 6575775 (mod 8388608): B = 7575292882 (mod 9663676416), clock 30, endpoint 911089181 + 1162261467 z. -/
def route87 : Chain :=
  ⟨⟨7575292882, 9663676416⟩, 30, [], 30⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7575292882 9663676416 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 6576113 (mod 8388608): B = 7575682258 (mod 9663676416), clock 30, endpoint 303712004 + 387420489 z. -/
def route88 : Chain :=
  ⟨⟨7575682258, 9663676416⟩, 30, [], 30⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7575682258 9663676416 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 6576373 (mod 8388608): B = 7575981778 (mod 9663676416), clock 30, endpoint 33747113 + 43046721 z. -/
def route89 : Chain :=
  ⟨⟨7575981778, 9663676416⟩, 30, [], 30⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7575981778 9663676416 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 6576830 (mod 8388608): B = 7576508242 (mod 9663676416), clock 30, endpoint 101248373 + 129140163 z. -/
def route90 : Chain :=
  ⟨⟨7576508242, 9663676416⟩, 30, [], 30⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7576508242 9663676416 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 6576947 (mod 8388608): B = 7576643026 (mod 9663676416), clock 30, endpoint 2733754691 + 3486784401 z. -/
def route91 : Chain :=
  ⟨⟨7576643026, 9663676416⟩, 30, [], 30⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7576643026 9663676416 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 6576948 (mod 8388608): B = 7576644178 (mod 9663676416), clock 30, endpoint 911251703 + 1162261467 z. -/
def route92 : Chain :=
  ⟨⟨7576644178, 9663676416⟩, 30, [], 30⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7576644178 9663676416 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 6578354 (mod 8388608): B = 7578263890 (mod 9663676416), clock 30, endpoint 2734339520 + 3486784401 z. -/
def route93 : Chain :=
  ⟨⟨7578263890, 9663676416⟩, 30, [], 30⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7578263890 9663676416 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 6578431 (mod 8388608): B = 7578352594 (mod 9663676416), clock 30, endpoint 303819059 + 387420489 z. -/
def route94 : Chain :=
  ⟨⟨7578352594, 9663676416⟩, 30, [], 30⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7578352594 9663676416 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 6578526 (mod 8388608): B = 7578462034 (mod 9663676416), clock 30, endpoint 911470340 + 1162261467 z. -/
def route95 : Chain :=
  ⟨⟨7578462034, 9663676416⟩, 30, [], 30⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7578462034 9663676416 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 6578994 (mod 8388608): B = 7579001170 (mod 9663676416), clock 30, endpoint 2734605542 + 3486784401 z. -/
def route96 : Chain :=
  ⟨⟨7579001170, 9663676416⟩, 30, [], 30⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7579001170 9663676416 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 6579115 (mod 8388608): B = 7579140562 (mod 9663676416), clock 30, endpoint 303850649 + 387420489 z. -/
def route97 : Chain :=
  ⟨⟨7579140562, 9663676416⟩, 30, [], 30⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7579140562 9663676416 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 6579117 (mod 8388608): B = 7579142866 (mod 9663676416), clock 30, endpoint 101283581 + 129140163 z. -/
def route98 : Chain :=
  ⟨⟨7579142866, 9663676416⟩, 30, [], 30⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7579142866 9663676416 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 6580316 (mod 8388608): B = 7580524114 (mod 9663676416), clock 30, endpoint 303906116 + 387420489 z. -/
def route99 : Chain :=
  ⟨⟨7580524114, 9663676416⟩, 30, [], 30⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7580524114 9663676416 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 6580483 (mod 8388608): B = 7580716498 (mod 9663676416), clock 30, endpoint 303913829 + 387420489 z. -/
def route100 : Chain :=
  ⟨⟨7580716498, 9663676416⟩, 30, [], 30⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7580716498 9663676416 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 6580825 (mod 8388608): B = 7581110482 (mod 9663676416), clock 30, endpoint 303929624 + 387420489 z. -/
def route101 : Chain :=
  ⟨⟨7581110482, 9663676416⟩, 30, [], 30⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7581110482 9663676416 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 6580977 (mod 8388608): B = 7581285586 (mod 9663676416), clock 30, endpoint 303936644 + 387420489 z. -/
def route102 : Chain :=
  ⟨⟨7581285586, 9663676416⟩, 30, [], 30⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7581285586 9663676416 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 6581717 (mod 8388608): B = 7582138066 (mod 9663676416), clock 30, endpoint 33774536 + 43046721 z. -/
def route103 : Chain :=
  ⟨⟨7582138066, 9663676416⟩, 30, [], 30⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7582138066 9663676416 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 6582418 (mod 8388608): B = 7582945618 (mod 9663676416), clock 30, endpoint 912009584 + 1162261467 z. -/
def route104 : Chain :=
  ⟨⟨7582945618, 9663676416⟩, 30, [], 30⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7582945618 9663676416 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 6582889 (mod 8388608): B = 7583488210 (mod 9663676416), clock 30, endpoint 912074843 + 1162261467 z. -/
def route105 : Chain :=
  ⟨⟨7583488210, 9663676416⟩, 30, [], 30⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7583488210 9663676416 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 6583024 (mod 8388608): B = 7583643730 (mod 9663676416), clock 30, endpoint 101343728 + 129140163 z. -/
def route106 : Chain :=
  ⟨⟨7583643730, 9663676416⟩, 30, [], 30⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7583643730 9663676416 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 6583219 (mod 8388608): B = 7583868370 (mod 9663676416), clock 30, endpoint 304040189 + 387420489 z. -/
def route107 : Chain :=
  ⟨⟨7583868370, 9663676416⟩, 30, [], 30⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7583868370 9663676416 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 6583303 (mod 8388608): B = 7583965138 (mod 9663676416), clock 30, endpoint 304044068 + 387420489 z. -/
def route108 : Chain :=
  ⟨⟨7583965138, 9663676416⟩, 30, [], 30⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7583965138 9663676416 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 6583535 (mod 8388608): B = 7584232402 (mod 9663676416), clock 30, endpoint 8209479134 + 10460353203 z. -/
def route109 : Chain :=
  ⟨⟨7584232402, 9663676416⟩, 30, [], 30⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7584232402 9663676416 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 6583599 (mod 8388608): B = 7584306130 (mod 9663676416), clock 30, endpoint 304057739 + 387420489 z. -/
def route110 : Chain :=
  ⟨⟨7584306130, 9663676416⟩, 30, [], 30⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7584306130 9663676416 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 6583941 (mod 8388608): B = 7584700114 (mod 9663676416), clock 30, endpoint 304073534 + 387420489 z. -/
def route111 : Chain :=
  ⟨⟨7584700114, 9663676416⟩, 30, [], 30⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7584700114 9663676416 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 6584069 (mod 8388608): B = 7584847570 (mod 9663676416), clock 30, endpoint 304079447 + 387420489 z. -/
def route112 : Chain :=
  ⟨⟨7584847570, 9663676416⟩, 30, [], 30⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7584847570 9663676416 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 6584126 (mod 8388608): B = 7584913234 (mod 9663676416), clock 30, endpoint 101360693 + 129140163 z. -/
def route113 : Chain :=
  ⟨⟨7584913234, 9663676416⟩, 30, [], 30⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7584913234 9663676416 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 6584613 (mod 8388608): B = 7585474258 (mod 9663676416), clock 30, endpoint 101368190 + 129140163 z. -/
def route114 : Chain :=
  ⟨⟨7585474258, 9663676416⟩, 30, [], 30⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7585474258 9663676416 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 6585251 (mod 8388608): B = 7586209234 (mod 9663676416), clock 30, endpoint 33792671 + 43046721 z. -/
def route115 : Chain :=
  ⟨⟨7586209234, 9663676416⟩, 30, [], 30⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7586209234 9663676416 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 6585269 (mod 8388608): B = 7586229970 (mod 9663676416), clock 30, endpoint 304134866 + 387420489 z. -/
def route116 : Chain :=
  ⟨⟨7586229970, 9663676416⟩, 30, [], 30⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7586229970 9663676416 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 6586214 (mod 8388608): B = 7587318610 (mod 9663676416), clock 30, endpoint 304178510 + 387420489 z. -/
def route117 : Chain :=
  ⟨⟨7587318610, 9663676416⟩, 30, [], 30⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7587318610 9663676416 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 6586323 (mod 8388608): B = 7587444178 (mod 9663676416), clock 30, endpoint 101394515 + 129140163 z. -/
def route118 : Chain :=
  ⟨⟨7587444178, 9663676416⟩, 30, [], 30⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7587444178 9663676416 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 6586687 (mod 8388608): B = 7587863506 (mod 9663676416), clock 30, endpoint 912601064 + 1162261467 z. -/
def route119 : Chain :=
  ⟨⟨7587863506, 9663676416⟩, 30, [], 30⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7587863506 9663676416 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 6587347 (mod 8388608): B = 7588623826 (mod 9663676416), clock 30, endpoint 24642697736 + 31381059609 z. -/
def route120 : Chain :=
  ⟨⟨7588623826, 9663676416⟩, 30, [], 30⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7588623826 9663676416 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 6587703 (mod 8388608): B = 7589033938 (mod 9663676416), clock 30, endpoint 304247279 + 387420489 z. -/
def route121 : Chain :=
  ⟨⟨7589033938, 9663676416⟩, 30, [], 30⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7589033938 9663676416 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 6588261 (mod 8388608): B = 7589676754 (mod 9663676416), clock 30, endpoint 101424350 + 129140163 z. -/
def route122 : Chain :=
  ⟨⟨7589676754, 9663676416⟩, 30, [], 30⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7589676754 9663676416 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 6588342 (mod 8388608): B = 7589770066 (mod 9663676416), clock 30, endpoint 304276790 + 387420489 z. -/
def route123 : Chain :=
  ⟨⟨7589770066, 9663676416⟩, 30, [], 30⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7589770066 9663676416 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 6589088 (mod 8388608): B = 7590629458 (mod 9663676416), clock 30, endpoint 912933728 + 1162261467 z. -/
def route124 : Chain :=
  ⟨⟨7590629458, 9663676416⟩, 30, [], 30⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7590629458 9663676416 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 6589262 (mod 8388608): B = 7590829906 (mod 9663676416), clock 30, endpoint 304319279 + 387420489 z. -/
def route125 : Chain :=
  ⟨⟨7590829906, 9663676416⟩, 30, [], 30⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7590829906 9663676416 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 6589570 (mod 8388608): B = 7591184722 (mod 9663676416), clock 30, endpoint 913000511 + 1162261467 z. -/
def route126 : Chain :=
  ⟨⟨7591184722, 9663676416⟩, 30, [], 30⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7591184722 9663676416 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 6589607 (mod 8388608): B = 7591227346 (mod 9663676416), clock 30, endpoint 2739016910 + 3486784401 z. -/
def route127 : Chain :=
  ⟨⟨7591227346, 9663676416⟩, 30, [], 30⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7591227346 9663676416 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 6589710 (mod 8388608): B = 7591346002 (mod 9663676416), clock 30, endpoint 304339970 + 387420489 z. -/
def route128 : Chain :=
  ⟨⟨7591346002, 9663676416⟩, 30, [], 30⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7591346002 9663676416 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 6589950 (mod 8388608): B = 7591622482 (mod 9663676416), clock 30, endpoint 913053161 + 1162261467 z. -/
def route129 : Chain :=
  ⟨⟨7591622482, 9663676416⟩, 30, [], 30⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7591622482 9663676416 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 6589971 (mod 8388608): B = 7591646674 (mod 9663676416), clock 30, endpoint 101450675 + 129140163 z. -/
def route130 : Chain :=
  ⟨⟨7591646674, 9663676416⟩, 30, [], 30⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7591646674 9663676416 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 6590085 (mod 8388608): B = 7591778002 (mod 9663676416), clock 30, endpoint 101452430 + 129140163 z. -/
def route131 : Chain :=
  ⟨⟨7591778002, 9663676416⟩, 30, [], 30⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7591778002 9663676416 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 6590292 (mod 8388608): B = 7592016466 (mod 9663676416), clock 30, endpoint 913100546 + 1162261467 z. -/
def route132 : Chain :=
  ⟨⟨7592016466, 9663676416⟩, 30, [], 30⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7592016466 9663676416 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 6590318 (mod 8388608): B = 7592046418 (mod 9663676416), clock 30, endpoint 304368050 + 387420489 z. -/
def route133 : Chain :=
  ⟨⟨7592046418, 9663676416⟩, 30, [], 30⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7592046418 9663676416 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 6590516 (mod 8388608): B = 7592274514 (mod 9663676416), clock 30, endpoint 304377194 + 387420489 z. -/
def route134 : Chain :=
  ⟨⟨7592274514, 9663676416⟩, 30, [], 30⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7592274514 9663676416 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 6590630 (mod 8388608): B = 7592405842 (mod 9663676416), clock 30, endpoint 304382459 + 387420489 z. -/
def route135 : Chain :=
  ⟨⟨7592405842, 9663676416⟩, 30, [], 30⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7592405842 9663676416 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 6590634 (mod 8388608): B = 7592410450 (mod 9663676416), clock 30, endpoint 2739443789 + 3486784401 z. -/
def route136 : Chain :=
  ⟨⟨7592410450, 9663676416⟩, 30, [], 30⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7592410450 9663676416 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 6590782 (mod 8388608): B = 7592580946 (mod 9663676416), clock 30, endpoint 304389479 + 387420489 z. -/
def route137 : Chain :=
  ⟨⟨7592580946, 9663676416⟩, 30, [], 30⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7592580946 9663676416 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 6590951 (mod 8388608): B = 7592775634 (mod 9663676416), clock 30, endpoint 33821921 + 43046721 z. -/
def route138 : Chain :=
  ⟨⟨7592775634, 9663676416⟩, 30, [], 30⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7592775634 9663676416 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 6590961 (mod 8388608): B = 7592787154 (mod 9663676416), clock 30, endpoint 913193237 + 1162261467 z. -/
def route139 : Chain :=
  ⟨⟨7592787154, 9663676416⟩, 30, [], 30⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7592787154 9663676416 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 6591059 (mod 8388608): B = 7592900050 (mod 9663676416), clock 30, endpoint 913206818 + 1162261467 z. -/
def route140 : Chain :=
  ⟨⟨7592900050, 9663676416⟩, 30, [], 30⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7592900050 9663676416 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 6591109 (mod 8388608): B = 7592957650 (mod 9663676416), clock 30, endpoint 2739641231 + 3486784401 z. -/
def route141 : Chain :=
  ⟨⟨7592957650, 9663676416⟩, 30, [], 30⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7592957650 9663676416 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 6591839 (mod 8388608): B = 7593798610 (mod 9663676416), clock 30, endpoint 2739944657 + 3486784401 z. -/
def route142 : Chain :=
  ⟨⟨7593798610, 9663676416⟩, 30, [], 30⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7593798610 9663676416 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 6592454 (mod 8388608): B = 7594507090 (mod 9663676416), clock 30, endpoint 304466699 + 387420489 z. -/
def route143 : Chain :=
  ⟨⟨7594507090, 9663676416⟩, 30, [], 30⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7594507090 9663676416 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 6592534 (mod 8388608): B = 7594599250 (mod 9663676416), clock 30, endpoint 913411181 + 1162261467 z. -/
def route144 : Chain :=
  ⟨⟨7594599250, 9663676416⟩, 30, [], 30⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7594599250 9663676416 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 6593384 (mod 8388608): B = 7595578450 (mod 9663676416), clock 30, endpoint 101503217 + 129140163 z. -/
def route145 : Chain :=
  ⟨⟨7595578450, 9663676416⟩, 30, [], 30⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7595578450 9663676416 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 6593672 (mod 8388608): B = 7595910226 (mod 9663676416), clock 30, endpoint 913568852 + 1162261467 z. -/
def route146 : Chain :=
  ⟨⟨7595910226, 9663676416⟩, 30, [], 30⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7595910226 9663676416 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 6593938 (mod 8388608): B = 7596216658 (mod 9663676416), clock 30, endpoint 913605707 + 1162261467 z. -/
def route147 : Chain :=
  ⟨⟨7596216658, 9663676416⟩, 30, [], 30⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7596216658 9663676416 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 6593976 (mod 8388608): B = 7596260434 (mod 9663676416), clock 30, endpoint 913610972 + 1162261467 z. -/
def route148 : Chain :=
  ⟨⟨7596260434, 9663676416⟩, 30, [], 30⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7596260434 9663676416 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 6594171 (mod 8388608): B = 7596485074 (mod 9663676416), clock 30, endpoint 33838445 + 43046721 z. -/
def route149 : Chain :=
  ⟨⟨7596485074, 9663676416⟩, 30, [], 30⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7596485074 9663676416 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 6594218 (mod 8388608): B = 7596539218 (mod 9663676416), clock 30, endpoint 2740933505 + 3486784401 z. -/
def route150 : Chain :=
  ⟨⟨7596539218, 9663676416⟩, 30, [], 30⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7596539218 9663676416 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 6594296 (mod 8388608): B = 7596629074 (mod 9663676416), clock 30, endpoint 101517257 + 129140163 z. -/
def route151 : Chain :=
  ⟨⟨7596629074, 9663676416⟩, 30, [], 30⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7596629074 9663676416 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 6594560 (mod 8388608): B = 7596933202 (mod 9663676416), clock 30, endpoint 2741075660 + 3486784401 z. -/
def route152 : Chain :=
  ⟨⟨7596933202, 9663676416⟩, 30, [], 30⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7596933202 9663676416 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 6594712 (mod 8388608): B = 7597108306 (mod 9663676416), clock 30, endpoint 2741138840 + 3486784401 z. -/
def route153 : Chain :=
  ⟨⟨7597108306, 9663676416⟩, 30, [], 30⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7597108306 9663676416 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 6595973 (mod 8388608): B = 7598560978 (mod 9663676416), clock 30, endpoint 304629221 + 387420489 z. -/
def route154 : Chain :=
  ⟨⟨7598560978, 9663676416⟩, 30, [], 30⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7598560978 9663676416 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 6596360 (mod 8388608): B = 7599006802 (mod 9663676416), clock 30, endpoint 304647095 + 387420489 z. -/
def route155 : Chain :=
  ⟨⟨7599006802, 9663676416⟩, 30, [], 30⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7599006802 9663676416 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 6596523 (mod 8388608): B = 7599194578 (mod 9663676416), clock 30, endpoint 33850514 + 43046721 z. -/
def route156 : Chain :=
  ⟨⟨7599194578, 9663676416⟩, 30, [], 30⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7599194578 9663676416 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 6596916 (mod 8388608): B = 7599647314 (mod 9663676416), clock 30, endpoint 2742054950 + 3486784401 z. -/
def route157 : Chain :=
  ⟨⟨7599647314, 9663676416⟩, 30, [], 30⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7599647314 9663676416 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 6597733 (mod 8388608): B = 7600588498 (mod 9663676416), clock 30, endpoint 914131514 + 1162261467 z. -/
def route158 : Chain :=
  ⟨⟨7600588498, 9663676416⟩, 30, [], 30⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7600588498 9663676416 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 6597797 (mod 8388608): B = 7600662226 (mod 9663676416), clock 30, endpoint 304713461 + 387420489 z. -/
def route159 : Chain :=
  ⟨⟨7600662226, 9663676416⟩, 30, [], 30⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7600662226 9663676416 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 6598063 (mod 8388608): B = 7600968658 (mod 9663676416), clock 30, endpoint 304725746 + 387420489 z. -/
def route160 : Chain :=
  ⟨⟨7600968658, 9663676416⟩, 30, [], 30⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7600968658 9663676416 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 6598402 (mod 8388608): B = 7601359186 (mod 9663676416), clock 30, endpoint 914224205 + 1162261467 z. -/
def route161 : Chain :=
  ⟨⟨7601359186, 9663676416⟩, 30, [], 30⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7601359186 9663676416 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 6598417 (mod 8388608): B = 7601376466 (mod 9663676416), clock 30, endpoint 914226284 + 1162261467 z. -/
def route162 : Chain :=
  ⟨⟨7601376466, 9663676416⟩, 30, [], 30⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7601376466 9663676416 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 6598565 (mod 8388608): B = 7601546962 (mod 9663676416), clock 30, endpoint 304748930 + 387420489 z. -/
def route163 : Chain :=
  ⟨⟨7601546962, 9663676416⟩, 30, [], 30⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7601546962 9663676416 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 6598575 (mod 8388608): B = 7601558482 (mod 9663676416), clock 30, endpoint 33861044 + 43046721 z. -/
def route164 : Chain :=
  ⟨⟨7601558482, 9663676416⟩, 30, [], 30⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7601558482 9663676416 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 6598721 (mod 8388608): B = 7601726674 (mod 9663676416), clock 30, endpoint 914268404 + 1162261467 z. -/
def route165 : Chain :=
  ⟨⟨7601726674, 9663676416⟩, 30, [], 30⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7601726674 9663676416 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 6598858 (mod 8388608): B = 7601884498 (mod 9663676416), clock 30, endpoint 914287385 + 1162261467 z. -/
def route166 : Chain :=
  ⟨⟨7601884498, 9663676416⟩, 30, [], 30⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7601884498 9663676416 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 6598931 (mod 8388608): B = 7601968594 (mod 9663676416), clock 30, endpoint 33862871 + 43046721 z. -/
def route167 : Chain :=
  ⟨⟨7601968594, 9663676416⟩, 30, [], 30⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7601968594 9663676416 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 6599440 (mod 8388608): B = 7602554962 (mod 9663676416), clock 30, endpoint 914368022 + 1162261467 z. -/
def route168 : Chain :=
  ⟨⟨7602554962, 9663676416⟩, 30, [], 30⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7602554962 9663676416 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 6599621 (mod 8388608): B = 7602763474 (mod 9663676416), clock 30, endpoint 304797701 + 387420489 z. -/
def route169 : Chain :=
  ⟨⟨7602763474, 9663676416⟩, 30, [], 30⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7602763474 9663676416 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 6599736 (mod 8388608): B = 7602895954 (mod 9663676416), clock 30, endpoint 2743227101 + 3486784401 z. -/
def route170 : Chain :=
  ⟨⟨7602895954, 9663676416⟩, 30, [], 30⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7602895954 9663676416 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 6600178 (mod 8388608): B = 7603405138 (mod 9663676416), clock 30, endpoint 914470274 + 1162261467 z. -/
def route171 : Chain :=
  ⟨⟨7603405138, 9663676416⟩, 30, [], 30⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7603405138 9663676416 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 6600184 (mod 8388608): B = 7603412050 (mod 9663676416), clock 30, endpoint 304823702 + 387420489 z. -/
def route172 : Chain :=
  ⟨⟨7603412050, 9663676416⟩, 30, [], 30⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7603412050 9663676416 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 6600867 (mod 8388608): B = 7604198866 (mod 9663676416), clock 30, endpoint 914565737 + 1162261467 z. -/
def route173 : Chain :=
  ⟨⟨7604198866, 9663676416⟩, 30, [], 30⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7604198866 9663676416 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 6600963 (mod 8388608): B = 7604309458 (mod 9663676416), clock 30, endpoint 914579039 + 1162261467 z. -/
def route174 : Chain :=
  ⟨⟨7604309458, 9663676416⟩, 30, [], 30⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7604309458 9663676416 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 6601305 (mod 8388608): B = 7604703442 (mod 9663676416), clock 30, endpoint 914626424 + 1162261467 z. -/
def route175 : Chain :=
  ⟨⟨7604703442, 9663676416⟩, 30, [], 30⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7604703442 9663676416 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 6602041 (mod 8388608): B = 7605551314 (mod 9663676416), clock 30, endpoint 101636489 + 129140163 z. -/
def route176 : Chain :=
  ⟨⟨7605551314, 9663676416⟩, 30, [], 30⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7605551314 9663676416 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 6602161 (mod 8388608): B = 7605689554 (mod 9663676416), clock 30, endpoint 914745023 + 1162261467 z. -/
def route177 : Chain :=
  ⟨⟨7605689554, 9663676416⟩, 30, [], 30⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7605689554 9663676416 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 6603015 (mod 8388608): B = 7606673362 (mod 9663676416), clock 30, endpoint 914863349 + 1162261467 z. -/
def route178 : Chain :=
  ⟨⟨7606673362, 9663676416⟩, 30, [], 30⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7606673362 9663676416 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 6603079 (mod 8388608): B = 7606747090 (mod 9663676416), clock 30, endpoint 304957406 + 387420489 z. -/
def route179 : Chain :=
  ⟨⟨7606747090, 9663676416⟩, 30, [], 30⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7606747090 9663676416 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 6603143 (mod 8388608): B = 7606820818 (mod 9663676416), clock 30, endpoint 101653454 + 129140163 z. -/
def route180 : Chain :=
  ⟨⟨7606820818, 9663676416⟩, 30, [], 30⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7606820818 9663676416 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 6603171 (mod 8388608): B = 7606853074 (mod 9663676416), clock 30, endpoint 101653886 + 129140163 z. -/
def route181 : Chain :=
  ⟨⟨7606853074, 9663676416⟩, 30, [], 30⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7606853074 9663676416 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 6603633 (mod 8388608): B = 7607385298 (mod 9663676416), clock 30, endpoint 914948972 + 1162261467 z. -/
def route182 : Chain :=
  ⟨⟨7607385298, 9663676416⟩, 30, [], 30⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7607385298 9663676416 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 6604098 (mod 8388608): B = 7607920978 (mod 9663676416), clock 30, endpoint 305004467 + 387420489 z. -/
def route183 : Chain :=
  ⟨⟨7607920978, 9663676416⟩, 30, [], 30⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7607920978 9663676416 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 6604447 (mod 8388608): B = 7608323026 (mod 9663676416), clock 30, endpoint 305020586 + 387420489 z. -/
def route184 : Chain :=
  ⟨⟨7608323026, 9663676416⟩, 30, [], 30⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7608323026 9663676416 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 6604539 (mod 8388608): B = 7608429010 (mod 9663676416), clock 30, endpoint 101674946 + 129140163 z. -/
def route185 : Chain :=
  ⟨⟨7608429010, 9663676416⟩, 30, [], 30⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7608429010 9663676416 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 6605034 (mod 8388608): B = 7608999250 (mod 9663676416), clock 30, endpoint 915143084 + 1162261467 z. -/
def route186 : Chain :=
  ⟨⟨7608999250, 9663676416⟩, 30, [], 30⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7608999250 9663676416 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 6605113 (mod 8388608): B = 7609090258 (mod 9663676416), clock 30, endpoint 915154031 + 1162261467 z. -/
def route187 : Chain :=
  ⟨⟨7609090258, 9663676416⟩, 30, [], 30⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7609090258 9663676416 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 6605269 (mod 8388608): B = 7609269970 (mod 9663676416), clock 30, endpoint 2745526934 + 3486784401 z. -/
def route188 : Chain :=
  ⟨⟨7609269970, 9663676416⟩, 30, [], 30⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7609269970 9663676416 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 6605478 (mod 8388608): B = 7609510738 (mod 9663676416), clock 30, endpoint 915204602 + 1162261467 z. -/
def route189 : Chain :=
  ⟨⟨7609510738, 9663676416⟩, 30, [], 30⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7609510738 9663676416 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 6605587 (mod 8388608): B = 7609636306 (mod 9663676416), clock 30, endpoint 305073236 + 387420489 z. -/
def route190 : Chain :=
  ⟨⟨7609636306, 9663676416⟩, 30, [], 30⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7609636306 9663676416 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 6606424 (mod 8388608): B = 7610600530 (mod 9663676416), clock 30, endpoint 305111891 + 387420489 z. -/
def route191 : Chain :=
  ⟨⟨7610600530, 9663676416⟩, 30, [], 30⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7610600530 9663676416 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 6606454 (mod 8388608): B = 7610635090 (mod 9663676416), clock 30, endpoint 305113277 + 387420489 z. -/
def route192 : Chain :=
  ⟨⟨7610635090, 9663676416⟩, 30, [], 30⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7610635090 9663676416 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 6606466 (mod 8388608): B = 7610648914 (mod 9663676416), clock 30, endpoint 915341492 + 1162261467 z. -/
def route193 : Chain :=
  ⟨⟨7610648914, 9663676416⟩, 30, [], 30⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7610648914 9663676416 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 6606662 (mod 8388608): B = 7610874706 (mod 9663676416), clock 30, endpoint 33902543 + 43046721 z. -/
def route194 : Chain :=
  ⟨⟨7610874706, 9663676416⟩, 30, [], 30⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7610874706 9663676416 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 6607267 (mod 8388608): B = 7611571666 (mod 9663676416), clock 30, endpoint 33905648 + 43046721 z. -/
def route195 : Chain :=
  ⟨⟨7611571666, 9663676416⟩, 30, [], 30⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7611571666 9663676416 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 6607480 (mod 8388608): B = 7611817042 (mod 9663676416), clock 30, endpoint 305160662 + 387420489 z. -/
def route196 : Chain :=
  ⟨⟨7611817042, 9663676416⟩, 30, [], 30⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7611817042 9663676416 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 6607895 (mod 8388608): B = 7612295122 (mod 9663676416), clock 30, endpoint 915539483 + 1162261467 z. -/
def route197 : Chain :=
  ⟨⟨7612295122, 9663676416⟩, 30, [], 30⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7612295122 9663676416 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 6608004 (mod 8388608): B = 7612420690 (mod 9663676416), clock 30, endpoint 915554585 + 1162261467 z. -/
def route198 : Chain :=
  ⟨⟨7612420690, 9663676416⟩, 30, [], 30⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7612420690 9663676416 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 6608090 (mod 8388608): B = 7612519762 (mod 9663676416), clock 30, endpoint 2746699499 + 3486784401 z. -/
def route199 : Chain :=
  ⟨⟨7612519762, 9663676416⟩, 30, [], 30⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7612519762 9663676416 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 6608199 (mod 8388608): B = 7612645330 (mod 9663676416), clock 30, endpoint 915581603 + 1162261467 z. -/
def route200 : Chain :=
  ⟨⟨7612645330, 9663676416⟩, 30, [], 30⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7612645330 9663676416 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 6608304 (mod 8388608): B = 7612766290 (mod 9663676416), clock 30, endpoint 101732906 + 129140163 z. -/
def route201 : Chain :=
  ⟨⟨7612766290, 9663676416⟩, 30, [], 30⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7612766290 9663676416 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 6609216 (mod 8388608): B = 7613816914 (mod 9663676416), clock 30, endpoint 101746946 + 129140163 z. -/
def route202 : Chain :=
  ⟨⟨7613816914, 9663676416⟩, 30, [], 30⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7613816914 9663676416 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 6609734 (mod 8388608): B = 7614413650 (mod 9663676416), clock 30, endpoint 915794282 + 1162261467 z. -/
def route203 : Chain :=
  ⟨⟨7614413650, 9663676416⟩, 30, [], 30⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7614413650 9663676416 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 6609862 (mod 8388608): B = 7614561106 (mod 9663676416), clock 30, endpoint 101756891 + 129140163 z. -/
def route204 : Chain :=
  ⟨⟨7614561106, 9663676416⟩, 30, [], 30⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7614561106 9663676416 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 6610003 (mod 8388608): B = 7614723538 (mod 9663676416), clock 30, endpoint 33919688 + 43046721 z. -/
def route205 : Chain :=
  ⟨⟨7614723538, 9663676416⟩, 30, [], 30⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7614723538 9663676416 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 6610036 (mod 8388608): B = 7614761554 (mod 9663676416), clock 30, endpoint 915836123 + 1162261467 z. -/
def route206 : Chain :=
  ⟨⟨7614761554, 9663676416⟩, 30, [], 30⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7614761554 9663676416 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 6610046 (mod 8388608): B = 7614773074 (mod 9663676416), clock 30, endpoint 915837509 + 1162261467 z. -/
def route207 : Chain :=
  ⟨⟨7614773074, 9663676416⟩, 30, [], 30⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7614773074 9663676416 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 6610134 (mod 8388608): B = 7614874450 (mod 9663676416), clock 30, endpoint 915849701 + 1162261467 z. -/
def route208 : Chain :=
  ⟨⟨7614874450, 9663676416⟩, 30, [], 30⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7614874450 9663676416 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 6610264 (mod 8388608): B = 7615024210 (mod 9663676416), clock 30, endpoint 915867713 + 1162261467 z. -/
def route209 : Chain :=
  ⟨⟨7615024210, 9663676416⟩, 30, [], 30⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7615024210 9663676416 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 6610356 (mod 8388608): B = 7615130194 (mod 9663676416), clock 30, endpoint 101764496 + 129140163 z. -/
def route210 : Chain :=
  ⟨⟨7615130194, 9663676416⟩, 30, [], 30⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7615130194 9663676416 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 6610360 (mod 8388608): B = 7615134802 (mod 9663676416), clock 30, endpoint 2747643041 + 3486784401 z. -/
def route211 : Chain :=
  ⟨⟨7615134802, 9663676416⟩, 30, [], 30⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7615134802 9663676416 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 6610470 (mod 8388608): B = 7615261522 (mod 9663676416), clock 30, endpoint 101766251 + 129140163 z. -/
def route212 : Chain :=
  ⟨⟨7615261522, 9663676416⟩, 30, [], 30⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7615261522 9663676416 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 6611000 (mod 8388608): B = 7615872082 (mod 9663676416), clock 30, endpoint 2747909063 + 3486784401 z. -/
def route213 : Chain :=
  ⟨⟨7615872082, 9663676416⟩, 30, [], 30⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7615872082 9663676416 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 6611729 (mod 8388608): B = 7616711890 (mod 9663676416), clock 30, endpoint 305356898 + 387420489 z. -/
def route214 : Chain :=
  ⟨⟨7616711890, 9663676416⟩, 30, [], 30⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7616711890 9663676416 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 6611817 (mod 8388608): B = 7616813266 (mod 9663676416), clock 30, endpoint 916082885 + 1162261467 z. -/
def route215 : Chain :=
  ⟨⟨7616813266, 9663676416⟩, 30, [], 30⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7616813266 9663676416 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 6611919 (mod 8388608): B = 7616930770 (mod 9663676416), clock 30, endpoint 305365673 + 387420489 z. -/
def route216 : Chain :=
  ⟨⟨7616930770, 9663676416⟩, 30, [], 30⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7616930770 9663676416 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 6612002 (mod 8388608): B = 7617026386 (mod 9663676416), clock 30, endpoint 916108517 + 1162261467 z. -/
def route217 : Chain :=
  ⟨⟨7617026386, 9663676416⟩, 30, [], 30⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7617026386 9663676416 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 6612013 (mod 8388608): B = 7617039058 (mod 9663676416), clock 30, endpoint 33930002 + 43046721 z. -/
def route218 : Chain :=
  ⟨⟨7617039058, 9663676416⟩, 30, [], 30⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7617039058 9663676416 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 6612033 (mod 8388608): B = 7617062098 (mod 9663676416), clock 30, endpoint 305370938 + 387420489 z. -/
def route219 : Chain :=
  ⟨⟨7617062098, 9663676416⟩, 30, [], 30⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7617062098 9663676416 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 6613381 (mod 8388608): B = 7618614994 (mod 9663676416), clock 30, endpoint 33937022 + 43046721 z. -/
def route220 : Chain :=
  ⟨⟨7618614994, 9663676416⟩, 30, [], 30⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7618614994 9663676416 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 6613971 (mod 8388608): B = 7619294674 (mod 9663676416), clock 30, endpoint 305460443 + 387420489 z. -/
def route221 : Chain :=
  ⟨⟨7619294674, 9663676416⟩, 30, [], 30⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7619294674 9663676416 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 6613983 (mod 8388608): B = 7619308498 (mod 9663676416), clock 30, endpoint 916382990 + 1162261467 z. -/
def route222 : Chain :=
  ⟨⟨7619308498, 9663676416⟩, 30, [], 30⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7619308498 9663676416 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 6614462 (mod 8388608): B = 7619860306 (mod 9663676416), clock 30, endpoint 916449356 + 1162261467 z. -/
def route223 : Chain :=
  ⟨⟨7619860306, 9663676416⟩, 30, [], 30⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7619860306 9663676416 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 6614579 (mod 8388608): B = 7619995090 (mod 9663676416), clock 30, endpoint 305488523 + 387420489 z. -/
def route224 : Chain :=
  ⟨⟨7619995090, 9663676416⟩, 30, [], 30⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7619995090 9663676416 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 6614863 (mod 8388608): B = 7620322258 (mod 9663676416), clock 30, endpoint 33944627 + 43046721 z. -/
def route225 : Chain :=
  ⟨⟨7620322258, 9663676416⟩, 30, [], 30⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7620322258 9663676416 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 6614885 (mod 8388608): B = 7620347602 (mod 9663676416), clock 30, endpoint 101834219 + 129140163 z. -/
def route226 : Chain :=
  ⟨⟨7620347602, 9663676416⟩, 30, [], 30⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7620347602 9663676416 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 6614895 (mod 8388608): B = 7620359122 (mod 9663676416), clock 30, endpoint 916509350 + 1162261467 z. -/
def route227 : Chain :=
  ⟨⟨7620359122, 9663676416⟩, 30, [], 30⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7620359122 9663676416 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 6614929 (mod 8388608): B = 7620398290 (mod 9663676416), clock 30, endpoint 305504687 + 387420489 z. -/
def route228 : Chain :=
  ⟨⟨7620398290, 9663676416⟩, 30, [], 30⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7620398290 9663676416 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 6615298 (mod 8388608): B = 7620823378 (mod 9663676416), clock 30, endpoint 916565186 + 1162261467 z. -/
def route229 : Chain :=
  ⟨⟨7620823378, 9663676416⟩, 30, [], 30⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7620823378 9663676416 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 6615385 (mod 8388608): B = 7620923602 (mod 9663676416), clock 30, endpoint 305525747 + 387420489 z. -/
def route230 : Chain :=
  ⟨⟨7620923602, 9663676416⟩, 30, [], 30⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7620923602 9663676416 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 6615461 (mod 8388608): B = 7621011154 (mod 9663676416), clock 30, endpoint 305529257 + 387420489 z. -/
def route231 : Chain :=
  ⟨⟨7621011154, 9663676416⟩, 30, [], 30⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7621011154 9663676416 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 6615688 (mod 8388608): B = 7621272658 (mod 9663676416), clock 30, endpoint 2749857662 + 3486784401 z. -/
def route232 : Chain :=
  ⟨⟨7621272658, 9663676416⟩, 30, [], 30⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7621272658 9663676416 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 6616010 (mod 8388608): B = 7621643602 (mod 9663676416), clock 30, endpoint 916663835 + 1162261467 z. -/
def route233 : Chain :=
  ⟨⟨7621643602, 9663676416⟩, 30, [], 30⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7621643602 9663676416 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 6616183 (mod 8388608): B = 7621842898 (mod 9663676416), clock 30, endpoint 305562602 + 387420489 z. -/
def route234 : Chain :=
  ⟨⟨7621842898, 9663676416⟩, 30, [], 30⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7621842898 9663676416 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 6616679 (mod 8388608): B = 7622414290 (mod 9663676416), clock 30, endpoint 8250808736 + 10460353203 z. -/
def route235 : Chain :=
  ⟨⟨7622414290, 9663676416⟩, 30, [], 30⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7622414290 9663676416 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 6617449 (mod 8388608): B = 7623301330 (mod 9663676416), clock 30, endpoint 916863212 + 1162261467 z. -/
def route236 : Chain :=
  ⟨⟨7623301330, 9663676416⟩, 30, [], 30⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7623301330 9663676416 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 6617726 (mod 8388608): B = 7623620434 (mod 9663676416), clock 30, endpoint 305633864 + 387420489 z. -/
def route237 : Chain :=
  ⟨⟨7623620434, 9663676416⟩, 30, [], 30⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7623620434 9663676416 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 6617963 (mod 8388608): B = 7623893458 (mod 9663676416), clock 30, endpoint 101881604 + 129140163 z. -/
def route238 : Chain :=
  ⟨⟨7623893458, 9663676416⟩, 30, [], 30⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7623893458 9663676416 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 6619241 (mod 8388608): B = 7625365714 (mod 9663676416), clock 30, endpoint 101901278 + 129140163 z. -/
def route239 : Chain :=
  ⟨⟨7625365714, 9663676416⟩, 30, [], 30⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7625365714 9663676416 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 6619413 (mod 8388608): B = 7625563858 (mod 9663676416), clock 30, endpoint 305711777 + 387420489 z. -/
def route240 : Chain :=
  ⟨⟨7625563858, 9663676416⟩, 30, [], 30⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7625563858 9663676416 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 6619469 (mod 8388608): B = 7625628370 (mod 9663676416), clock 30, endpoint 101904788 + 129140163 z. -/
def route241 : Chain :=
  ⟨⟨7625628370, 9663676416⟩, 30, [], 30⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7625628370 9663676416 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 6620009 (mod 8388608): B = 7626250450 (mod 9663676416), clock 30, endpoint 2751653717 + 3486784401 z. -/
def route242 : Chain :=
  ⟨⟨7626250450, 9663676416⟩, 30, [], 30⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7626250450 9663676416 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 6620016 (mod 8388608): B = 7626258514 (mod 9663676416), clock 30, endpoint 101913209 + 129140163 z. -/
def route243 : Chain :=
  ⟨⟨7626258514, 9663676416⟩, 30, [], 30⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7626258514 9663676416 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 6620039 (mod 8388608): B = 7626285010 (mod 9663676416), clock 30, endpoint 101913563 + 129140163 z. -/
def route244 : Chain :=
  ⟨⟨7626285010, 9663676416⟩, 30, [], 30⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7626285010 9663676416 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 6620075 (mod 8388608): B = 7626326482 (mod 9663676416), clock 30, endpoint 2751681152 + 3486784401 z. -/
def route245 : Chain :=
  ⟨⟨7626326482, 9663676416⟩, 30, [], 30⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7626326482 9663676416 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 6620267 (mod 8388608): B = 7626547666 (mod 9663676416), clock 30, endpoint 101917073 + 129140163 z. -/
def route246 : Chain :=
  ⟨⟨7626547666, 9663676416⟩, 30, [], 30⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7626547666 9663676416 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 6620296 (mod 8388608): B = 7626581074 (mod 9663676416), clock 30, endpoint 917257670 + 1162261467 z. -/
def route247 : Chain :=
  ⟨⟨7626581074, 9663676416⟩, 30, [], 30⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7626581074 9663676416 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 6620393 (mod 8388608): B = 7626692818 (mod 9663676416), clock 30, endpoint 305757038 + 387420489 z. -/
def route248 : Chain :=
  ⟨⟨7626692818, 9663676416⟩, 30, [], 30⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7626692818 9663676416 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 6620882 (mod 8388608): B = 7627256146 (mod 9663676416), clock 30, endpoint 917338862 + 1162261467 z. -/
def route249 : Chain :=
  ⟨⟨7627256146, 9663676416⟩, 30, [], 30⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7627256146 9663676416 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 6620930 (mod 8388608): B = 7627311442 (mod 9663676416), clock 30, endpoint 917345513 + 1162261467 z. -/
def route250 : Chain :=
  ⟨⟨7627311442, 9663676416⟩, 30, [], 30⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7627311442 9663676416 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 6621032 (mod 8388608): B = 7627428946 (mod 9663676416), clock 30, endpoint 305786549 + 387420489 z. -/
def route251 : Chain :=
  ⟨⟨7627428946, 9663676416⟩, 30, [], 30⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7627428946 9663676416 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 6621094 (mod 8388608): B = 7627500370 (mod 9663676416), clock 30, endpoint 917368235 + 1162261467 z. -/
def route252 : Chain :=
  ⟨⟨7627500370, 9663676416⟩, 30, [], 30⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7627500370 9663676416 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 6621148 (mod 8388608): B = 7627562578 (mod 9663676416), clock 30, endpoint 101930636 + 129140163 z. -/
def route253 : Chain :=
  ⟨⟨7627562578, 9663676416⟩, 30, [], 30⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7627562578 9663676416 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 6621747 (mod 8388608): B = 7628252626 (mod 9663676416), clock 30, endpoint 2752376132 + 3486784401 z. -/
def route254 : Chain :=
  ⟨⟨7628252626, 9663676416⟩, 30, [], 30⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7628252626 9663676416 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 6621863 (mod 8388608): B = 7628386258 (mod 9663676416), clock 30, endpoint 2752424345 + 3486784401 z. -/
def route255 : Chain :=
  ⟨⟨7628386258, 9663676416⟩, 30, [], 30⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7628386258 9663676416 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 6621944 (mod 8388608): B = 7628479570 (mod 9663676416), clock 30, endpoint 305828669 + 387420489 z. -/
def route256 : Chain :=
  ⟨⟨7628479570, 9663676416⟩, 30, [], 30⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7628479570 9663676416 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 6622142 (mod 8388608): B = 7628707666 (mod 9663676416), clock 30, endpoint 305837813 + 387420489 z. -/
def route257 : Chain :=
  ⟨⟨7628707666, 9663676416⟩, 30, [], 30⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7628707666 9663676416 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 6622661 (mod 8388608): B = 7629305554 (mod 9663676416), clock 30, endpoint 101953928 + 129140163 z. -/
def route258 : Chain :=
  ⟨⟨7629305554, 9663676416⟩, 30, [], 30⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7629305554 9663676416 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 6622691 (mod 8388608): B = 7629340114 (mod 9663676416), clock 30, endpoint 11328266 + 14348907 z. -/
def route259 : Chain :=
  ⟨⟨7629340114, 9663676416⟩, 30, [], 30⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7629340114 9663676416 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 6622750 (mod 8388608): B = 7629408082 (mod 9663676416), clock 30, endpoint 305865893 + 387420489 z. -/
def route260 : Chain :=
  ⟨⟨7629408082, 9663676416⟩, 30, [], 30⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7629408082 9663676416 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 6622830 (mod 8388608): B = 7629500242 (mod 9663676416), clock 30, endpoint 917608763 + 1162261467 z. -/
def route261 : Chain :=
  ⟨⟨7629500242, 9663676416⟩, 30, [], 30⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7629500242 9663676416 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 6622891 (mod 8388608): B = 7629570514 (mod 9663676416), clock 30, endpoint 917617214 + 1162261467 z. -/
def route262 : Chain :=
  ⟨⟨7629570514, 9663676416⟩, 30, [], 30⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7629570514 9663676416 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 6623092 (mod 8388608): B = 7629802066 (mod 9663676416), clock 30, endpoint 305881688 + 387420489 z. -/
def route263 : Chain :=
  ⟨⟨7629802066, 9663676416⟩, 30, [], 30⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7629802066 9663676416 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 6623461 (mod 8388608): B = 7630227154 (mod 9663676416), clock 30, endpoint 917696189 + 1162261467 z. -/
def route264 : Chain :=
  ⟨⟨7630227154, 9663676416⟩, 30, [], 30⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7630227154 9663676416 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 6623655 (mod 8388608): B = 7630450642 (mod 9663676416), clock 30, endpoint 2753169203 + 3486784401 z. -/
def route265 : Chain :=
  ⟨⟨7630450642, 9663676416⟩, 30, [], 30⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7630450642 9663676416 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 6623658 (mod 8388608): B = 7630454098 (mod 9663676416), clock 30, endpoint 917723483 + 1162261467 z. -/
def route266 : Chain :=
  ⟨⟨7630454098, 9663676416⟩, 30, [], 30⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7630454098 9663676416 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 6623662 (mod 8388608): B = 7630458706 (mod 9663676416), clock 30, endpoint 305908013 + 387420489 z. -/
def route267 : Chain :=
  ⟨⟨7630458706, 9663676416⟩, 30, [], 30⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7630458706 9663676416 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 6623799 (mod 8388608): B = 7630616530 (mod 9663676416), clock 30, endpoint 2753229062 + 3486784401 z. -/
def route268 : Chain :=
  ⟨⟨7630616530, 9663676416⟩, 30, [], 30⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7630616530 9663676416 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 6623998 (mod 8388608): B = 7630845778 (mod 9663676416), clock 30, endpoint 101974511 + 129140163 z. -/
def route269 : Chain :=
  ⟨⟨7630845778, 9663676416⟩, 30, [], 30⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7630845778 9663676416 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 6624133 (mod 8388608): B = 7631001298 (mod 9663676416), clock 30, endpoint 101976590 + 129140163 z. -/
def route270 : Chain :=
  ⟨⟨7631001298, 9663676416⟩, 30, [], 30⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7631001298 9663676416 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 6624308 (mod 8388608): B = 7631202898 (mod 9663676416), clock 30, endpoint 305937848 + 387420489 z. -/
def route271 : Chain :=
  ⟨⟨7631202898, 9663676416⟩, 30, [], 30⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7631202898 9663676416 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 6624325 (mod 8388608): B = 7631222482 (mod 9663676416), clock 30, endpoint 33993182 + 43046721 z. -/
def route272 : Chain :=
  ⟨⟨7631222482, 9663676416⟩, 30, [], 30⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7631222482 9663676416 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 6624350 (mod 8388608): B = 7631251282 (mod 9663676416), clock 30, endpoint 917819363 + 1162261467 z. -/
def route273 : Chain :=
  ⟨⟨7631251282, 9663676416⟩, 30, [], 30⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7631251282 9663676416 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 6625030 (mod 8388608): B = 7632034642 (mod 9663676416), clock 30, endpoint 33996800 + 43046721 z. -/
def route274 : Chain :=
  ⟨⟨7632034642, 9663676416⟩, 30, [], 30⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7632034642 9663676416 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 6625336 (mod 8388608): B = 7632387154 (mod 9663676416), clock 30, endpoint 917955974 + 1162261467 z. -/
def route275 : Chain :=
  ⟨⟨7632387154, 9663676416⟩, 30, [], 30⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7632387154 9663676416 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 6625927 (mod 8388608): B = 7633067986 (mod 9663676416), clock 30, endpoint 306012620 + 387420489 z. -/
def route276 : Chain :=
  ⟨⟨7633067986, 9663676416⟩, 30, [], 30⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7633067986 9663676416 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 6625944 (mod 8388608): B = 7633087570 (mod 9663676416), clock 30, endpoint 918040214 + 1162261467 z. -/
def route277 : Chain :=
  ⟨⟨7633087570, 9663676416⟩, 30, [], 30⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7633087570 9663676416 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 6626471 (mod 8388608): B = 7633694674 (mod 9663676416), clock 30, endpoint 8263019081 + 10460353203 z. -/
def route278 : Chain :=
  ⟨⟨7633694674, 9663676416⟩, 30, [], 30⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7633694674 9663676416 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 6626718 (mod 8388608): B = 7633979218 (mod 9663676416), clock 30, endpoint 2754442361 + 3486784401 z. -/
def route279 : Chain :=
  ⟨⟨7633979218, 9663676416⟩, 30, [], 30⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7633979218 9663676416 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 6626946 (mod 8388608): B = 7634241874 (mod 9663676416), clock 30, endpoint 2754537131 + 3486784401 z. -/
def route280 : Chain :=
  ⟨⟨7634241874, 9663676416⟩, 30, [], 30⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7634241874 9663676416 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 6627174 (mod 8388608): B = 7634504530 (mod 9663676416), clock 30, endpoint 2754631901 + 3486784401 z. -/
def route281 : Chain :=
  ⟨⟨7634504530, 9663676416⟩, 30, [], 30⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7634504530 9663676416 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 6627392 (mod 8388608): B = 7634755666 (mod 9663676416), clock 30, endpoint 2754722513 + 3486784401 z. -/
def route282 : Chain :=
  ⟨⟨7634755666, 9663676416⟩, 30, [], 30⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7634755666 9663676416 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 6627459 (mod 8388608): B = 7634832850 (mod 9663676416), clock 30, endpoint 918250121 + 1162261467 z. -/
def route283 : Chain :=
  ⟨⟨7634832850, 9663676416⟩, 30, [], 30⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7634832850 9663676416 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 6627845 (mod 8388608): B = 7635277522 (mod 9663676416), clock 30, endpoint 34011245 + 43046721 z. -/
def route284 : Chain :=
  ⟨⟨7635277522, 9663676416⟩, 30, [], 30⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7635277522 9663676416 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 6628131 (mod 8388608): B = 7635606994 (mod 9663676416), clock 30, endpoint 306114410 + 387420489 z. -/
def route285 : Chain :=
  ⟨⟨7635606994, 9663676416⟩, 30, [], 30⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7635606994 9663676416 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 6629507 (mod 8388608): B = 7637192146 (mod 9663676416), clock 30, endpoint 306177959 + 387420489 z. -/
def route286 : Chain :=
  ⟨⟨7637192146, 9663676416⟩, 30, [], 30⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7637192146 9663676416 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 6629727 (mod 8388608): B = 7637445586 (mod 9663676416), clock 30, endpoint 306188120 + 387420489 z. -/
def route287 : Chain :=
  ⟨⟨7637445586, 9663676416⟩, 30, [], 30⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7637445586 9663676416 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 6629887 (mod 8388608): B = 7637629906 (mod 9663676416), clock 30, endpoint 306195509 + 387420489 z. -/
def route288 : Chain :=
  ⟨⟨7637629906, 9663676416⟩, 30, [], 30⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7637629906 9663676416 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 6630385 (mod 8388608): B = 7638203602 (mod 9663676416), clock 30, endpoint 918655526 + 1162261467 z. -/
def route289 : Chain :=
  ⟨⟨7638203602, 9663676416⟩, 30, [], 30⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7638203602 9663676416 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 6630520 (mod 8388608): B = 7638359122 (mod 9663676416), clock 30, endpoint 102074915 + 129140163 z. -/
def route290 : Chain :=
  ⟨⟨7638359122, 9663676416⟩, 30, [], 30⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7638359122 9663676416 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 6630533 (mod 8388608): B = 7638374098 (mod 9663676416), clock 30, endpoint 306225344 + 387420489 z. -/
def route291 : Chain :=
  ⟨⟨7638374098, 9663676416⟩, 30, [], 30⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7638374098 9663676416 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 6630723 (mod 8388608): B = 7638592978 (mod 9663676416), clock 30, endpoint 306234119 + 387420489 z. -/
def route292 : Chain :=
  ⟨⟨7638592978, 9663676416⟩, 30, [], 30⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7638592978 9663676416 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 6631016 (mod 8388608): B = 7638930514 (mod 9663676416), clock 30, endpoint 918742952 + 1162261467 z. -/
def route293 : Chain :=
  ⟨⟨7638930514, 9663676416⟩, 30, [], 30⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7638930514 9663676416 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 6631027 (mod 8388608): B = 7638943186 (mod 9663676416), clock 30, endpoint 306248159 + 387420489 z. -/
def route294 : Chain :=
  ⟨⟨7638943186, 9663676416⟩, 30, [], 30⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7638943186 9663676416 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 6631058 (mod 8388608): B = 7638978898 (mod 9663676416), clock 30, endpoint 2756246312 + 3486784401 z. -/
def route295 : Chain :=
  ⟨⟨7638978898, 9663676416⟩, 30, [], 30⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7638978898 9663676416 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 6631152 (mod 8388608): B = 7639087186 (mod 9663676416), clock 30, endpoint 918761798 + 1162261467 z. -/
def route296 : Chain :=
  ⟨⟨7639087186, 9663676416⟩, 30, [], 30⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7639087186 9663676416 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 6631255 (mod 8388608): B = 7639205842 (mod 9663676416), clock 30, endpoint 306258689 + 387420489 z. -/
def route297 : Chain :=
  ⟨⟨7639205842, 9663676416⟩, 30, [], 30⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7639205842 9663676416 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 6631354 (mod 8388608): B = 7639319890 (mod 9663676416), clock 30, endpoint 306263261 + 387420489 z. -/
def route298 : Chain :=
  ⟨⟨7639319890, 9663676416⟩, 30, [], 30⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7639319890 9663676416 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 6631502 (mod 8388608): B = 7639490386 (mod 9663676416), clock 30, endpoint 2756430863 + 3486784401 z. -/
def route299 : Chain :=
  ⟨⟨7639490386, 9663676416⟩, 30, [], 30⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7639490386 9663676416 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 6631635 (mod 8388608): B = 7639643602 (mod 9663676416), clock 30, endpoint 306276239 + 387420489 z. -/
def route300 : Chain :=
  ⟨⟨7639643602, 9663676416⟩, 30, [], 30⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7639643602 9663676416 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 6631787 (mod 8388608): B = 7639818706 (mod 9663676416), clock 30, endpoint 306283259 + 387420489 z. -/
def route301 : Chain :=
  ⟨⟨7639818706, 9663676416⟩, 30, [], 30⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7639818706 9663676416 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 6632099 (mod 8388608): B = 7640178130 (mod 9663676416), clock 30, endpoint 102099224 + 129140163 z. -/
def route302 : Chain :=
  ⟨⟨7640178130, 9663676416⟩, 30, [], 30⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7640178130 9663676416 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 6632184 (mod 8388608): B = 7640276050 (mod 9663676416), clock 30, endpoint 918904781 + 1162261467 z. -/
def route303 : Chain :=
  ⟨⟨7640276050, 9663676416⟩, 30, [], 30⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7640276050 9663676416 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 6632661 (mod 8388608): B = 7640825554 (mod 9663676416), clock 30, endpoint 306323624 + 387420489 z. -/
def route304 : Chain :=
  ⟨⟨7640825554, 9663676416⟩, 30, [], 30⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7640825554 9663676416 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 6633477 (mod 8388608): B = 7641765586 (mod 9663676416), clock 30, endpoint 102120437 + 129140163 z. -/
def route305 : Chain :=
  ⟨⟨7641765586, 9663676416⟩, 30, [], 30⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7641765586 9663676416 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 6634821 (mod 8388608): B = 7643313874 (mod 9663676416), clock 30, endpoint 102141128 + 129140163 z. -/
def route306 : Chain :=
  ⟨⟨7643313874, 9663676416⟩, 30, [], 30⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7643313874 9663676416 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 6634919 (mod 8388608): B = 7643426770 (mod 9663676416), clock 30, endpoint 2757851165 + 3486784401 z. -/
def route307 : Chain :=
  ⟨⟨7643426770, 9663676416⟩, 30, [], 30⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7643426770 9663676416 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 6635263 (mod 8388608): B = 7643823058 (mod 9663676416), clock 30, endpoint 102147932 + 129140163 z. -/
def route308 : Chain :=
  ⟨⟨7643823058, 9663676416⟩, 30, [], 30⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7643823058 9663676416 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 6635479 (mod 8388608): B = 7644071890 (mod 9663676416), clock 30, endpoint 2758083932 + 3486784401 z. -/
def route309 : Chain :=
  ⟨⟨7644071890, 9663676416⟩, 30, [], 30⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7644071890 9663676416 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 6635541 (mod 8388608): B = 7644143314 (mod 9663676416), clock 30, endpoint 306456635 + 387420489 z. -/
def route310 : Chain :=
  ⟨⟨7644143314, 9663676416⟩, 30, [], 30⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7644143314 9663676416 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 6635651 (mod 8388608): B = 7644270034 (mod 9663676416), clock 30, endpoint 2758155425 + 3486784401 z. -/
def route311 : Chain :=
  ⟨⟨7644270034, 9663676416⟩, 30, [], 30⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7644270034 9663676416 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 6636078 (mod 8388608): B = 7644761938 (mod 9663676416), clock 30, endpoint 919444304 + 1162261467 z. -/
def route312 : Chain :=
  ⟨⟨7644761938, 9663676416⟩, 30, [], 30⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7644761938 9663676416 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 6636099 (mod 8388608): B = 7644786130 (mod 9663676416), clock 30, endpoint 102160802 + 129140163 z. -/
def route313 : Chain :=
  ⟨⟨7644786130, 9663676416⟩, 30, [], 30⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7644786130 9663676416 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 6636111 (mod 8388608): B = 7644799954 (mod 9663676416), clock 30, endpoint 306482960 + 387420489 z. -/
def route314 : Chain :=
  ⟨⟨7644799954, 9663676416⟩, 30, [], 30⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7644799954 9663676416 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 6636165 (mod 8388608): B = 7644862162 (mod 9663676416), clock 30, endpoint 306485453 + 387420489 z. -/
def route315 : Chain :=
  ⟨⟨7644862162, 9663676416⟩, 30, [], 30⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7644862162 9663676416 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 6636537 (mod 8388608): B = 7645290706 (mod 9663676416), clock 30, endpoint 34055849 + 43046721 z. -/
def route316 : Chain :=
  ⟨⟨7645290706, 9663676416⟩, 30, [], 30⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7645290706 9663676416 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 6636613 (mod 8388608): B = 7645378258 (mod 9663676416), clock 30, endpoint 11352080 + 14348907 z. -/
def route317 : Chain :=
  ⟨⟨7645378258, 9663676416⟩, 30, [], 30⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7645378258 9663676416 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 6636636 (mod 8388608): B = 7645404754 (mod 9663676416), clock 30, endpoint 306507206 + 387420489 z. -/
def route318 : Chain :=
  ⟨⟨7645404754, 9663676416⟩, 30, [], 30⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7645404754 9663676416 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 6636783 (mod 8388608): B = 7645574098 (mod 9663676416), clock 30, endpoint 102171332 + 129140163 z. -/
def route319 : Chain :=
  ⟨⟨7645574098, 9663676416⟩, 30, [], 30⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7645574098 9663676416 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 6636864 (mod 8388608): B = 7645667410 (mod 9663676416), clock 30, endpoint 306517736 + 387420489 z. -/
def route320 : Chain :=
  ⟨⟨7645667410, 9663676416⟩, 30, [], 30⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7645667410 9663676416 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 6637268 (mod 8388608): B = 7646132818 (mod 9663676416), clock 30, endpoint 919609181 + 1162261467 z. -/
def route321 : Chain :=
  ⟨⟨7646132818, 9663676416⟩, 30, [], 30⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7646132818 9663676416 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 6637290 (mod 8388608): B = 7646158162 (mod 9663676416), clock 30, endpoint 306537410 + 387420489 z. -/
def route322 : Chain :=
  ⟨⟨7646158162, 9663676416⟩, 30, [], 30⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7646158162 9663676416 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 6637358 (mod 8388608): B = 7646236498 (mod 9663676416), clock 30, endpoint 306540551 + 387420489 z. -/
def route323 : Chain :=
  ⟨⟨7646236498, 9663676416⟩, 30, [], 30⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7646236498 9663676416 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 6637480 (mod 8388608): B = 7646377042 (mod 9663676416), clock 30, endpoint 306546185 + 387420489 z. -/
def route324 : Chain :=
  ⟨⟨7646377042, 9663676416⟩, 30, [], 30⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7646377042 9663676416 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 6637529 (mod 8388608): B = 7646433490 (mod 9663676416), clock 30, endpoint 919645346 + 1162261467 z. -/
def route325 : Chain :=
  ⟨⟨7646433490, 9663676416⟩, 30, [], 30⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7646433490 9663676416 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 6637768 (mod 8388608): B = 7646708818 (mod 9663676416), clock 30, endpoint 919678457 + 1162261467 z. -/
def route326 : Chain :=
  ⟨⟨7646708818, 9663676416⟩, 30, [], 30⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7646708818 9663676416 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 6637809 (mod 8388608): B = 7646756050 (mod 9663676416), clock 30, endpoint 102187127 + 129140163 z. -/
def route327 : Chain :=
  ⟨⟨7646756050, 9663676416⟩, 30, [], 30⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7646756050 9663676416 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 6637898 (mod 8388608): B = 7646858578 (mod 9663676416), clock 30, endpoint 306565490 + 387420489 z. -/
def route328 : Chain :=
  ⟨⟨7646858578, 9663676416⟩, 30, [], 30⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7646858578 9663676416 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 6637972 (mod 8388608): B = 7646943826 (mod 9663676416), clock 30, endpoint 2759120165 + 3486784401 z. -/
def route329 : Chain :=
  ⟨⟨7646943826, 9663676416⟩, 30, [], 30⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7646943826 9663676416 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 6637974 (mod 8388608): B = 7646946130 (mod 9663676416), clock 30, endpoint 306569000 + 387420489 z. -/
def route330 : Chain :=
  ⟨⟨7646946130, 9663676416⟩, 30, [], 30⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7646946130 9663676416 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 6638213 (mod 8388608): B = 7647221458 (mod 9663676416), clock 30, endpoint 919740116 + 1162261467 z. -/
def route331 : Chain :=
  ⟨⟨7647221458, 9663676416⟩, 30, [], 30⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7647221458 9663676416 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 6638255 (mod 8388608): B = 7647269842 (mod 9663676416), clock 30, endpoint 102193994 + 129140163 z. -/
def route332 : Chain :=
  ⟨⟨7647269842, 9663676416⟩, 30, [], 30⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7647269842 9663676416 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 6638468 (mod 8388608): B = 7647515218 (mod 9663676416), clock 30, endpoint 306591815 + 387420489 z. -/
def route333 : Chain :=
  ⟨⟨7647515218, 9663676416⟩, 30, [], 30⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7647515218 9663676416 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 6638607 (mod 8388608): B = 7647675346 (mod 9663676416), clock 30, endpoint 102199412 + 129140163 z. -/
def route334 : Chain :=
  ⟨⟨7647675346, 9663676416⟩, 30, [], 30⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7647675346 9663676416 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 6639027 (mod 8388608): B = 7648159186 (mod 9663676416), clock 30, endpoint 919852895 + 1162261467 z. -/
def route335 : Chain :=
  ⟨⟨7648159186, 9663676416⟩, 30, [], 30⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7648159186 9663676416 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 6639239 (mod 8388608): B = 7648403410 (mod 9663676416), clock 30, endpoint 919882271 + 1162261467 z. -/
def route336 : Chain :=
  ⟨⟨7648403410, 9663676416⟩, 30, [], 30⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7648403410 9663676416 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 6639243 (mod 8388608): B = 7648408018 (mod 9663676416), clock 30, endpoint 306627608 + 387420489 z. -/
def route337 : Chain :=
  ⟨⟨7648408018, 9663676416⟩, 30, [], 30⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7648408018 9663676416 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 6639680 (mod 8388608): B = 7648911442 (mod 9663676416), clock 30, endpoint 919943369 + 1162261467 z. -/
def route338 : Chain :=
  ⟨⟨7648911442, 9663676416⟩, 30, [], 30⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7648911442 9663676416 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 6640167 (mod 8388608): B = 7649472466 (mod 9663676416), clock 30, endpoint 920010845 + 1162261467 z. -/
def route339 : Chain :=
  ⟨⟨7649472466, 9663676416⟩, 30, [], 30⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7649472466 9663676416 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 6640391 (mod 8388608): B = 7649730514 (mod 9663676416), clock 30, endpoint 306680627 + 387420489 z. -/
def route340 : Chain :=
  ⟨⟨7649730514, 9663676416⟩, 30, [], 30⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7649730514 9663676416 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 6640486 (mod 8388608): B = 7649839954 (mod 9663676416), clock 30, endpoint 920055044 + 1162261467 z. -/
def route341 : Chain :=
  ⟨⟨7649839954, 9663676416⟩, 30, [], 30⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7649839954 9663676416 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 6641526 (mod 8388608): B = 7651038034 (mod 9663676416), clock 30, endpoint 102244349 + 129140163 z. -/
def route342 : Chain :=
  ⟨⟨7651038034, 9663676416⟩, 30, [], 30⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7651038034 9663676416 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 6641586 (mod 8388608): B = 7651107154 (mod 9663676416), clock 30, endpoint 920207450 + 1162261467 z. -/
def route343 : Chain :=
  ⟨⟨7651107154, 9663676416⟩, 30, [], 30⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7651107154 9663676416 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 6642424 (mod 8388608): B = 7652072530 (mod 9663676416), clock 30, endpoint 920323559 + 1162261467 z. -/
def route344 : Chain :=
  ⟨⟨7652072530, 9663676416⟩, 30, [], 30⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7652072530 9663676416 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 6643293 (mod 8388608): B = 7653073618 (mod 9663676416), clock 30, endpoint 306814655 + 387420489 z. -/
def route345 : Chain :=
  ⟨⟨7653073618, 9663676416⟩, 30, [], 30⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7653073618 9663676416 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 6643844 (mod 8388608): B = 7653708370 (mod 9663676416), clock 30, endpoint 102280034 + 129140163 z. -/
def route346 : Chain :=
  ⟨⟨7653708370, 9663676416⟩, 30, [], 30⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7653708370 9663676416 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 6644095 (mod 8388608): B = 7653997522 (mod 9663676416), clock 30, endpoint 11364878 + 14348907 z. -/
def route347 : Chain :=
  ⟨⟨7653997522, 9663676416⟩, 30, [], 30⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7653997522 9663676416 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 6644647 (mod 8388608): B = 7654633426 (mod 9663676416), clock 30, endpoint 306877187 + 387420489 z. -/
def route348 : Chain :=
  ⟨⟨7654633426, 9663676416⟩, 30, [], 30⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7654633426 9663676416 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 6644984 (mod 8388608): B = 7655021650 (mod 9663676416), clock 30, endpoint 102297584 + 129140163 z. -/
def route349 : Chain :=
  ⟨⟨7655021650, 9663676416⟩, 30, [], 30⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7655021650 9663676416 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 6645681 (mod 8388608): B = 7655824594 (mod 9663676416), clock 30, endpoint 306924941 + 387420489 z. -/
def route350 : Chain :=
  ⟨⟨7655824594, 9663676416⟩, 30, [], 30⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7655824594 9663676416 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 6645855 (mod 8388608): B = 7656025042 (mod 9663676416), clock 30, endpoint 920798930 + 1162261467 z. -/
def route351 : Chain :=
  ⟨⟨7656025042, 9663676416⟩, 30, [], 30⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7656025042 9663676416 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 6646023 (mod 8388608): B = 7656218578 (mod 9663676416), clock 30, endpoint 306940736 + 387420489 z. -/
def route352 : Chain :=
  ⟨⟨7656218578, 9663676416⟩, 30, [], 30⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7656218578 9663676416 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 6646039 (mod 8388608): B = 7656237010 (mod 9663676416), clock 30, endpoint 920824424 + 1162261467 z. -/
def route353 : Chain :=
  ⟨⟨7656237010, 9663676416⟩, 30, [], 30⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7656237010 9663676416 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 6646319 (mod 8388608): B = 7656559570 (mod 9663676416), clock 30, endpoint 306954407 + 387420489 z. -/
def route354 : Chain :=
  ⟨⟨7656559570, 9663676416⟩, 30, [], 30⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7656559570 9663676416 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 6646354 (mod 8388608): B = 7656599890 (mod 9663676416), clock 30, endpoint 920868068 + 1162261467 z. -/
def route355 : Chain :=
  ⟨⟨7656599890, 9663676416⟩, 30, [], 30⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7656599890 9663676416 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 6646392 (mod 8388608): B = 7656643666 (mod 9663676416), clock 30, endpoint 920873333 + 1162261467 z. -/
def route356 : Chain :=
  ⟨⟨7656643666, 9663676416⟩, 30, [], 30⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7656643666 9663676416 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 6646407 (mod 8388608): B = 7656660946 (mod 9663676416), clock 30, endpoint 920875412 + 1162261467 z. -/
def route357 : Chain :=
  ⟨⟨7656660946, 9663676416⟩, 30, [], 30⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7656660946 9663676416 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 6646430 (mod 8388608): B = 7656687442 (mod 9663676416), clock 30, endpoint 920878598 + 1162261467 z. -/
def route358 : Chain :=
  ⟨⟨7656687442, 9663676416⟩, 30, [], 30⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7656687442 9663676416 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 6646734 (mod 8388608): B = 7657037650 (mod 9663676416), clock 30, endpoint 920920718 + 1162261467 z. -/
def route359 : Chain :=
  ⟨⟨7657037650, 9663676416⟩, 30, [], 30⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7657037650 9663676416 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 6646784 (mod 8388608): B = 7657095250 (mod 9663676416), clock 30, endpoint 920927645 + 1162261467 z. -/
def route360 : Chain :=
  ⟨⟨7657095250, 9663676416⟩, 30, [], 30⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7657095250 9663676416 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 6646848 (mod 8388608): B = 7657168978 (mod 9663676416), clock 30, endpoint 920936513 + 1162261467 z. -/
def route361 : Chain :=
  ⟨⟨7657168978, 9663676416⟩, 30, [], 30⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7657168978 9663676416 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 6647097 (mod 8388608): B = 7657455826 (mod 9663676416), clock 30, endpoint 34110038 + 43046721 z. -/
def route362 : Chain :=
  ⟨⟨7657455826, 9663676416⟩, 30, [], 30⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7657455826 9663676416 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 6647129 (mod 8388608): B = 7657492690 (mod 9663676416), clock 30, endpoint 920975447 + 1162261467 z. -/
def route363 : Chain :=
  ⟨⟨7657492690, 9663676416⟩, 30, [], 30⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7657492690 9663676416 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 6647139 (mod 8388608): B = 7657504210 (mod 9663676416), clock 30, endpoint 34110254 + 43046721 z. -/
def route364 : Chain :=
  ⟨⟨7657504210, 9663676416⟩, 30, [], 30⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7657504210 9663676416 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 6647575 (mod 8388608): B = 7658006482 (mod 9663676416), clock 30, endpoint 102337472 + 129140163 z. -/
def route365 : Chain :=
  ⟨⟨7658006482, 9663676416⟩, 30, [], 30⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7658006482 9663676416 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 6647687 (mod 8388608): B = 7658135506 (mod 9663676416), clock 30, endpoint 307017587 + 387420489 z. -/
def route366 : Chain :=
  ⟨⟨7658135506, 9663676416⟩, 30, [], 30⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7658135506 9663676416 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 6647794 (mod 8388608): B = 7658258770 (mod 9663676416), clock 30, endpoint 307022528 + 387420489 z. -/
def route367 : Chain :=
  ⟨⟨7658258770, 9663676416⟩, 30, [], 30⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7658258770 9663676416 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 6647917 (mod 8388608): B = 7658400466 (mod 9663676416), clock 30, endpoint 102342737 + 129140163 z. -/
def route368 : Chain :=
  ⟨⟨7658400466, 9663676416⟩, 30, [], 30⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7658400466 9663676416 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 6647954 (mod 8388608): B = 7658443090 (mod 9663676416), clock 30, endpoint 2763269255 + 3486784401 z. -/
def route369 : Chain :=
  ⟨⟨7658443090, 9663676416⟩, 30, [], 30⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7658443090 9663676416 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 6648206 (mod 8388608): B = 7658733394 (mod 9663676416), clock 30, endpoint 921124667 + 1162261467 z. -/
def route370 : Chain :=
  ⟨⟨7658733394, 9663676416⟩, 30, [], 30⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7658733394 9663676416 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 6648576 (mod 8388608): B = 7659159634 (mod 9663676416), clock 30, endpoint 921175931 + 1162261467 z. -/
def route371 : Chain :=
  ⟨⟨7659159634, 9663676416⟩, 30, [], 30⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7659159634 9663676416 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 6648597 (mod 8388608): B = 7659183826 (mod 9663676416), clock 30, endpoint 307059614 + 387420489 z. -/
def route372 : Chain :=
  ⟨⟨7659183826, 9663676416⟩, 30, [], 30⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7659183826 9663676416 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 6648911 (mod 8388608): B = 7659545554 (mod 9663676416), clock 30, endpoint 307074116 + 387420489 z. -/
def route373 : Chain :=
  ⟨⟨7659545554, 9663676416⟩, 30, [], 30⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7659545554 9663676416 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 6649605 (mod 8388608): B = 7660345042 (mod 9663676416), clock 30, endpoint 34122908 + 43046721 z. -/
def route374 : Chain :=
  ⟨⟨7660345042, 9663676416⟩, 30, [], 30⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7660345042 9663676416 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 6649863 (mod 8388608): B = 7660642258 (mod 9663676416), clock 30, endpoint 921354248 + 1162261467 z. -/
def route375 : Chain :=
  ⟨⟨7660642258, 9663676416⟩, 30, [], 30⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7660642258 9663676416 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 6650227 (mod 8388608): B = 7661061586 (mod 9663676416), clock 30, endpoint 921404681 + 1162261467 z. -/
def route376 : Chain :=
  ⟨⟨7661061586, 9663676416⟩, 30, [], 30⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7661061586 9663676416 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 6651085 (mod 8388608): B = 7662050002 (mod 9663676416), clock 30, endpoint 307174520 + 387420489 z. -/
def route377 : Chain :=
  ⟨⟨7662050002, 9663676416⟩, 30, [], 30⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7662050002 9663676416 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 6652546 (mod 8388608): B = 7663733074 (mod 9663676416), clock 30, endpoint 921725984 + 1162261467 z. -/
def route378 : Chain :=
  ⟨⟨7663733074, 9663676416⟩, 30, [], 30⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7663733074 9663676416 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 6652734 (mod 8388608): B = 7663949650 (mod 9663676416), clock 30, endpoint 307250678 + 387420489 z. -/
def route379 : Chain :=
  ⟨⟨7663949650, 9663676416⟩, 30, [], 30⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7663949650 9663676416 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 6652888 (mod 8388608): B = 7664127058 (mod 9663676416), clock 30, endpoint 921773369 + 1162261467 z. -/
def route380 : Chain :=
  ⟨⟨7664127058, 9663676416⟩, 30, [], 30⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7664127058 9663676416 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 6653442 (mod 8388608): B = 7664765266 (mod 9663676416), clock 30, endpoint 921850127 + 1162261467 z. -/
def route381 : Chain :=
  ⟨⟨7664765266, 9663676416⟩, 30, [], 30⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7664765266 9663676416 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 6653806 (mod 8388608): B = 7665184594 (mod 9663676416), clock 30, endpoint 307300187 + 387420489 z. -/
def route382 : Chain :=
  ⟨⟨7665184594, 9663676416⟩, 30, [], 30⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7665184594 9663676416 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 6654056 (mod 8388608): B = 7665472594 (mod 9663676416), clock 30, endpoint 921935198 + 1162261467 z. -/
def route383 : Chain :=
  ⟨⟨7665472594, 9663676416⟩, 30, [], 30⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7665472594 9663676416 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 6654437 (mod 8388608): B = 7665911506 (mod 9663676416), clock 30, endpoint 2765963963 + 3486784401 z. -/
def route384 : Chain :=
  ⟨⟨7665911506, 9663676416⟩, 30, [], 30⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7665911506 9663676416 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 6654439 (mod 8388608): B = 7665913810 (mod 9663676416), clock 30, endpoint 102443141 + 129140163 z. -/
def route385 : Chain :=
  ⟨⟨7665913810, 9663676416⟩, 30, [], 30⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7665913810 9663676416 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 6654816 (mod 8388608): B = 7666348114 (mod 9663676416), clock 30, endpoint 922040498 + 1162261467 z. -/
def route386 : Chain :=
  ⟨⟨7666348114, 9663676416⟩, 30, [], 30⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7666348114 9663676416 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 6655239 (mod 8388608): B = 7666835410 (mod 9663676416), clock 30, endpoint 922099106 + 1162261467 z. -/
def route387 : Chain :=
  ⟨⟨7666835410, 9663676416⟩, 30, [], 30⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7666835410 9663676416 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 6655326 (mod 8388608): B = 7666935634 (mod 9663676416), clock 30, endpoint 307370387 + 387420489 z. -/
def route388 : Chain :=
  ⟨⟨7666935634, 9663676416⟩, 30, [], 30⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7666935634 9663676416 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 6655500 (mod 8388608): B = 7667136082 (mod 9663676416), clock 30, endpoint 922135268 + 1162261467 z. -/
def route389 : Chain :=
  ⟨⟨7667136082, 9663676416⟩, 30, [], 30⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7667136082 9663676416 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 6655645 (mod 8388608): B = 7667303122 (mod 9663676416), clock 30, endpoint 307385120 + 387420489 z. -/
def route390 : Chain :=
  ⟨⟨7667303122, 9663676416⟩, 30, [], 30⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7667303122 9663676416 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 6656028 (mod 8388608): B = 7667744338 (mod 9663676416), clock 30, endpoint 102467603 + 129140163 z. -/
def route391 : Chain :=
  ⟨⟨7667744338, 9663676416⟩, 30, [], 30⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7667744338 9663676416 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 6656250 (mod 8388608): B = 7668000082 (mod 9663676416), clock 30, endpoint 922239182 + 1162261467 z. -/
def route392 : Chain :=
  ⟨⟨7668000082, 9663676416⟩, 30, [], 30⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7668000082 9663676416 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 6656934 (mod 8388608): B = 7668788050 (mod 9663676416), clock 30, endpoint 922333952 + 1162261467 z. -/
def route393 : Chain :=
  ⟨⟨7668788050, 9663676416⟩, 30, [], 30⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7668788050 9663676416 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 6656983 (mod 8388608): B = 7668844498 (mod 9663676416), clock 30, endpoint 307446914 + 387420489 z. -/
def route394 : Chain :=
  ⟨⟨7668844498, 9663676416⟩, 30, [], 30⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7668844498 9663676416 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 6657030 (mod 8388608): B = 7668898642 (mod 9663676416), clock 30, endpoint 102483029 + 129140163 z. -/
def route395 : Chain :=
  ⟨⟨7668898642, 9663676416⟩, 30, [], 30⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7668898642 9663676416 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 6657253 (mod 8388608): B = 7669155538 (mod 9663676416), clock 30, endpoint 922378151 + 1162261467 z. -/
def route396 : Chain :=
  ⟨⟨7669155538, 9663676416⟩, 30, [], 30⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7669155538 9663676416 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 6657960 (mod 8388608): B = 7669970002 (mod 9663676416), clock 30, endpoint 922476107 + 1162261467 z. -/
def route397 : Chain :=
  ⟨⟨7669970002, 9663676416⟩, 30, [], 30⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7669970002 9663676416 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 6658097 (mod 8388608): B = 7670127826 (mod 9663676416), clock 30, endpoint 8302455794 + 10460353203 z. -/
def route398 : Chain :=
  ⟨⟨7670127826, 9663676416⟩, 30, [], 30⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7670127826 9663676416 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 6658382 (mod 8388608): B = 7670456146 (mod 9663676416), clock 30, endpoint 2767603727 + 3486784401 z. -/
def route399 : Chain :=
  ⟨⟨7670456146, 9663676416⟩, 30, [], 30⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7670456146 9663676416 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 6659208 (mod 8388608): B = 7671407698 (mod 9663676416), clock 30, endpoint 2767947059 + 3486784401 z. -/
def route400 : Chain :=
  ⟨⟨7671407698, 9663676416⟩, 30, [], 30⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7671407698 9663676416 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 6659301 (mod 8388608): B = 7671514834 (mod 9663676416), clock 30, endpoint 307553969 + 387420489 z. -/
def route401 : Chain :=
  ⟨⟨7671514834, 9663676416⟩, 30, [], 30⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7671514834 9663676416 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 6659871 (mod 8388608): B = 7672171474 (mod 9663676416), clock 30, endpoint 307580294 + 387420489 z. -/
def route402 : Chain :=
  ⟨⟨7672171474, 9663676416⟩, 30, [], 30⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7672171474 9663676416 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 6659954 (mod 8388608): B = 7672267090 (mod 9663676416), clock 30, endpoint 922752380 + 1162261467 z. -/
def route403 : Chain :=
  ⟨⟨7672267090, 9663676416⟩, 30, [], 30⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7672267090 9663676416 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 6660441 (mod 8388608): B = 7672828114 (mod 9663676416), clock 30, endpoint 307606619 + 387420489 z. -/
def route404 : Chain :=
  ⟨⟨7672828114, 9663676416⟩, 30, [], 30⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7672828114 9663676416 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 6661013 (mod 8388608): B = 7673487058 (mod 9663676416), clock 30, endpoint 102544346 + 129140163 z. -/
def route405 : Chain :=
  ⟨⟨7673487058, 9663676416⟩, 30, [], 30⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7673487058 9663676416 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 6661125 (mod 8388608): B = 7673616082 (mod 9663676416), clock 30, endpoint 307638209 + 387420489 z. -/
def route406 : Chain :=
  ⟨⟨7673616082, 9663676416⟩, 30, [], 30⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7673616082 9663676416 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 6661187 (mod 8388608): B = 7673687506 (mod 9663676416), clock 30, endpoint 922923215 + 1162261467 z. -/
def route407 : Chain :=
  ⟨⟨7673687506, 9663676416⟩, 30, [], 30⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7673687506 9663676416 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 6661603 (mod 8388608): B = 7674166738 (mod 9663676416), clock 30, endpoint 34184477 + 43046721 z. -/
def route408 : Chain :=
  ⟨⟨7674166738, 9663676416⟩, 30, [], 30⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7674166738 9663676416 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 6661855 (mod 8388608): B = 7674457042 (mod 9663676416), clock 30, endpoint 307671923 + 387420489 z. -/
def route409 : Chain :=
  ⟨⟨7674457042, 9663676416⟩, 30, [], 30⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7674457042 9663676416 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 6661871 (mod 8388608): B = 7674475474 (mod 9663676416), clock 30, endpoint 923017985 + 1162261467 z. -/
def route410 : Chain :=
  ⟨⟨7674475474, 9663676416⟩, 30, [], 30⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7674475474 9663676416 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 6662034 (mod 8388608): B = 7674663250 (mod 9663676416), clock 30, endpoint 923040569 + 1162261467 z. -/
def route411 : Chain :=
  ⟨⟨7674663250, 9663676416⟩, 30, [], 30⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7674663250 9663676416 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 6662072 (mod 8388608): B = 7674707026 (mod 9663676416), clock 30, endpoint 923045834 + 1162261467 z. -/
def route412 : Chain :=
  ⟨⟨7674707026, 9663676416⟩, 30, [], 30⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7674707026 9663676416 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 6662182 (mod 8388608): B = 7674833746 (mod 9663676416), clock 30, endpoint 2769183227 + 3486784401 z. -/
def route413 : Chain :=
  ⟨⟨7674833746, 9663676416⟩, 30, [], 30⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7674833746 9663676416 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 6662186 (mod 8388608): B = 7674838354 (mod 9663676416), clock 30, endpoint 923061629 + 1162261467 z. -/
def route414 : Chain :=
  ⟨⟨7674838354, 9663676416⟩, 30, [], 30⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7674838354 9663676416 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 6662376 (mod 8388608): B = 7675057234 (mod 9663676416), clock 30, endpoint 923087954 + 1162261467 z. -/
def route415 : Chain :=
  ⟨⟨7675057234, 9663676416⟩, 30, [], 30⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7675057234 9663676416 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 6662379 (mod 8388608): B = 7675060690 (mod 9663676416), clock 30, endpoint 307696124 + 387420489 z. -/
def route416 : Chain :=
  ⟨⟨7675060690, 9663676416⟩, 30, [], 30⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7675060690 9663676416 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 6662387 (mod 8388608): B = 7675069906 (mod 9663676416), clock 30, endpoint 307696493 + 387420489 z. -/
def route417 : Chain :=
  ⟨⟨7675069906, 9663676416⟩, 30, [], 30⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7675069906 9663676416 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 6662505 (mod 8388608): B = 7675205842 (mod 9663676416), clock 30, endpoint 923105828 + 1162261467 z. -/
def route418 : Chain :=
  ⟨⟨7675205842, 9663676416⟩, 30, [], 30⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7675205842 9663676416 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 6662642 (mod 8388608): B = 7675363666 (mod 9663676416), clock 30, endpoint 923124809 + 1162261467 z. -/
def route419 : Chain :=
  ⟨⟨7675363666, 9663676416⟩, 30, [], 30⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7675363666 9663676416 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 6662827 (mod 8388608): B = 7675576786 (mod 9663676416), clock 30, endpoint 923150441 + 1162261467 z. -/
def route420 : Chain :=
  ⟨⟨7675576786, 9663676416⟩, 30, [], 30⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7675576786 9663676416 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 6663022 (mod 8388608): B = 7675801426 (mod 9663676416), clock 30, endpoint 923177459 + 1162261467 z. -/
def route421 : Chain :=
  ⟨⟨7675801426, 9663676416⟩, 30, [], 30⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7675801426 9663676416 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 6663063 (mod 8388608): B = 7675848658 (mod 9663676416), clock 30, endpoint 307727714 + 387420489 z. -/
def route422 : Chain :=
  ⟨⟨7675848658, 9663676416⟩, 30, [], 30⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7675848658 9663676416 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 6663407 (mod 8388608): B = 7676244946 (mod 9663676416), clock 30, endpoint 102581201 + 129140163 z. -/
def route423 : Chain :=
  ⟨⟨7676244946, 9663676416⟩, 30, [], 30⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7676244946 9663676416 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 6663474 (mod 8388608): B = 7676322130 (mod 9663676416), clock 30, endpoint 307746695 + 387420489 z. -/
def route424 : Chain :=
  ⟨⟨7676322130, 9663676416⟩, 30, [], 30⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7676322130 9663676416 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 6663511 (mod 8388608): B = 7676364754 (mod 9663676416), clock 30, endpoint 923245211 + 1162261467 z. -/
def route425 : Chain :=
  ⟨⟨7676364754, 9663676416⟩, 30, [], 30⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7676364754 9663676416 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 6663571 (mod 8388608): B = 7676433874 (mod 9663676416), clock 30, endpoint 307751177 + 387420489 z. -/
def route426 : Chain :=
  ⟨⟨7676433874, 9663676416⟩, 30, [], 30⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7676433874 9663676416 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 6663626 (mod 8388608): B = 7676497234 (mod 9663676416), clock 30, endpoint 307753715 + 387420489 z. -/
def route427 : Chain :=
  ⟨⟨7676497234, 9663676416⟩, 30, [], 30⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7676497234 9663676416 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 6663759 (mod 8388608): B = 7676650450 (mod 9663676416), clock 30, endpoint 923279573 + 1162261467 z. -/
def route428 : Chain :=
  ⟨⟨7676650450, 9663676416⟩, 30, [], 30⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7676650450 9663676416 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 6663831 (mod 8388608): B = 7676733394 (mod 9663676416), clock 30, endpoint 307763183 + 387420489 z. -/
def route429 : Chain :=
  ⟨⟨7676733394, 9663676416⟩, 30, [], 30⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7676733394 9663676416 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 6664021 (mod 8388608): B = 7676952274 (mod 9663676416), clock 30, endpoint 307771958 + 387420489 z. -/
def route430 : Chain :=
  ⟨⟨7676952274, 9663676416⟩, 30, [], 30⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7676952274 9663676416 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 6664190 (mod 8388608): B = 7677146962 (mod 9663676416), clock 30, endpoint 923339288 + 1162261467 z. -/
def route431 : Chain :=
  ⟨⟨7677146962, 9663676416⟩, 30, [], 30⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7677146962 9663676416 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 6664256 (mod 8388608): B = 7677222994 (mod 9663676416), clock 30, endpoint 923348432 + 1162261467 z. -/
def route432 : Chain :=
  ⟨⟨7677222994, 9663676416⟩, 30, [], 30⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7677222994 9663676416 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 6664392 (mod 8388608): B = 7677379666 (mod 9663676416), clock 30, endpoint 923367275 + 1162261467 z. -/
def route433 : Chain :=
  ⟨⟨7677379666, 9663676416⟩, 30, [], 30⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7677379666 9663676416 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 6664537 (mod 8388608): B = 7677546706 (mod 9663676416), clock 30, endpoint 923387366 + 1162261467 z. -/
def route434 : Chain :=
  ⟨⟨7677546706, 9663676416⟩, 30, [], 30⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7677546706 9663676416 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 6665123 (mod 8388608): B = 7678221778 (mod 9663676416), clock 30, endpoint 34202540 + 43046721 z. -/
def route435 : Chain :=
  ⟨⟨7678221778, 9663676416⟩, 30, [], 30⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7678221778 9663676416 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 6665272 (mod 8388608): B = 7678393426 (mod 9663676416), clock 30, endpoint 8311402811 + 10460353203 z. -/
def route436 : Chain :=
  ⟨⟨7678393426, 9663676416⟩, 30, [], 30⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7678393426 9663676416 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 6666083 (mod 8388608): B = 7679327698 (mod 9663676416), clock 30, endpoint 11402489 + 14348907 z. -/
def route437 : Chain :=
  ⟨⟨7679327698, 9663676416⟩, 30, [], 30⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7679327698 9663676416 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 6666151 (mod 8388608): B = 7679406034 (mod 9663676416), clock 30, endpoint 923610989 + 1162261467 z. -/
def route438 : Chain :=
  ⟨⟨7679406034, 9663676416⟩, 30, [], 30⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7679406034 9663676416 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 6666343 (mod 8388608): B = 7679627218 (mod 9663676416), clock 30, endpoint 923637593 + 1162261467 z. -/
def route439 : Chain :=
  ⟨⟨7679627218, 9663676416⟩, 30, [], 30⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7679627218 9663676416 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 6666678 (mod 8388608): B = 7680013138 (mod 9663676416), clock 30, endpoint 8313156056 + 10460353203 z. -/
def route440 : Chain :=
  ⟨⟨7680013138, 9663676416⟩, 30, [], 30⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7680013138 9663676416 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 6667511 (mod 8388608): B = 7680972754 (mod 9663676416), clock 30, endpoint 102644381 + 129140163 z. -/
def route441 : Chain :=
  ⟨⟨7680972754, 9663676416⟩, 30, [], 30⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7680972754 9663676416 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 6668210 (mod 8388608): B = 7681778002 (mod 9663676416), clock 30, endpoint 923896268 + 1162261467 z. -/
def route442 : Chain :=
  ⟨⟨7681778002, 9663676416⟩, 30, [], 30⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7681778002 9663676416 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 6668309 (mod 8388608): B = 7681892050 (mod 9663676416), clock 30, endpoint 102656666 + 129140163 z. -/
def route443 : Chain :=
  ⟨⟨7681892050, 9663676416⟩, 30, [], 30⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7681892050 9663676416 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 6668910 (mod 8388608): B = 7682584402 (mod 9663676416), clock 30, endpoint 923993255 + 1162261467 z. -/
def route444 : Chain :=
  ⟨⟨7682584402, 9663676416⟩, 30, [], 30⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7682584402 9663676416 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 6669110 (mod 8388608): B = 7682814802 (mod 9663676416), clock 30, endpoint 924020966 + 1162261467 z. -/
def route445 : Chain :=
  ⟨⟨7682814802, 9663676416⟩, 30, [], 30⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7682814802 9663676416 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 6669554 (mod 8388608): B = 7683326290 (mod 9663676416), clock 30, endpoint 308027495 + 387420489 z. -/
def route446 : Chain :=
  ⟨⟨7683326290, 9663676416⟩, 30, [], 30⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7683326290 9663676416 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 6669638 (mod 8388608): B = 7683423058 (mod 9663676416), clock 30, endpoint 308031374 + 387420489 z. -/
def route447 : Chain :=
  ⟨⟨7683423058, 9663676416⟩, 30, [], 30⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7683423058 9663676416 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 6670258 (mod 8388608): B = 7684137298 (mod 9663676416), clock 30, endpoint 8317620209 + 10460353203 z. -/
def route448 : Chain :=
  ⟨⟨7684137298, 9663676416⟩, 30, [], 30⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7684137298 9663676416 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 6670284 (mod 8388608): B = 7684167250 (mod 9663676416), clock 30, endpoint 308061209 + 387420489 z. -/
def route449 : Chain :=
  ⟨⟨7684167250, 9663676416⟩, 30, [], 30⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7684167250 9663676416 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 6670312 (mod 8388608): B = 7684199506 (mod 9663676416), clock 30, endpoint 308062502 + 387420489 z. -/
def route450 : Chain :=
  ⟨⟨7684199506, 9663676416⟩, 30, [], 30⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7684199506 9663676416 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 6670478 (mod 8388608): B = 7684390738 (mod 9663676416), clock 30, endpoint 924210506 + 1162261467 z. -/
def route451 : Chain :=
  ⟨⟨7684390738, 9663676416⟩, 30, [], 30⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7684390738 9663676416 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 6670613 (mod 8388608): B = 7684546258 (mod 9663676416), clock 30, endpoint 102692135 + 129140163 z. -/
def route452 : Chain :=
  ⟨⟨7684546258, 9663676416⟩, 30, [], 30⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7684546258 9663676416 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 6670765 (mod 8388608): B = 7684721362 (mod 9663676416), clock 30, endpoint 102694475 + 129140163 z. -/
def route453 : Chain :=
  ⟨⟨7684721362, 9663676416⟩, 30, [], 30⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7684721362 9663676416 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 6670995 (mod 8388608): B = 7684986322 (mod 9663676416), clock 30, endpoint 924282137 + 1162261467 z. -/
def route454 : Chain :=
  ⟨⟨7684986322, 9663676416⟩, 30, [], 30⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7684986322 9663676416 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 6671390 (mod 8388608): B = 7685441362 (mod 9663676416), clock 30, endpoint 924336866 + 1162261467 z. -/
def route455 : Chain :=
  ⟨⟨7685441362, 9663676416⟩, 30, [], 30⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7685441362 9663676416 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 6671496 (mod 8388608): B = 7685563474 (mod 9663676416), clock 30, endpoint 924351551 + 1162261467 z. -/
def route456 : Chain :=
  ⟨⟨7685563474, 9663676416⟩, 30, [], 30⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7685563474 9663676416 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 6671831 (mod 8388608): B = 7685949394 (mod 9663676416), clock 30, endpoint 924397967 + 1162261467 z. -/
def route457 : Chain :=
  ⟨⟨7685949394, 9663676416⟩, 30, [], 30⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7685949394 9663676416 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 6671890 (mod 8388608): B = 7686017362 (mod 9663676416), clock 30, endpoint 2773218422 + 3486784401 z. -/
def route458 : Chain :=
  ⟨⟨7686017362, 9663676416⟩, 30, [], 30⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7686017362 9663676416 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 6671982 (mod 8388608): B = 7686123346 (mod 9663676416), clock 30, endpoint 2773256663 + 3486784401 z. -/
def route459 : Chain :=
  ⟨⟨7686123346, 9663676416⟩, 30, [], 30⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7686123346 9663676416 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 6672184 (mod 8388608): B = 7686356050 (mod 9663676416), clock 30, endpoint 308148959 + 387420489 z. -/
def route460 : Chain :=
  ⟨⟨7686356050, 9663676416⟩, 30, [], 30⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7686356050 9663676416 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 6672833 (mod 8388608): B = 7687103698 (mod 9663676416), clock 30, endpoint 2773610387 + 3486784401 z. -/
def route461 : Chain :=
  ⟨⟨7687103698, 9663676416⟩, 30, [], 30⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7687103698 9663676416 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 6673190 (mod 8388608): B = 7687514962 (mod 9663676416), clock 30, endpoint 102731807 + 129140163 z. -/
def route462 : Chain :=
  ⟨⟨7687514962, 9663676416⟩, 30, [], 30⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7687514962 9663676416 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 6673646 (mod 8388608): B = 7688040274 (mod 9663676416), clock 30, endpoint 102738827 + 129140163 z. -/
def route463 : Chain :=
  ⟨⟨7688040274, 9663676416⟩, 30, [], 30⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7688040274 9663676416 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 6674670 (mod 8388608): B = 7689219922 (mod 9663676416), clock 30, endpoint 2774373950 + 3486784401 z. -/
def route464 : Chain :=
  ⟨⟨7689219922, 9663676416⟩, 30, [], 30⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7689219922 9663676416 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 6675060 (mod 8388608): B = 7689669202 (mod 9663676416), clock 30, endpoint 2774536055 + 3486784401 z. -/
def route465 : Chain :=
  ⟨⟨7689669202, 9663676416⟩, 30, [], 30⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7689669202 9663676416 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 6675572 (mod 8388608): B = 7690259026 (mod 9663676416), clock 30, endpoint 2774748872 + 3486784401 z. -/
def route466 : Chain :=
  ⟨⟨7690259026, 9663676416⟩, 30, [], 30⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7690259026 9663676416 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 6676075 (mod 8388608): B = 7690838482 (mod 9663676416), clock 30, endpoint 102776222 + 129140163 z. -/
def route467 : Chain :=
  ⟨⟨7690838482, 9663676416⟩, 30, [], 30⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7690838482 9663676416 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 6676273 (mod 8388608): B = 7691066578 (mod 9663676416), clock 30, endpoint 308337806 + 387420489 z. -/
def route468 : Chain :=
  ⟨⟨7691066578, 9663676416⟩, 30, [], 30⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7691066578 9663676416 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 6676778 (mod 8388608): B = 7691648338 (mod 9663676416), clock 30, endpoint 2775250154 + 3486784401 z. -/
def route469 : Chain :=
  ⟨⟨7691648338, 9663676416⟩, 30, [], 30⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7691648338 9663676416 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 6677235 (mod 8388608): B = 7692174802 (mod 9663676416), clock 30, endpoint 925146704 + 1162261467 z. -/
def route470 : Chain :=
  ⟨⟨7692174802, 9663676416⟩, 30, [], 30⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7692174802 9663676416 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 6677294 (mod 8388608): B = 7692242770 (mod 9663676416), clock 30, endpoint 2775464633 + 3486784401 z. -/
def route471 : Chain :=
  ⟨⟨7692242770, 9663676416⟩, 30, [], 30⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7692242770 9663676416 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 6677714 (mod 8388608): B = 7692726610 (mod 9663676416), clock 30, endpoint 925213070 + 1162261467 z. -/
def route472 : Chain :=
  ⟨⟨7692726610, 9663676416⟩, 30, [], 30⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7692726610 9663676416 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 6677767 (mod 8388608): B = 7692787666 (mod 9663676416), clock 30, endpoint 925220414 + 1162261467 z. -/
def route473 : Chain :=
  ⟨⟨7692787666, 9663676416⟩, 30, [], 30⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7692787666 9663676416 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 6678035 (mod 8388608): B = 7693096402 (mod 9663676416), clock 30, endpoint 308419184 + 387420489 z. -/
def route474 : Chain :=
  ⟨⟨7693096402, 9663676416⟩, 30, [], 30⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7693096402 9663676416 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 6678067 (mod 8388608): B = 7693133266 (mod 9663676416), clock 30, endpoint 308420660 + 387420489 z. -/
def route475 : Chain :=
  ⟨⟨7693133266, 9663676416⟩, 30, [], 30⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7693133266 9663676416 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 6678132 (mod 8388608): B = 7693208146 (mod 9663676416), clock 30, endpoint 925270985 + 1162261467 z. -/
def route476 : Chain :=
  ⟨⟨7693208146, 9663676416⟩, 30, [], 30⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7693208146 9663676416 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 6678360 (mod 8388608): B = 7693470802 (mod 9663676416), clock 30, endpoint 925302575 + 1162261467 z. -/
def route477 : Chain :=
  ⟨⟨7693470802, 9663676416⟩, 30, [], 30⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7693470802 9663676416 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 6678395 (mod 8388608): B = 7693511122 (mod 9663676416), clock 30, endpoint 11423549 + 14348907 z. -/
def route478 : Chain :=
  ⟨⟨7693511122, 9663676416⟩, 30, [], 30⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7693511122 9663676416 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 6678474 (mod 8388608): B = 7693602130 (mod 9663676416), clock 30, endpoint 925318370 + 1162261467 z. -/
def route479 : Chain :=
  ⟨⟨7693602130, 9663676416⟩, 30, [], 30⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7693602130 9663676416 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 6678485 (mod 8388608): B = 7693614802 (mod 9663676416), clock 30, endpoint 308439965 + 387420489 z. -/
def route480 : Chain :=
  ⟨⟨7693614802, 9663676416⟩, 30, [], 30⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7693614802 9663676416 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 6678535 (mod 8388608): B = 7693672402 (mod 9663676416), clock 30, endpoint 8327941391 + 10460353203 z. -/
def route481 : Chain :=
  ⟨⟨7693672402, 9663676416⟩, 30, [], 30⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7693672402 9663676416 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 6678895 (mod 8388608): B = 7694087122 (mod 9663676416), clock 30, endpoint 308458901 + 387420489 z. -/
def route482 : Chain :=
  ⟨⟨7694087122, 9663676416⟩, 30, [], 30⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7694087122 9663676416 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 6678968 (mod 8388608): B = 7694171218 (mod 9663676416), clock 30, endpoint 925386815 + 1162261467 z. -/
def route483 : Chain :=
  ⟨⟨7694171218, 9663676416⟩, 30, [], 30⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7694171218 9663676416 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 6679061 (mod 8388608): B = 7694278354 (mod 9663676416), clock 30, endpoint 308466569 + 387420489 z. -/
def route484 : Chain :=
  ⟨⟨7694278354, 9663676416⟩, 30, [], 30⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7694278354 9663676416 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 6679086 (mod 8388608): B = 7694307154 (mod 9663676416), clock 30, endpoint 2776209491 + 3486784401 z. -/
def route485 : Chain :=
  ⟨⟨7694307154, 9663676416⟩, 30, [], 30⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7694307154 9663676416 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 6679268 (mod 8388608): B = 7694516818 (mod 9663676416), clock 30, endpoint 308476127 + 387420489 z. -/
def route486 : Chain :=
  ⟨⟨7694516818, 9663676416⟩, 30, [], 30⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7694516818 9663676416 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 6679352 (mod 8388608): B = 7694613586 (mod 9663676416), clock 30, endpoint 2776320056 + 3486784401 z. -/
def route487 : Chain :=
  ⟨⟨7694613586, 9663676416⟩, 30, [], 30⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7694613586 9663676416 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 6679353 (mod 8388608): B = 7694614738 (mod 9663676416), clock 30, endpoint 102826685 + 129140163 z. -/
def route488 : Chain :=
  ⟨⟨7694614738, 9663676416⟩, 30, [], 30⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7694614738 9663676416 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 6680369 (mod 8388608): B = 7695785170 (mod 9663676416), clock 30, endpoint 925580927 + 1162261467 z. -/
def route489 : Chain :=
  ⟨⟨7695785170, 9663676416⟩, 30, [], 30⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7695785170 9663676416 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 6681063 (mod 8388608): B = 7696584658 (mod 9663676416), clock 30, endpoint 102853010 + 129140163 z. -/
def route490 : Chain :=
  ⟨⟨7696584658, 9663676416⟩, 30, [], 30⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7696584658 9663676416 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 6681598 (mod 8388608): B = 7697200978 (mod 9663676416), clock 30, endpoint 8331760865 + 10460353203 z. -/
def route491 : Chain :=
  ⟨⟨7697200978, 9663676416⟩, 30, [], 30⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7697200978 9663676416 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 6681719 (mod 8388608): B = 7697340370 (mod 9663676416), clock 30, endpoint 925767974 + 1162261467 z. -/
def route492 : Chain :=
  ⟨⟨7697340370, 9663676416⟩, 30, [], 30⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7697340370 9663676416 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 6681907 (mod 8388608): B = 7697556946 (mod 9663676416), clock 30, endpoint 925794020 + 1162261467 z. -/
def route493 : Chain :=
  ⟨⟨7697556946, 9663676416⟩, 30, [], 30⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7697556946 9663676416 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 6682536 (mod 8388608): B = 7698281554 (mod 9663676416), clock 30, endpoint 308627057 + 387420489 z. -/
def route494 : Chain :=
  ⟨⟨7698281554, 9663676416⟩, 30, [], 30⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7698281554 9663676416 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 6682645 (mod 8388608): B = 7698407122 (mod 9663676416), clock 30, endpoint 102877364 + 129140163 z. -/
def route495 : Chain :=
  ⟨⟨7698407122, 9663676416⟩, 30, [], 30⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7698407122 9663676416 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 6682695 (mod 8388608): B = 7698464722 (mod 9663676416), clock 30, endpoint 308634401 + 387420489 z. -/
def route496 : Chain :=
  ⟨⟨7698464722, 9663676416⟩, 30, [], 30⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7698464722 9663676416 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 6682759 (mod 8388608): B = 7698538450 (mod 9663676416), clock 30, endpoint 102879119 + 129140163 z. -/
def route497 : Chain :=
  ⟨⟨7698538450, 9663676416⟩, 30, [], 30⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7698538450 9663676416 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 6683367 (mod 8388608): B = 7699238866 (mod 9663676416), clock 30, endpoint 102888479 + 129140163 z. -/
def route498 : Chain :=
  ⟨⟨7699238866, 9663676416⟩, 30, [], 30⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7699238866 9663676416 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 6683479 (mod 8388608): B = 7699367890 (mod 9663676416), clock 30, endpoint 2778035474 + 3486784401 z. -/
def route499 : Chain :=
  ⟨⟨7699367890, 9663676416⟩, 30, [], 30⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7699367890 9663676416 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 6683557 (mod 8388608): B = 7699457746 (mod 9663676416), clock 30, endpoint 102891404 + 129140163 z. -/
def route500 : Chain :=
  ⟨⟨7699457746, 9663676416⟩, 30, [], 30⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7699457746 9663676416 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 6683714 (mod 8388608): B = 7699638610 (mod 9663676416), clock 30, endpoint 308681462 + 387420489 z. -/
def route501 : Chain :=
  ⟨⟨7699638610, 9663676416⟩, 30, [], 30⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7699638610 9663676416 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 6684027 (mod 8388608): B = 7699999186 (mod 9663676416), clock 30, endpoint 102898640 + 129140163 z. -/
def route502 : Chain :=
  ⟨⟨7699999186, 9663676416⟩, 30, [], 30⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7699999186 9663676416 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 6684600 (mod 8388608): B = 7700659282 (mod 9663676416), clock 30, endpoint 926167142 + 1162261467 z. -/
def route503 : Chain :=
  ⟨⟨7700659282, 9663676416⟩, 30, [], 30⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7700659282 9663676416 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 6684786 (mod 8388608): B = 7700873554 (mod 9663676416), clock 30, endpoint 308730971 + 387420489 z. -/
def route504 : Chain :=
  ⟨⟨7700873554, 9663676416⟩, 30, [], 30⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7700873554 9663676416 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 6684824 (mod 8388608): B = 7700917330 (mod 9663676416), clock 30, endpoint 308732726 + 387420489 z. -/
def route505 : Chain :=
  ⟨⟨7700917330, 9663676416⟩, 30, [], 30⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7700917330 9663676416 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 6685167 (mod 8388608): B = 7701312466 (mod 9663676416), clock 30, endpoint 102916190 + 129140163 z. -/
def route506 : Chain :=
  ⟨⟨7701312466, 9663676416⟩, 30, [], 30⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7701312466 9663676416 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 6685398 (mod 8388608): B = 7701578578 (mod 9663676416), clock 30, endpoint 926277707 + 1162261467 z. -/
def route507 : Chain :=
  ⟨⟨7701578578, 9663676416⟩, 30, [], 30⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7701578578 9663676416 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 6685652 (mod 8388608): B = 7701871186 (mod 9663676416), clock 30, endpoint 308770967 + 387420489 z. -/
def route508 : Chain :=
  ⟨⟨7701871186, 9663676416⟩, 30, [], 30⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7701871186 9663676416 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 6685875 (mod 8388608): B = 7702128082 (mod 9663676416), clock 30, endpoint 2779031387 + 3486784401 z. -/
def route509 : Chain :=
  ⟨⟨7702128082, 9663676416⟩, 30, [], 30⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7702128082 9663676416 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 6685936 (mod 8388608): B = 7702198354 (mod 9663676416), clock 30, endpoint 34309343 + 43046721 z. -/
def route510 : Chain :=
  ⟨⟨7702198354, 9663676416⟩, 30, [], 30⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7702198354 9663676416 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 6685943 (mod 8388608): B = 7702206418 (mod 9663676416), clock 30, endpoint 34309379 + 43046721 z. -/
def route511 : Chain :=
  ⟨⟨7702206418, 9663676416⟩, 30, [], 30⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7702206418 9663676416 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 6685956 (mod 8388608): B = 7702221394 (mod 9663676416), clock 30, endpoint 308785007 + 387420489 z. -/
def route512 : Chain :=
  ⟨⟨7702221394, 9663676416⟩, 30, [], 30⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7702221394 9663676416 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 6686040 (mod 8388608): B = 7702318162 (mod 9663676416), clock 30, endpoint 308788886 + 387420489 z. -/
def route513 : Chain :=
  ⟨⟨7702318162, 9663676416⟩, 30, [], 30⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7702318162 9663676416 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 6686051 (mod 8388608): B = 7702330834 (mod 9663676416), clock 30, endpoint 926368184 + 1162261467 z. -/
def route514 : Chain :=
  ⟨⟨7702330834, 9663676416⟩, 30, [], 30⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7702330834 9663676416 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 6686079 (mod 8388608): B = 7702363090 (mod 9663676416), clock 30, endpoint 102930230 + 129140163 z. -/
def route515 : Chain :=
  ⟨⟨7702363090, 9663676416⟩, 30, [], 30⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7702363090 9663676416 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 6686090 (mod 8388608): B = 7702375762 (mod 9663676416), clock 30, endpoint 8337362258 + 10460353203 z. -/
def route516 : Chain :=
  ⟨⟨7702375762, 9663676416⟩, 30, [], 30⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7702375762 9663676416 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 6686115 (mod 8388608): B = 7702404562 (mod 9663676416), clock 30, endpoint 308792351 + 387420489 z. -/
def route517 : Chain :=
  ⟨⟨7702404562, 9663676416⟩, 30, [], 30⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7702404562 9663676416 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 6686741 (mod 8388608): B = 7703125714 (mod 9663676416), clock 30, endpoint 34313474 + 43046721 z. -/
def route518 : Chain :=
  ⟨⟨7703125714, 9663676416⟩, 30, [], 30⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7703125714 9663676416 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 6686799 (mod 8388608): B = 7703192530 (mod 9663676416), clock 30, endpoint 308823941 + 387420489 z. -/
def route519 : Chain :=
  ⟨⟨7703192530, 9663676416⟩, 30, [], 30⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7703192530 9663676416 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 6687045 (mod 8388608): B = 7703475922 (mod 9663676416), clock 30, endpoint 11438345 + 14348907 z. -/
def route520 : Chain :=
  ⟨⟨7703475922, 9663676416⟩, 30, [], 30⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7703475922 9663676416 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 6687077 (mod 8388608): B = 7703512786 (mod 9663676416), clock 30, endpoint 926510339 + 1162261467 z. -/
def route521 : Chain :=
  ⟨⟨7703512786, 9663676416⟩, 30, [], 30⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7703512786 9663676416 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 6687920 (mod 8388608): B = 7704483922 (mod 9663676416), clock 30, endpoint 102958571 + 129140163 z. -/
def route522 : Chain :=
  ⟨⟨7704483922, 9663676416⟩, 30, [], 30⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7704483922 9663676416 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 6688383 (mod 8388608): B = 7705017298 (mod 9663676416), clock 30, endpoint 102965699 + 129140163 z. -/
def route523 : Chain :=
  ⟨⟨7705017298, 9663676416⟩, 30, [], 30⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7705017298 9663676416 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 6689135 (mod 8388608): B = 7705883602 (mod 9663676416), clock 30, endpoint 926795477 + 1162261467 z. -/
def route524 : Chain :=
  ⟨⟨7705883602, 9663676416⟩, 30, [], 30⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7705883602 9663676416 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 6689206 (mod 8388608): B = 7705965394 (mod 9663676416), clock 30, endpoint 926805314 + 1162261467 z. -/
def route525 : Chain :=
  ⟨⟨7705965394, 9663676416⟩, 30, [], 30⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7705965394 9663676416 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 6689295 (mod 8388608): B = 7706067922 (mod 9663676416), clock 30, endpoint 102979739 + 129140163 z. -/
def route526 : Chain :=
  ⟨⟨7706067922, 9663676416⟩, 30, [], 30⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7706067922 9663676416 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 6689350 (mod 8388608): B = 7706131282 (mod 9663676416), clock 30, endpoint 926825267 + 1162261467 z. -/
def route527 : Chain :=
  ⟨⟨7706131282, 9663676416⟩, 30, [], 30⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7706131282 9663676416 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 6689477 (mod 8388608): B = 7706277586 (mod 9663676416), clock 30, endpoint 34327514 + 43046721 z. -/
def route528 : Chain :=
  ⟨⟨7706277586, 9663676416⟩, 30, [], 30⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7706277586 9663676416 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 6689711 (mod 8388608): B = 7706547154 (mod 9663676416), clock 30, endpoint 308958428 + 387420489 z. -/
def route529 : Chain :=
  ⟨⟨7706547154, 9663676416⟩, 30, [], 30⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7706547154 9663676416 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 6689799 (mod 8388608): B = 7706648530 (mod 9663676416), clock 30, endpoint 8341987277 + 10460353203 z. -/
def route530 : Chain :=
  ⟨⟨7706648530, 9663676416⟩, 30, [], 30⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7706648530 9663676416 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 6690122 (mod 8388608): B = 7707020626 (mod 9663676416), clock 30, endpoint 2780796683 + 3486784401 z. -/
def route531 : Chain :=
  ⟨⟨7707020626, 9663676416⟩, 30, [], 30⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7707020626 9663676416 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 6690616 (mod 8388608): B = 7707589714 (mod 9663676416), clock 30, endpoint 2781002018 + 3486784401 z. -/
def route532 : Chain :=
  ⟨⟨7707589714, 9663676416⟩, 30, [], 30⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7707589714 9663676416 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 6690872 (mod 8388608): B = 7707884626 (mod 9663676416), clock 30, endpoint 2781108425 + 3486784401 z. -/
def route533 : Chain :=
  ⟨⟨7707884626, 9663676416⟩, 30, [], 30⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7707884626 9663676416 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 6690958 (mod 8388608): B = 7707983698 (mod 9663676416), clock 30, endpoint 2781144173 + 3486784401 z. -/
def route534 : Chain :=
  ⟨⟨7707983698, 9663676416⟩, 30, [], 30⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7707983698 9663676416 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 6691124 (mod 8388608): B = 7708174930 (mod 9663676416), clock 30, endpoint 309023687 + 387420489 z. -/
def route535 : Chain :=
  ⟨⟨7708174930, 9663676416⟩, 30, [], 30⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7708174930 9663676416 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 6691176 (mod 8388608): B = 7708234834 (mod 9663676416), clock 30, endpoint 2781234785 + 3486784401 z. -/
def route536 : Chain :=
  ⟨⟨7708234834, 9663676416⟩, 30, [], 30⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7708234834 9663676416 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 6691294 (mod 8388608): B = 7708370770 (mod 9663676416), clock 30, endpoint 34336838 + 43046721 z. -/
def route537 : Chain :=
  ⟨⟨7708370770, 9663676416⟩, 30, [], 30⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7708370770 9663676416 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 6691338 (mod 8388608): B = 7708421458 (mod 9663676416), clock 30, endpoint 2781302123 + 3486784401 z. -/
def route538 : Chain :=
  ⟨⟨7708421458, 9663676416⟩, 30, [], 30⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7708421458 9663676416 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 6691796 (mod 8388608): B = 7708949074 (mod 9663676416), clock 30, endpoint 103018241 + 129140163 z. -/
def route539 : Chain :=
  ⟨⟨7708949074, 9663676416⟩, 30, [], 30⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7708949074 9663676416 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 6692915 (mod 8388608): B = 7710238162 (mod 9663676416), clock 30, endpoint 927319205 + 1162261467 z. -/
def route540 : Chain :=
  ⟨⟨7710238162, 9663676416⟩, 30, [], 30⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7710238162 9663676416 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 6693240 (mod 8388608): B = 7710612562 (mod 9663676416), clock 30, endpoint 103040471 + 129140163 z. -/
def route541 : Chain :=
  ⟨⟨7710612562, 9663676416⟩, 30, [], 30⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7710612562 9663676416 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 6693777 (mod 8388608): B = 7711231186 (mod 9663676416), clock 30, endpoint 309146213 + 387420489 z. -/
def route542 : Chain :=
  ⟨⟨7711231186, 9663676416⟩, 30, [], 30⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7711231186 9663676416 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 6693937 (mod 8388608): B = 7711415506 (mod 9663676416), clock 30, endpoint 309153602 + 387420489 z. -/
def route543 : Chain :=
  ⟨⟨7711415506, 9663676416⟩, 30, [], 30⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7711415506 9663676416 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 6694292 (mod 8388608): B = 7711824466 (mod 9663676416), clock 30, endpoint 2782529972 + 3486784401 z. -/
def route544 : Chain :=
  ⟨⟨7711824466, 9663676416⟩, 30, [], 30⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7711824466 9663676416 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 6694613 (mod 8388608): B = 7712194258 (mod 9663676416), clock 30, endpoint 309184823 + 387420489 z. -/
def route545 : Chain :=
  ⟨⟨7712194258, 9663676416⟩, 30, [], 30⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7712194258 9663676416 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 6694648 (mod 8388608): B = 7712234578 (mod 9663676416), clock 30, endpoint 927559316 + 1162261467 z. -/
def route546 : Chain :=
  ⟨⟨7712234578, 9663676416⟩, 30, [], 30⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7712234578 9663676416 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 6694727 (mod 8388608): B = 7712325586 (mod 9663676416), clock 30, endpoint 309190088 + 387420489 z. -/
def route547 : Chain :=
  ⟨⟨7712325586, 9663676416⟩, 30, [], 30⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7712325586 9663676416 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 6694967 (mod 8388608): B = 7712602066 (mod 9663676416), clock 30, endpoint 927603515 + 1162261467 z. -/
def route548 : Chain :=
  ⟨⟨7712602066, 9663676416⟩, 30, [], 30⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7712602066 9663676416 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 6695028 (mod 8388608): B = 7712672338 (mod 9663676416), clock 30, endpoint 927611966 + 1162261467 z. -/
def route549 : Chain :=
  ⟨⟨7712672338, 9663676416⟩, 30, [], 30⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7712672338 9663676416 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 6695070 (mod 8388608): B = 7712720722 (mod 9663676416), clock 30, endpoint 2782853354 + 3486784401 z. -/
def route550 : Chain :=
  ⟨⟨7712720722, 9663676416⟩, 30, [], 30⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7712720722 9663676416 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 6695153 (mod 8388608): B = 7712816338 (mod 9663676416), clock 30, endpoint 309209762 + 387420489 z. -/
def route551 : Chain :=
  ⟨⟨7712816338, 9663676416⟩, 30, [], 30⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7712816338 9663676416 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 6695191 (mod 8388608): B = 7712860114 (mod 9663676416), clock 30, endpoint 309211517 + 387420489 z. -/
def route552 : Chain :=
  ⟨⟨7712860114, 9663676416⟩, 30, [], 30⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7712860114 9663676416 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 6695480 (mod 8388608): B = 7713193042 (mod 9663676416), clock 30, endpoint 309224864 + 387420489 z. -/
def route553 : Chain :=
  ⟨⟨7713193042, 9663676416⟩, 30, [], 30⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7713193042 9663676416 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 6695875 (mod 8388608): B = 7713648082 (mod 9663676416), clock 30, endpoint 309243107 + 387420489 z. -/
def route554 : Chain :=
  ⟨⟨7713648082, 9663676416⟩, 30, [], 30⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7713648082 9663676416 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 6695919 (mod 8388608): B = 7713698770 (mod 9663676416), clock 30, endpoint 309245141 + 387420489 z. -/
def route555 : Chain :=
  ⟨⟨7713698770, 9663676416⟩, 30, [], 30⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7713698770 9663676416 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 6695974 (mod 8388608): B = 7713762130 (mod 9663676416), clock 30, endpoint 309247679 + 387420489 z. -/
def route556 : Chain :=
  ⟨⟨7713762130, 9663676416⟩, 30, [], 30⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7713762130 9663676416 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 6696072 (mod 8388608): B = 7713875026 (mod 9663676416), clock 30, endpoint 927756614 + 1162261467 z. -/
def route557 : Chain :=
  ⟨⟨7713875026, 9663676416⟩, 30, [], 30⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7713875026 9663676416 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 6696211 (mod 8388608): B = 7714035154 (mod 9663676416), clock 30, endpoint 103086209 + 129140163 z. -/
def route558 : Chain :=
  ⟨⟨7714035154, 9663676416⟩, 30, [], 30⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7714035154 9663676416 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 6697095 (mod 8388608): B = 7715053522 (mod 9663676416), clock 30, endpoint 927898355 + 1162261467 z. -/
def route559 : Chain :=
  ⟨⟨7715053522, 9663676416⟩, 30, [], 30⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7715053522 9663676416 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 6697323 (mod 8388608): B = 7715316178 (mod 9663676416), clock 30, endpoint 927929945 + 1162261467 z. -/
def route560 : Chain :=
  ⟨⟨7715316178, 9663676416⟩, 30, [], 30⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7715316178 9663676416 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 6697907 (mod 8388608): B = 7715988946 (mod 9663676416), clock 30, endpoint 103112318 + 129140163 z. -/
def route561 : Chain :=
  ⟨⟨7715988946, 9663676416⟩, 30, [], 30⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7715988946 9663676416 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 6697945 (mod 8388608): B = 7716032722 (mod 9663676416), clock 30, endpoint 103112903 + 129140163 z. -/
def route562 : Chain :=
  ⟨⟨7716032722, 9663676416⟩, 30, [], 30⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7716032722 9663676416 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 6698653 (mod 8388608): B = 7716848338 (mod 9663676416), clock 30, endpoint 928114220 + 1162261467 z. -/
def route563 : Chain :=
  ⟨⟨7716848338, 9663676416⟩, 30, [], 30⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7716848338 9663676416 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 6698931 (mod 8388608): B = 7717168594 (mod 9663676416), clock 30, endpoint 2784458207 + 3486784401 z. -/
def route564 : Chain :=
  ⟨⟨7717168594, 9663676416⟩, 30, [], 30⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7717168594 9663676416 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 6699199 (mod 8388608): B = 7717477330 (mod 9663676416), clock 30, endpoint 103132208 + 129140163 z. -/
def route565 : Chain :=
  ⟨⟨7717477330, 9663676416⟩, 30, [], 30⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7717477330 9663676416 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 6699859 (mod 8388608): B = 7718237650 (mod 9663676416), clock 30, endpoint 103142369 + 129140163 z. -/
def route566 : Chain :=
  ⟨⟨7718237650, 9663676416⟩, 30, [], 30⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7718237650 9663676416 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 6699883 (mod 8388608): B = 7718265298 (mod 9663676416), clock 30, endpoint 103142738 + 129140163 z. -/
def route567 : Chain :=
  ⟨⟨7718265298, 9663676416⟩, 30, [], 30⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7718265298 9663676416 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 6699944 (mod 8388608): B = 7718335570 (mod 9663676416), clock 30, endpoint 34381226 + 43046721 z. -/
def route568 : Chain :=
  ⟨⟨7718335570, 9663676416⟩, 30, [], 30⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7718335570 9663676416 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 6700111 (mod 8388608): B = 7718527954 (mod 9663676416), clock 30, endpoint 103146248 + 129140163 z. -/
def route569 : Chain :=
  ⟨⟨7718527954, 9663676416⟩, 30, [], 30⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7718527954 9663676416 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 6700276 (mod 8388608): B = 7718718034 (mod 9663676416), clock 30, endpoint 309446363 + 387420489 z. -/
def route570 : Chain :=
  ⟨⟨7718718034, 9663676416⟩, 30, [], 30⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7718718034 9663676416 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 6700453 (mod 8388608): B = 7718921938 (mod 9663676416), clock 30, endpoint 103151513 + 129140163 z. -/
def route571 : Chain :=
  ⟨⟨7718921938, 9663676416⟩, 30, [], 30⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7718921938 9663676416 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 6700498 (mod 8388608): B = 7718973778 (mod 9663676416), clock 30, endpoint 928369847 + 1162261467 z. -/
def route572 : Chain :=
  ⟨⟨7718973778, 9663676416⟩, 30, [], 30⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7718973778 9663676416 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 6700812 (mod 8388608): B = 7719335506 (mod 9663676416), clock 30, endpoint 928413353 + 1162261467 z. -/
def route573 : Chain :=
  ⟨⟨7719335506, 9663676416⟩, 30, [], 30⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7719335506 9663676416 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 6701205 (mod 8388608): B = 7719788242 (mod 9663676416), clock 30, endpoint 34387697 + 43046721 z. -/
def route574 : Chain :=
  ⟨⟨7719788242, 9663676416⟩, 30, [], 30⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7719788242 9663676416 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 6701528 (mod 8388608): B = 7720160338 (mod 9663676416), clock 30, endpoint 2785537667 + 3486784401 z. -/
def route575 : Chain :=
  ⟨⟨7720160338, 9663676416⟩, 30, [], 30⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7720160338 9663676416 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 6701606 (mod 8388608): B = 7720250194 (mod 9663676416), clock 30, endpoint 309507788 + 387420489 z. -/
def route576 : Chain :=
  ⟨⟨7720250194, 9663676416⟩, 30, [], 30⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7720250194 9663676416 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 6701838 (mod 8388608): B = 7720517458 (mod 9663676416), clock 30, endpoint 928555508 + 1162261467 z. -/
def route577 : Chain :=
  ⟨⟨7720517458, 9663676416⟩, 30, [], 30⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7720517458 9663676416 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 6702484 (mod 8388608): B = 7721261650 (mod 9663676416), clock 30, endpoint 2785935035 + 3486784401 z. -/
def route578 : Chain :=
  ⟨⟨7721261650, 9663676416⟩, 30, [], 30⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7721261650 9663676416 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 6702594 (mod 8388608): B = 7721388370 (mod 9663676416), clock 30, endpoint 309553418 + 387420489 z. -/
def route579 : Chain :=
  ⟨⟨7721388370, 9663676416⟩, 30, [], 30⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7721388370 9663676416 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 6702847 (mod 8388608): B = 7721679826 (mod 9663676416), clock 30, endpoint 103188368 + 129140163 z. -/
def route580 : Chain :=
  ⟨⟨7721679826, 9663676416⟩, 30, [], 30⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7721679826 9663676416 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 6702936 (mod 8388608): B = 7721782354 (mod 9663676416), clock 30, endpoint 309569213 + 387420489 z. -/
def route581 : Chain :=
  ⟨⟨7721782354, 9663676416⟩, 30, [], 30⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7721782354 9663676416 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 6703599 (mod 8388608): B = 7722546130 (mod 9663676416), clock 30, endpoint 34399982 + 43046721 z. -/
def route582 : Chain :=
  ⟨⟨7722546130, 9663676416⟩, 30, [], 30⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7722546130 9663676416 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 6703999 (mod 8388608): B = 7723006930 (mod 9663676416), clock 30, endpoint 309618308 + 387420489 z. -/
def route583 : Chain :=
  ⟨⟨7723006930, 9663676416⟩, 30, [], 30⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7723006930 9663676416 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 6704359 (mod 8388608): B = 7723421650 (mod 9663676416), clock 30, endpoint 928904798 + 1162261467 z. -/
def route584 : Chain :=
  ⟨⟨7723421650, 9663676416⟩, 30, [], 30⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7723421650 9663676416 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 6704405 (mod 8388608): B = 7723474642 (mod 9663676416), clock 30, endpoint 103212353 + 129140163 z. -/
def route585 : Chain :=
  ⟨⟨7723474642, 9663676416⟩, 30, [], 30⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7723474642 9663676416 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 6704745 (mod 8388608): B = 7723866322 (mod 9663676416), clock 30, endpoint 309652760 + 387420489 z. -/
def route586 : Chain :=
  ⟨⟨7723866322, 9663676416⟩, 30, [], 30⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7723866322 9663676416 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 6705354 (mod 8388608): B = 7724567890 (mod 9663676416), clock 30, endpoint 929042657 + 1162261467 z. -/
def route587 : Chain :=
  ⟨⟨7724567890, 9663676416⟩, 30, [], 30⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7724567890 9663676416 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 6706215 (mod 8388608): B = 7725559762 (mod 9663676416), clock 30, endpoint 2787485852 + 3486784401 z. -/
def route588 : Chain :=
  ⟨⟨7725559762, 9663676416⟩, 30, [], 30⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7725559762 9663676416 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 6706374 (mod 8388608): B = 7725742930 (mod 9663676416), clock 30, endpoint 103242665 + 129140163 z. -/
def route589 : Chain :=
  ⟨⟨7725742930, 9663676416⟩, 30, [], 30⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7725742930 9663676416 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 6706538 (mod 8388608): B = 7725931858 (mod 9663676416), clock 30, endpoint 929206703 + 1162261467 z. -/
def route590 : Chain :=
  ⟨⟨7725931858, 9663676416⟩, 30, [], 30⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7725931858 9663676416 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 6706777 (mod 8388608): B = 7726207186 (mod 9663676416), clock 30, endpoint 34416290 + 43046721 z. -/
def route591 : Chain :=
  ⟨⟨7726207186, 9663676416⟩, 30, [], 30⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7726207186 9663676416 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 6706830 (mod 8388608): B = 7726268242 (mod 9663676416), clock 30, endpoint 103249685 + 129140163 z. -/
def route592 : Chain :=
  ⟨⟨7726268242, 9663676416⟩, 30, [], 30⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7726268242 9663676416 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 6707008 (mod 8388608): B = 7726473298 (mod 9663676416), clock 30, endpoint 2787815468 + 3486784401 z. -/
def route593 : Chain :=
  ⟨⟨7726473298, 9663676416⟩, 30, [], 30⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7726473298 9663676416 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 6707747 (mod 8388608): B = 7727324626 (mod 9663676416), clock 30, endpoint 309791405 + 387420489 z. -/
def route594 : Chain :=
  ⟨⟨7727324626, 9663676416⟩, 30, [], 30⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7727324626 9663676416 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 6707982 (mod 8388608): B = 7727595346 (mod 9663676416), clock 30, endpoint 309802259 + 387420489 z. -/
def route595 : Chain :=
  ⟨⟨7727595346, 9663676416⟩, 30, [], 30⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7727595346 9663676416 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 6707989 (mod 8388608): B = 7727603410 (mod 9663676416), clock 30, endpoint 309802583 + 387420489 z. -/
def route596 : Chain :=
  ⟨⟨7727603410, 9663676416⟩, 30, [], 30⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7727603410 9663676416 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 6708049 (mod 8388608): B = 7727672530 (mod 9663676416), clock 30, endpoint 2788248167 + 3486784401 z. -/
def route597 : Chain :=
  ⟨⟨7727672530, 9663676416⟩, 30, [], 30⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7727672530 9663676416 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 6708447 (mod 8388608): B = 7728131026 (mod 9663676416), clock 30, endpoint 2788413599 + 3486784401 z. -/
def route598 : Chain :=
  ⟨⟨7728131026, 9663676416⟩, 30, [], 30⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7728131026 9663676416 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 6708606 (mod 8388608): B = 7728314194 (mod 9663676416), clock 30, endpoint 309831077 + 387420489 z. -/
def route599 : Chain :=
  ⟨⟨7728314194, 9663676416⟩, 30, [], 30⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7728314194 9663676416 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 6709077 (mod 8388608): B = 7728856786 (mod 9663676416), clock 30, endpoint 309852830 + 387420489 z. -/
def route600 : Chain :=
  ⟨⟨7728856786, 9663676416⟩, 30, [], 30⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7728856786 9663676416 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 6709566 (mod 8388608): B = 7729420114 (mod 9663676416), clock 30, endpoint 103291805 + 129140163 z. -/
def route601 : Chain :=
  ⟨⟨7729420114, 9663676416⟩, 30, [], 30⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7729420114 9663676416 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 6709682 (mod 8388608): B = 7729553746 (mod 9663676416), clock 30, endpoint 929642312 + 1162261467 z. -/
def route602 : Chain :=
  ⟨⟨7729553746, 9663676416⟩, 30, [], 30⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7729553746 9663676416 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 6709720 (mod 8388608): B = 7729597522 (mod 9663676416), clock 30, endpoint 929647577 + 1162261467 z. -/
def route603 : Chain :=
  ⟨⟨7729597522, 9663676416⟩, 30, [], 30⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7729597522 9663676416 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 6710001 (mod 8388608): B = 7729921234 (mod 9663676416), clock 30, endpoint 929686511 + 1162261467 z. -/
def route604 : Chain :=
  ⟨⟨7729921234, 9663676416⟩, 30, [], 30⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7729921234 9663676416 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 6710024 (mod 8388608): B = 7729947730 (mod 9663676416), clock 30, endpoint 929689697 + 1162261467 z. -/
def route605 : Chain :=
  ⟨⟨7729947730, 9663676416⟩, 30, [], 30⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7729947730 9663676416 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 6710209 (mod 8388608): B = 7730160850 (mod 9663676416), clock 30, endpoint 929715329 + 1162261467 z. -/
def route606 : Chain :=
  ⟨⟨7730160850, 9663676416⟩, 30, [], 30⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7730160850 9663676416 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 6710377 (mod 8388608): B = 7730354386 (mod 9663676416), clock 30, endpoint 309912869 + 387420489 z. -/
def route607 : Chain :=
  ⟨⟨7730354386, 9663676416⟩, 30, [], 30⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7730354386 9663676416 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 6710594 (mod 8388608): B = 7730604370 (mod 9663676416), clock 30, endpoint 929768672 + 1162261467 z. -/
def route608 : Chain :=
  ⟨⟨7730604370, 9663676416⟩, 30, [], 30⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7730604370 9663676416 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 6710675 (mod 8388608): B = 7730697682 (mod 9663676416), clock 30, endpoint 103308878 + 129140163 z. -/
def route609 : Chain :=
  ⟨⟨7730697682, 9663676416⟩, 30, [], 30⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7730697682 9663676416 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 6710932 (mod 8388608): B = 7730993746 (mod 9663676416), clock 30, endpoint 309938501 + 387420489 z. -/
def route610 : Chain :=
  ⟨⟨7730993746, 9663676416⟩, 30, [], 30⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7730993746 9663676416 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 6711312 (mod 8388608): B = 7731431506 (mod 9663676416), clock 30, endpoint 309956051 + 387420489 z. -/
def route611 : Chain :=
  ⟨⟨7731431506, 9663676416⟩, 30, [], 30⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7731431506 9663676416 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 6711366 (mod 8388608): B = 7731493714 (mod 9663676416), clock 30, endpoint 103319516 + 129140163 z. -/
def route612 : Chain :=
  ⟨⟨7731493714, 9663676416⟩, 30, [], 30⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7731493714 9663676416 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 6711426 (mod 8388608): B = 7731562834 (mod 9663676416), clock 30, endpoint 309961316 + 387420489 z. -/
def route613 : Chain :=
  ⟨⟨7731562834, 9663676416⟩, 30, [], 30⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7731562834 9663676416 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 6711493 (mod 8388608): B = 7731640018 (mod 9663676416), clock 30, endpoint 34440491 + 43046721 z. -/
def route614 : Chain :=
  ⟨⟨7731640018, 9663676416⟩, 30, [], 30⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7731640018 9663676416 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 6711582 (mod 8388608): B = 7731742546 (mod 9663676416), clock 30, endpoint 929905562 + 1162261467 z. -/
def route615 : Chain :=
  ⟨⟨7731742546, 9663676416⟩, 30, [], 30⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7731742546 9663676416 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 6712718 (mod 8388608): B = 7733051218 (mod 9663676416), clock 30, endpoint 310020986 + 387420489 z. -/
def route616 : Chain :=
  ⟨⟨7733051218, 9663676416⟩, 30, [], 30⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7733051218 9663676416 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 6712955 (mod 8388608): B = 7733324242 (mod 9663676416), clock 30, endpoint 103343978 + 129140163 z. -/
def route617 : Chain :=
  ⟨⟨7733324242, 9663676416⟩, 30, [], 30⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7733324242 9663676416 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 6713173 (mod 8388608): B = 7733575378 (mod 9663676416), clock 30, endpoint 930125999 + 1162261467 z. -/
def route618 : Chain :=
  ⟨⟨7733575378, 9663676416⟩, 30, [], 30⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7733575378 9663676416 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 6713283 (mod 8388608): B = 7733702098 (mod 9663676416), clock 30, endpoint 103349027 + 129140163 z. -/
def route619 : Chain :=
  ⟨⟨7733702098, 9663676416⟩, 30, [], 30⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7733702098 9663676416 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 6713457 (mod 8388608): B = 7733902546 (mod 9663676416), clock 30, endpoint 930165347 + 1162261467 z. -/
def route620 : Chain :=
  ⟨⟨7733902546, 9663676416⟩, 30, [], 30⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7733902546 9663676416 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 6713799 (mod 8388608): B = 7734296530 (mod 9663676416), clock 30, endpoint 930212732 + 1162261467 z. -/
def route621 : Chain :=
  ⟨⟨7734296530, 9663676416⟩, 30, [], 30⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7734296530 9663676416 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 6713843 (mod 8388608): B = 7734347218 (mod 9663676416), clock 30, endpoint 310072943 + 387420489 z. -/
def route622 : Chain :=
  ⟨⟨7734347218, 9663676416⟩, 30, [], 30⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7734347218 9663676416 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 6713891 (mod 8388608): B = 7734402514 (mod 9663676416), clock 30, endpoint 103358387 + 129140163 z. -/
def route623 : Chain :=
  ⟨⟨7734402514, 9663676416⟩, 30, [], 30⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7734402514 9663676416 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 6713967 (mod 8388608): B = 7734490066 (mod 9663676416), clock 30, endpoint 103359557 + 129140163 z. -/
def route624 : Chain :=
  ⟨⟨7734490066, 9663676416⟩, 30, [], 30⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7734490066 9663676416 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 6714003 (mod 8388608): B = 7734531538 (mod 9663676416), clock 30, endpoint 25116506912 + 31381059609 z. -/
def route625 : Chain :=
  ⟨⟨7734531538, 9663676416⟩, 30, [], 30⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7734531538 9663676416 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 6714217 (mod 8388608): B = 7734778066 (mod 9663676416), clock 30, endpoint 930270647 + 1162261467 z. -/
def route626 : Chain :=
  ⟨⟨7734778066, 9663676416⟩, 30, [], 30⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7734778066 9663676416 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 6714309 (mod 8388608): B = 7734884050 (mod 9663676416), clock 30, endpoint 103364822 + 129140163 z. -/
def route627 : Chain :=
  ⟨⟨7734884050, 9663676416⟩, 30, [], 30⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7734884050 9663676416 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 6714535 (mod 8388608): B = 7735144402 (mod 9663676416), clock 30, endpoint 2790944120 + 3486784401 z. -/
def route628 : Chain :=
  ⟨⟨7735144402, 9663676416⟩, 30, [], 30⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7735144402 9663676416 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 6715007 (mod 8388608): B = 7735688146 (mod 9663676416), clock 30, endpoint 103375568 + 129140163 z. -/
def route629 : Chain :=
  ⟨⟨7735688146, 9663676416⟩, 30, [], 30⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7735688146 9663676416 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 6715031 (mod 8388608): B = 7735715794 (mod 9663676416), clock 30, endpoint 103375937 + 129140163 z. -/
def route630 : Chain :=
  ⟨⟨7735715794, 9663676416⟩, 30, [], 30⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7735715794 9663676416 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 6715827 (mod 8388608): B = 7736632786 (mod 9663676416), clock 30, endpoint 2791481150 + 3486784401 z. -/
def route631 : Chain :=
  ⟨⟨7736632786, 9663676416⟩, 30, [], 30⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7736632786 9663676416 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 6715831 (mod 8388608): B = 7736637394 (mod 9663676416), clock 30, endpoint 8374448432 + 10460353203 z. -/
def route632 : Chain :=
  ⟨⟨7736637394, 9663676416⟩, 30, [], 30⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7736637394 9663676416 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 6716411 (mod 8388608): B = 7737305554 (mod 9663676416), clock 30, endpoint 310191545 + 387420489 z. -/
def route633 : Chain :=
  ⟨⟨7737305554, 9663676416⟩, 30, [], 30⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7737305554 9663676416 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 6716884 (mod 8388608): B = 7737850450 (mod 9663676416), clock 30, endpoint 930640166 + 1162261467 z. -/
def route634 : Chain :=
  ⟨⟨7737850450, 9663676416⟩, 30, [], 30⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7737850450 9663676416 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 6716910 (mod 8388608): B = 7737880402 (mod 9663676416), clock 30, endpoint 930643769 + 1162261467 z. -/
def route635 : Chain :=
  ⟨⟨7737880402, 9663676416⟩, 30, [], 30⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7737880402 9663676416 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 6716936 (mod 8388608): B = 7737910354 (mod 9663676416), clock 30, endpoint 310215791 + 387420489 z. -/
def route636 : Chain :=
  ⟨⟨7737910354, 9663676416⟩, 30, [], 30⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7737910354 9663676416 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 6717270 (mod 8388608): B = 7738295122 (mod 9663676416), clock 30, endpoint 930693647 + 1162261467 z. -/
def route637 : Chain :=
  ⟨⟨7738295122, 9663676416⟩, 30, [], 30⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7738295122 9663676416 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 6717362 (mod 8388608): B = 7738401106 (mod 9663676416), clock 30, endpoint 310235465 + 387420489 z. -/
def route638 : Chain :=
  ⟨⟨7738401106, 9663676416⟩, 30, [], 30⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7738401106 9663676416 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 6717653 (mod 8388608): B = 7738736338 (mod 9663676416), clock 30, endpoint 103416302 + 129140163 z. -/
def route639 : Chain :=
  ⟨⟨7738736338, 9663676416⟩, 30, [], 30⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7738736338 9663676416 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 6717767 (mod 8388608): B = 7738867666 (mod 9663676416), clock 30, endpoint 103418057 + 129140163 z. -/
def route640 : Chain :=
  ⟨⟨7738867666, 9663676416⟩, 30, [], 30⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7738867666 9663676416 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 6717959 (mod 8388608): B = 7739088850 (mod 9663676416), clock 30, endpoint 930789110 + 1162261467 z. -/
def route641 : Chain :=
  ⟨⟨7739088850, 9663676416⟩, 30, [], 30⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7739088850 9663676416 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 6718312 (mod 8388608): B = 7739495506 (mod 9663676416), clock 30, endpoint 310279340 + 387420489 z. -/
def route642 : Chain :=
  ⟨⟨7739495506, 9663676416⟩, 30, [], 30⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7739495506 9663676416 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 6718405 (mod 8388608): B = 7739602642 (mod 9663676416), clock 30, endpoint 34475960 + 43046721 z. -/
def route643 : Chain :=
  ⟨⟨7739602642, 9663676416⟩, 30, [], 30⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7739602642 9663676416 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 6718512 (mod 8388608): B = 7739725906 (mod 9663676416), clock 30, endpoint 34476509 + 43046721 z. -/
def route644 : Chain :=
  ⟨⟨7739725906, 9663676416⟩, 30, [], 30⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7739725906 9663676416 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 6718741 (mod 8388608): B = 7739989714 (mod 9663676416), clock 30, endpoint 930897461 + 1162261467 z. -/
def route645 : Chain :=
  ⟨⟨7739989714, 9663676416⟩, 30, [], 30⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7739989714 9663676416 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 6718791 (mod 8388608): B = 7740047314 (mod 9663676416), clock 30, endpoint 2792713160 + 3486784401 z. -/
def route646 : Chain :=
  ⟨⟨7740047314, 9663676416⟩, 30, [], 30⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7740047314 9663676416 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 6719327 (mod 8388608): B = 7740664786 (mod 9663676416), clock 30, endpoint 930978650 + 1162261467 z. -/
def route647 : Chain :=
  ⟨⟨7740664786, 9663676416⟩, 30, [], 30⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7740664786 9663676416 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 6719436 (mod 8388608): B = 7740790354 (mod 9663676416), clock 30, endpoint 930993752 + 1162261467 z. -/
def route648 : Chain :=
  ⟨⟨7740790354, 9663676416⟩, 30, [], 30⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7740790354 9663676416 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 6720115 (mod 8388608): B = 7741572562 (mod 9663676416), clock 30, endpoint 931087829 + 1162261467 z. -/
def route649 : Chain :=
  ⟨⟨7741572562, 9663676416⟩, 30, [], 30⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7741572562 9663676416 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 6720551 (mod 8388608): B = 7742074834 (mod 9663676416), clock 30, endpoint 75423007217 + 94143178827 z. -/
def route650 : Chain :=
  ⟨⟨7742074834, 9663676416⟩, 30, [], 30⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7742074834 9663676416 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 6720691 (mod 8388608): B = 7742236114 (mod 9663676416), clock 30, endpoint 310389212 + 387420489 z. -/
def route651 : Chain :=
  ⟨⟨7742236114, 9663676416⟩, 30, [], 30⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7742236114 9663676416 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 6720722 (mod 8388608): B = 7742271826 (mod 9663676416), clock 30, endpoint 25141642103 + 31381059609 z. -/
def route652 : Chain :=
  ⟨⟨7742271826, 9663676416⟩, 30, [], 30⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7742271826 9663676416 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 6720870 (mod 8388608): B = 7742442322 (mod 9663676416), clock 30, endpoint 931192436 + 1162261467 z. -/
def route653 : Chain :=
  ⟨⟨7742442322, 9663676416⟩, 30, [], 30⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7742442322 9663676416 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 6720898 (mod 8388608): B = 7742474578 (mod 9663676416), clock 30, endpoint 931196315 + 1162261467 z. -/
def route654 : Chain :=
  ⟨⟨7742474578, 9663676416⟩, 30, [], 30⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7742474578 9663676416 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 6720954 (mod 8388608): B = 7742539090 (mod 9663676416), clock 30, endpoint 2793612221 + 3486784401 z. -/
def route655 : Chain :=
  ⟨⟨7742539090, 9663676416⟩, 30, [], 30⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7742539090 9663676416 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 6721142 (mod 8388608): B = 7742755666 (mod 9663676416), clock 30, endpoint 103470014 + 129140163 z. -/
def route656 : Chain :=
  ⟨⟨7742755666, 9663676416⟩, 30, [], 30⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7742755666 9663676416 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 6721300 (mod 8388608): B = 7742937682 (mod 9663676416), clock 30, endpoint 931252013 + 1162261467 z. -/
def route657 : Chain :=
  ⟨⟨7742937682, 9663676416⟩, 30, [], 30⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7742937682 9663676416 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 6721605 (mod 8388608): B = 7743289042 (mod 9663676416), clock 30, endpoint 103477142 + 129140163 z. -/
def route658 : Chain :=
  ⟨⟨7743289042, 9663676416⟩, 30, [], 30⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7743289042 9663676416 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 6721636 (mod 8388608): B = 7743324754 (mod 9663676416), clock 30, endpoint 103477619 + 129140163 z. -/
def route659 : Chain :=
  ⟨⟨7743324754, 9663676416⟩, 30, [], 30⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7743324754 9663676416 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 6722168 (mod 8388608): B = 7743937618 (mod 9663676416), clock 30, endpoint 103485809 + 129140163 z. -/
def route660 : Chain :=
  ⟨⟨7743937618, 9663676416⟩, 30, [], 30⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7743937618 9663676416 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 6723230 (mod 8388608): B = 7745161042 (mod 9663676416), clock 30, endpoint 2794558259 + 3486784401 z. -/
def route661 : Chain :=
  ⟨⟨7745161042, 9663676416⟩, 30, [], 30⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7745161042 9663676416 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 6723294 (mod 8388608): B = 7745234770 (mod 9663676416), clock 30, endpoint 931528289 + 1162261467 z. -/
def route662 : Chain :=
  ⟨⟨7745234770, 9663676416⟩, 30, [], 30⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7745234770 9663676416 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 6723496 (mod 8388608): B = 7745467474 (mod 9663676416), clock 30, endpoint 2794668824 + 3486784401 z. -/
def route663 : Chain :=
  ⟨⟨7745467474, 9663676416⟩, 30, [], 30⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7745467474 9663676416 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 6723700 (mod 8388608): B = 7745702482 (mod 9663676416), clock 30, endpoint 310528181 + 387420489 z. -/
def route664 : Chain :=
  ⟨⟨7745702482, 9663676416⟩, 30, [], 30⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7745702482 9663676416 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 6724184 (mod 8388608): B = 7746260050 (mod 9663676416), clock 30, endpoint 931651598 + 1162261467 z. -/
def route665 : Chain :=
  ⟨⟨7746260050, 9663676416⟩, 30, [], 30⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7746260050 9663676416 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 6724759 (mod 8388608): B = 7746922450 (mod 9663676416), clock 30, endpoint 931731266 + 1162261467 z. -/
def route666 : Chain :=
  ⟨⟨7746922450, 9663676416⟩, 30, [], 30⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7746922450 9663676416 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 6724847 (mod 8388608): B = 7747023826 (mod 9663676416), clock 30, endpoint 310581155 + 387420489 z. -/
def route667 : Chain :=
  ⟨⟨7747023826, 9663676416⟩, 30, [], 30⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7747023826 9663676416 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 6724997 (mod 8388608): B = 7747196626 (mod 9663676416), clock 30, endpoint 8385878180 + 10460353203 z. -/
def route668 : Chain :=
  ⟨⟨7747196626, 9663676416⟩, 30, [], 30⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7747196626 9663676416 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 6725183 (mod 8388608): B = 7747410898 (mod 9663676416), clock 30, endpoint 310596671 + 387420489 z. -/
def route669 : Chain :=
  ⟨⟨7747410898, 9663676416⟩, 30, [], 30⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7747410898 9663676416 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 6725221 (mod 8388608): B = 7747454674 (mod 9663676416), clock 30, endpoint 310598426 + 387420489 z. -/
def route670 : Chain :=
  ⟨⟨7747454674, 9663676416⟩, 30, [], 30⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7747454674 9663676416 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 6725231 (mod 8388608): B = 7747466194 (mod 9663676416), clock 30, endpoint 34510988 + 43046721 z. -/
def route671 : Chain :=
  ⟨⟨7747466194, 9663676416⟩, 30, [], 30⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7747466194 9663676416 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 6725479 (mod 8388608): B = 7747751890 (mod 9663676416), clock 30, endpoint 310610342 + 387420489 z. -/
def route672 : Chain :=
  ⟨⟨7747751890, 9663676416⟩, 30, [], 30⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7747751890 9663676416 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 6725491 (mod 8388608): B = 7747765714 (mod 9663676416), clock 30, endpoint 931832687 + 1162261467 z. -/
def route673 : Chain :=
  ⟨⟨7747765714, 9663676416⟩, 30, [], 30⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7747765714 9663676416 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 6725609 (mod 8388608): B = 7747901650 (mod 9663676416), clock 30, endpoint 2795547107 + 3486784401 z. -/
def route674 : Chain :=
  ⟨⟨7747901650, 9663676416⟩, 30, [], 30⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7747901650 9663676416 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 6725957 (mod 8388608): B = 7748302546 (mod 9663676416), clock 30, endpoint 34514714 + 43046721 z. -/
def route675 : Chain :=
  ⟨⟨7748302546, 9663676416⟩, 30, [], 30⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7748302546 9663676416 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 6725970 (mod 8388608): B = 7748317522 (mod 9663676416), clock 30, endpoint 931899053 + 1162261467 z. -/
def route676 : Chain :=
  ⟨⟨7748317522, 9663676416⟩, 30, [], 30⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7748317522 9663676416 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 6726163 (mod 8388608): B = 7748539858 (mod 9663676416), clock 30, endpoint 310641932 + 387420489 z. -/
def route677 : Chain :=
  ⟨⟨7748539858, 9663676416⟩, 30, [], 30⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7748539858 9663676416 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 6726171 (mod 8388608): B = 7748549074 (mod 9663676416), clock 30, endpoint 310642301 + 387420489 z. -/
def route678 : Chain :=
  ⟨⟨7748549074, 9663676416⟩, 30, [], 30⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7748549074 9663676416 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 6726226 (mod 8388608): B = 7748612434 (mod 9663676416), clock 30, endpoint 931934522 + 1162261467 z. -/
def route679 : Chain :=
  ⟨⟨7748612434, 9663676416⟩, 30, [], 30⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7748612434 9663676416 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 6726399 (mod 8388608): B = 7748811730 (mod 9663676416), clock 30, endpoint 310652831 + 387420489 z. -/
def route680 : Chain :=
  ⟨⟨7748811730, 9663676416⟩, 30, [], 30⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7748811730 9663676416 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 6726557 (mod 8388608): B = 7748993746 (mod 9663676416), clock 30, endpoint 310660130 + 387420489 z. -/
def route681 : Chain :=
  ⟨⟨7748993746, 9663676416⟩, 30, [], 30⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7748993746 9663676416 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 6726703 (mod 8388608): B = 7749161938 (mod 9663676416), clock 30, endpoint 310666871 + 387420489 z. -/
def route682 : Chain :=
  ⟨⟨7749161938, 9663676416⟩, 30, [], 30⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7749161938 9663676416 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 6726707 (mod 8388608): B = 7749166546 (mod 9663676416), clock 30, endpoint 932001167 + 1162261467 z. -/
def route683 : Chain :=
  ⟨⟨7749166546, 9663676416⟩, 30, [], 30⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7749166546 9663676416 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 6727087 (mod 8388608): B = 7749604306 (mod 9663676416), clock 30, endpoint 932053817 + 1162261467 z. -/
def route684 : Chain :=
  ⟨⟨7749604306, 9663676416⟩, 30, [], 30⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7749604306 9663676416 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 6727106 (mod 8388608): B = 7749626194 (mod 9663676416), clock 30, endpoint 310685483 + 387420489 z. -/
def route685 : Chain :=
  ⟨⟨7749626194, 9663676416⟩, 30, [], 30⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7749626194 9663676416 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 6727159 (mod 8388608): B = 7749687250 (mod 9663676416), clock 30, endpoint 310687931 + 387420489 z. -/
def route686 : Chain :=
  ⟨⟨7749687250, 9663676416⟩, 30, [], 30⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7749687250 9663676416 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 6727315 (mod 8388608): B = 7749866962 (mod 9663676416), clock 30, endpoint 932085407 + 1162261467 z. -/
def route687 : Chain :=
  ⟨⟨7749866962, 9663676416⟩, 30, [], 30⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7749866962 9663676416 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 6727638 (mod 8388608): B = 7750239058 (mod 9663676416), clock 30, endpoint 310710053 + 387420489 z. -/
def route688 : Chain :=
  ⟨⟨7750239058, 9663676416⟩, 30, [], 30⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7750239058 9663676416 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 6727729 (mod 8388608): B = 7750343890 (mod 9663676416), clock 30, endpoint 310714256 + 387420489 z. -/
def route689 : Chain :=
  ⟨⟨7750343890, 9663676416⟩, 30, [], 30⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7750343890 9663676416 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 6727759 (mod 8388608): B = 7750378450 (mod 9663676416), clock 30, endpoint 310715642 + 387420489 z. -/
def route690 : Chain :=
  ⟨⟨7750378450, 9663676416⟩, 30, [], 30⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7750378450 9663676416 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 6727864 (mod 8388608): B = 7750499410 (mod 9663676416), clock 30, endpoint 2796484412 + 3486784401 z. -/
def route691 : Chain :=
  ⟨⟨7750499410, 9663676416⟩, 30, [], 30⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7750499410 9663676416 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 6728159 (mod 8388608): B = 7750839250 (mod 9663676416), clock 30, endpoint 932202344 + 1162261467 z. -/
def route692 : Chain :=
  ⟨⟨7750839250, 9663676416⟩, 30, [], 30⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7750839250 9663676416 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 6728367 (mod 8388608): B = 7751078866 (mod 9663676416), clock 30, endpoint 2796693500 + 3486784401 z. -/
def route693 : Chain :=
  ⟨⟨7751078866, 9663676416⟩, 30, [], 30⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7751078866 9663676416 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 6728621 (mod 8388608): B = 7751371474 (mod 9663676416), clock 30, endpoint 103585151 + 129140163 z. -/
def route694 : Chain :=
  ⟨⟨7751371474, 9663676416⟩, 30, [], 30⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7751371474 9663676416 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 6728664 (mod 8388608): B = 7751421010 (mod 9663676416), clock 30, endpoint 310757438 + 387420489 z. -/
def route695 : Chain :=
  ⟨⟨7751421010, 9663676416⟩, 30, [], 30⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7751421010 9663676416 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 6729107 (mod 8388608): B = 7751931346 (mod 9663676416), clock 30, endpoint 34530878 + 43046721 z. -/
def route696 : Chain :=
  ⟨⟨7751931346, 9663676416⟩, 30, [], 30⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7751931346 9663676416 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 6729507 (mod 8388608): B = 7752392146 (mod 9663676416), clock 30, endpoint 310796372 + 387420489 z. -/
def route697 : Chain :=
  ⟨⟨7752392146, 9663676416⟩, 30, [], 30⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7752392146 9663676416 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 6730087 (mod 8388608): B = 7753060306 (mod 9663676416), clock 30, endpoint 932469473 + 1162261467 z. -/
def route698 : Chain :=
  ⟨⟨7753060306, 9663676416⟩, 30, [], 30⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7753060306 9663676416 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 6730899 (mod 8388608): B = 7753995730 (mod 9663676416), clock 30, endpoint 2797745933 + 3486784401 z. -/
def route699 : Chain :=
  ⟨⟨7753995730, 9663676416⟩, 30, [], 30⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7753995730 9663676416 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 6731058 (mod 8388608): B = 7754178898 (mod 9663676416), clock 30, endpoint 310868003 + 387420489 z. -/
def route700 : Chain :=
  ⟨⟨7754178898, 9663676416⟩, 30, [], 30⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7754178898 9663676416 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 6731089 (mod 8388608): B = 7754214610 (mod 9663676416), clock 30, endpoint 2797824908 + 3486784401 z. -/
def route701 : Chain :=
  ⟨⟨7754214610, 9663676416⟩, 30, [], 30⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7754214610 9663676416 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 6731091 (mod 8388608): B = 7754216914 (mod 9663676416), clock 30, endpoint 103623176 + 129140163 z. -/
def route702 : Chain :=
  ⟨⟨7754216914, 9663676416⟩, 30, [], 30⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7754216914 9663676416 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 6731711 (mod 8388608): B = 7754931154 (mod 9663676416), clock 30, endpoint 932694482 + 1162261467 z. -/
def route703 : Chain :=
  ⟨⟨7754931154, 9663676416⟩, 30, [], 30⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7754931154 9663676416 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 6731775 (mod 8388608): B = 7755004882 (mod 9663676416), clock 30, endpoint 103633706 + 129140163 z. -/
def route704 : Chain :=
  ⟨⟨7755004882, 9663676416⟩, 30, [], 30⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7755004882 9663676416 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 6731894 (mod 8388608): B = 7755141970 (mod 9663676416), clock 30, endpoint 310906613 + 387420489 z. -/
def route705 : Chain :=
  ⟨⟨7755141970, 9663676416⟩, 30, [], 30⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7755141970 9663676416 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 6732003 (mod 8388608): B = 7755267538 (mod 9663676416), clock 30, endpoint 103637216 + 129140163 z. -/
def route706 : Chain :=
  ⟨⟨7755267538, 9663676416⟩, 30, [], 30⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7755267538 9663676416 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 6732852 (mod 8388608): B = 7756245586 (mod 9663676416), clock 30, endpoint 310950857 + 387420489 z. -/
def route707 : Chain :=
  ⟨⟨7756245586, 9663676416⟩, 30, [], 30⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7756245586 9663676416 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 6733122 (mod 8388608): B = 7756556626 (mod 9663676416), clock 30, endpoint 932889980 + 1162261467 z. -/
def route708 : Chain :=
  ⟨⟨7756556626, 9663676416⟩, 30, [], 30⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7756556626 9663676416 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 6733156 (mod 8388608): B = 7756595794 (mod 9663676416), clock 30, endpoint 310964897 + 387420489 z. -/
def route709 : Chain :=
  ⟨⟨7756595794, 9663676416⟩, 30, [], 30⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7756595794 9663676416 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 6733194 (mod 8388608): B = 7756639570 (mod 9663676416), clock 30, endpoint 310966652 + 387420489 z. -/
def route710 : Chain :=
  ⟨⟨7756639570, 9663676416⟩, 30, [], 30⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7756639570 9663676416 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 6733439 (mod 8388608): B = 7756921810 (mod 9663676416), clock 30, endpoint 34553108 + 43046721 z. -/
def route711 : Chain :=
  ⟨⟨7756921810, 9663676416⟩, 30, [], 30⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7756921810 9663676416 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 6733650 (mod 8388608): B = 7757164882 (mod 9663676416), clock 30, endpoint 310987712 + 387420489 z. -/
def route712 : Chain :=
  ⟨⟨7757164882, 9663676416⟩, 30, [], 30⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7757164882 9663676416 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 6733867 (mod 8388608): B = 7757414866 (mod 9663676416), clock 30, endpoint 932993201 + 1162261467 z. -/
def route713 : Chain :=
  ⟨⟨7757414866, 9663676416⟩, 30, [], 30⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7757414866 9663676416 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 6733895 (mod 8388608): B = 7757447122 (mod 9663676416), clock 30, endpoint 34555448 + 43046721 z. -/
def route714 : Chain :=
  ⟨⟨7757447122, 9663676416⟩, 30, [], 30⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7757447122 9663676416 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 6734136 (mod 8388608): B = 7757724754 (mod 9663676416), clock 30, endpoint 311010158 + 387420489 z. -/
def route715 : Chain :=
  ⟨⟨7757724754, 9663676416⟩, 30, [], 30⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7757724754 9663676416 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 6734144 (mod 8388608): B = 7757733970 (mod 9663676416), clock 30, endpoint 311010527 + 387420489 z. -/
def route716 : Chain :=
  ⟨⟨7757733970, 9663676416⟩, 30, [], 30⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7757733970 9663676416 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 6734247 (mod 8388608): B = 7757852626 (mod 9663676416), clock 30, endpoint 933045851 + 1162261467 z. -/
def route717 : Chain :=
  ⟨⟨7757852626, 9663676416⟩, 30, [], 30⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7757852626 9663676416 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 6734399 (mod 8388608): B = 7758027730 (mod 9663676416), clock 30, endpoint 933066911 + 1162261467 z. -/
def route718 : Chain :=
  ⟨⟨7758027730, 9663676416⟩, 30, [], 30⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7758027730 9663676416 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 6734600 (mod 8388608): B = 7758259282 (mod 9663676416), clock 30, endpoint 311031587 + 387420489 z. -/
def route719 : Chain :=
  ⟨⟨7758259282, 9663676416⟩, 30, [], 30⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7758259282 9663676416 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 6734703 (mod 8388608): B = 7758377938 (mod 9663676416), clock 30, endpoint 933109031 + 1162261467 z. -/
def route720 : Chain :=
  ⟨⟨7758377938, 9663676416⟩, 30, [], 30⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7758377938 9663676416 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 6734904 (mod 8388608): B = 7758609490 (mod 9663676416), clock 30, endpoint 311045627 + 387420489 z. -/
def route721 : Chain :=
  ⟨⟨7758609490, 9663676416⟩, 30, [], 30⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7758609490 9663676416 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 6736023 (mod 8388608): B = 7759898578 (mod 9663676416), clock 30, endpoint 933291920 + 1162261467 z. -/
def route722 : Chain :=
  ⟨⟨7759898578, 9663676416⟩, 30, [], 30⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7759898578 9663676416 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 6736869 (mod 8388608): B = 7760873170 (mod 9663676416), clock 30, endpoint 933409136 + 1162261467 z. -/
def route723 : Chain :=
  ⟨⟨7760873170, 9663676416⟩, 30, [], 30⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7760873170 9663676416 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 6736903 (mod 8388608): B = 7760912338 (mod 9663676416), clock 30, endpoint 311137949 + 387420489 z. -/
def route724 : Chain :=
  ⟨⟨7760912338, 9663676416⟩, 30, [], 30⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7760912338 9663676416 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 6737018 (mod 8388608): B = 7761044818 (mod 9663676416), clock 30, endpoint 933429779 + 1162261467 z. -/
def route725 : Chain :=
  ⟨⟨7761044818, 9663676416⟩, 30, [], 30⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7761044818 9663676416 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 6737262 (mod 8388608): B = 7761325906 (mod 9663676416), clock 30, endpoint 933463586 + 1162261467 z. -/
def route726 : Chain :=
  ⟨⟨7761325906, 9663676416⟩, 30, [], 30⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7761325906 9663676416 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 6737420 (mod 8388608): B = 7761507922 (mod 9663676416), clock 30, endpoint 311161826 + 387420489 z. -/
def route727 : Chain :=
  ⟨⟨7761507922, 9663676416⟩, 30, [], 30⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7761507922 9663676416 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 6737624 (mod 8388608): B = 7761742930 (mod 9663676416), clock 30, endpoint 2800541225 + 3486784401 z. -/
def route728 : Chain :=
  ⟨⟨7761742930, 9663676416⟩, 30, [], 30⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7761742930 9663676416 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 6738312 (mod 8388608): B = 7762535506 (mod 9663676416), clock 30, endpoint 2800827197 + 3486784401 z. -/
def route729 : Chain :=
  ⟨⟨7762535506, 9663676416⟩, 30, [], 30⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7762535506 9663676416 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 6738330 (mod 8388608): B = 7762556242 (mod 9663676416), clock 30, endpoint 2800834679 + 3486784401 z. -/
def route730 : Chain :=
  ⟨⟨7762556242, 9663676416⟩, 30, [], 30⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7762556242 9663676416 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 6739487 (mod 8388608): B = 7763889106 (mod 9663676416), clock 30, endpoint 311257289 + 387420489 z. -/
def route731 : Chain :=
  ⟨⟨7763889106, 9663676416⟩, 30, [], 30⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7763889106 9663676416 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 6739710 (mod 8388608): B = 7764146002 (mod 9663676416), clock 30, endpoint 103755863 + 129140163 z. -/
def route732 : Chain :=
  ⟨⟨7764146002, 9663676416⟩, 30, [], 30⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7764146002 9663676416 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 6740051 (mod 8388608): B = 7764538834 (mod 9663676416), clock 30, endpoint 34587038 + 43046721 z. -/
def route733 : Chain :=
  ⟨⟨7764538834, 9663676416⟩, 30, [], 30⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7764538834 9663676416 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 6740088 (mod 8388608): B = 7764581458 (mod 9663676416), clock 30, endpoint 2801565407 + 3486784401 z. -/
def route734 : Chain :=
  ⟨⟨7764581458, 9663676416⟩, 30, [], 30⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7764581458 9663676416 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 6740627 (mod 8388608): B = 7765202386 (mod 9663676416), clock 30, endpoint 311309939 + 387420489 z. -/
def route735 : Chain :=
  ⟨⟨7765202386, 9663676416⟩, 30, [], 30⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7765202386 9663676416 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 6740790 (mod 8388608): B = 7765390162 (mod 9663676416), clock 30, endpoint 2801857196 + 3486784401 z. -/
def route736 : Chain :=
  ⟨⟨7765390162, 9663676416⟩, 30, [], 30⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7765390162 9663676416 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 6741063 (mod 8388608): B = 7765704658 (mod 9663676416), clock 30, endpoint 34592231 + 43046721 z. -/
def route737 : Chain :=
  ⟨⟨7765704658, 9663676416⟩, 30, [], 30⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7765704658 9663676416 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 6741230 (mod 8388608): B = 7765897042 (mod 9663676416), clock 30, endpoint 103779263 + 129140163 z. -/
def route738 : Chain :=
  ⟨⟨7765897042, 9663676416⟩, 30, [], 30⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7765897042 9663676416 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 6741931 (mod 8388608): B = 7766704594 (mod 9663676416), clock 30, endpoint 934110488 + 1162261467 z. -/
def route739 : Chain :=
  ⟨⟨7766704594, 9663676416⟩, 30, [], 30⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7766704594 9663676416 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 6742058 (mod 8388608): B = 7766850898 (mod 9663676416), clock 30, endpoint 934128083 + 1162261467 z. -/
def route740 : Chain :=
  ⟨⟨7766850898, 9663676416⟩, 30, [], 30⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7766850898 9663676416 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 6742679 (mod 8388608): B = 7767566290 (mod 9663676416), clock 30, endpoint 311404709 + 387420489 z. -/
def route741 : Chain :=
  ⟨⟨7767566290, 9663676416⟩, 30, [], 30⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7767566290 9663676416 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 6742680 (mod 8388608): B = 7767567442 (mod 9663676416), clock 30, endpoint 2802642788 + 3486784401 z. -/
def route742 : Chain :=
  ⟨⟨7767567442, 9663676416⟩, 30, [], 30⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7767567442 9663676416 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 6742687 (mod 8388608): B = 7767575506 (mod 9663676416), clock 30, endpoint 311405078 + 387420489 z. -/
def route743 : Chain :=
  ⟨⟨7767575506, 9663676416⟩, 30, [], 30⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7767575506 9663676416 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 6743128 (mod 8388608): B = 7768083538 (mod 9663676416), clock 30, endpoint 311425445 + 387420489 z. -/
def route744 : Chain :=
  ⟨⟨7768083538, 9663676416⟩, 30, [], 30⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7768083538 9663676416 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 6743219 (mod 8388608): B = 7768188370 (mod 9663676416), clock 30, endpoint 311429648 + 387420489 z. -/
def route745 : Chain :=
  ⟨⟨7768188370, 9663676416⟩, 30, [], 30⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7768188370 9663676416 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 6743450 (mod 8388608): B = 7768454482 (mod 9663676416), clock 30, endpoint 2802962843 + 3486784401 z. -/
def route746 : Chain :=
  ⟨⟨7768454482, 9663676416⟩, 30, [], 30⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7768454482 9663676416 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 6743571 (mod 8388608): B = 7768593874 (mod 9663676416), clock 30, endpoint 34605101 + 43046721 z. -/
def route747 : Chain :=
  ⟨⟨7768593874, 9663676416⟩, 30, [], 30⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7768593874 9663676416 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 6743749 (mod 8388608): B = 7768798930 (mod 9663676416), clock 30, endpoint 103818044 + 129140163 z. -/
def route748 : Chain :=
  ⟨⟨7768798930, 9663676416⟩, 30, [], 30⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7768798930 9663676416 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 6743769 (mod 8388608): B = 7768821970 (mod 9663676416), clock 30, endpoint 103818350 + 129140163 z. -/
def route749 : Chain :=
  ⟨⟨7768821970, 9663676416⟩, 30, [], 30⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7768821970 9663676416 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 6744021 (mod 8388608): B = 7769112274 (mod 9663676416), clock 30, endpoint 934400063 + 1162261467 z. -/
def route750 : Chain :=
  ⟨⟨7769112274, 9663676416⟩, 30, [], 30⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7769112274 9663676416 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 6744561 (mod 8388608): B = 7769734354 (mod 9663676416), clock 30, endpoint 934474880 + 1162261467 z. -/
def route751 : Chain :=
  ⟨⟨7769734354, 9663676416⟩, 30, [], 30⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7769734354 9663676416 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 6745167 (mod 8388608): B = 7770432466 (mod 9663676416), clock 30, endpoint 34613291 + 43046721 z. -/
def route752 : Chain :=
  ⟨⟨7770432466, 9663676416⟩, 30, [], 30⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7770432466 9663676416 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 6745467 (mod 8388608): B = 7770778066 (mod 9663676416), clock 30, endpoint 311533472 + 387420489 z. -/
def route753 : Chain :=
  ⟨⟨7770778066, 9663676416⟩, 30, [], 30⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7770778066 9663676416 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 6746581 (mod 8388608): B = 7772061394 (mod 9663676416), clock 30, endpoint 103861640 + 129140163 z. -/
def route754 : Chain :=
  ⟨⟨7772061394, 9663676416⟩, 30, [], 30⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7772061394 9663676416 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 6747733 (mod 8388608): B = 7773388498 (mod 9663676416), clock 30, endpoint 311638124 + 387420489 z. -/
def route755 : Chain :=
  ⟨⟨7773388498, 9663676416⟩, 30, [], 30⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7773388498 9663676416 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 6747949 (mod 8388608): B = 7773637330 (mod 9663676416), clock 30, endpoint 103882700 + 129140163 z. -/
def route756 : Chain :=
  ⟨⟨7773637330, 9663676416⟩, 30, [], 30⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7773637330 9663676416 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 6748075 (mod 8388608): B = 7773782482 (mod 9663676416), clock 30, endpoint 311653919 + 387420489 z. -/
def route757 : Chain :=
  ⟨⟨7773782482, 9663676416⟩, 30, [], 30⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7773782482 9663676416 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 6748144 (mod 8388608): B = 7773861970 (mod 9663676416), clock 30, endpoint 311657105 + 387420489 z. -/
def route758 : Chain :=
  ⟨⟨7773861970, 9663676416⟩, 30, [], 30⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7773861970 9663676416 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 6748179 (mod 8388608): B = 7773902290 (mod 9663676416), clock 30, endpoint 8414785460 + 10460353203 z. -/
def route759 : Chain :=
  ⟨⟨7773902290, 9663676416⟩, 30, [], 30⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7773902290 9663676416 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 6748304 (mod 8388608): B = 7774046290 (mod 9663676416), clock 30, endpoint 311664494 + 387420489 z. -/
def route760 : Chain :=
  ⟨⟨7774046290, 9663676416⟩, 30, [], 30⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7774046290 9663676416 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 6748494 (mod 8388608): B = 7774265170 (mod 9663676416), clock 30, endpoint 311673269 + 387420489 z. -/
def route761 : Chain :=
  ⟨⟨7774265170, 9663676416⟩, 30, [], 30⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7774265170 9663676416 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 6748942 (mod 8388608): B = 7774781266 (mod 9663676416), clock 30, endpoint 311693960 + 387420489 z. -/
def route762 : Chain :=
  ⟨⟨7774781266, 9663676416⟩, 30, [], 30⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7774781266 9663676416 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 6748975 (mod 8388608): B = 7774819282 (mod 9663676416), clock 30, endpoint 103898495 + 129140163 z. -/
def route763 : Chain :=
  ⟨⟨7774819282, 9663676416⟩, 30, [], 30⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7774819282 9663676416 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 6749138 (mod 8388608): B = 7775007058 (mod 9663676416), clock 30, endpoint 2805327101 + 3486784401 z. -/
def route764 : Chain :=
  ⟨⟨7775007058, 9663676416⟩, 30, [], 30⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7775007058 9663676416 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 6749140 (mod 8388608): B = 7775009362 (mod 9663676416), clock 30, endpoint 311703104 + 387420489 z. -/
def route765 : Chain :=
  ⟨⟨7775009362, 9663676416⟩, 30, [], 30⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7775009362 9663676416 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 6749144 (mod 8388608): B = 7775013970 (mod 9663676416), clock 30, endpoint 935109866 + 1162261467 z. -/
def route766 : Chain :=
  ⟨⟨7775013970, 9663676416⟩, 30, [], 30⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7775013970 9663676416 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 6749322 (mod 8388608): B = 7775219026 (mod 9663676416), clock 30, endpoint 311711510 + 387420489 z. -/
def route767 : Chain :=
  ⟨⟨7775219026, 9663676416⟩, 30, [], 30⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7775219026 9663676416 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 6749390 (mod 8388608): B = 7775297362 (mod 9663676416), clock 30, endpoint 935143949 + 1162261467 z. -/
def route768 : Chain :=
  ⟨⟨7775297362, 9663676416⟩, 30, [], 30⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7775297362 9663676416 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 6749431 (mod 8388608): B = 7775344594 (mod 9663676416), clock 30, endpoint 103905515 + 129140163 z. -/
def route769 : Chain :=
  ⟨⟨7775344594, 9663676416⟩, 30, [], 30⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7775344594 9663676416 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 6749482 (mod 8388608): B = 7775403346 (mod 9663676416), clock 30, endpoint 311718899 + 387420489 z. -/
def route770 : Chain :=
  ⟨⟨7775403346, 9663676416⟩, 30, [], 30⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7775403346 9663676416 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 6749938 (mod 8388608): B = 7775928658 (mod 9663676416), clock 30, endpoint 311739959 + 387420489 z. -/
def route771 : Chain :=
  ⟨⟨7775928658, 9663676416⟩, 30, [], 30⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7775928658 9663676416 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 6750128 (mod 8388608): B = 7776147538 (mod 9663676416), clock 30, endpoint 311748734 + 387420489 z. -/
def route772 : Chain :=
  ⟨⟨7776147538, 9663676416⟩, 30, [], 30⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7776147538 9663676416 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 6750193 (mod 8388608): B = 7776222418 (mod 9663676416), clock 30, endpoint 935255207 + 1162261467 z. -/
def route773 : Chain :=
  ⟨⟨7776222418, 9663676416⟩, 30, [], 30⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7776222418 9663676416 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 6750231 (mod 8388608): B = 7776266194 (mod 9663676416), clock 30, endpoint 935260472 + 1162261467 z. -/
def route774 : Chain :=
  ⟨⟨7776266194, 9663676416⟩, 30, [], 30⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7776266194 9663676416 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 6750405 (mod 8388608): B = 7776466642 (mod 9663676416), clock 30, endpoint 935284583 + 1162261467 z. -/
def route775 : Chain :=
  ⟨⟨7776466642, 9663676416⟩, 30, [], 30⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7776466642 9663676416 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 6750799 (mod 8388608): B = 7776920530 (mod 9663676416), clock 30, endpoint 103926575 + 129140163 z. -/
def route776 : Chain :=
  ⟨⟨7776920530, 9663676416⟩, 30, [], 30⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7776920530 9663676416 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 6751095 (mod 8388608): B = 7777261522 (mod 9663676416), clock 30, endpoint 34643711 + 43046721 z. -/
def route777 : Chain :=
  ⟨⟨7777261522, 9663676416⟩, 30, [], 30⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7777261522 9663676416 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 6751234 (mod 8388608): B = 7777421650 (mod 9663676416), clock 30, endpoint 935399441 + 1162261467 z. -/
def route778 : Chain :=
  ⟨⟨7777421650, 9663676416⟩, 30, [], 30⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7777421650 9663676416 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 6751704 (mod 8388608): B = 7777963090 (mod 9663676416), clock 30, endpoint 103940507 + 129140163 z. -/
def route779 : Chain :=
  ⟨⟨7777963090, 9663676416⟩, 30, [], 30⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7777963090 9663676416 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 6751903 (mod 8388608): B = 7778192338 (mod 9663676416), clock 30, endpoint 935492132 + 1162261467 z. -/
def route780 : Chain :=
  ⟨⟨7778192338, 9663676416⟩, 30, [], 30⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7778192338 9663676416 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 6752007 (mod 8388608): B = 7778312146 (mod 9663676416), clock 30, endpoint 935506541 + 1162261467 z. -/
def route781 : Chain :=
  ⟨⟨7778312146, 9663676416⟩, 30, [], 30⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7778312146 9663676416 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 6752240 (mod 8388608): B = 7778580562 (mod 9663676416), clock 30, endpoint 935538824 + 1162261467 z. -/
def route782 : Chain :=
  ⟨⟨7778580562, 9663676416⟩, 30, [], 30⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7778580562 9663676416 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 6752388 (mod 8388608): B = 7778751058 (mod 9663676416), clock 30, endpoint 103951037 + 129140163 z. -/
def route783 : Chain :=
  ⟨⟨7778751058, 9663676416⟩, 30, [], 30⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7778751058 9663676416 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 6752564 (mod 8388608): B = 7778953810 (mod 9663676416), clock 30, endpoint 935583716 + 1162261467 z. -/
def route784 : Chain :=
  ⟨⟨7778953810, 9663676416⟩, 30, [], 30⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7778953810 9663676416 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 6752866 (mod 8388608): B = 7779301714 (mod 9663676416), clock 30, endpoint 935625557 + 1162261467 z. -/
def route785 : Chain :=
  ⟨⟨7779301714, 9663676416⟩, 30, [], 30⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7779301714 9663676416 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 6752904 (mod 8388608): B = 7779345490 (mod 9663676416), clock 30, endpoint 935630822 + 1162261467 z. -/
def route786 : Chain :=
  ⟨⟨7779345490, 9663676416⟩, 30, [], 30⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7779345490 9663676416 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 6753002 (mod 8388608): B = 7779458386 (mod 9663676416), clock 30, endpoint 935644400 + 1162261467 z. -/
def route787 : Chain :=
  ⟨⟨7779458386, 9663676416⟩, 30, [], 30⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7779458386 9663676416 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 6753034 (mod 8388608): B = 7779495250 (mod 9663676416), clock 30, endpoint 103960982 + 129140163 z. -/
def route788 : Chain :=
  ⟨⟨7779495250, 9663676416⟩, 30, [], 30⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7779495250 9663676416 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 6753583 (mod 8388608): B = 7780127698 (mod 9663676416), clock 30, endpoint 75793716839 + 94143178827 z. -/
def route789 : Chain :=
  ⟨⟨7780127698, 9663676416⟩, 30, [], 30⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7780127698 9663676416 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 6753754 (mod 8388608): B = 7780324690 (mod 9663676416), clock 30, endpoint 2807245775 + 3486784401 z. -/
def route790 : Chain :=
  ⟨⟨7780324690, 9663676416⟩, 30, [], 30⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7780324690 9663676416 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 6754951 (mod 8388608): B = 7781703634 (mod 9663676416), clock 30, endpoint 8423229953 + 10460353203 z. -/
def route791 : Chain :=
  ⟨⟨7781703634, 9663676416⟩, 30, [], 30⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7781703634 9663676416 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 6755243 (mod 8388608): B = 7782040018 (mod 9663676416), clock 30, endpoint 311984966 + 387420489 z. -/
def route792 : Chain :=
  ⟨⟨7782040018, 9663676416⟩, 30, [], 30⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7782040018 9663676416 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 6756863 (mod 8388608): B = 7783906258 (mod 9663676416), clock 30, endpoint 936179351 + 1162261467 z. -/
def route793 : Chain :=
  ⟨⟨7783906258, 9663676416⟩, 30, [], 30⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7783906258 9663676416 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 6756969 (mod 8388608): B = 7784028370 (mod 9663676416), clock 30, endpoint 2808582113 + 3486784401 z. -/
def route794 : Chain :=
  ⟨⟨7784028370, 9663676416⟩, 30, [], 30⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7784028370 9663676416 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 6757031 (mod 8388608): B = 7784099794 (mod 9663676416), clock 30, endpoint 936202628 + 1162261467 z. -/
def route795 : Chain :=
  ⟨⟨7784099794, 9663676416⟩, 30, [], 30⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7784099794 9663676416 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 6757143 (mod 8388608): B = 7784228818 (mod 9663676416), clock 30, endpoint 312072716 + 387420489 z. -/
def route796 : Chain :=
  ⟨⟨7784228818, 9663676416⟩, 30, [], 30⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7784228818 9663676416 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 6757155 (mod 8388608): B = 7784242642 (mod 9663676416), clock 30, endpoint 936219809 + 1162261467 z. -/
def route797 : Chain :=
  ⟨⟨7784242642, 9663676416⟩, 30, [], 30⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7784242642 9663676416 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 6757178 (mod 8388608): B = 7784269138 (mod 9663676416), clock 30, endpoint 936222995 + 1162261467 z. -/
def route798 : Chain :=
  ⟨⟨7784269138, 9663676416⟩, 30, [], 30⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7784269138 9663676416 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 6757406 (mod 8388608): B = 7784531794 (mod 9663676416), clock 30, endpoint 936254585 + 1162261467 z. -/
def route799 : Chain :=
  ⟨⟨7784531794, 9663676416⟩, 30, [], 30⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7784531794 9663676416 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 6757911 (mod 8388608): B = 7785113554 (mod 9663676416), clock 30, endpoint 312108185 + 387420489 z. -/
def route800 : Chain :=
  ⟨⟨7785113554, 9663676416⟩, 30, [], 30⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7785113554 9663676416 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 6757976 (mod 8388608): B = 7785188434 (mod 9663676416), clock 30, endpoint 936333560 + 1162261467 z. -/
def route801 : Chain :=
  ⟨⟨7785188434, 9663676416⟩, 30, [], 30⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7785188434 9663676416 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 6758356 (mod 8388608): B = 7785626194 (mod 9663676416), clock 30, endpoint 936386210 + 1162261467 z. -/
def route802 : Chain :=
  ⟨⟨7785626194, 9663676416⟩, 30, [], 30⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7785626194 9663676416 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 6758360 (mod 8388608): B = 7785630802 (mod 9663676416), clock 30, endpoint 2809160291 + 3486784401 z. -/
def route803 : Chain :=
  ⟨⟨7785630802, 9663676416⟩, 30, [], 30⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7785630802 9663676416 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 6758367 (mod 8388608): B = 7785638866 (mod 9663676416), clock 30, endpoint 312129245 + 387420489 z. -/
def route804 : Chain :=
  ⟨⟨7785638866, 9663676416⟩, 30, [], 30⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7785638866 9663676416 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 6758465 (mod 8388608): B = 7785751762 (mod 9663676416), clock 30, endpoint 936401312 + 1162261467 z. -/
def route805 : Chain :=
  ⟨⟨7785751762, 9663676416⟩, 30, [], 30⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7785751762 9663676416 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 6758751 (mod 8388608): B = 7786081234 (mod 9663676416), clock 30, endpoint 936440939 + 1162261467 z. -/
def route806 : Chain :=
  ⟨⟨7786081234, 9663676416⟩, 30, [], 30⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7786081234 9663676416 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 6758789 (mod 8388608): B = 7786125010 (mod 9663676416), clock 30, endpoint 936446204 + 1162261467 z. -/
def route807 : Chain :=
  ⟨⟨7786125010, 9663676416⟩, 30, [], 30⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7786125010 9663676416 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 6758921 (mod 8388608): B = 7786277074 (mod 9663676416), clock 30, endpoint 936464492 + 1162261467 z. -/
def route808 : Chain :=
  ⟨⟨7786277074, 9663676416⟩, 30, [], 30⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7786277074 9663676416 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 6759150 (mod 8388608): B = 7786540882 (mod 9663676416), clock 30, endpoint 312165407 + 387420489 z. -/
def route809 : Chain :=
  ⟨⟨7786540882, 9663676416⟩, 30, [], 30⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7786540882 9663676416 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 6759247 (mod 8388608): B = 7786652626 (mod 9663676416), clock 30, endpoint 312169889 + 387420489 z. -/
def route810 : Chain :=
  ⟨⟨7786652626, 9663676416⟩, 30, [], 30⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7786652626 9663676416 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 6759283 (mod 8388608): B = 7786694098 (mod 9663676416), clock 30, endpoint 936514649 + 1162261467 z. -/
def route811 : Chain :=
  ⟨⟨7786694098, 9663676416⟩, 30, [], 30⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7786694098 9663676416 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 6759378 (mod 8388608): B = 7786803538 (mod 9663676416), clock 30, endpoint 312175937 + 387420489 z. -/
def route812 : Chain :=
  ⟨⟨7786803538, 9663676416⟩, 30, [], 30⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7786803538 9663676416 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 6759410 (mod 8388608): B = 7786840402 (mod 9663676416), clock 30, endpoint 936532244 + 1162261467 z. -/
def route813 : Chain :=
  ⟨⟨7786840402, 9663676416⟩, 30, [], 30⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7786840402 9663676416 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 6759529 (mod 8388608): B = 7786977490 (mod 9663676416), clock 30, endpoint 936548732 + 1162261467 z. -/
def route814 : Chain :=
  ⟨⟨7786977490, 9663676416⟩, 30, [], 30⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7786977490 9663676416 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 6760062 (mod 8388608): B = 7787591506 (mod 9663676416), clock 30, endpoint 312207527 + 387420489 z. -/
def route815 : Chain :=
  ⟨⟨7787591506, 9663676416⟩, 30, [], 30⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7787591506 9663676416 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 6760191 (mod 8388608): B = 7787740114 (mod 9663676416), clock 30, endpoint 312213485 + 387420489 z. -/
def route816 : Chain :=
  ⟨⟨7787740114, 9663676416⟩, 30, [], 30⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7787740114 9663676416 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 6760218 (mod 8388608): B = 7787771218 (mod 9663676416), clock 30, endpoint 2809932581 + 3486784401 z. -/
def route817 : Chain :=
  ⟨⟨7787771218, 9663676416⟩, 30, [], 30⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7787771218 9663676416 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 6760254 (mod 8388608): B = 7787812690 (mod 9663676416), clock 30, endpoint 104072132 + 129140163 z. -/
def route818 : Chain :=
  ⟨⟨7787812690, 9663676416⟩, 30, [], 30⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7787812690 9663676416 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 6760817 (mod 8388608): B = 7788461266 (mod 9663676416), clock 30, endpoint 104080799 + 129140163 z. -/
def route819 : Chain :=
  ⟨⟨7788461266, 9663676416⟩, 30, [], 30⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7788461266 9663676416 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 6761278 (mod 8388608): B = 7788992338 (mod 9663676416), clock 30, endpoint 2810373185 + 3486784401 z. -/
def route820 : Chain :=
  ⟨⟨7788992338, 9663676416⟩, 30, [], 30⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7788992338 9663676416 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 6761393 (mod 8388608): B = 7789124818 (mod 9663676416), clock 30, endpoint 936806993 + 1162261467 z. -/
def route821 : Chain :=
  ⟨⟨7789124818, 9663676416⟩, 30, [], 30⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7789124818 9663676416 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 6761455 (mod 8388608): B = 7789196242 (mod 9663676416), clock 30, endpoint 34696874 + 43046721 z. -/
def route822 : Chain :=
  ⟨⟨7789196242, 9663676416⟩, 30, [], 30⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7789196242 9663676416 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 6761463 (mod 8388608): B = 7789205458 (mod 9663676416), clock 30, endpoint 104090744 + 129140163 z. -/
def route823 : Chain :=
  ⟨⟨7789205458, 9663676416⟩, 30, [], 30⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7789205458 9663676416 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 6761523 (mod 8388608): B = 7789274578 (mod 9663676416), clock 30, endpoint 936825005 + 1162261467 z. -/
def route824 : Chain :=
  ⟨⟨7789274578, 9663676416⟩, 30, [], 30⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7789274578 9663676416 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 6761735 (mod 8388608): B = 7789518802 (mod 9663676416), clock 30, endpoint 936854378 + 1162261467 z. -/
def route825 : Chain :=
  ⟨⟨7789518802, 9663676416⟩, 30, [], 30⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7789518802 9663676416 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 6761751 (mod 8388608): B = 7789537234 (mod 9663676416), clock 30, endpoint 936856595 + 1162261467 z. -/
def route826 : Chain :=
  ⟨⟨7789537234, 9663676416⟩, 30, [], 30⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7789537234 9663676416 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 6762836 (mod 8388608): B = 7790787154 (mod 9663676416), clock 30, endpoint 312335642 + 387420489 z. -/
def route827 : Chain :=
  ⟨⟨7790787154, 9663676416⟩, 30, [], 30⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7790787154 9663676416 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 6763071 (mod 8388608): B = 7791057874 (mod 9663676416), clock 30, endpoint 937039484 + 1162261467 z. -/
def route828 : Chain :=
  ⟨⟨7791057874, 9663676416⟩, 30, [], 30⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7791057874 9663676416 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 6763674 (mod 8388608): B = 7791752530 (mod 9663676416), clock 30, endpoint 937123031 + 1162261467 z. -/
def route829 : Chain :=
  ⟨⟨7791752530, 9663676416⟩, 30, [], 30⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7791752530 9663676416 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 6764030 (mod 8388608): B = 7792162642 (mod 9663676416), clock 30, endpoint 2811517067 + 3486784401 z. -/
def route830 : Chain :=
  ⟨⟨7792162642, 9663676416⟩, 30, [], 30⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7792162642 9663676416 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 6764266 (mod 8388608): B = 7792434514 (mod 9663676416), clock 30, endpoint 937205054 + 1162261467 z. -/
def route831 : Chain :=
  ⟨⟨7792434514, 9663676416⟩, 30, [], 30⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7792434514 9663676416 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 6764288 (mod 8388608): B = 7792459858 (mod 9663676416), clock 30, endpoint 312402701 + 387420489 z. -/
def route832 : Chain :=
  ⟨⟨7792459858, 9663676416⟩, 30, [], 30⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7792459858 9663676416 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 6764546 (mod 8388608): B = 7792757074 (mod 9663676416), clock 30, endpoint 312414617 + 387420489 z. -/
def route833 : Chain :=
  ⟨⟨7792757074, 9663676416⟩, 30, [], 30⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7792757074 9663676416 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 6764933 (mod 8388608): B = 7793202898 (mod 9663676416), clock 30, endpoint 312432491 + 387420489 z. -/
def route834 : Chain :=
  ⟨⟨7793202898, 9663676416⟩, 30, [], 30⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7793202898 9663676416 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 6764951 (mod 8388608): B = 7793223634 (mod 9663676416), clock 30, endpoint 8435699660 + 10460353203 z. -/
def route835 : Chain :=
  ⟨⟨7793223634, 9663676416⟩, 30, [], 30⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7793223634 9663676416 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 6765314 (mod 8388608): B = 7793641810 (mod 9663676416), clock 30, endpoint 312450086 + 387420489 z. -/
def route836 : Chain :=
  ⟨⟨7793641810, 9663676416⟩, 30, [], 30⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7793641810 9663676416 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 6765491 (mod 8388608): B = 7793845714 (mod 9663676416), clock 30, endpoint 104152754 + 129140163 z. -/
def route837 : Chain :=
  ⟨⟨7793845714, 9663676416⟩, 30, [], 30⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7793845714 9663676416 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 6765574 (mod 8388608): B = 7793941330 (mod 9663676416), clock 30, endpoint 104154032 + 129140163 z. -/
def route838 : Chain :=
  ⟨⟨7793941330, 9663676416⟩, 30, [], 30⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7793941330 9663676416 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 6765798 (mod 8388608): B = 7794199378 (mod 9663676416), clock 30, endpoint 312472439 + 387420489 z. -/
def route839 : Chain :=
  ⟨⟨7794199378, 9663676416⟩, 30, [], 30⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7794199378 9663676416 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 6765800 (mod 8388608): B = 7794201682 (mod 9663676416), clock 30, endpoint 312472532 + 387420489 z. -/
def route840 : Chain :=
  ⟨⟨7794201682, 9663676416⟩, 30, [], 30⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7794201682 9663676416 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 6765926 (mod 8388608): B = 7794346834 (mod 9663676416), clock 30, endpoint 937435052 + 1162261467 z. -/
def route841 : Chain :=
  ⟨⟨7794346834, 9663676416⟩, 30, [], 30⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7794346834 9663676416 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 6765959 (mod 8388608): B = 7794384850 (mod 9663676416), clock 30, endpoint 312479876 + 387420489 z. -/
def route842 : Chain :=
  ⟨⟨7794384850, 9663676416⟩, 30, [], 30⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7794384850 9663676416 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 6766237 (mod 8388608): B = 7794705106 (mod 9663676416), clock 30, endpoint 937478144 + 1162261467 z. -/
def route843 : Chain :=
  ⟨⟨7794705106, 9663676416⟩, 30, [], 30⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7794705106 9663676416 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 6766350 (mod 8388608): B = 7794835282 (mod 9663676416), clock 30, endpoint 34721993 + 43046721 z. -/
def route844 : Chain :=
  ⟨⟨7794835282, 9663676416⟩, 30, [], 30⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7794835282 9663676416 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 6766671 (mod 8388608): B = 7795205074 (mod 9663676416), clock 30, endpoint 937538273 + 1162261467 z. -/
def route845 : Chain :=
  ⟨⟨7795205074, 9663676416⟩, 30, [], 30⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7795205074 9663676416 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 6767536 (mod 8388608): B = 7796201554 (mod 9663676416), clock 30, endpoint 104184236 + 129140163 z. -/
def route846 : Chain :=
  ⟨⟨7796201554, 9663676416⟩, 30, [], 30⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7796201554 9663676416 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 6767731 (mod 8388608): B = 7796426194 (mod 9663676416), clock 30, endpoint 312561713 + 387420489 z. -/
def route847 : Chain :=
  ⟨⟨7796426194, 9663676416⟩, 30, [], 30⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7796426194 9663676416 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 6768622 (mod 8388608): B = 7797452626 (mod 9663676416), clock 30, endpoint 937808588 + 1162261467 z. -/
def route848 : Chain :=
  ⟨⟨7797452626, 9663676416⟩, 30, [], 30⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7797452626 9663676416 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 6768750 (mod 8388608): B = 7797600082 (mod 9663676416), clock 30, endpoint 2813478968 + 3486784401 z. -/
def route849 : Chain :=
  ⟨⟨7797600082, 9663676416⟩, 30, [], 30⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7797600082 9663676416 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 6769138 (mod 8388608): B = 7798047058 (mod 9663676416), clock 30, endpoint 937880081 + 1162261467 z. -/
def route850 : Chain :=
  ⟨⟨7798047058, 9663676416⟩, 30, [], 30⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7798047058 9663676416 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 6769154 (mod 8388608): B = 7798065490 (mod 9663676416), clock 30, endpoint 937882298 + 1162261467 z. -/
def route851 : Chain :=
  ⟨⟨7798065490, 9663676416⟩, 30, [], 30⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7798065490 9663676416 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 6769474 (mod 8388608): B = 7798434130 (mod 9663676416), clock 30, endpoint 104214071 + 129140163 z. -/
def route852 : Chain :=
  ⟨⟨7798434130, 9663676416⟩, 30, [], 30⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7798434130 9663676416 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 6769480 (mod 8388608): B = 7798441042 (mod 9663676416), clock 30, endpoint 937927466 + 1162261467 z. -/
def route853 : Chain :=
  ⟨⟨7798441042, 9663676416⟩, 30, [], 30⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7798441042 9663676416 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 6771330 (mod 8388608): B = 7800572242 (mod 9663676416), clock 30, endpoint 2814551363 + 3486784401 z. -/
def route854 : Chain :=
  ⟨⟨7800572242, 9663676416⟩, 30, [], 30⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7800572242 9663676416 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 6771526 (mod 8388608): B = 7800798034 (mod 9663676416), clock 30, endpoint 104245661 + 129140163 z. -/
def route855 : Chain :=
  ⟨⟨7800798034, 9663676416⟩, 30, [], 30⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7800798034 9663676416 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 6771642 (mod 8388608): B = 7800931666 (mod 9663676416), clock 30, endpoint 938227016 + 1162261467 z. -/
def route856 : Chain :=
  ⟨⟨7800931666, 9663676416⟩, 30, [], 30⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7800931666 9663676416 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 6772759 (mod 8388608): B = 7802218450 (mod 9663676416), clock 30, endpoint 938381780 + 1162261467 z. -/
def route857 : Chain :=
  ⟨⟨7802218450, 9663676416⟩, 30, [], 30⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7802218450 9663676416 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 6772801 (mod 8388608): B = 7802266834 (mod 9663676416), clock 30, endpoint 2815162796 + 3486784401 z. -/
def route858 : Chain :=
  ⟨⟨7802266834, 9663676416⟩, 30, [], 30⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7802266834 9663676416 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 6772975 (mod 8388608): B = 7802467282 (mod 9663676416), clock 30, endpoint 312803903 + 387420489 z. -/
def route859 : Chain :=
  ⟨⟨7802467282, 9663676416⟩, 30, [], 30⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7802467282 9663676416 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 6773287 (mod 8388608): B = 7802826706 (mod 9663676416), clock 30, endpoint 312818312 + 387420489 z. -/
def route860 : Chain :=
  ⟨⟨7802826706, 9663676416⟩, 30, [], 30⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7802826706 9663676416 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 6773525 (mod 8388608): B = 7803100882 (mod 9663676416), clock 30, endpoint 34758812 + 43046721 z. -/
def route861 : Chain :=
  ⟨⟨7803100882, 9663676416⟩, 30, [], 30⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7803100882 9663676416 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 6773545 (mod 8388608): B = 7803123922 (mod 9663676416), clock 30, endpoint 312830228 + 387420489 z. -/
def route862 : Chain :=
  ⟨⟨7803123922, 9663676416⟩, 30, [], 30⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7803123922 9663676416 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 6773656 (mod 8388608): B = 7803251794 (mod 9663676416), clock 30, endpoint 938506061 + 1162261467 z. -/
def route863 : Chain :=
  ⟨⟨7803251794, 9663676416⟩, 30, [], 30⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7803251794 9663676416 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 6773895 (mod 8388608): B = 7803527122 (mod 9663676416), clock 30, endpoint 312846392 + 387420489 z. -/
def route864 : Chain :=
  ⟨⟨7803527122, 9663676416⟩, 30, [], 30⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7803527122 9663676416 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 6773960 (mod 8388608): B = 7803602002 (mod 9663676416), clock 30, endpoint 938548181 + 1162261467 z. -/
def route865 : Chain :=
  ⟨⟨7803602002, 9663676416⟩, 30, [], 30⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7803602002 9663676416 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 6774437 (mod 8388608): B = 7804151506 (mod 9663676416), clock 30, endpoint 34763492 + 43046721 z. -/
def route866 : Chain :=
  ⟨⟨7804151506, 9663676416⟩, 30, [], 30⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7804151506 9663676416 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 6774617 (mod 8388608): B = 7804358866 (mod 9663676416), clock 30, endpoint 312879737 + 387420489 z. -/
def route867 : Chain :=
  ⟨⟨7804358866, 9663676416⟩, 30, [], 30⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7804358866 9663676416 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 6774799 (mod 8388608): B = 7804568530 (mod 9663676416), clock 30, endpoint 312888143 + 387420489 z. -/
def route868 : Chain :=
  ⟨⟨7804568530, 9663676416⟩, 30, [], 30⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7804568530 9663676416 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 6775242 (mod 8388608): B = 7805078866 (mod 9663676416), clock 30, endpoint 938725805 + 1162261467 z. -/
def route869 : Chain :=
  ⟨⟨7805078866, 9663676416⟩, 30, [], 30⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7805078866 9663676416 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 6775255 (mod 8388608): B = 7805093842 (mod 9663676416), clock 30, endpoint 312909203 + 387420489 z. -/
def route870 : Chain :=
  ⟨⟨7805093842, 9663676416⟩, 30, [], 30⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7805093842 9663676416 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 6775323 (mod 8388608): B = 7805172178 (mod 9663676416), clock 30, endpoint 938737028 + 1162261467 z. -/
def route871 : Chain :=
  ⟨⟨7805172178, 9663676416⟩, 30, [], 30⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7805172178 9663676416 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 6775438 (mod 8388608): B = 7805304658 (mod 9663676416), clock 30, endpoint 312917654 + 387420489 z. -/
def route872 : Chain :=
  ⟨⟨7805304658, 9663676416⟩, 30, [], 30⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7805304658 9663676416 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 6775512 (mod 8388608): B = 7805389906 (mod 9663676416), clock 30, endpoint 2816289641 + 3486784401 z. -/
def route873 : Chain :=
  ⟨⟨7805389906, 9663676416⟩, 30, [], 30⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7805389906 9663676416 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 6775859 (mod 8388608): B = 7805789650 (mod 9663676416), clock 30, endpoint 2816433875 + 3486784401 z. -/
def route874 : Chain :=
  ⟨⟨7805789650, 9663676416⟩, 30, [], 30⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7805789650 9663676416 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 6776040 (mod 8388608): B = 7805998162 (mod 9663676416), clock 30, endpoint 938836370 + 1162261467 z. -/
def route875 : Chain :=
  ⟨⟨7805998162, 9663676416⟩, 30, [], 30⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7805998162 9663676416 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 6776055 (mod 8388608): B = 7806015442 (mod 9663676416), clock 30, endpoint 104315384 + 129140163 z. -/
def route876 : Chain :=
  ⟨⟨7806015442, 9663676416⟩, 30, [], 30⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7806015442 9663676416 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 6776255 (mod 8388608): B = 7806245842 (mod 9663676416), clock 30, endpoint 938866160 + 1162261467 z. -/
def route877 : Chain :=
  ⟨⟨7806245842, 9663676416⟩, 30, [], 30⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7806245842 9663676416 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 6776293 (mod 8388608): B = 7806289618 (mod 9663676416), clock 30, endpoint 938871425 + 1162261467 z. -/
def route878 : Chain :=
  ⟨⟨7806289618, 9663676416⟩, 30, [], 30⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7806289618 9663676416 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 6776491 (mod 8388608): B = 7806517714 (mod 9663676416), clock 30, endpoint 938898857 + 1162261467 z. -/
def route879 : Chain :=
  ⟨⟨7806517714, 9663676416⟩, 30, [], 30⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7806517714 9663676416 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 6776681 (mod 8388608): B = 7806736594 (mod 9663676416), clock 30, endpoint 938925182 + 1162261467 z. -/
def route880 : Chain :=
  ⟨⟨7806736594, 9663676416⟩, 30, [], 30⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7806736594 9663676416 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 6777067 (mod 8388608): B = 7807181266 (mod 9663676416), clock 30, endpoint 104330963 + 129140163 z. -/
def route881 : Chain :=
  ⟨⟨7807181266, 9663676416⟩, 30, [], 30⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7807181266 9663676416 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 6777567 (mod 8388608): B = 7807757266 (mod 9663676416), clock 30, endpoint 939047939 + 1162261467 z. -/
def route882 : Chain :=
  ⟨⟨7807757266, 9663676416⟩, 30, [], 30⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7807757266 9663676416 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 6777616 (mod 8388608): B = 7807813714 (mod 9663676416), clock 30, endpoint 8451492554 + 10460353203 z. -/
def route883 : Chain :=
  ⟨⟨7807813714, 9663676416⟩, 30, [], 30⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7807813714 9663676416 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 6777751 (mod 8388608): B = 7807969234 (mod 9663676416), clock 30, endpoint 104341493 + 129140163 z. -/
def route884 : Chain :=
  ⟨⟨7807969234, 9663676416⟩, 30, [], 30⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7807969234 9663676416 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 6777858 (mod 8388608): B = 7808092498 (mod 9663676416), clock 30, endpoint 2817264773 + 3486784401 z. -/
def route885 : Chain :=
  ⟨⟨7808092498, 9663676416⟩, 30, [], 30⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7808092498 9663676416 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 6777903 (mod 8388608): B = 7808144338 (mod 9663676416), clock 30, endpoint 104343833 + 129140163 z. -/
def route886 : Chain :=
  ⟨⟨7808144338, 9663676416⟩, 30, [], 30⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7808144338 9663676416 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 6778039 (mod 8388608): B = 7808301010 (mod 9663676416), clock 30, endpoint 25356060056 + 31381059609 z. -/
def route887 : Chain :=
  ⟨⟨7808301010, 9663676416⟩, 30, [], 30⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7808301010 9663676416 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 6778115 (mod 8388608): B = 7808388562 (mod 9663676416), clock 30, endpoint 939123866 + 1162261467 z. -/
def route888 : Chain :=
  ⟨⟨7808388562, 9663676416⟩, 30, [], 30⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7808388562 9663676416 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 6778245 (mod 8388608): B = 7808538322 (mod 9663676416), clock 30, endpoint 104349098 + 129140163 z. -/
def route889 : Chain :=
  ⟨⟨7808538322, 9663676416⟩, 30, [], 30⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7808538322 9663676416 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 6778359 (mod 8388608): B = 7808669650 (mod 9663676416), clock 30, endpoint 104350853 + 129140163 z. -/
def route890 : Chain :=
  ⟨⟨7808669650, 9663676416⟩, 30, [], 30⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7808669650 9663676416 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 6778972 (mod 8388608): B = 7809375826 (mod 9663676416), clock 30, endpoint 313080869 + 387420489 z. -/
def route891 : Chain :=
  ⟨⟨7809375826, 9663676416⟩, 30, [], 30⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7809375826 9663676416 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 6778993 (mod 8388608): B = 7809400018 (mod 9663676416), clock 30, endpoint 2817736544 + 3486784401 z. -/
def route892 : Chain :=
  ⟨⟨7809400018, 9663676416⟩, 30, [], 30⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7809400018 9663676416 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 6779271 (mod 8388608): B = 7809720274 (mod 9663676416), clock 30, endpoint 104364893 + 129140163 z. -/
def route893 : Chain :=
  ⟨⟨7809720274, 9663676416⟩, 30, [], 30⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7809720274 9663676416 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 6779283 (mod 8388608): B = 7809734098 (mod 9663676416), clock 30, endpoint 313095233 + 387420489 z. -/
def route894 : Chain :=
  ⟨⟨7809734098, 9663676416⟩, 30, [], 30⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7809734098 9663676416 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 6779335 (mod 8388608): B = 7809794002 (mod 9663676416), clock 30, endpoint 2817878699 + 3486784401 z. -/
def route895 : Chain :=
  ⟨⟨7809794002, 9663676416⟩, 30, [], 30⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7809794002 9663676416 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 6779410 (mod 8388608): B = 7809880402 (mod 9663676416), clock 30, endpoint 2817909872 + 3486784401 z. -/
def route896 : Chain :=
  ⟨⟨7809880402, 9663676416⟩, 30, [], 30⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7809880402 9663676416 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 6779497 (mod 8388608): B = 7809980626 (mod 9663676416), clock 30, endpoint 2817946037 + 3486784401 z. -/
def route897 : Chain :=
  ⟨⟨7809980626, 9663676416⟩, 30, [], 30⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7809980626 9663676416 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 6779499 (mod 8388608): B = 7809982930 (mod 9663676416), clock 30, endpoint 104368403 + 129140163 z. -/
def route898 : Chain :=
  ⟨⟨7809982930, 9663676416⟩, 30, [], 30⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7809982930 9663676416 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 6779862 (mod 8388608): B = 7810401106 (mod 9663676416), clock 30, endpoint 2818097750 + 3486784401 z. -/
def route899 : Chain :=
  ⟨⟨7810401106, 9663676416⟩, 30, [], 30⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7810401106 9663676416 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 6779886 (mod 8388608): B = 7810428754 (mod 9663676416), clock 30, endpoint 939369242 + 1162261467 z. -/
def route900 : Chain :=
  ⟨⟨7810428754, 9663676416⟩, 30, [], 30⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7810428754 9663676416 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 6780162 (mod 8388608): B = 7810746706 (mod 9663676416), clock 30, endpoint 939407483 + 1162261467 z. -/
def route901 : Chain :=
  ⟨⟨7810746706, 9663676416⟩, 30, [], 30⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7810746706 9663676416 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 6780804 (mod 8388608): B = 7811486290 (mod 9663676416), clock 30, endpoint 313165478 + 387420489 z. -/
def route902 : Chain :=
  ⟨⟨7811486290, 9663676416⟩, 30, [], 30⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7811486290 9663676416 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 6780880 (mod 8388608): B = 7811573842 (mod 9663676416), clock 30, endpoint 313168988 + 387420489 z. -/
def route903 : Chain :=
  ⟨⟨7811573842, 9663676416⟩, 30, [], 30⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7811573842 9663676416 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 6780994 (mod 8388608): B = 7811705170 (mod 9663676416), clock 30, endpoint 313174253 + 387420489 z. -/
def route904 : Chain :=
  ⟨⟨7811705170, 9663676416⟩, 30, [], 30⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7811705170 9663676416 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 6781077 (mod 8388608): B = 7811800786 (mod 9663676416), clock 30, endpoint 34797566 + 43046721 z. -/
def route905 : Chain :=
  ⟨⟨7811800786, 9663676416⟩, 30, [], 30⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7811800786 9663676416 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 6781222 (mod 8388608): B = 7811967826 (mod 9663676416), clock 30, endpoint 313184783 + 387420489 z. -/
def route906 : Chain :=
  ⟨⟨7811967826, 9663676416⟩, 30, [], 30⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7811967826 9663676416 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 6781553 (mod 8388608): B = 7812349138 (mod 9663676416), clock 30, endpoint 939600209 + 1162261467 z. -/
def route907 : Chain :=
  ⟨⟨7812349138, 9663676416⟩, 30, [], 30⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7812349138 9663676416 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 6781944 (mod 8388608): B = 7812799570 (mod 9663676416), clock 30, endpoint 313218128 + 387420489 z. -/
def route908 : Chain :=
  ⟨⟨7812799570, 9663676416⟩, 30, [], 30⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7812799570 9663676416 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 6782298 (mod 8388608): B = 7813207378 (mod 9663676416), clock 30, endpoint 939703430 + 1162261467 z. -/
def route909 : Chain :=
  ⟨⟨7813207378, 9663676416⟩, 30, [], 30⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7813207378 9663676416 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 6782430 (mod 8388608): B = 7813359442 (mod 9663676416), clock 30, endpoint 313240574 + 387420489 z. -/
def route910 : Chain :=
  ⟨⟨7813359442, 9663676416⟩, 30, [], 30⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7813359442 9663676416 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 6782503 (mod 8388608): B = 7813443538 (mod 9663676416), clock 30, endpoint 939731834 + 1162261467 z. -/
def route911 : Chain :=
  ⟨⟨7813443538, 9663676416⟩, 30, [], 30⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7813443538 9663676416 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 6782693 (mod 8388608): B = 7813662418 (mod 9663676416), clock 30, endpoint 939758159 + 1162261467 z. -/
def route912 : Chain :=
  ⟨⟨7813662418, 9663676416⟩, 30, [], 30⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7813662418 9663676416 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 6782704 (mod 8388608): B = 7813675090 (mod 9663676416), clock 30, endpoint 313253228 + 387420489 z. -/
def route913 : Chain :=
  ⟨⟨7813675090, 9663676416⟩, 30, [], 30⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7813675090 9663676416 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 6784970 (mod 8388608): B = 7816285522 (mod 9663676416), clock 30, endpoint 940073642 + 1162261467 z. -/
def route914 : Chain :=
  ⟨⟨7816285522, 9663676416⟩, 30, [], 30⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7816285522 9663676416 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 6785176 (mod 8388608): B = 7816522834 (mod 9663676416), clock 30, endpoint 940102184 + 1162261467 z. -/
def route915 : Chain :=
  ⟨⟨7816522834, 9663676416⟩, 30, [], 30⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7816522834 9663676416 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 6785368 (mod 8388608): B = 7816744018 (mod 9663676416), clock 30, endpoint 940128788 + 1162261467 z. -/
def route916 : Chain :=
  ⟨⟨7816744018, 9663676416⟩, 30, [], 30⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7816744018 9663676416 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 6785478 (mod 8388608): B = 7816870738 (mod 9663676416), clock 30, endpoint 313381343 + 387420489 z. -/
def route917 : Chain :=
  ⟨⟨7816870738, 9663676416⟩, 30, [], 30⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7816870738 9663676416 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 6785990 (mod 8388608): B = 7817460562 (mod 9663676416), clock 30, endpoint 104468330 + 129140163 z. -/
def route918 : Chain :=
  ⟨⟨7817460562, 9663676416⟩, 30, [], 30⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7817460562 9663676416 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 6786165 (mod 8388608): B = 7817662162 (mod 9663676416), clock 30, endpoint 34823675 + 43046721 z. -/
def route919 : Chain :=
  ⟨⟨7817662162, 9663676416⟩, 30, [], 30⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7817662162 9663676416 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 6786800 (mod 8388608): B = 7818393682 (mod 9663676416), clock 30, endpoint 313442399 + 387420489 z. -/
def route920 : Chain :=
  ⟨⟨7818393682, 9663676416⟩, 30, [], 30⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7818393682 9663676416 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 6786900 (mod 8388608): B = 7818508882 (mod 9663676416), clock 30, endpoint 2821023146 + 3486784401 z. -/
def route921 : Chain :=
  ⟨⟨7818508882, 9663676416⟩, 30, [], 30⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7818508882 9663676416 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 6787636 (mod 8388608): B = 7819356754 (mod 9663676416), clock 30, endpoint 940443023 + 1162261467 z. -/
def route922 : Chain :=
  ⟨⟨7819356754, 9663676416⟩, 30, [], 30⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7819356754 9663676416 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 6787935 (mod 8388608): B = 7819701202 (mod 9663676416), clock 30, endpoint 940484450 + 1162261467 z. -/
def route923 : Chain :=
  ⟨⟨7819701202, 9663676416⟩, 30, [], 30⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7819701202 9663676416 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 6788135 (mod 8388608): B = 7819931602 (mod 9663676416), clock 30, endpoint 940512161 + 1162261467 z. -/
def route924 : Chain :=
  ⟨⟨7819931602, 9663676416⟩, 30, [], 30⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7819931602 9663676416 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 6788401 (mod 8388608): B = 7820238034 (mod 9663676416), clock 30, endpoint 940549016 + 1162261467 z. -/
def route925 : Chain :=
  ⟨⟨7820238034, 9663676416⟩, 30, [], 30⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7820238034 9663676416 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 6788959 (mod 8388608): B = 7820880850 (mod 9663676416), clock 30, endpoint 313542110 + 387420489 z. -/
def route926 : Chain :=
  ⟨⟨7820880850, 9663676416⟩, 30, [], 30⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7820880850 9663676416 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 6789035 (mod 8388608): B = 7820968402 (mod 9663676416), clock 30, endpoint 313545620 + 387420489 z. -/
def route927 : Chain :=
  ⟨⟨7820968402, 9663676416⟩, 30, [], 30⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7820968402 9663676416 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 6789526 (mod 8388608): B = 7821534034 (mod 9663676416), clock 30, endpoint 940704887 + 1162261467 z. -/
def route928 : Chain :=
  ⟨⟨7821534034, 9663676416⟩, 30, [], 30⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7821534034 9663676416 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 6789721 (mod 8388608): B = 7821758674 (mod 9663676416), clock 30, endpoint 104525768 + 129140163 z. -/
def route929 : Chain :=
  ⟨⟨7821758674, 9663676416⟩, 30, [], 30⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7821758674 9663676416 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 6789944 (mod 8388608): B = 7822015570 (mod 9663676416), clock 30, endpoint 940762802 + 1162261467 z. -/
def route930 : Chain :=
  ⟨⟨7822015570, 9663676416⟩, 30, [], 30⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7822015570 9663676416 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 6790383 (mod 8388608): B = 7822521298 (mod 9663676416), clock 30, endpoint 34845320 + 43046721 z. -/
def route931 : Chain :=
  ⟨⟨7822521298, 9663676416⟩, 30, [], 30⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7822521298 9663676416 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 6790487 (mod 8388608): B = 7822641106 (mod 9663676416), clock 30, endpoint 313612679 + 387420489 z. -/
def route932 : Chain :=
  ⟨⟨7822641106, 9663676416⟩, 30, [], 30⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7822641106 9663676416 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 6790738 (mod 8388608): B = 7822930258 (mod 9663676416), clock 30, endpoint 313624271 + 387420489 z. -/
def route933 : Chain :=
  ⟨⟨7822930258, 9663676416⟩, 30, [], 30⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7822930258 9663676416 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 6791002 (mod 8388608): B = 7823234386 (mod 9663676416), clock 30, endpoint 2822728169 + 3486784401 z. -/
def route934 : Chain :=
  ⟨⟨7823234386, 9663676416⟩, 30, [], 30⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7823234386 9663676416 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 6791399 (mod 8388608): B = 7823691730 (mod 9663676416), clock 30, endpoint 313654799 + 387420489 z. -/
def route935 : Chain :=
  ⟨⟨7823691730, 9663676416⟩, 30, [], 30⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7823691730 9663676416 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 6792083 (mod 8388608): B = 7824479698 (mod 9663676416), clock 30, endpoint 313686389 + 387420489 z. -/
def route936 : Chain :=
  ⟨⟨7824479698, 9663676416⟩, 30, [], 30⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7824479698 9663676416 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 6792505 (mod 8388608): B = 7824965842 (mod 9663676416), clock 30, endpoint 941117636 + 1162261467 z. -/
def route937 : Chain :=
  ⟨⟨7824965842, 9663676416⟩, 30, [], 30⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7824965842 9663676416 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 6793073 (mod 8388608): B = 7825620178 (mod 9663676416), clock 30, endpoint 941196332 + 1162261467 z. -/
def route938 : Chain :=
  ⟨⟨7825620178, 9663676416⟩, 30, [], 30⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7825620178 9663676416 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 6793349 (mod 8388608): B = 7825938130 (mod 9663676416), clock 30, endpoint 941234573 + 1162261467 z. -/
def route939 : Chain :=
  ⟨⟨7825938130, 9663676416⟩, 30, [], 30⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7825938130 9663676416 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 6793583 (mod 8388608): B = 7826207698 (mod 9663676416), clock 30, endpoint 104585222 + 129140163 z. -/
def route940 : Chain :=
  ⟨⟨7826207698, 9663676416⟩, 30, [], 30⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7826207698 9663676416 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 6794728 (mod 8388608): B = 7827526738 (mod 9663676416), clock 30, endpoint 313808546 + 387420489 z. -/
def route941 : Chain :=
  ⟨⟨7827526738, 9663676416⟩, 30, [], 30⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7827526738 9663676416 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 6795184 (mod 8388608): B = 7828052050 (mod 9663676416), clock 30, endpoint 313829606 + 387420489 z. -/
def route942 : Chain :=
  ⟨⟨7828052050, 9663676416⟩, 30, [], 30⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7828052050 9663676416 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 6795222 (mod 8388608): B = 7828095826 (mod 9663676416), clock 30, endpoint 313831361 + 387420489 z. -/
def route943 : Chain :=
  ⟨⟨7828095826, 9663676416⟩, 30, [], 30⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7828095826 9663676416 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 6795329 (mod 8388608): B = 7828219090 (mod 9663676416), clock 30, endpoint 2824526720 + 3486784401 z. -/
def route944 : Chain :=
  ⟨⟨7828219090, 9663676416⟩, 30, [], 30⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7828219090 9663676416 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 6795447 (mod 8388608): B = 7828355026 (mod 9663676416), clock 30, endpoint 8473727297 + 10460353203 z. -/
def route945 : Chain :=
  ⟨⟨7828355026, 9663676416⟩, 30, [], 30⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7828355026 9663676416 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 6795566 (mod 8388608): B = 7828492114 (mod 9663676416), clock 30, endpoint 941541743 + 1162261467 z. -/
def route946 : Chain :=
  ⟨⟨7828492114, 9663676416⟩, 30, [], 30⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7828492114 9663676416 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 6795832 (mod 8388608): B = 7828798546 (mod 9663676416), clock 30, endpoint 941578598 + 1162261467 z. -/
def route947 : Chain :=
  ⟨⟨7828798546, 9663676416⟩, 30, [], 30⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7828798546 9663676416 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 6796027 (mod 8388608): B = 7829023186 (mod 9663676416), clock 30, endpoint 313868540 + 387420489 z. -/
def route948 : Chain :=
  ⟨⟨7829023186, 9663676416⟩, 30, [], 30⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7829023186 9663676416 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 6796792 (mod 8388608): B = 7829904466 (mod 9663676416), clock 30, endpoint 941711609 + 1162261467 z. -/
def route949 : Chain :=
  ⟨⟨7829904466, 9663676416⟩, 30, [], 30⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7829904466 9663676416 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 6796824 (mod 8388608): B = 7829941330 (mod 9663676416), clock 30, endpoint 2825148125 + 3486784401 z. -/
def route950 : Chain :=
  ⟨⟨7829941330, 9663676416⟩, 30, [], 30⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7829941330 9663676416 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 6796894 (mod 8388608): B = 7830021970 (mod 9663676416), clock 30, endpoint 313908581 + 387420489 z. -/
def route951 : Chain :=
  ⟨⟨7830021970, 9663676416⟩, 30, [], 30⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7830021970 9663676416 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 6796909 (mod 8388608): B = 7830039250 (mod 9663676416), clock 30, endpoint 34878809 + 43046721 z. -/
def route952 : Chain :=
  ⟨⟨7830039250, 9663676416⟩, 30, [], 30⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7830039250 9663676416 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 6796927 (mod 8388608): B = 7830059986 (mod 9663676416), clock 30, endpoint 104636702 + 129140163 z. -/
def route953 : Chain :=
  ⟨⟨7830059986, 9663676416⟩, 30, [], 30⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7830059986 9663676416 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 6797124 (mod 8388608): B = 7830286930 (mod 9663676416), clock 30, endpoint 104639735 + 129140163 z. -/
def route954 : Chain :=
  ⟨⟨7830286930, 9663676416⟩, 30, [], 30⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7830286930 9663676416 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 6797160 (mod 8388608): B = 7830328402 (mod 9663676416), clock 30, endpoint 313920866 + 387420489 z. -/
def route955 : Chain :=
  ⟨⟨7830328402, 9663676416⟩, 30, [], 30⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7830328402 9663676416 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 6797238 (mod 8388608): B = 7830418258 (mod 9663676416), clock 30, endpoint 104641490 + 129140163 z. -/
def route956 : Chain :=
  ⟨⟨7830418258, 9663676416⟩, 30, [], 30⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7830418258 9663676416 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 6797662 (mod 8388608): B = 7830906706 (mod 9663676416), clock 30, endpoint 313944050 + 387420489 z. -/
def route957 : Chain :=
  ⟨⟨7830906706, 9663676416⟩, 30, [], 30⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7830906706 9663676416 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 6797928 (mod 8388608): B = 7831213138 (mod 9663676416), clock 30, endpoint 313956335 + 387420489 z. -/
def route958 : Chain :=
  ⟨⟨7831213138, 9663676416⟩, 30, [], 30⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7831213138 9663676416 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 6797951 (mod 8388608): B = 7831239634 (mod 9663676416), clock 30, endpoint 2825616575 + 3486784401 z. -/
def route959 : Chain :=
  ⟨⟨7831239634, 9663676416⟩, 30, [], 30⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7831239634 9663676416 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 6798150 (mod 8388608): B = 7831468882 (mod 9663676416), clock 30, endpoint 104655530 + 129140163 z. -/
def route960 : Chain :=
  ⟨⟨7831468882, 9663676416⟩, 30, [], 30⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7831468882 9663676416 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 6798493 (mod 8388608): B = 7831864018 (mod 9663676416), clock 30, endpoint 104660810 + 129140163 z. -/
def route961 : Chain :=
  ⟨⟨7831864018, 9663676416⟩, 30, [], 30⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7831864018 9663676416 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 6798791 (mod 8388608): B = 7832207314 (mod 9663676416), clock 30, endpoint 941988575 + 1162261467 z. -/
def route962 : Chain :=
  ⟨⟨7832207314, 9663676416⟩, 30, [], 30⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7832207314 9663676416 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 6799280 (mod 8388608): B = 7832770642 (mod 9663676416), clock 30, endpoint 942056327 + 1162261467 z. -/
def route963 : Chain :=
  ⟨⟨7832770642, 9663676416⟩, 30, [], 30⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7832770642 9663676416 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 6799501 (mod 8388608): B = 7833025234 (mod 9663676416), clock 30, endpoint 314028983 + 387420489 z. -/
def route964 : Chain :=
  ⟨⟨7833025234, 9663676416⟩, 30, [], 30⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7833025234 9663676416 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 6799504 (mod 8388608): B = 7833028690 (mod 9663676416), clock 30, endpoint 104676374 + 129140163 z. -/
def route965 : Chain :=
  ⟨⟨7833028690, 9663676416⟩, 30, [], 30⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7833028690 9663676416 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 6799574 (mod 8388608): B = 7833109330 (mod 9663676416), clock 30, endpoint 942097061 + 1162261467 z. -/
def route966 : Chain :=
  ⟨⟨7833109330, 9663676416⟩, 30, [], 30⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7833109330 9663676416 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 6800144 (mod 8388608): B = 7833765970 (mod 9663676416), clock 30, endpoint 942176036 + 1162261467 z. -/
def route967 : Chain :=
  ⟨⟨7833765970, 9663676416⟩, 30, [], 30⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7833765970 9663676416 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 6800514 (mod 8388608): B = 7834192210 (mod 9663676416), clock 30, endpoint 942227300 + 1162261467 z. -/
def route968 : Chain :=
  ⟨⟨7834192210, 9663676416⟩, 30, [], 30⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7834192210 9663676416 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 6800644 (mod 8388608): B = 7834341970 (mod 9663676416), clock 30, endpoint 104693924 + 129140163 z. -/
def route969 : Chain :=
  ⟨⟨7834341970, 9663676416⟩, 30, [], 30⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7834341970 9663676416 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 6800744 (mod 8388608): B = 7834457170 (mod 9663676416), clock 30, endpoint 942259169 + 1162261467 z. -/
def route970 : Chain :=
  ⟨⟨7834457170, 9663676416⟩, 30, [], 30⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7834457170 9663676416 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 6800894 (mod 8388608): B = 7834629970 (mod 9663676416), clock 30, endpoint 942279950 + 1162261467 z. -/
def route971 : Chain :=
  ⟨⟨7834629970, 9663676416⟩, 30, [], 30⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7834629970 9663676416 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 6801138 (mod 8388608): B = 7834911058 (mod 9663676416), clock 30, endpoint 104701529 + 129140163 z. -/
def route972 : Chain :=
  ⟨⟨7834911058, 9663676416⟩, 30, [], 30⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7834911058 9663676416 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 6801145 (mod 8388608): B = 7834919122 (mod 9663676416), clock 30, endpoint 104701637 + 129140163 z. -/
def route973 : Chain :=
  ⟨⟨7834919122, 9663676416⟩, 30, [], 30⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7834919122 9663676416 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 6801560 (mod 8388608): B = 7835397202 (mod 9663676416), clock 30, endpoint 2827116677 + 3486784401 z. -/
def route974 : Chain :=
  ⟨⟨7835397202, 9663676416⟩, 30, [], 30⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7835397202 9663676416 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 6801958 (mod 8388608): B = 7835855698 (mod 9663676416), clock 30, endpoint 942427370 + 1162261467 z. -/
def route975 : Chain :=
  ⟨⟨7835855698, 9663676416⟩, 30, [], 30⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7835855698 9663676416 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 6801997 (mod 8388608): B = 7835900626 (mod 9663676416), clock 30, endpoint 34904918 + 43046721 z. -/
def route976 : Chain :=
  ⟨⟨7835900626, 9663676416⟩, 30, [], 30⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7835900626 9663676416 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 6802103 (mod 8388608): B = 7836022738 (mod 9663676416), clock 30, endpoint 2827342379 + 3486784401 z. -/
def route977 : Chain :=
  ⟨⟨7836022738, 9663676416⟩, 30, [], 30⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7836022738 9663676416 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 6803074 (mod 8388608): B = 7837141330 (mod 9663676416), clock 30, endpoint 2827745984 + 3486784401 z. -/
def route978 : Chain :=
  ⟨⟨7837141330, 9663676416⟩, 30, [], 30⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7837141330 9663676416 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 6803304 (mod 8388608): B = 7837406290 (mod 9663676416), clock 30, endpoint 104734874 + 129140163 z. -/
def route979 : Chain :=
  ⟨⟨7837406290, 9663676416⟩, 30, [], 30⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7837406290 9663676416 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 6804069 (mod 8388608): B = 7838287570 (mod 9663676416), clock 30, endpoint 314239952 + 387420489 z. -/
def route980 : Chain :=
  ⟨⟨7838287570, 9663676416⟩, 30, [], 30⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7838287570 9663676416 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 6804109 (mod 8388608): B = 7838333650 (mod 9663676416), clock 30, endpoint 11638586 + 14348907 z. -/
def route981 : Chain :=
  ⟨⟨7838333650, 9663676416⟩, 30, [], 30⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7838333650 9663676416 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 6804639 (mod 8388608): B = 7838944210 (mod 9663676416), clock 30, endpoint 314266277 + 387420489 z. -/
def route982 : Chain :=
  ⟨⟨7838944210, 9663676416⟩, 30, [], 30⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7838944210 9663676416 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 6804777 (mod 8388608): B = 7839103186 (mod 9663676416), clock 30, endpoint 942817949 + 1162261467 z. -/
def route983 : Chain :=
  ⟨⟨7839103186, 9663676416⟩, 30, [], 30⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7839103186 9663676416 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 6805211 (mod 8388608): B = 7839603154 (mod 9663676416), clock 30, endpoint 104764232 + 129140163 z. -/
def route984 : Chain :=
  ⟨⟨7839603154, 9663676416⟩, 30, [], 30⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7839603154 9663676416 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 6805551 (mod 8388608): B = 7839994834 (mod 9663676416), clock 30, endpoint 314308397 + 387420489 z. -/
def route985 : Chain :=
  ⟨⟨7839994834, 9663676416⟩, 30, [], 30⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7839994834 9663676416 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 6805627 (mod 8388608): B = 7840082386 (mod 9663676416), clock 30, endpoint 314311907 + 387420489 z. -/
def route986 : Chain :=
  ⟨⟨7840082386, 9663676416⟩, 30, [], 30⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7840082386 9663676416 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 6805814 (mod 8388608): B = 7840297810 (mod 9663676416), clock 30, endpoint 942961628 + 1162261467 z. -/
def route987 : Chain :=
  ⟨⟨7840297810, 9663676416⟩, 30, [], 30⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7840297810 9663676416 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 6805863 (mod 8388608): B = 7840354258 (mod 9663676416), clock 30, endpoint 314322806 + 387420489 z. -/
def route988 : Chain :=
  ⟨⟨7840354258, 9663676416⟩, 30, [], 30⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7840354258 9663676416 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 6805893 (mod 8388608): B = 7840388818 (mod 9663676416), clock 30, endpoint 314324192 + 387420489 z. -/
def route989 : Chain :=
  ⟨⟨7840388818, 9663676416⟩, 30, [], 30⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7840388818 9663676416 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 6806081 (mod 8388608): B = 7840605394 (mod 9663676416), clock 30, endpoint 314332874 + 387420489 z. -/
def route990 : Chain :=
  ⟨⟨7840605394, 9663676416⟩, 30, [], 30⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7840605394 9663676416 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 6806281 (mod 8388608): B = 7840835794 (mod 9663676416), clock 30, endpoint 314342111 + 387420489 z. -/
def route991 : Chain :=
  ⟨⟨7840835794, 9663676416⟩, 30, [], 30⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7840835794 9663676416 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 6806309 (mod 8388608): B = 7840868050 (mod 9663676416), clock 30, endpoint 314343404 + 387420489 z. -/
def route992 : Chain :=
  ⟨⟨7840868050, 9663676416⟩, 30, [], 30⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7840868050 9663676416 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 6806547 (mod 8388608): B = 7841142226 (mod 9663676416), clock 30, endpoint 314354396 + 387420489 z. -/
def route993 : Chain :=
  ⟨⟨7841142226, 9663676416⟩, 30, [], 30⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7841142226 9663676416 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 6806570 (mod 8388608): B = 7841168722 (mod 9663676416), clock 30, endpoint 314355458 + 387420489 z. -/
def route994 : Chain :=
  ⟨⟨7841168722, 9663676416⟩, 30, [], 30⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7841168722 9663676416 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 6806578 (mod 8388608): B = 7841177938 (mod 9663676416), clock 30, endpoint 2829202445 + 3486784401 z. -/
def route995 : Chain :=
  ⟨⟨7841177938, 9663676416⟩, 30, [], 30⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7841177938 9663676416 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 6807026 (mod 8388608): B = 7841694034 (mod 9663676416), clock 30, endpoint 314376518 + 387420489 z. -/
def route996 : Chain :=
  ⟨⟨7841694034, 9663676416⟩, 30, [], 30⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7841694034 9663676416 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 6807134 (mod 8388608): B = 7841818450 (mod 9663676416), clock 30, endpoint 943144517 + 1162261467 z. -/
def route997 : Chain :=
  ⟨⟨7841818450, 9663676416⟩, 30, [], 30⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7841818450 9663676416 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 6807193 (mod 8388608): B = 7841886418 (mod 9663676416), clock 30, endpoint 314384231 + 387420489 z. -/
def route998 : Chain :=
  ⟨⟨7841886418, 9663676416⟩, 30, [], 30⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7841886418 9663676416 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 6807383 (mod 8388608): B = 7842105298 (mod 9663676416), clock 30, endpoint 314393006 + 387420489 z. -/
def route999 : Chain :=
  ⟨⟨7842105298, 9663676416⟩, 30, [], 30⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7842105298 9663676416 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 6807925 (mod 8388608): B = 7842729682 (mod 9663676416), clock 30, endpoint 34935338 + 43046721 z. -/
def route1000 : Chain :=
  ⟨⟨7842729682, 9663676416⟩, 30, [], 30⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7842729682 9663676416 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 6808527 (mod 8388608): B = 7843423186 (mod 9663676416), clock 30, endpoint 943337522 + 1162261467 z. -/
def route1001 : Chain :=
  ⟨⟨7843423186, 9663676416⟩, 30, [], 30⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7843423186 9663676416 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 6808973 (mod 8388608): B = 7843936978 (mod 9663676416), clock 30, endpoint 104822147 + 129140163 z. -/
def route1002 : Chain :=
  ⟨⟨7843936978, 9663676416⟩, 30, [], 30⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7843936978 9663676416 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 6809014 (mod 8388608): B = 7843984210 (mod 9663676416), clock 30, endpoint 8490644957 + 10460353203 z. -/
def route1003 : Chain :=
  ⟨⟨7843984210, 9663676416⟩, 30, [], 30⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7843984210 9663676416 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 6809301 (mod 8388608): B = 7844314834 (mod 9663676416), clock 30, endpoint 104827196 + 129140163 z. -/
def route1004 : Chain :=
  ⟨⟨7844314834, 9663676416⟩, 30, [], 30⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7844314834 9663676416 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 6809657 (mod 8388608): B = 7844724946 (mod 9663676416), clock 30, endpoint 104832677 + 129140163 z. -/
def route1005 : Chain :=
  ⟨⟨7844724946, 9663676416⟩, 30, [], 30⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7844724946 9663676416 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 6809795 (mod 8388608): B = 7844883922 (mod 9663676416), clock 30, endpoint 104834801 + 129140163 z. -/
def route1006 : Chain :=
  ⟨⟨7844883922, 9663676416⟩, 30, [], 30⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7844883922 9663676416 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 6809921 (mod 8388608): B = 7845029074 (mod 9663676416), clock 30, endpoint 314510222 + 387420489 z. -/
def route1007 : Chain :=
  ⟨⟨7845029074, 9663676416⟩, 30, [], 30⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7845029074 9663676416 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 6810013 (mod 8388608): B = 7845135058 (mod 9663676416), clock 30, endpoint 104838158 + 129140163 z. -/
def route1008 : Chain :=
  ⟨⟨7845135058, 9663676416⟩, 30, [], 30⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7845135058 9663676416 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 6810206 (mod 8388608): B = 7845357394 (mod 9663676416), clock 30, endpoint 2830710449 + 3486784401 z. -/
def route1009 : Chain :=
  ⟨⟨7845357394, 9663676416⟩, 30, [], 30⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7845357394 9663676416 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 6810263 (mod 8388608): B = 7845423058 (mod 9663676416), clock 30, endpoint 314526017 + 387420489 z. -/
def route1010 : Chain :=
  ⟨⟨7845423058, 9663676416⟩, 30, [], 30⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7845423058 9663676416 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 6810327 (mod 8388608): B = 7845496786 (mod 9663676416), clock 30, endpoint 104842991 + 129140163 z. -/
def route1011 : Chain :=
  ⟨⟨7845496786, 9663676416⟩, 30, [], 30⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7845496786 9663676416 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 6810560 (mod 8388608): B = 7845765202 (mod 9663676416), clock 30, endpoint 314539733 + 387420489 z. -/
def route1012 : Chain :=
  ⟨⟨7845765202, 9663676416⟩, 30, [], 30⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7845765202 9663676416 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 6811003 (mod 8388608): B = 7846275538 (mod 9663676416), clock 30, endpoint 34951133 + 43046721 z. -/
def route1013 : Chain :=
  ⟨⟨7846275538, 9663676416⟩, 30, [], 30⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7846275538 9663676416 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 6811277 (mod 8388608): B = 7846591186 (mod 9663676416), clock 30, endpoint 104857616 + 129140163 z. -/
def route1014 : Chain :=
  ⟨⟨7846591186, 9663676416⟩, 30, [], 30⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7846591186 9663676416 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 6811284 (mod 8388608): B = 7846599250 (mod 9663676416), clock 30, endpoint 943719509 + 1162261467 z. -/
def route1015 : Chain :=
  ⟨⟨7846599250, 9663676416⟩, 30, [], 30⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7846599250 9663676416 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 6811381 (mod 8388608): B = 7846710994 (mod 9663676416), clock 30, endpoint 104859218 + 129140163 z. -/
def route1016 : Chain :=
  ⟨⟨7846710994, 9663676416⟩, 30, [], 30⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7846710994 9663676416 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 6811403 (mod 8388608): B = 7846736338 (mod 9663676416), clock 30, endpoint 314578667 + 387420489 z. -/
def route1017 : Chain :=
  ⟨⟨7846736338, 9663676416⟩, 30, [], 30⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7846736338 9663676416 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 6811458 (mod 8388608): B = 7846799698 (mod 9663676416), clock 30, endpoint 943743617 + 1162261467 z. -/
def route1018 : Chain :=
  ⟨⟨7846799698, 9663676416⟩, 30, [], 30⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7846799698 9663676416 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 6811503 (mod 8388608): B = 7846851538 (mod 9663676416), clock 30, endpoint 2831249558 + 3486784401 z. -/
def route1019 : Chain :=
  ⟨⟨7846851538, 9663676416⟩, 30, [], 30⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7846851538 9663676416 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 6811537 (mod 8388608): B = 7846890706 (mod 9663676416), clock 30, endpoint 943754564 + 1162261467 z. -/
def route1020 : Chain :=
  ⟨⟨7846890706, 9663676416⟩, 30, [], 30⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7846890706 9663676416 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 6811950 (mod 8388608): B = 7847366482 (mod 9663676416), clock 30, endpoint 2831435354 + 3486784401 z. -/
def route1021 : Chain :=
  ⟨⟨7847366482, 9663676416⟩, 30, [], 30⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7847366482 9663676416 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 6811966 (mod 8388608): B = 7847384914 (mod 9663676416), clock 30, endpoint 314604668 + 387420489 z. -/
def route1022 : Chain :=
  ⟨⟨7847384914, 9663676416⟩, 30, [], 30⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7847384914 9663676416 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 6812151 (mod 8388608): B = 7847598034 (mod 9663676416), clock 30, endpoint 104871071 + 129140163 z. -/
def route1023 : Chain :=
  ⟨⟨7847598034, 9663676416⟩, 30, [], 30⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7847598034 9663676416 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 6812707 (mod 8388608): B = 7848238546 (mod 9663676416), clock 30, endpoint 943916672 + 1162261467 z. -/
def route1024 : Chain :=
  ⟨⟨7848238546, 9663676416⟩, 30, [], 30⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7848238546 9663676416 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 6812726 (mod 8388608): B = 7848260434 (mod 9663676416), clock 30, endpoint 314639768 + 387420489 z. -/
def route1025 : Chain :=
  ⟨⟨7848260434, 9663676416⟩, 30, [], 30⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7848260434 9663676416 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 6812738 (mod 8388608): B = 7848274258 (mod 9663676416), clock 30, endpoint 943920965 + 1162261467 z. -/
def route1026 : Chain :=
  ⟨⟨7848274258, 9663676416⟩, 30, [], 30⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7848274258 9663676416 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 6812772 (mod 8388608): B = 7848313426 (mod 9663676416), clock 30, endpoint 314641892 + 387420489 z. -/
def route1027 : Chain :=
  ⟨⟨7848313426, 9663676416⟩, 30, [], 30⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7848313426 9663676416 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 6812992 (mod 8388608): B = 7848566866 (mod 9663676416), clock 30, endpoint 314652053 + 387420489 z. -/
def route1028 : Chain :=
  ⟨⟨7848566866, 9663676416⟩, 30, [], 30⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7848566866 9663676416 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 6813194 (mod 8388608): B = 7848799570 (mod 9663676416), clock 30, endpoint 943984145 + 1162261467 z. -/
def route1029 : Chain :=
  ⟨⟨7848799570, 9663676416⟩, 30, [], 30⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7848799570 9663676416 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 6813397 (mod 8388608): B = 7849033426 (mod 9663676416), clock 30, endpoint 34963418 + 43046721 z. -/
def route1030 : Chain :=
  ⟨⟨7849033426, 9663676416⟩, 30, [], 30⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7849033426 9663676416 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 6813638 (mod 8388608): B = 7849311058 (mod 9663676416), clock 30, endpoint 314681888 + 387420489 z. -/
def route1031 : Chain :=
  ⟨⟨7849311058, 9663676416⟩, 30, [], 30⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7849311058 9663676416 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 6813954 (mod 8388608): B = 7849675090 (mod 9663676416), clock 30, endpoint 944089445 + 1162261467 z. -/
def route1032 : Chain :=
  ⟨⟨7849675090, 9663676416⟩, 30, [], 30⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7849675090 9663676416 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 6814102 (mod 8388608): B = 7849845586 (mod 9663676416), clock 30, endpoint 314703317 + 387420489 z. -/
def route1033 : Chain :=
  ⟨⟨7849845586, 9663676416⟩, 30, [], 30⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7849845586 9663676416 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 6814109 (mod 8388608): B = 7849853650 (mod 9663676416), clock 30, endpoint 34967072 + 43046721 z. -/
def route1034 : Chain :=
  ⟨⟨7849853650, 9663676416⟩, 30, [], 30⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7849853650 9663676416 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 6814459 (mod 8388608): B = 7850256850 (mod 9663676416), clock 30, endpoint 104906603 + 129140163 z. -/
def route1035 : Chain :=
  ⟨⟨7850256850, 9663676416⟩, 30, [], 30⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7850256850 9663676416 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 6814775 (mod 8388608): B = 7850620882 (mod 9663676416), clock 30, endpoint 944203196 + 1162261467 z. -/
def route1036 : Chain :=
  ⟨⟨7850620882, 9663676416⟩, 30, [], 30⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7850620882 9663676416 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 6814823 (mod 8388608): B = 7850676178 (mod 9663676416), clock 30, endpoint 314736617 + 387420489 z. -/
def route1037 : Chain :=
  ⟨⟨7850676178, 9663676416⟩, 30, [], 30⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7850676178 9663676416 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 6814961 (mod 8388608): B = 7850835154 (mod 9663676416), clock 30, endpoint 314742989 + 387420489 z. -/
def route1038 : Chain :=
  ⟨⟨7850835154, 9663676416⟩, 30, [], 30⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7850835154 9663676416 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 6815079 (mod 8388608): B = 7850971090 (mod 9663676416), clock 30, endpoint 944245316 + 1162261467 z. -/
def route1039 : Chain :=
  ⟨⟨7850971090, 9663676416⟩, 30, [], 30⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7850971090 9663676416 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 6815151 (mod 8388608): B = 7851054034 (mod 9663676416), clock 30, endpoint 2832765878 + 3486784401 z. -/
def route1040 : Chain :=
  ⟨⟨7851054034, 9663676416⟩, 30, [], 30⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7851054034 9663676416 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 6815335 (mod 8388608): B = 7851266002 (mod 9663676416), clock 30, endpoint 944280785 + 1162261467 z. -/
def route1041 : Chain :=
  ⟨⟨7851266002, 9663676416⟩, 30, [], 30⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7851266002 9663676416 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 6815526 (mod 8388608): B = 7851486034 (mod 9663676416), clock 30, endpoint 104923028 + 129140163 z. -/
def route1042 : Chain :=
  ⟨⟨7851486034, 9663676416⟩, 30, [], 30⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7851486034 9663676416 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 6815678 (mod 8388608): B = 7851661138 (mod 9663676416), clock 30, endpoint 104925368 + 129140163 z. -/
def route1043 : Chain :=
  ⟨⟨7851661138, 9663676416⟩, 30, [], 30⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7851661138 9663676416 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 6815728 (mod 8388608): B = 7851718738 (mod 9663676416), clock 30, endpoint 314778413 + 387420489 z. -/
def route1044 : Chain :=
  ⟨⟨7851718738, 9663676416⟩, 30, [], 30⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7851718738 9663676416 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 6815791 (mod 8388608): B = 7851791314 (mod 9663676416), clock 30, endpoint 944343965 + 1162261467 z. -/
def route1045 : Chain :=
  ⟨⟨7851791314, 9663676416⟩, 30, [], 30⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7851791314 9663676416 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 6816134 (mod 8388608): B = 7852186450 (mod 9663676416), clock 30, endpoint 104932388 + 129140163 z. -/
def route1046 : Chain :=
  ⟨⟨7852186450, 9663676416⟩, 30, [], 30⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7852186450 9663676416 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 6816576 (mod 8388608): B = 7852695634 (mod 9663676416), clock 30, endpoint 944452730 + 1162261467 z. -/
def route1047 : Chain :=
  ⟨⟨7852695634, 9663676416⟩, 30, [], 30⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7852695634 9663676416 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 6816650 (mod 8388608): B = 7852780882 (mod 9663676416), clock 30, endpoint 944462981 + 1162261467 z. -/
def route1048 : Chain :=
  ⟨⟨7852780882, 9663676416⟩, 30, [], 30⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7852780882 9663676416 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 6816726 (mod 8388608): B = 7852868434 (mod 9663676416), clock 30, endpoint 944473511 + 1162261467 z. -/
def route1049 : Chain :=
  ⟨⟨7852868434, 9663676416⟩, 30, [], 30⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7852868434 9663676416 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 6816888 (mod 8388608): B = 7853055058 (mod 9663676416), clock 30, endpoint 944495957 + 1162261467 z. -/
def route1050 : Chain :=
  ⟨⟨7853055058, 9663676416⟩, 30, [], 30⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7853055058 9663676416 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 6817638 (mod 8388608): B = 7853919058 (mod 9663676416), clock 30, endpoint 944599871 + 1162261467 z. -/
def route1051 : Chain :=
  ⟨⟨7853919058, 9663676416⟩, 30, [], 30⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7853919058 9663676416 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 6817842 (mod 8388608): B = 7854154066 (mod 9663676416), clock 30, endpoint 2833884407 + 3486784401 z. -/
def route1052 : Chain :=
  ⟨⟨7854154066, 9663676416⟩, 30, [], 30⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7854154066 9663676416 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 6817946 (mod 8388608): B = 7854273874 (mod 9663676416), clock 30, endpoint 2833927634 + 3486784401 z. -/
def route1053 : Chain :=
  ⟨⟨7854273874, 9663676416⟩, 30, [], 30⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7854273874 9663676416 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 6818008 (mod 8388608): B = 7854345298 (mod 9663676416), clock 30, endpoint 944651135 + 1162261467 z. -/
def route1054 : Chain :=
  ⟨⟨7854345298, 9663676416⟩, 30, [], 30⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7854345298 9663676416 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 6818402 (mod 8388608): B = 7854799186 (mod 9663676416), clock 30, endpoint 2834117174 + 3486784401 z. -/
def route1055 : Chain :=
  ⟨⟨7854799186, 9663676416⟩, 30, [], 30⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7854799186 9663676416 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 6818516 (mod 8388608): B = 7854930514 (mod 9663676416), clock 30, endpoint 2834164559 + 3486784401 z. -/
def route1056 : Chain :=
  ⟨⟨7854930514, 9663676416⟩, 30, [], 30⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7854930514 9663676416 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 6818870 (mod 8388608): B = 7855338322 (mod 9663676416), clock 30, endpoint 104974508 + 129140163 z. -/
def route1057 : Chain :=
  ⟨⟨7855338322, 9663676416⟩, 30, [], 30⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7855338322 9663676416 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 6819136 (mod 8388608): B = 7855644754 (mod 9663676416), clock 30, endpoint 104978603 + 129140163 z. -/
def route1058 : Chain :=
  ⟨⟨7855644754, 9663676416⟩, 30, [], 30⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7855644754 9663676416 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 6819423 (mod 8388608): B = 7855975378 (mod 9663676416), clock 30, endpoint 2834541560 + 3486784401 z. -/
def route1059 : Chain :=
  ⟨⟨7855975378, 9663676416⟩, 30, [], 30⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7855975378 9663676416 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 6819673 (mod 8388608): B = 7856263378 (mod 9663676416), clock 30, endpoint 314960609 + 387420489 z. -/
def route1060 : Chain :=
  ⟨⟨7856263378, 9663676416⟩, 30, [], 30⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7856263378 9663676416 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 6819950 (mod 8388608): B = 7856582482 (mod 9663676416), clock 30, endpoint 2834760611 + 3486784401 z. -/
def route1061 : Chain :=
  ⟨⟨7856582482, 9663676416⟩, 30, [], 30⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7856582482 9663676416 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 6819955 (mod 8388608): B = 7856588242 (mod 9663676416), clock 30, endpoint 2834762690 + 3486784401 z. -/
def route1062 : Chain :=
  ⟨⟨7856588242, 9663676416⟩, 30, [], 30⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7856588242 9663676416 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 6820223 (mod 8388608): B = 7856896978 (mod 9663676416), clock 30, endpoint 34998446 + 43046721 z. -/
def route1063 : Chain :=
  ⟨⟨7856896978, 9663676416⟩, 30, [], 30⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7856896978 9663676416 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 6820711 (mod 8388608): B = 7857459154 (mod 9663676416), clock 30, endpoint 945025643 + 1162261467 z. -/
def route1064 : Chain :=
  ⟨⟨7857459154, 9663676416⟩, 30, [], 30⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7857459154 9663676416 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 6820958 (mod 8388608): B = 7857743698 (mod 9663676416), clock 30, endpoint 2835179597 + 3486784401 z. -/
def route1065 : Chain :=
  ⟨⟨7857743698, 9663676416⟩, 30, [], 30⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7857743698 9663676416 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 6821043 (mod 8388608): B = 7857841618 (mod 9663676416), clock 30, endpoint 945071642 + 1162261467 z. -/
def route1066 : Chain :=
  ⟨⟨7857841618, 9663676416⟩, 30, [], 30⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7857841618 9663676416 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 6821076 (mod 8388608): B = 7857879634 (mod 9663676416), clock 30, endpoint 945076214 + 1162261467 z. -/
def route1067 : Chain :=
  ⟨⟨7857879634, 9663676416⟩, 30, [], 30⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7857879634 9663676416 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 6821186 (mod 8388608): B = 7858006354 (mod 9663676416), clock 30, endpoint 2835274367 + 3486784401 z. -/
def route1068 : Chain :=
  ⟨⟨7858006354, 9663676416⟩, 30, [], 30⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7858006354 9663676416 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 6821674 (mod 8388608): B = 7858568530 (mod 9663676416), clock 30, endpoint 945159068 + 1162261467 z. -/
def route1069 : Chain :=
  ⟨⟨7858568530, 9663676416⟩, 30, [], 30⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7858568530 9663676416 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 6821695 (mod 8388608): B = 7858592722 (mod 9663676416), clock 30, endpoint 315053993 + 387420489 z. -/
def route1070 : Chain :=
  ⟨⟨7858592722, 9663676416⟩, 30, [], 30⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7858592722 9663676416 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 6822026 (mod 8388608): B = 7858974034 (mod 9663676416), clock 30, endpoint 945207839 + 1162261467 z. -/
def route1071 : Chain :=
  ⟨⟨7858974034, 9663676416⟩, 30, [], 30⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7858974034 9663676416 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 6822227 (mod 8388608): B = 7859205586 (mod 9663676416), clock 30, endpoint 315078563 + 387420489 z. -/
def route1072 : Chain :=
  ⟨⟨7859205586, 9663676416⟩, 30, [], 30⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7859205586 9663676416 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 6822249 (mod 8388608): B = 7859230930 (mod 9663676416), clock 30, endpoint 945238736 + 1162261467 z. -/
def route1073 : Chain :=
  ⟨⟨7859230930, 9663676416⟩, 30, [], 30⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7859230930 9663676416 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 6822706 (mod 8388608): B = 7859757394 (mod 9663676416), clock 30, endpoint 315100685 + 387420489 z. -/
def route1074 : Chain :=
  ⟨⟨7859757394, 9663676416⟩, 30, [], 30⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7859757394 9663676416 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 6822858 (mod 8388608): B = 7859932498 (mod 9663676416), clock 30, endpoint 315107705 + 387420489 z. -/
def route1075 : Chain :=
  ⟨⟨7859932498, 9663676416⟩, 30, [], 30⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7859932498 9663676416 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 6823385 (mod 8388608): B = 7860539602 (mod 9663676416), clock 30, endpoint 105044015 + 129140163 z. -/
def route1076 : Chain :=
  ⟨⟨7860539602, 9663676416⟩, 30, [], 30⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7860539602 9663676416 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 6823443 (mod 8388608): B = 7860606418 (mod 9663676416), clock 30, endpoint 315134723 + 387420489 z. -/
def route1077 : Chain :=
  ⟨⟨7860606418, 9663676416⟩, 30, [], 30⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7860606418 9663676416 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 6823551 (mod 8388608): B = 7860730834 (mod 9663676416), clock 30, endpoint 105046571 + 129140163 z. -/
def route1078 : Chain :=
  ⟨⟨7860730834, 9663676416⟩, 30, [], 30⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7860730834 9663676416 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 6823557 (mod 8388608): B = 7860737746 (mod 9663676416), clock 30, endpoint 315139988 + 387420489 z. -/
def route1079 : Chain :=
  ⟨⟨7860737746, 9663676416⟩, 30, [], 30⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7860737746 9663676416 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 6824469 (mod 8388608): B = 7861788370 (mod 9663676416), clock 30, endpoint 35020235 + 43046721 z. -/
def route1080 : Chain :=
  ⟨⟨7861788370, 9663676416⟩, 30, [], 30⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7861788370 9663676416 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 6824504 (mod 8388608): B = 7861828690 (mod 9663676416), clock 30, endpoint 8509960541 + 10460353203 z. -/
def route1081 : Chain :=
  ⟨⟨7861828690, 9663676416⟩, 30, [], 30⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7861828690 9663676416 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 6824568 (mod 8388608): B = 7861902418 (mod 9663676416), clock 30, endpoint 315186680 + 387420489 z. -/
def route1082 : Chain :=
  ⟨⟨7861902418, 9663676416⟩, 30, [], 30⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7861902418 9663676416 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 6824715 (mod 8388608): B = 7862071762 (mod 9663676416), clock 30, endpoint 105064490 + 129140163 z. -/
def route1083 : Chain :=
  ⟨⟨7862071762, 9663676416⟩, 30, [], 30⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7862071762 9663676416 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 6824783 (mod 8388608): B = 7862150098 (mod 9663676416), clock 30, endpoint 35021846 + 43046721 z. -/
def route1084 : Chain :=
  ⟨⟨7862150098, 9663676416⟩, 30, [], 30⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7862150098 9663676416 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 6824811 (mod 8388608): B = 7862182354 (mod 9663676416), clock 30, endpoint 35021990 + 43046721 z. -/
def route1085 : Chain :=
  ⟨⟨7862182354, 9663676416⟩, 30, [], 30⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7862182354 9663676416 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 6824841 (mod 8388608): B = 7862216914 (mod 9663676416), clock 30, endpoint 315199289 + 387420489 z. -/
def route1086 : Chain :=
  ⟨⟨7862216914, 9663676416⟩, 30, [], 30⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7862216914 9663676416 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 6825133 (mod 8388608): B = 7862553298 (mod 9663676416), clock 30, endpoint 105070925 + 129140163 z. -/
def route1087 : Chain :=
  ⟨⟨7862553298, 9663676416⟩, 30, [], 30⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7862553298 9663676416 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 6825717 (mod 8388608): B = 7863226066 (mod 9663676416), clock 30, endpoint 105079916 + 129140163 z. -/
def route1088 : Chain :=
  ⟨⟨7863226066, 9663676416⟩, 30, [], 30⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7863226066 9663676416 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 6826031 (mod 8388608): B = 7863587794 (mod 9663676416), clock 30, endpoint 945762743 + 1162261467 z. -/
def route1089 : Chain :=
  ⟨⟨7863587794, 9663676416⟩, 30, [], 30⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7863587794 9663676416 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 6826653 (mod 8388608): B = 7864304338 (mod 9663676416), clock 30, endpoint 105094325 + 129140163 z. -/
def route1090 : Chain :=
  ⟨⟨7864304338, 9663676416⟩, 30, [], 30⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7864304338 9663676416 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 6826993 (mod 8388608): B = 7864696018 (mod 9663676416), clock 30, endpoint 2837688086 + 3486784401 z. -/
def route1091 : Chain :=
  ⟨⟨7864696018, 9663676416⟩, 30, [], 30⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7864696018 9663676416 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 6827002 (mod 8388608): B = 7864706386 (mod 9663676416), clock 30, endpoint 945897275 + 1162261467 z. -/
def route1092 : Chain :=
  ⟨⟨7864706386, 9663676416⟩, 30, [], 30⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7864706386 9663676416 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 6827235 (mod 8388608): B = 7864974802 (mod 9663676416), clock 30, endpoint 315309854 + 387420489 z. -/
def route1093 : Chain :=
  ⟨⟨7864974802, 9663676416⟩, 30, [], 30⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7864974802 9663676416 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 6827287 (mod 8388608): B = 7865034706 (mod 9663676416), clock 30, endpoint 2837810288 + 3486784401 z. -/
def route1094 : Chain :=
  ⟨⟨7865034706, 9663676416⟩, 30, [], 30⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7865034706 9663676416 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 6827463 (mod 8388608): B = 7865237458 (mod 9663676416), clock 30, endpoint 315320384 + 387420489 z. -/
def route1095 : Chain :=
  ⟨⟨7865237458, 9663676416⟩, 30, [], 30⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7865237458 9663676416 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 6827578 (mod 8388608): B = 7865369938 (mod 9663676416), clock 30, endpoint 315325694 + 387420489 z. -/
def route1096 : Chain :=
  ⟨⟨7865369938, 9663676416⟩, 30, [], 30⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7865369938 9663676416 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 6827859 (mod 8388608): B = 7865693650 (mod 9663676416), clock 30, endpoint 315338672 + 387420489 z. -/
def route1097 : Chain :=
  ⟨⟨7865693650, 9663676416⟩, 30, [], 30⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7865693650 9663676416 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 6828278 (mod 8388608): B = 7866176338 (mod 9663676416), clock 30, endpoint 946074068 + 1162261467 z. -/
def route1098 : Chain :=
  ⟨⟨7866176338, 9663676416⟩, 30, [], 30⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7866176338 9663676416 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 6828342 (mod 8388608): B = 7866250066 (mod 9663676416), clock 30, endpoint 946082936 + 1162261467 z. -/
def route1099 : Chain :=
  ⟨⟨7866250066, 9663676416⟩, 30, [], 30⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7866250066 9663676416 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 6828591 (mod 8388608): B = 7866536914 (mod 9663676416), clock 30, endpoint 105124160 + 129140163 z. -/
def route1100 : Chain :=
  ⟨⟨7866536914, 9663676416⟩, 30, [], 30⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7866536914 9663676416 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 6828778 (mod 8388608): B = 7866752338 (mod 9663676416), clock 30, endpoint 946143344 + 1162261467 z. -/
def route1101 : Chain :=
  ⟨⟨7866752338, 9663676416⟩, 30, [], 30⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7866752338 9663676416 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 6828786 (mod 8388608): B = 7866761554 (mod 9663676416), clock 30, endpoint 315381485 + 387420489 z. -/
def route1102 : Chain :=
  ⟨⟨7866761554, 9663676416⟩, 30, [], 30⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7866761554 9663676416 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 6828819 (mod 8388608): B = 7866799570 (mod 9663676416), clock 30, endpoint 105127670 + 129140163 z. -/
def route1103 : Chain :=
  ⟨⟨7866799570, 9663676416⟩, 30, [], 30⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7866799570 9663676416 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 6828984 (mod 8388608): B = 7866989650 (mod 9663676416), clock 30, endpoint 315390629 + 387420489 z. -/
def route1104 : Chain :=
  ⟨⟨7866989650, 9663676416⟩, 30, [], 30⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7866989650 9663676416 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 6829006 (mod 8388608): B = 7867014994 (mod 9663676416), clock 30, endpoint 946174934 + 1162261467 z. -/
def route1105 : Chain :=
  ⟨⟨7867014994, 9663676416⟩, 30, [], 30⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7867014994 9663676416 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 6829934 (mod 8388608): B = 7868084050 (mod 9663676416), clock 30, endpoint 315434504 + 387420489 z. -/
def route1106 : Chain :=
  ⟨⟨7868084050, 9663676416⟩, 30, [], 30⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7868084050 9663676416 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 6830238 (mod 8388608): B = 7868434258 (mod 9663676416), clock 30, endpoint 315448544 + 387420489 z. -/
def route1107 : Chain :=
  ⟨⟨7868434258, 9663676416⟩, 30, [], 30⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7868434258 9663676416 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 6830643 (mod 8388608): B = 7868900818 (mod 9663676416), clock 30, endpoint 105155750 + 129140163 z. -/
def route1108 : Chain :=
  ⟨⟨7868900818, 9663676416⟩, 30, [], 30⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7868900818 9663676416 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 6830690 (mod 8388608): B = 7868954962 (mod 9663676416), clock 30, endpoint 946408256 + 1162261467 z. -/
def route1109 : Chain :=
  ⟨⟨7868954962, 9663676416⟩, 30, [], 30⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7868954962 9663676416 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 6830728 (mod 8388608): B = 7868998738 (mod 9663676416), clock 30, endpoint 946413521 + 1162261467 z. -/
def route1110 : Chain :=
  ⟨⟨7868998738, 9663676416⟩, 30, [], 30⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7868998738 9663676416 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 6830840 (mod 8388608): B = 7869127762 (mod 9663676416), clock 30, endpoint 105158783 + 129140163 z. -/
def route1111 : Chain :=
  ⟨⟨7869127762, 9663676416⟩, 30, [], 30⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7869127762 9663676416 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 6830846 (mod 8388608): B = 7869134674 (mod 9663676416), clock 30, endpoint 315476624 + 387420489 z. -/
def route1112 : Chain :=
  ⟨⟨7869134674, 9663676416⟩, 30, [], 30⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7869134674 9663676416 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 6830975 (mod 8388608): B = 7869283282 (mod 9663676416), clock 30, endpoint 105160862 + 129140163 z. -/
def route1113 : Chain :=
  ⟨⟨7869283282, 9663676416⟩, 30, [], 30⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7869283282 9663676416 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 6831063 (mod 8388608): B = 7869384658 (mod 9663676416), clock 30, endpoint 946459937 + 1162261467 z. -/
def route1114 : Chain :=
  ⟨⟨7869384658, 9663676416⟩, 30, [], 30⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7869384658 9663676416 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 6831993 (mod 8388608): B = 7870456018 (mod 9663676416), clock 30, endpoint 35058845 + 43046721 z. -/
def route1115 : Chain :=
  ⟨⟨7870456018, 9663676416⟩, 30, [], 30⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7870456018 9663676416 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 6832178 (mod 8388608): B = 7870669138 (mod 9663676416), clock 30, endpoint 946614422 + 1162261467 z. -/
def route1116 : Chain :=
  ⟨⟨7870669138, 9663676416⟩, 30, [], 30⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7870669138 9663676416 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 6832232 (mod 8388608): B = 7870731346 (mod 9663676416), clock 30, endpoint 105180212 + 129140163 z. -/
def route1117 : Chain :=
  ⟨⟨7870731346, 9663676416⟩, 30, [], 30⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7870731346 9663676416 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 6832574 (mod 8388608): B = 7871125330 (mod 9663676416), clock 30, endpoint 105185477 + 129140163 z. -/
def route1118 : Chain :=
  ⟨⟨7871125330, 9663676416⟩, 30, [], 30⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7871125330 9663676416 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 6832786 (mod 8388608): B = 7871369554 (mod 9663676416), clock 30, endpoint 946698662 + 1162261467 z. -/
def route1119 : Chain :=
  ⟨⟨7871369554, 9663676416⟩, 30, [], 30⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7871369554 9663676416 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 6832824 (mod 8388608): B = 7871413330 (mod 9663676416), clock 30, endpoint 946703927 + 1162261467 z. -/
def route1120 : Chain :=
  ⟨⟨7871413330, 9663676416⟩, 30, [], 30⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7871413330 9663676416 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 6833111 (mod 8388608): B = 7871743954 (mod 9663676416), clock 30, endpoint 315581231 + 387420489 z. -/
def route1121 : Chain :=
  ⟨⟨7871743954, 9663676416⟩, 30, [], 30⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7871743954 9663676416 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 6833566 (mod 8388608): B = 7872268114 (mod 9663676416), clock 30, endpoint 2840420198 + 3486784401 z. -/
def route1122 : Chain :=
  ⟨⟨7872268114, 9663676416⟩, 30, [], 30⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7872268114 9663676416 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 6834118 (mod 8388608): B = 7872904018 (mod 9663676416), clock 30, endpoint 946883216 + 1162261467 z. -/
def route1123 : Chain :=
  ⟨⟨7872904018, 9663676416⟩, 30, [], 30⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7872904018 9663676416 :=
  path (face J) hinv route1123 (by decide +kernel)

/-- n = 6834158 (mod 8388608): B = 7872950098 (mod 9663676416), clock 30, endpoint 2840666267 + 3486784401 z. -/
def route1124 : Chain :=
  ⟨⟨7872950098, 9663676416⟩, 30, [], 30⟩

theorem line1124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7872950098 9663676416 :=
  path (face J) hinv route1124 (by decide +kernel)

/-- n = 6834690 (mod 8388608): B = 7873562962 (mod 9663676416), clock 30, endpoint 2840887397 + 3486784401 z. -/
def route1125 : Chain :=
  ⟨⟨7873562962, 9663676416⟩, 30, [], 30⟩

theorem line1125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7873562962 9663676416 :=
  path (face J) hinv route1125 (by decide +kernel)

/-- n = 6835315 (mod 8388608): B = 7874282962 (mod 9663676416), clock 30, endpoint 315683021 + 387420489 z. -/
def route1126 : Chain :=
  ⟨⟨7874282962, 9663676416⟩, 30, [], 30⟩

theorem line1126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7874282962 9663676416 :=
  path (face J) hinv route1126 (by decide +kernel)

/-- n = 6835858 (mod 8388608): B = 7874908498 (mod 9663676416), clock 30, endpoint 2841372884 + 3486784401 z. -/
def route1127 : Chain :=
  ⟨⟨7874908498, 9663676416⟩, 30, [], 30⟩

theorem line1127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7874908498 9663676416 :=
  path (face J) hinv route1127 (by decide +kernel)

/-- n = 6835904 (mod 8388608): B = 7874961490 (mod 9663676416), clock 30, endpoint 947130668 + 1162261467 z. -/
def route1128 : Chain :=
  ⟨⟨7874961490, 9663676416⟩, 30, [], 30⟩

theorem line1128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7874961490 9663676416 :=
  path (face J) hinv route1128 (by decide +kernel)

/-- n = 6835969 (mod 8388608): B = 7875036370 (mod 9663676416), clock 30, endpoint 315713225 + 387420489 z. -/
def route1129 : Chain :=
  ⟨⟨7875036370, 9663676416⟩, 30, [], 30⟩

theorem line1129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7875036370 9663676416 :=
  path (face J) hinv route1129 (by decide +kernel)

/-- n = 6836014 (mod 8388608): B = 7875088210 (mod 9663676416), clock 30, endpoint 2841437726 + 3486784401 z. -/
def route1130 : Chain :=
  ⟨⟨7875088210, 9663676416⟩, 30, [], 30⟩

theorem line1130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7875088210 9663676416 :=
  path (face J) hinv route1130 (by decide +kernel)

/-- n = 6836273 (mod 8388608): B = 7875386578 (mod 9663676416), clock 30, endpoint 315727265 + 387420489 z. -/
def route1131 : Chain :=
  ⟨⟨7875386578, 9663676416⟩, 30, [], 30⟩

theorem line1131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7875386578 9663676416 :=
  path (face J) hinv route1131 (by decide +kernel)

/-- n = 6836745 (mod 8388608): B = 7875930322 (mod 9663676416), clock 30, endpoint 947247191 + 1162261467 z. -/
def route1132 : Chain :=
  ⟨⟨7875930322, 9663676416⟩, 30, [], 30⟩

theorem line1132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7875930322 9663676416 :=
  path (face J) hinv route1132 (by decide +kernel)

/-- n = 6837288 (mod 8388608): B = 7876555858 (mod 9663676416), clock 30, endpoint 947322425 + 1162261467 z. -/
def route1133 : Chain :=
  ⟨⟨7876555858, 9663676416⟩, 30, [], 30⟩

theorem line1133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7876555858 9663676416 :=
  path (face J) hinv route1133 (by decide +kernel)

/-- n = 6837364 (mod 8388608): B = 7876643410 (mod 9663676416), clock 30, endpoint 947332955 + 1162261467 z. -/
def route1134 : Chain :=
  ⟨⟨7876643410, 9663676416⟩, 30, [], 30⟩

theorem line1134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7876643410 9663676416 :=
  path (face J) hinv route1134 (by decide +kernel)

/-- n = 6837451 (mod 8388608): B = 7876743634 (mod 9663676416), clock 30, endpoint 315781670 + 387420489 z. -/
def route1135 : Chain :=
  ⟨⟨7876743634, 9663676416⟩, 30, [], 30⟩

theorem line1135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7876743634 9663676416 :=
  path (face J) hinv route1135 (by decide +kernel)

/-- n = 6837671 (mod 8388608): B = 7876997074 (mod 9663676416), clock 30, endpoint 315791831 + 387420489 z. -/
def route1136 : Chain :=
  ⟨⟨7876997074, 9663676416⟩, 30, [], 30⟩

theorem line1136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7876997074 9663676416 :=
  path (face J) hinv route1136 (by decide +kernel)

/-- n = 6837858 (mod 8388608): B = 7877212498 (mod 9663676416), clock 30, endpoint 947401400 + 1162261467 z. -/
def route1137 : Chain :=
  ⟨⟨7877212498, 9663676416⟩, 30, [], 30⟩

theorem line1137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7877212498 9663676416 :=
  path (face J) hinv route1137 (by decide +kernel)

/-- n = 6838272 (mod 8388608): B = 7877689426 (mod 9663676416), clock 30, endpoint 315819587 + 387420489 z. -/
def route1138 : Chain :=
  ⟨⟨7877689426, 9663676416⟩, 30, [], 30⟩

theorem line1138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7877689426 9663676416 :=
  path (face J) hinv route1138 (by decide +kernel)

/-- n = 6838318 (mod 8388608): B = 7877742418 (mod 9663676416), clock 30, endpoint 2842395401 + 3486784401 z. -/
def route1139 : Chain :=
  ⟨⟨7877742418, 9663676416⟩, 30, [], 30⟩

theorem line1139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7877742418 9663676416 :=
  path (face J) hinv route1139 (by decide +kernel)

/-- n = 6838629 (mod 8388608): B = 7878100690 (mod 9663676416), clock 30, endpoint 315836075 + 387420489 z. -/
def route1140 : Chain :=
  ⟨⟨7878100690, 9663676416⟩, 30, [], 30⟩

theorem line1140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7878100690 9663676416 :=
  path (face J) hinv route1140 (by decide +kernel)

/-- n = 6839026 (mod 8388608): B = 7878558034 (mod 9663676416), clock 30, endpoint 947563229 + 1162261467 z. -/
def route1141 : Chain :=
  ⟨⟨7878558034, 9663676416⟩, 30, [], 30⟩

theorem line1141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7878558034 9663676416 :=
  path (face J) hinv route1141 (by decide +kernel)

/-- n = 6839047 (mod 8388608): B = 7878582226 (mod 9663676416), clock 30, endpoint 315855380 + 387420489 z. -/
def route1142 : Chain :=
  ⟨⟨7878582226, 9663676416⟩, 30, [], 30⟩

theorem line1142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7878582226 9663676416 :=
  path (face J) hinv route1142 (by decide +kernel)

/-- n = 6839254 (mod 8388608): B = 7878820690 (mod 9663676416), clock 30, endpoint 947594819 + 1162261467 z. -/
def route1143 : Chain :=
  ⟨⟨7878820690, 9663676416⟩, 30, [], 30⟩

theorem line1143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7878820690 9663676416 :=
  path (face J) hinv route1143 (by decide +kernel)

/-- n = 6839667 (mod 8388608): B = 7879296466 (mod 9663676416), clock 30, endpoint 947652041 + 1162261467 z. -/
def route1144 : Chain :=
  ⟨⟨7879296466, 9663676416⟩, 30, [], 30⟩

theorem line1144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7879296466 9663676416 :=
  path (face J) hinv route1144 (by decide +kernel)

/-- n = 6840153 (mod 8388608): B = 7879856338 (mod 9663676416), clock 30, endpoint 947719379 + 1162261467 z. -/
def route1145 : Chain :=
  ⟨⟨7879856338, 9663676416⟩, 30, [], 30⟩

theorem line1145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7879856338 9663676416 :=
  path (face J) hinv route1145 (by decide +kernel)

/-- n = 6840281 (mod 8388608): B = 7880003794 (mod 9663676416), clock 30, endpoint 105304124 + 129140163 z. -/
def route1146 : Chain :=
  ⟨⟨7880003794, 9663676416⟩, 30, [], 30⟩

theorem line1146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7880003794 9663676416 :=
  path (face J) hinv route1146 (by decide +kernel)

/-- n = 6840438 (mod 8388608): B = 7880184658 (mod 9663676416), clock 30, endpoint 2843276600 + 3486784401 z. -/
def route1147 : Chain :=
  ⟨⟨7880184658, 9663676416⟩, 30, [], 30⟩

theorem line1147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7880184658 9663676416 :=
  path (face J) hinv route1147 (by decide +kernel)

/-- n = 6840552 (mod 8388608): B = 7880315986 (mod 9663676416), clock 30, endpoint 315924887 + 387420489 z. -/
def route1148 : Chain :=
  ⟨⟨7880315986, 9663676416⟩, 30, [], 30⟩

theorem line1148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7880315986 9663676416 :=
  path (face J) hinv route1148 (by decide +kernel)

/-- n = 6840602 (mod 8388608): B = 7880373586 (mod 9663676416), clock 30, endpoint 947781587 + 1162261467 z. -/
def route1149 : Chain :=
  ⟨⟨7880373586, 9663676416⟩, 30, [], 30⟩

theorem line1149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7880373586 9663676416 :=
  path (face J) hinv route1149 (by decide +kernel)

/-- n = 6840895 (mod 8388608): B = 7880711122 (mod 9663676416), clock 30, endpoint 947822183 + 1162261467 z. -/
def route1150 : Chain :=
  ⟨⟨7880711122, 9663676416⟩, 30, [], 30⟩

theorem line1150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7880711122 9663676416 :=
  path (face J) hinv route1150 (by decide +kernel)

/-- n = 6840965 (mod 8388608): B = 7880791762 (mod 9663676416), clock 30, endpoint 105314654 + 129140163 z. -/
def route1151 : Chain :=
  ⟨⟨7880791762, 9663676416⟩, 30, [], 30⟩

theorem line1151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7880791762 9663676416 :=
  path (face J) hinv route1151 (by decide +kernel)

/-- n = 6841194 (mod 8388608): B = 7881055570 (mod 9663676416), clock 30, endpoint 947863610 + 1162261467 z. -/
def route1152 : Chain :=
  ⟨⟨7881055570, 9663676416⟩, 30, [], 30⟩

theorem line1152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7881055570 9663676416 :=
  path (face J) hinv route1152 (by decide +kernel)

/-- n = 6841367 (mod 8388608): B = 7881254866 (mod 9663676416), clock 30, endpoint 947887580 + 1162261467 z. -/
def route1153 : Chain :=
  ⟨⟨7881254866, 9663676416⟩, 30, [], 30⟩

theorem line1153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7881254866 9663676416 :=
  path (face J) hinv route1153 (by decide +kernel)

/-- n = 6841542 (mod 8388608): B = 7881456466 (mod 9663676416), clock 30, endpoint 105323537 + 129140163 z. -/
def route1154 : Chain :=
  ⟨⟨7881456466, 9663676416⟩, 30, [], 30⟩

theorem line1154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7881456466 9663676416 :=
  path (face J) hinv route1154 (by decide +kernel)

/-- n = 6841687 (mod 8388608): B = 7881623506 (mod 9663676416), clock 30, endpoint 105325769 + 129140163 z. -/
def route1155 : Chain :=
  ⟨⟨7881623506, 9663676416⟩, 30, [], 30⟩

theorem line1155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7881623506 9663676416 :=
  path (face J) hinv route1155 (by decide +kernel)

/-- n = 6842371 (mod 8388608): B = 7882411474 (mod 9663676416), clock 30, endpoint 105336299 + 129140163 z. -/
def route1156 : Chain :=
  ⟨⟨7882411474, 9663676416⟩, 30, [], 30⟩

theorem line1156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7882411474 9663676416 :=
  path (face J) hinv route1156 (by decide +kernel)

/-- n = 6842383 (mod 8388608): B = 7882425298 (mod 9663676416), clock 30, endpoint 316009451 + 387420489 z. -/
def route1157 : Chain :=
  ⟨⟨7882425298, 9663676416⟩, 30, [], 30⟩

theorem line1157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7882425298 9663676416 :=
  path (face J) hinv route1157 (by decide +kernel)

/-- n = 6842421 (mod 8388608): B = 7882469074 (mod 9663676416), clock 30, endpoint 316011206 + 387420489 z. -/
def route1158 : Chain :=
  ⟨⟨7882469074, 9663676416⟩, 30, [], 30⟩

theorem line1158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7882469074 9663676416 :=
  path (face J) hinv route1158 (by decide +kernel)

/-- n = 6842447 (mod 8388608): B = 7882499026 (mod 9663676416), clock 30, endpoint 105337469 + 129140163 z. -/
def route1159 : Chain :=
  ⟨⟨7882499026, 9663676416⟩, 30, [], 30⟩

theorem line1159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7882499026 9663676416 :=
  path (face J) hinv route1159 (by decide +kernel)

/-- n = 6842835 (mod 8388608): B = 7882946002 (mod 9663676416), clock 30, endpoint 2844272924 + 3486784401 z. -/
def route1160 : Chain :=
  ⟨⟨7882946002, 9663676416⟩, 30, [], 30⟩

theorem line1160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7882946002 9663676416 :=
  path (face J) hinv route1160 (by decide +kernel)

/-- n = 6843007 (mod 8388608): B = 7883144146 (mod 9663676416), clock 30, endpoint 316038269 + 387420489 z. -/
def route1161 : Chain :=
  ⟨⟨7883144146, 9663676416⟩, 30, [], 30⟩

theorem line1161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7883144146 9663676416 :=
  path (face J) hinv route1161 (by decide +kernel)

/-- n = 6843224 (mod 8388608): B = 7883394130 (mod 9663676416), clock 30, endpoint 8533303850 + 10460353203 z. -/
def route1162 : Chain :=
  ⟨⟨7883394130, 9663676416⟩, 30, [], 30⟩

theorem line1162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7883394130 9663676416 :=
  path (face J) hinv route1162 (by decide +kernel)

/-- n = 6843283 (mod 8388608): B = 7883462098 (mod 9663676416), clock 30, endpoint 105350339 + 129140163 z. -/
def route1163 : Chain :=
  ⟨⟨7883462098, 9663676416⟩, 30, [], 30⟩

theorem line1163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7883462098 9663676416 :=
  path (face J) hinv route1163 (by decide +kernel)

/-- n = 6843832 (mod 8388608): B = 7884094546 (mod 9663676416), clock 30, endpoint 948229112 + 1162261467 z. -/
def route1164 : Chain :=
  ⟨⟨7884094546, 9663676416⟩, 30, [], 30⟩

theorem line1164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7884094546 9663676416 :=
  path (face J) hinv route1164 (by decide +kernel)

/-- n = 6844048 (mod 8388608): B = 7884343378 (mod 9663676416), clock 30, endpoint 316086347 + 387420489 z. -/
def route1165 : Chain :=
  ⟨⟨7884343378, 9663676416⟩, 30, [], 30⟩

theorem line1165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7884343378 9663676416 :=
  path (face J) hinv route1165 (by decide +kernel)

/-- n = 6844132 (mod 8388608): B = 7884440146 (mod 9663676416), clock 30, endpoint 316090226 + 387420489 z. -/
def route1166 : Chain :=
  ⟨⟨7884440146, 9663676416⟩, 30, [], 30⟩

theorem line1166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7884440146 9663676416 :=
  path (face J) hinv route1166 (by decide +kernel)

/-- n = 6844211 (mod 8388608): B = 7884531154 (mod 9663676416), clock 30, endpoint 2844844868 + 3486784401 z. -/
def route1167 : Chain :=
  ⟨⟨7884531154, 9663676416⟩, 30, [], 30⟩

theorem line1167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7884531154 9663676416 :=
  path (face J) hinv route1167 (by decide +kernel)

/-- n = 6844276 (mod 8388608): B = 7884606034 (mod 9663676416), clock 30, endpoint 316096877 + 387420489 z. -/
def route1168 : Chain :=
  ⟨⟨7884606034, 9663676416⟩, 30, [], 30⟩

theorem line1168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7884606034 9663676416 :=
  path (face J) hinv route1168 (by decide +kernel)

/-- n = 6844322 (mod 8388608): B = 7884659026 (mod 9663676416), clock 30, endpoint 316099001 + 387420489 z. -/
def route1169 : Chain :=
  ⟨⟨7884659026, 9663676416⟩, 30, [], 30⟩

theorem line1169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7884659026 9663676416 :=
  path (face J) hinv route1169 (by decide +kernel)

/-- n = 6844610 (mod 8388608): B = 7884990802 (mod 9663676416), clock 30, endpoint 948336905 + 1162261467 z. -/
def route1170 : Chain :=
  ⟨⟨7884990802, 9663676416⟩, 30, [], 30⟩

theorem line1170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7884990802 9663676416 :=
  path (face J) hinv route1170 (by decide +kernel)

/-- n = 6844651 (mod 8388608): B = 7885038034 (mod 9663676416), clock 30, endpoint 105371399 + 129140163 z. -/
def route1171 : Chain :=
  ⟨⟨7885038034, 9663676416⟩, 30, [], 30⟩

theorem line1171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7885038034 9663676416 :=
  path (face J) hinv route1171 (by decide +kernel)

/-- n = 6844816 (mod 8388608): B = 7885228114 (mod 9663676416), clock 30, endpoint 316121816 + 387420489 z. -/
def route1172 : Chain :=
  ⟨⟨7885228114, 9663676416⟩, 30, [], 30⟩

theorem line1172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7885228114 9663676416 :=
  path (face J) hinv route1172 (by decide +kernel)

/-- n = 6845055 (mod 8388608): B = 7885503442 (mod 9663676416), clock 30, endpoint 948398564 + 1162261467 z. -/
def route1173 : Chain :=
  ⟨⟨7885503442, 9663676416⟩, 30, [], 30⟩

theorem line1173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7885503442 9663676416 :=
  path (face J) hinv route1173 (by decide +kernel)

/-- n = 6845066 (mod 8388608): B = 7885516114 (mod 9663676416), clock 30, endpoint 948400085 + 1162261467 z. -/
def route1174 : Chain :=
  ⟨⟨7885516114, 9663676416⟩, 30, [], 30⟩

theorem line1174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7885516114 9663676416 :=
  path (face J) hinv route1174 (by decide +kernel)

/-- n = 6845314 (mod 8388608): B = 7885801810 (mod 9663676416), clock 30, endpoint 2845303337 + 3486784401 z. -/
def route1175 : Chain :=
  ⟨⟨7885801810, 9663676416⟩, 30, [], 30⟩

theorem line1175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7885801810 9663676416 :=
  path (face J) hinv route1175 (by decide +kernel)

/-- n = 6845352 (mod 8388608): B = 7885845586 (mod 9663676416), clock 30, endpoint 948439712 + 1162261467 z. -/
def route1176 : Chain :=
  ⟨⟨7885845586, 9663676416⟩, 30, [], 30⟩

theorem line1176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7885845586 9663676416 :=
  path (face J) hinv route1176 (by decide +kernel)

/-- n = 6845461 (mod 8388608): B = 7885971154 (mod 9663676416), clock 30, endpoint 316151606 + 387420489 z. -/
def route1177 : Chain :=
  ⟨⟨7885971154, 9663676416⟩, 30, [], 30⟩

theorem line1177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7885971154 9663676416 :=
  path (face J) hinv route1177 (by decide +kernel)

/-- n = 6845810 (mod 8388608): B = 7886373202 (mod 9663676416), clock 30, endpoint 316167725 + 387420489 z. -/
def route1178 : Chain :=
  ⟨⟨7886373202, 9663676416⟩, 30, [], 30⟩

theorem line1178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7886373202 9663676416 :=
  path (face J) hinv route1178 (by decide +kernel)

/-- n = 6847836 (mod 8388608): B = 7888707154 (mod 9663676416), clock 30, endpoint 105420431 + 129140163 z. -/
def route1179 : Chain :=
  ⟨⟨7888707154, 9663676416⟩, 30, [], 30⟩

theorem line1179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7888707154 9663676416 :=
  path (face J) hinv route1179 (by decide +kernel)

/-- n = 6848496 (mod 8388608): B = 7889467474 (mod 9663676416), clock 30, endpoint 105430592 + 129140163 z. -/
def route1180 : Chain :=
  ⟨⟨7889467474, 9663676416⟩, 30, [], 30⟩

theorem line1180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7889467474 9663676416 :=
  path (face J) hinv route1180 (by decide +kernel)

/-- n = 6848770 (mod 8388608): B = 7889783122 (mod 9663676416), clock 30, endpoint 948913283 + 1162261467 z. -/
def route1181 : Chain :=
  ⟨⟨7889783122, 9663676416⟩, 30, [], 30⟩

theorem line1181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7889783122 9663676416 :=
  path (face J) hinv route1181 (by decide +kernel)

/-- n = 6848824 (mod 8388608): B = 7889845330 (mod 9663676416), clock 30, endpoint 105435641 + 129140163 z. -/
def route1182 : Chain :=
  ⟨⟨7889845330, 9663676416⟩, 30, [], 30⟩

theorem line1182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7889845330 9663676416 :=
  path (face J) hinv route1182 (by decide +kernel)

/-- n = 6848838 (mod 8388608): B = 7889861458 (mod 9663676416), clock 30, endpoint 105435857 + 129140163 z. -/
def route1183 : Chain :=
  ⟨⟨7889861458, 9663676416⟩, 30, [], 30⟩

theorem line1183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7889861458 9663676416 :=
  path (face J) hinv route1183 (by decide +kernel)

/-- n = 6848846 (mod 8388608): B = 7889870674 (mod 9663676416), clock 30, endpoint 948923813 + 1162261467 z. -/
def route1184 : Chain :=
  ⟨⟨7889870674, 9663676416⟩, 30, [], 30⟩

theorem line1184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7889870674 9663676416 :=
  path (face J) hinv route1184 (by decide +kernel)

/-- n = 6848852 (mod 8388608): B = 7889877586 (mod 9663676416), clock 30, endpoint 316308215 + 387420489 z. -/
def route1185 : Chain :=
  ⟨⟨7889877586, 9663676416⟩, 30, [], 30⟩

theorem line1185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7889877586 9663676416 :=
  path (face J) hinv route1185 (by decide +kernel)

/-- n = 6848867 (mod 8388608): B = 7889894866 (mod 9663676416), clock 30, endpoint 2846780174 + 3486784401 z. -/
def route1186 : Chain :=
  ⟨⟨7889894866, 9663676416⟩, 30, [], 30⟩

theorem line1186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7889894866 9663676416 :=
  path (face J) hinv route1186 (by decide +kernel)

/-- n = 6849266 (mod 8388608): B = 7890354514 (mod 9663676416), clock 30, endpoint 948982007 + 1162261467 z. -/
def route1187 : Chain :=
  ⟨⟨7890354514, 9663676416⟩, 30, [], 30⟩

theorem line1187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7890354514 9663676416 :=
  path (face J) hinv route1187 (by decide +kernel)

/-- n = 6849318 (mod 8388608): B = 7890414418 (mod 9663676416), clock 30, endpoint 105443246 + 129140163 z. -/
def route1188 : Chain :=
  ⟨⟨7890414418, 9663676416⟩, 30, [], 30⟩

theorem line1188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7890414418 9663676416 :=
  path (face J) hinv route1188 (by decide +kernel)

/-- n = 6849786 (mod 8388608): B = 7890953554 (mod 9663676416), clock 30, endpoint 949054052 + 1162261467 z. -/
def route1189 : Chain :=
  ⟨⟨7890953554, 9663676416⟩, 30, [], 30⟩

theorem line1189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7890953554 9663676416 :=
  path (face J) hinv route1189 (by decide +kernel)

/-- n = 6849848 (mod 8388608): B = 7891024978 (mod 9663676416), clock 30, endpoint 2847187928 + 3486784401 z. -/
def route1190 : Chain :=
  ⟨⟨7891024978, 9663676416⟩, 30, [], 30⟩

theorem line1190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7891024978 9663676416 :=
  path (face J) hinv route1190 (by decide +kernel)

/-- n = 6849943 (mod 8388608): B = 7891134418 (mod 9663676416), clock 30, endpoint 8541682247 + 10460353203 z. -/
def route1191 : Chain :=
  ⟨⟨7891134418, 9663676416⟩, 30, [], 30⟩

theorem line1191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7891134418 9663676416 :=
  path (face J) hinv route1191 (by decide +kernel)

/-- n = 6850192 (mod 8388608): B = 7891421266 (mod 9663676416), clock 30, endpoint 105456701 + 129140163 z. -/
def route1192 : Chain :=
  ⟨⟨7891421266, 9663676416⟩, 30, [], 30⟩

theorem line1192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7891421266 9663676416 :=
  path (face J) hinv route1192 (by decide +kernel)

/-- n = 6850344 (mod 8388608): B = 7891596370 (mod 9663676416), clock 30, endpoint 105459041 + 129140163 z. -/
def route1193 : Chain :=
  ⟨⟨7891596370, 9663676416⟩, 30, [], 30⟩

theorem line1193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7891596370 9663676416 :=
  path (face J) hinv route1193 (by decide +kernel)

/-- n = 6850691 (mod 8388608): B = 7891996114 (mod 9663676416), clock 30, endpoint 316393148 + 387420489 z. -/
def route1194 : Chain :=
  ⟨⟨7891996114, 9663676416⟩, 30, [], 30⟩

theorem line1194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7891996114 9663676416 :=
  path (face J) hinv route1194 (by decide +kernel)

/-- n = 6851337 (mod 8388608): B = 7892740306 (mod 9663676416), clock 30, endpoint 316422983 + 387420489 z. -/
def route1195 : Chain :=
  ⟨⟨7892740306, 9663676416⟩, 30, [], 30⟩

theorem line1195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7892740306 9663676416 :=
  path (face J) hinv route1195 (by decide +kernel)

/-- n = 6851496 (mod 8388608): B = 7892923474 (mod 9663676416), clock 30, endpoint 316430327 + 387420489 z. -/
def route1196 : Chain :=
  ⟨⟨7892923474, 9663676416⟩, 30, [], 30⟩

theorem line1196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7892923474 9663676416 :=
  path (face J) hinv route1196 (by decide +kernel)

/-- n = 6851621 (mod 8388608): B = 7893067474 (mod 9663676416), clock 30, endpoint 11719856 + 14348907 z. -/
def route1197 : Chain :=
  ⟨⟨7893067474, 9663676416⟩, 30, [], 30⟩

theorem line1197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7893067474 9663676416 :=
  path (face J) hinv route1197 (by decide +kernel)

/-- n = 6851826 (mod 8388608): B = 7893303634 (mod 9663676416), clock 30, endpoint 105481856 + 129140163 z. -/
def route1198 : Chain :=
  ⟨⟨7893303634, 9663676416⟩, 30, [], 30⟩

theorem line1198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7893303634 9663676416 :=
  path (face J) hinv route1198 (by decide +kernel)

/-- n = 6851838 (mod 8388608): B = 7893317458 (mod 9663676416), clock 30, endpoint 316446122 + 387420489 z. -/
def route1199 : Chain :=
  ⟨⟨7893317458, 9663676416⟩, 30, [], 30⟩

theorem line1199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7893317458 9663676416 :=
  path (face J) hinv route1199 (by decide +kernel)

/-- n = 6852135 (mod 8388608): B = 7893659602 (mod 9663676416), clock 30, endpoint 316459838 + 387420489 z. -/
def route1200 : Chain :=
  ⟨⟨7893659602, 9663676416⟩, 30, [], 30⟩

theorem line1200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7893659602 9663676416 :=
  path (face J) hinv route1200 (by decide +kernel)

/-- n = 6852249 (mod 8388608): B = 7893790930 (mod 9663676416), clock 30, endpoint 316465103 + 387420489 z. -/
def route1201 : Chain :=
  ⟨⟨7893790930, 9663676416⟩, 30, [], 30⟩

theorem line1201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7893790930 9663676416 :=
  path (face J) hinv route1201 (by decide +kernel)

/-- n = 6852251 (mod 8388608): B = 7893793234 (mod 9663676416), clock 30, endpoint 105488399 + 129140163 z. -/
def route1202 : Chain :=
  ⟨⟨7893793234, 9663676416⟩, 30, [], 30⟩

theorem line1202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7893793234 9663676416 :=
  path (face J) hinv route1202 (by decide +kernel)

/-- n = 6852561 (mod 8388608): B = 7894150354 (mod 9663676416), clock 30, endpoint 316479512 + 387420489 z. -/
def route1203 : Chain :=
  ⟨⟨7894150354, 9663676416⟩, 30, [], 30⟩

theorem line1203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7894150354 9663676416 :=
  path (face J) hinv route1203 (by decide +kernel)

/-- n = 6852571 (mod 8388608): B = 7894161874 (mod 9663676416), clock 30, endpoint 35164442 + 43046721 z. -/
def route1204 : Chain :=
  ⟨⟨7894161874, 9663676416⟩, 30, [], 30⟩

theorem line1204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7894161874 9663676416 :=
  path (face J) hinv route1204 (by decide +kernel)

/-- n = 6852945 (mod 8388608): B = 7894592722 (mod 9663676416), clock 30, endpoint 949491740 + 1162261467 z. -/
def route1205 : Chain :=
  ⟨⟨7894592722, 9663676416⟩, 30, [], 30⟩

theorem line1205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7894592722 9663676416 :=
  path (face J) hinv route1205 (by decide +kernel)

/-- n = 6853251 (mod 8388608): B = 7894945234 (mod 9663676416), clock 30, endpoint 949534136 + 1162261467 z. -/
def route1206 : Chain :=
  ⟨⟨7894945234, 9663676416⟩, 30, [], 30⟩

theorem line1206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7894945234 9663676416 :=
  path (face J) hinv route1206 (by decide +kernel)

/-- n = 6853272 (mod 8388608): B = 7894969426 (mod 9663676416), clock 30, endpoint 949537046 + 1162261467 z. -/
def route1207 : Chain :=
  ⟨⟨7894969426, 9663676416⟩, 30, [], 30⟩

theorem line1207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7894969426 9663676416 :=
  path (face J) hinv route1207 (by decide +kernel)

/-- n = 6853591 (mod 8388608): B = 7895336914 (mod 9663676416), clock 30, endpoint 949581245 + 1162261467 z. -/
def route1208 : Chain :=
  ⟨⟨7895336914, 9663676416⟩, 30, [], 30⟩

theorem line1208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7895336914 9663676416 :=
  path (face J) hinv route1208 (by decide +kernel)

/-- n = 6853967 (mod 8388608): B = 7895770066 (mod 9663676416), clock 30, endpoint 316544447 + 387420489 z. -/
def route1209 : Chain :=
  ⟨⟨7895770066, 9663676416⟩, 30, [], 30⟩

theorem line1209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7895770066 9663676416 :=
  path (face J) hinv route1209 (by decide +kernel)

/-- n = 6854174 (mod 8388608): B = 7896008530 (mod 9663676416), clock 30, endpoint 949662020 + 1162261467 z. -/
def route1210 : Chain :=
  ⟨⟨7896008530, 9663676416⟩, 30, [], 30⟩

theorem line1210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7896008530 9663676416 :=
  path (face J) hinv route1210 (by decide +kernel)

/-- n = 6854195 (mod 8388608): B = 7896032722 (mod 9663676416), clock 30, endpoint 316554977 + 387420489 z. -/
def route1211 : Chain :=
  ⟨⟨7896032722, 9663676416⟩, 30, [], 30⟩

theorem line1211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7896032722 9663676416 :=
  path (face J) hinv route1211 (by decide +kernel)

/-- n = 6854484 (mod 8388608): B = 7896365650 (mod 9663676416), clock 30, endpoint 316568324 + 387420489 z. -/
def route1212 : Chain :=
  ⟨⟨7896365650, 9663676416⟩, 30, [], 30⟩

theorem line1212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7896365650 9663676416 :=
  path (face J) hinv route1212 (by decide +kernel)

/-- n = 6854773 (mod 8388608): B = 7896698578 (mod 9663676416), clock 30, endpoint 105527225 + 129140163 z. -/
def route1213 : Chain :=
  ⟨⟨7896698578, 9663676416⟩, 30, [], 30⟩

theorem line1213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7896698578 9663676416 :=
  path (face J) hinv route1213 (by decide +kernel)

/-- n = 6855054 (mod 8388608): B = 7897022290 (mod 9663676416), clock 30, endpoint 316594649 + 387420489 z. -/
def route1214 : Chain :=
  ⟨⟨7897022290, 9663676416⟩, 30, [], 30⟩

theorem line1214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7897022290 9663676416 :=
  path (face J) hinv route1214 (by decide +kernel)

/-- n = 6855095 (mod 8388608): B = 7897069522 (mod 9663676416), clock 30, endpoint 2849368880 + 3486784401 z. -/
def route1215 : Chain :=
  ⟨⟨7897069522, 9663676416⟩, 30, [], 30⟩

theorem line1215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7897069522 9663676416 :=
  path (face J) hinv route1215 (by decide +kernel)

/-- n = 6855266 (mod 8388608): B = 7897266514 (mod 9663676416), clock 30, endpoint 949813319 + 1162261467 z. -/
def route1216 : Chain :=
  ⟨⟨7897266514, 9663676416⟩, 30, [], 30⟩

theorem line1216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7897266514 9663676416 :=
  path (face J) hinv route1216 (by decide +kernel)

/-- n = 6855443 (mod 8388608): B = 7897470418 (mod 9663676416), clock 30, endpoint 105537539 + 129140163 z. -/
def route1217 : Chain :=
  ⟨⟨7897470418, 9663676416⟩, 30, [], 30⟩

theorem line1217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7897470418 9663676416 :=
  path (face J) hinv route1217 (by decide +kernel)

/-- n = 6855557 (mod 8388608): B = 7897601746 (mod 9663676416), clock 30, endpoint 105539294 + 129140163 z. -/
def route1218 : Chain :=
  ⟨⟨7897601746, 9663676416⟩, 30, [], 30⟩

theorem line1218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7897601746 9663676416 :=
  path (face J) hinv route1218 (by decide +kernel)

/-- n = 6855833 (mod 8388608): B = 7897919698 (mod 9663676416), clock 30, endpoint 949891880 + 1162261467 z. -/
def route1219 : Chain :=
  ⟨⟨7897919698, 9663676416⟩, 30, [], 30⟩

theorem line1219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7897919698 9663676416 :=
  path (face J) hinv route1219 (by decide +kernel)

/-- n = 6855885 (mod 8388608): B = 7897979602 (mod 9663676416), clock 30, endpoint 105544343 + 129140163 z. -/
def route1220 : Chain :=
  ⟨⟨7897979602, 9663676416⟩, 30, [], 30⟩

theorem line1220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7897979602 9663676416 :=
  path (face J) hinv route1220 (by decide +kernel)

/-- n = 6855890 (mod 8388608): B = 7897985362 (mod 9663676416), clock 30, endpoint 316633259 + 387420489 z. -/
def route1221 : Chain :=
  ⟨⟨7897985362, 9663676416⟩, 30, [], 30⟩

theorem line1221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7897985362 9663676416 :=
  path (face J) hinv route1221 (by decide +kernel)

/-- n = 6856469 (mod 8388608): B = 7898652370 (mod 9663676416), clock 30, endpoint 105553334 + 129140163 z. -/
def route1222 : Chain :=
  ⟨⟨7898652370, 9663676416⟩, 30, [], 30⟩

theorem line1222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7898652370 9663676416 :=
  path (face J) hinv route1222 (by decide +kernel)

/-- n = 6856581 (mod 8388608): B = 7898781394 (mod 9663676416), clock 30, endpoint 316665173 + 387420489 z. -/
def route1223 : Chain :=
  ⟨⟨7898781394, 9663676416⟩, 30, [], 30⟩

theorem line1223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7898781394 9663676416 :=
  path (face J) hinv route1223 (by decide +kernel)

/-- n = 6856819 (mod 8388608): B = 7899055570 (mod 9663676416), clock 30, endpoint 950028491 + 1162261467 z. -/
def route1224 : Chain :=
  ⟨⟨7899055570, 9663676416⟩, 30, [], 30⟩

theorem line1224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7899055570 9663676416 :=
  path (face J) hinv route1224 (by decide +kernel)

/-- n = 6857063 (mod 8388608): B = 7899336658 (mod 9663676416), clock 30, endpoint 105562478 + 129140163 z. -/
def route1225 : Chain :=
  ⟨⟨7899336658, 9663676416⟩, 30, [], 30⟩

theorem line1225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7899336658 9663676416 :=
  path (face J) hinv route1225 (by decide +kernel)

/-- n = 6857495 (mod 8388608): B = 7899834322 (mod 9663676416), clock 30, endpoint 105569129 + 129140163 z. -/
def route1226 : Chain :=
  ⟨⟨7899834322, 9663676416⟩, 30, [], 30⟩

theorem line1226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7899834322 9663676416 :=
  path (face J) hinv route1226 (by decide +kernel)

/-- n = 6858036 (mod 8388608): B = 7900457554 (mod 9663676416), clock 30, endpoint 35192486 + 43046721 z. -/
def route1227 : Chain :=
  ⟨⟨7900457554, 9663676416⟩, 30, [], 30⟩

theorem line1227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7900457554 9663676416 :=
  path (face J) hinv route1227 (by decide +kernel)

/-- n = 6858497 (mod 8388608): B = 7900988626 (mod 9663676416), clock 30, endpoint 316753661 + 387420489 z. -/
def route1228 : Chain :=
  ⟨⟨7900988626, 9663676416⟩, 30, [], 30⟩

theorem line1228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7900988626 9663676416 :=
  path (face J) hinv route1228 (by decide +kernel)

/-- n = 6858543 (mod 8388608): B = 7901041618 (mod 9663676416), clock 30, endpoint 25657218605 + 31381059609 z. -/
def route1229 : Chain :=
  ⟨⟨7901041618, 9663676416⟩, 30, [], 30⟩

theorem line1229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7901041618 9663676416 :=
  path (face J) hinv route1229 (by decide +kernel)

/-- n = 6858609 (mod 8388608): B = 7901117650 (mod 9663676416), clock 30, endpoint 2850829499 + 3486784401 z. -/
def route1230 : Chain :=
  ⟨⟨7901117650, 9663676416⟩, 30, [], 30⟩

theorem line1230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7901117650 9663676416 :=
  path (face J) hinv route1230 (by decide +kernel)

/-- n = 6858664 (mod 8388608): B = 7901181010 (mod 9663676416), clock 30, endpoint 316761374 + 387420489 z. -/
def route1231 : Chain :=
  ⟨⟨7901181010, 9663676416⟩, 30, [], 30⟩

theorem line1231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7901181010 9663676416 :=
  path (face J) hinv route1231 (by decide +kernel)

/-- n = 6858773 (mod 8388608): B = 7901306578 (mod 9663676416), clock 30, endpoint 105588803 + 129140163 z. -/
def route1232 : Chain :=
  ⟨⟨7901306578, 9663676416⟩, 30, [], 30⟩

theorem line1232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7901306578 9663676416 :=
  path (face J) hinv route1232 (by decide +kernel)

/-- n = 6858899 (mod 8388608): B = 7901451730 (mod 9663676416), clock 30, endpoint 316772228 + 387420489 z. -/
def route1233 : Chain :=
  ⟨⟨7901451730, 9663676416⟩, 30, [], 30⟩

theorem line1233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7901451730 9663676416 :=
  path (face J) hinv route1233 (by decide +kernel)

/-- n = 6859001 (mod 8388608): B = 7901569234 (mod 9663676416), clock 30, endpoint 105592313 + 129140163 z. -/
def route1234 : Chain :=
  ⟨⟨7901569234, 9663676416⟩, 30, [], 30⟩

theorem line1234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7901569234 9663676416 :=
  path (face J) hinv route1234 (by decide +kernel)

/-- n = 6859113 (mod 8388608): B = 7901698258 (mod 9663676416), clock 30, endpoint 2851038992 + 3486784401 z. -/
def route1235 : Chain :=
  ⟨⟨7901698258, 9663676416⟩, 30, [], 30⟩

theorem line1235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7901698258 9663676416 :=
  path (face J) hinv route1235 (by decide +kernel)

/-- n = 6859205 (mod 8388608): B = 7901804242 (mod 9663676416), clock 30, endpoint 105595454 + 129140163 z. -/
def route1236 : Chain :=
  ⟨⟨7901804242, 9663676416⟩, 30, [], 30⟩

theorem line1236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7901804242 9663676416 :=
  path (face J) hinv route1236 (by decide +kernel)

/-- n = 6859502 (mod 8388608): B = 7902146386 (mod 9663676416), clock 30, endpoint 950400227 + 1162261467 z. -/
def route1237 : Chain :=
  ⟨⟨7902146386, 9663676416⟩, 30, [], 30⟩

theorem line1237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7902146386 9663676416 :=
  path (face J) hinv route1237 (by decide +kernel)

/-- n = 6859550 (mod 8388608): B = 7902201682 (mod 9663676416), clock 30, endpoint 950406878 + 1162261467 z. -/
def route1238 : Chain :=
  ⟨⟨7902201682, 9663676416⟩, 30, [], 30⟩

theorem line1238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7902201682 9663676416 :=
  path (face J) hinv route1238 (by decide +kernel)

/-- n = 6859590 (mod 8388608): B = 7902247762 (mod 9663676416), clock 30, endpoint 316804142 + 387420489 z. -/
def route1239 : Chain :=
  ⟨⟨7902247762, 9663676416⟩, 30, [], 30⟩

theorem line1239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7902247762 9663676416 :=
  path (face J) hinv route1239 (by decide +kernel)

/-- n = 6859778 (mod 8388608): B = 7902464338 (mod 9663676416), clock 30, endpoint 950438468 + 1162261467 z. -/
def route1240 : Chain :=
  ⟨⟨7902464338, 9663676416⟩, 30, [], 30⟩

theorem line1240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7902464338 9663676416 :=
  path (face J) hinv route1240 (by decide +kernel)

/-- n = 6859942 (mod 8388608): B = 7902653266 (mod 9663676416), clock 30, endpoint 950461190 + 1162261467 z. -/
def route1241 : Chain :=
  ⟨⟨7902653266, 9663676416⟩, 30, [], 30⟩

theorem line1241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7902653266 9663676416 :=
  path (face J) hinv route1241 (by decide +kernel)

/-- n = 6860120 (mod 8388608): B = 7902858322 (mod 9663676416), clock 30, endpoint 950485853 + 1162261467 z. -/
def route1242 : Chain :=
  ⟨⟨7902858322, 9663676416⟩, 30, [], 30⟩

theorem line1242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7902858322 9663676416 :=
  path (face J) hinv route1242 (by decide +kernel)

/-- n = 6860367 (mod 8388608): B = 7903142866 (mod 9663676416), clock 30, endpoint 2851560227 + 3486784401 z. -/
def route1243 : Chain :=
  ⟨⟨7903142866, 9663676416⟩, 30, [], 30⟩

theorem line1243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7903142866 9663676416 :=
  path (face J) hinv route1243 (by decide +kernel)

/-- n = 6860442 (mod 8388608): B = 7903229266 (mod 9663676416), clock 30, endpoint 950530466 + 1162261467 z. -/
def route1244 : Chain :=
  ⟨⟨7903229266, 9663676416⟩, 30, [], 30⟩

theorem line1244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7903229266 9663676416 :=
  path (face J) hinv route1244 (by decide +kernel)

/-- n = 6860594 (mod 8388608): B = 7903404370 (mod 9663676416), clock 30, endpoint 950551526 + 1162261467 z. -/
def route1245 : Chain :=
  ⟨⟨7903404370, 9663676416⟩, 30, [], 30⟩

theorem line1245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7903404370 9663676416 :=
  path (face J) hinv route1245 (by decide +kernel)

/-- n = 6860648 (mod 8388608): B = 7903466578 (mod 9663676416), clock 30, endpoint 316853003 + 387420489 z. -/
def route1246 : Chain :=
  ⟨⟨7903466578, 9663676416⟩, 30, [], 30⟩

theorem line1246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7903466578 9663676416 :=
  path (face J) hinv route1246 (by decide +kernel)

/-- n = 6860724 (mod 8388608): B = 7903554130 (mod 9663676416), clock 30, endpoint 316856513 + 387420489 z. -/
def route1247 : Chain :=
  ⟨⟨7903554130, 9663676416⟩, 30, [], 30⟩

theorem line1247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7903554130 9663676416 :=
  path (face J) hinv route1247 (by decide +kernel)

/-- n = 6861167 (mod 8388608): B = 7904064466 (mod 9663676416), clock 30, endpoint 105625658 + 129140163 z. -/
def route1248 : Chain :=
  ⟨⟨7904064466, 9663676416⟩, 30, [], 30⟩

theorem line1248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7904064466 9663676416 :=
  path (face J) hinv route1248 (by decide +kernel)

/-- n = 6861552 (mod 8388608): B = 7904507986 (mod 9663676416), clock 30, endpoint 316894754 + 387420489 z. -/
def route1249 : Chain :=
  ⟨⟨7904507986, 9663676416⟩, 30, [], 30⟩

theorem line1249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7904507986 9663676416 :=
  path (face J) hinv route1249 (by decide +kernel)

/-- n = 6861914 (mod 8388608): B = 7904925010 (mod 9663676416), clock 30, endpoint 950734415 + 1162261467 z. -/
def route1250 : Chain :=
  ⟨⟨7904925010, 9663676416⟩, 30, [], 30⟩

theorem line1250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7904925010 9663676416 :=
  path (face J) hinv route1250 (by decide +kernel)

/-- n = 6862006 (mod 8388608): B = 7905030994 (mod 9663676416), clock 30, endpoint 316915721 + 387420489 z. -/
def route1251 : Chain :=
  ⟨⟨7905030994, 9663676416⟩, 30, [], 30⟩

theorem line1251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7905030994 9663676416 :=
  path (face J) hinv route1251 (by decide +kernel)

/-- n = 6862503 (mod 8388608): B = 7905603538 (mod 9663676416), clock 30, endpoint 2852448068 + 3486784401 z. -/
def route1252 : Chain :=
  ⟨⟨7905603538, 9663676416⟩, 30, [], 30⟩

theorem line1252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7905603538 9663676416 :=
  path (face J) hinv route1252 (by decide +kernel)

/-- n = 6862649 (mod 8388608): B = 7905771730 (mod 9663676416), clock 30, endpoint 105648473 + 129140163 z. -/
def route1253 : Chain :=
  ⟨⟨7905771730, 9663676416⟩, 30, [], 30⟩

theorem line1253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7905771730 9663676416 :=
  path (face J) hinv route1253 (by decide +kernel)

/-- n = 6862734 (mod 8388608): B = 7905869650 (mod 9663676416), clock 30, endpoint 950848028 + 1162261467 z. -/
def route1254 : Chain :=
  ⟨⟨7905869650, 9663676416⟩, 30, [], 30⟩

theorem line1254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7905869650 9663676416 :=
  path (face J) hinv route1254 (by decide +kernel)

/-- n = 6862803 (mod 8388608): B = 7905949138 (mod 9663676416), clock 30, endpoint 950857589 + 1162261467 z. -/
def route1255 : Chain :=
  ⟨⟨7905949138, 9663676416⟩, 30, [], 30⟩

theorem line1255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7905949138 9663676416 :=
  path (face J) hinv route1255 (by decide +kernel)

/-- n = 6862807 (mod 8388608): B = 7905953746 (mod 9663676416), clock 30, endpoint 2852574428 + 3486784401 z. -/
def route1256 : Chain :=
  ⟨⟨7905953746, 9663676416⟩, 30, [], 30⟩

theorem line1256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7905953746 9663676416 :=
  path (face J) hinv route1256 (by decide +kernel)

/-- n = 6863106 (mod 8388608): B = 7906298194 (mod 9663676416), clock 30, endpoint 2852698709 + 3486784401 z. -/
def route1257 : Chain :=
  ⟨⟨7906298194, 9663676416⟩, 30, [], 30⟩

theorem line1257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7906298194 9663676416 :=
  path (face J) hinv route1257 (by decide +kernel)

/-- n = 6863502 (mod 8388608): B = 7906754386 (mod 9663676416), clock 30, endpoint 950954438 + 1162261467 z. -/
def route1258 : Chain :=
  ⟨⟨7906754386, 9663676416⟩, 30, [], 30⟩

theorem line1258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7906754386 9663676416 :=
  path (face J) hinv route1258 (by decide +kernel)

/-- n = 6863630 (mod 8388608): B = 7906901842 (mod 9663676416), clock 30, endpoint 105663575 + 129140163 z. -/
def route1259 : Chain :=
  ⟨⟨7906901842, 9663676416⟩, 30, [], 30⟩

theorem line1259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7906901842 9663676416 :=
  path (face J) hinv route1259 (by decide +kernel)

/-- n = 6864167 (mod 8388608): B = 7907520466 (mod 9663676416), clock 30, endpoint 317015525 + 387420489 z. -/
def route1260 : Chain :=
  ⟨⟨7907520466, 9663676416⟩, 30, [], 30⟩

theorem line1260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7907520466 9663676416 :=
  path (face J) hinv route1260 (by decide +kernel)

/-- n = 6864802 (mod 8388608): B = 7908251986 (mod 9663676416), clock 30, endpoint 951134555 + 1162261467 z. -/
def route1261 : Chain :=
  ⟨⟨7908251986, 9663676416⟩, 30, [], 30⟩

theorem line1261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7908251986 9663676416 :=
  path (face J) hinv route1261 (by decide +kernel)

/-- n = 6864820 (mod 8388608): B = 7908272722 (mod 9663676416), clock 30, endpoint 317045684 + 387420489 z. -/
def route1262 : Chain :=
  ⟨⟨7908272722, 9663676416⟩, 30, [], 30⟩

theorem line1262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7908272722 9663676416 :=
  path (face J) hinv route1262 (by decide +kernel)

/-- n = 6864863 (mod 8388608): B = 7908322258 (mod 9663676416), clock 30, endpoint 8560287056 + 10460353203 z. -/
def route1263 : Chain :=
  ⟨⟨7908322258, 9663676416⟩, 30, [], 30⟩

theorem line1263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7908322258 9663676416 :=
  path (face J) hinv route1263 (by decide +kernel)

/-- n = 6865230 (mod 8388608): B = 7908745042 (mod 9663676416), clock 30, endpoint 2853581564 + 3486784401 z. -/
def route1264 : Chain :=
  ⟨⟨7908745042, 9663676416⟩, 30, [], 30⟩

theorem line1264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7908745042 9663676416 :=
  path (face J) hinv route1264 (by decide +kernel)

/-- n = 6865447 (mod 8388608): B = 7908995026 (mod 9663676416), clock 30, endpoint 2853671762 + 3486784401 z. -/
def route1265 : Chain :=
  ⟨⟨7908995026, 9663676416⟩, 30, [], 30⟩

theorem line1265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7908995026 9663676416 :=
  path (face J) hinv route1265 (by decide +kernel)

/-- n = 6865781 (mod 8388608): B = 7909379794 (mod 9663676416), clock 30, endpoint 35232230 + 43046721 z. -/
def route1266 : Chain :=
  ⟨⟨7909379794, 9663676416⟩, 30, [], 30⟩

theorem line1266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7909379794 9663676416 :=
  path (face J) hinv route1266 (by decide +kernel)

/-- n = 6866050 (mod 8388608): B = 7909689682 (mod 9663676416), clock 30, endpoint 2853922403 + 3486784401 z. -/
def route1267 : Chain :=
  ⟨⟨7909689682, 9663676416⟩, 30, [], 30⟩

theorem line1267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7909689682 9663676416 :=
  path (face J) hinv route1267 (by decide +kernel)

/-- n = 6866302 (mod 8388608): B = 7909979986 (mod 9663676416), clock 30, endpoint 317114129 + 387420489 z. -/
def route1268 : Chain :=
  ⟨⟨7909979986, 9663676416⟩, 30, [], 30⟩

theorem line1268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7909979986 9663676416 :=
  path (face J) hinv route1268 (by decide +kernel)

/-- n = 6866744 (mod 8388608): B = 7910489170 (mod 9663676416), clock 30, endpoint 2854210871 + 3486784401 z. -/
def route1269 : Chain :=
  ⟨⟨7910489170, 9663676416⟩, 30, [], 30⟩

theorem line1269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7910489170 9663676416 :=
  path (face J) hinv route1269 (by decide +kernel)

/-- n = 6867086 (mod 8388608): B = 7910883154 (mod 9663676416), clock 30, endpoint 2854353026 + 3486784401 z. -/
def route1270 : Chain :=
  ⟨⟨7910883154, 9663676416⟩, 30, [], 30⟩

theorem line1270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7910883154 9663676416 :=
  path (face J) hinv route1270 (by decide +kernel)

/-- n = 6867207 (mod 8388608): B = 7911022546 (mod 9663676416), clock 30, endpoint 317155925 + 387420489 z. -/
def route1271 : Chain :=
  ⟨⟨7911022546, 9663676416⟩, 30, [], 30⟩

theorem line1271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7911022546 9663676416 :=
  path (face J) hinv route1271 (by decide +kernel)

/-- n = 6867335 (mod 8388608): B = 7911170002 (mod 9663676416), clock 30, endpoint 317161838 + 387420489 z. -/
def route1272 : Chain :=
  ⟨⟨7911170002, 9663676416⟩, 30, [], 30⟩

theorem line1272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7911170002 9663676416 :=
  path (face J) hinv route1272 (by decide +kernel)

/-- n = 6867855 (mod 8388608): B = 7911769042 (mod 9663676416), clock 30, endpoint 105728618 + 129140163 z. -/
def route1273 : Chain :=
  ⟨⟨7911769042, 9663676416⟩, 30, [], 30⟩

theorem line1273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7911769042 9663676416 :=
  path (face J) hinv route1273 (by decide +kernel)

/-- n = 6867967 (mod 8388608): B = 7911898066 (mod 9663676416), clock 30, endpoint 317191025 + 387420489 z. -/
def route1274 : Chain :=
  ⟨⟨7911898066, 9663676416⟩, 30, [], 30⟩

theorem line1274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7911898066 9663676416 :=
  path (face J) hinv route1274 (by decide +kernel)

/-- n = 6867998 (mod 8388608): B = 7911933778 (mod 9663676416), clock 30, endpoint 2854732106 + 3486784401 z. -/
def route1275 : Chain :=
  ⟨⟨7911933778, 9663676416⟩, 30, [], 30⟩

theorem line1275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7911933778 9663676416 :=
  path (face J) hinv route1275 (by decide +kernel)

/-- n = 6868914 (mod 8388608): B = 7912989010 (mod 9663676416), clock 30, endpoint 951704282 + 1162261467 z. -/
def route1276 : Chain :=
  ⟨⟨7912989010, 9663676416⟩, 30, [], 30⟩

theorem line1276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7912989010 9663676416 :=
  path (face J) hinv route1276 (by decide +kernel)

/-- n = 6868952 (mod 8388608): B = 7913032786 (mod 9663676416), clock 30, endpoint 951709547 + 1162261467 z. -/
def route1277 : Chain :=
  ⟨⟨7913032786, 9663676416⟩, 30, [], 30⟩

theorem line1277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7913032786 9663676416 :=
  path (face J) hinv route1277 (by decide +kernel)

/-- n = 6869119 (mod 8388608): B = 7913225170 (mod 9663676416), clock 30, endpoint 951732686 + 1162261467 z. -/
def route1278 : Chain :=
  ⟨⟨7913225170, 9663676416⟩, 30, [], 30⟩

theorem line1278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7913225170 9663676416 :=
  path (face J) hinv route1278 (by decide +kernel)

/-- n = 6869233 (mod 8388608): B = 7913356498 (mod 9663676416), clock 30, endpoint 951748481 + 1162261467 z. -/
def route1279 : Chain :=
  ⟨⟨7913356498, 9663676416⟩, 30, [], 30⟩

theorem line1279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7913356498 9663676416 :=
  path (face J) hinv route1279 (by decide +kernel)

/-- n = 6869335 (mod 8388608): B = 7913474002 (mod 9663676416), clock 30, endpoint 317254205 + 387420489 z. -/
def route1280 : Chain :=
  ⟨⟨7913474002, 9663676416⟩, 30, [], 30⟩

theorem line1280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7913474002 9663676416 :=
  path (face J) hinv route1280 (by decide +kernel)

/-- n = 6869771 (mod 8388608): B = 7913976274 (mod 9663676416), clock 30, endpoint 35252705 + 43046721 z. -/
def route1281 : Chain :=
  ⟨⟨7913976274, 9663676416⟩, 30, [], 30⟩

theorem line1281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7913976274 9663676416 :=
  path (face J) hinv route1281 (by decide +kernel)

/-- n = 6869989 (mod 8388608): B = 7914227410 (mod 9663676416), clock 30, endpoint 317284409 + 387420489 z. -/
def route1282 : Chain :=
  ⟨⟨7914227410, 9663676416⟩, 30, [], 30⟩

theorem line1282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7914227410 9663676416 :=
  path (face J) hinv route1282 (by decide +kernel)

/-- n = 6870363 (mod 8388608): B = 7914658258 (mod 9663676416), clock 30, endpoint 105767228 + 129140163 z. -/
def route1283 : Chain :=
  ⟨⟨7914658258, 9663676416⟩, 30, [], 30⟩

theorem line1283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7914658258 9663676416 :=
  path (face J) hinv route1283 (by decide +kernel)

/-- n = 6870487 (mod 8388608): B = 7914801106 (mod 9663676416), clock 30, endpoint 951922226 + 1162261467 z. -/
def route1284 : Chain :=
  ⟨⟨7914801106, 9663676416⟩, 30, [], 30⟩

theorem line1284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7914801106 9663676416 :=
  path (face J) hinv route1284 (by decide +kernel)

/-- n = 6870618 (mod 8388608): B = 7914952018 (mod 9663676416), clock 30, endpoint 2855821124 + 3486784401 z. -/
def route1285 : Chain :=
  ⟨⟨7914952018, 9663676416⟩, 30, [], 30⟩

theorem line1285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7914952018 9663676416 :=
  path (face J) hinv route1285 (by decide +kernel)

/-- n = 6870886 (mod 8388608): B = 7915260754 (mod 9663676416), clock 30, endpoint 317325836 + 387420489 z. -/
def route1286 : Chain :=
  ⟨⟨7915260754, 9663676416⟩, 30, [], 30⟩

theorem line1286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7915260754 9663676416 :=
  path (face J) hinv route1286 (by decide +kernel)

/-- n = 6871032 (mod 8388608): B = 7915428946 (mod 9663676416), clock 30, endpoint 951997736 + 1162261467 z. -/
def route1287 : Chain :=
  ⟨⟨7915428946, 9663676416⟩, 30, [], 30⟩

theorem line1287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7915428946 9663676416 :=
  path (face J) hinv route1287 (by decide +kernel)

/-- n = 6871156 (mod 8388608): B = 7915571794 (mod 9663676416), clock 30, endpoint 952014917 + 1162261467 z. -/
def route1288 : Chain :=
  ⟨⟨7915571794, 9663676416⟩, 30, [], 30⟩

theorem line1288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7915571794 9663676416 :=
  path (face J) hinv route1288 (by decide +kernel)

/-- n = 6871289 (mod 8388608): B = 7915725010 (mod 9663676416), clock 30, endpoint 105781484 + 129140163 z. -/
def route1289 : Chain :=
  ⟨⟨7915725010, 9663676416⟩, 30, [], 30⟩

theorem line1289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7915725010 9663676416 :=
  path (face J) hinv route1289 (by decide +kernel)

/-- n = 6871379 (mod 8388608): B = 7915828690 (mod 9663676416), clock 30, endpoint 952045814 + 1162261467 z. -/
def route1290 : Chain :=
  ⟨⟨7915828690, 9663676416⟩, 30, [], 30⟩

theorem line1290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7915828690 9663676416 :=
  path (face J) hinv route1290 (by decide +kernel)

/-- n = 6871817 (mod 8388608): B = 7916333266 (mod 9663676416), clock 30, endpoint 952106501 + 1162261467 z. -/
def route1291 : Chain :=
  ⟨⟨7916333266, 9663676416⟩, 30, [], 30⟩

theorem line1291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7916333266 9663676416 :=
  path (face J) hinv route1291 (by decide +kernel)

/-- n = 6872114 (mod 8388608): B = 7916675410 (mod 9663676416), clock 30, endpoint 8569328843 + 10460353203 z. -/
def route1292 : Chain :=
  ⟨⟨7916675410, 9663676416⟩, 30, [], 30⟩

theorem line1292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7916675410 9663676416 :=
  path (face J) hinv route1292 (by decide +kernel)

/-- n = 6872134 (mod 8388608): B = 7916698450 (mod 9663676416), clock 30, endpoint 952150421 + 1162261467 z. -/
def route1293 : Chain :=
  ⟨⟨7916698450, 9663676416⟩, 30, [], 30⟩

theorem line1293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7916698450 9663676416 :=
  path (face J) hinv route1293 (by decide +kernel)

/-- n = 6872729 (mod 8388608): B = 7917383890 (mod 9663676416), clock 30, endpoint 952232861 + 1162261467 z. -/
def route1294 : Chain :=
  ⟨⟨7917383890, 9663676416⟩, 30, [], 30⟩

theorem line1294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7917383890 9663676416 :=
  path (face J) hinv route1294 (by decide +kernel)

/-- n = 6873123 (mod 8388608): B = 7917837778 (mod 9663676416), clock 30, endpoint 105809717 + 129140163 z. -/
def route1295 : Chain :=
  ⟨⟨7917837778, 9663676416⟩, 30, [], 30⟩

theorem line1295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7917837778 9663676416 :=
  path (face J) hinv route1295 (by decide +kernel)

/-- n = 6873189 (mod 8388608): B = 7917913810 (mod 9663676416), clock 30, endpoint 317432198 + 387420489 z. -/
def route1296 : Chain :=
  ⟨⟨7917913810, 9663676416⟩, 30, [], 30⟩

theorem line1296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7917913810 9663676416 :=
  path (face J) hinv route1296 (by decide +kernel)

/-- n = 6873655 (mod 8388608): B = 7918450642 (mod 9663676416), clock 30, endpoint 105817907 + 129140163 z. -/
def route1297 : Chain :=
  ⟨⟨7918450642, 9663676416⟩, 30, [], 30⟩

theorem line1297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7918450642 9663676416 :=
  path (face J) hinv route1297 (by decide +kernel)

/-- n = 6873683 (mod 8388608): B = 7918482898 (mod 9663676416), clock 30, endpoint 105818339 + 129140163 z. -/
def route1298 : Chain :=
  ⟨⟨7918482898, 9663676416⟩, 30, [], 30⟩

theorem line1298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7918482898 9663676416 :=
  path (face J) hinv route1298 (by decide +kernel)

/-- n = 6873767 (mod 8388608): B = 7918579666 (mod 9663676416), clock 30, endpoint 2857130030 + 3486784401 z. -/
def route1299 : Chain :=
  ⟨⟨7918579666, 9663676416⟩, 30, [], 30⟩

theorem line1299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7918579666 9663676416 :=
  path (face J) hinv route1299 (by decide +kernel)

/-- n = 6875151 (mod 8388608): B = 7920174034 (mod 9663676416), clock 30, endpoint 105840938 + 129140163 z. -/
def route1300 : Chain :=
  ⟨⟨7920174034, 9663676416⟩, 30, [], 30⟩

theorem line1300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7920174034 9663676416 :=
  path (face J) hinv route1300 (by decide +kernel)

/-- n = 6875631 (mod 8388608): B = 7920726994 (mod 9663676416), clock 30, endpoint 105848327 + 129140163 z. -/
def route1301 : Chain :=
  ⟨⟨7920726994, 9663676416⟩, 30, [], 30⟩

theorem line1301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7920726994 9663676416 :=
  path (face J) hinv route1301 (by decide +kernel)

/-- n = 6875927 (mod 8388608): B = 7921067986 (mod 9663676416), clock 30, endpoint 35284295 + 43046721 z. -/
def route1302 : Chain :=
  ⟨⟨7921067986, 9663676416⟩, 30, [], 30⟩

theorem line1302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7921067986 9663676416 :=
  path (face J) hinv route1302 (by decide +kernel)

/-- n = 6875946 (mod 8388608): B = 7921089874 (mod 9663676416), clock 30, endpoint 2858035745 + 3486784401 z. -/
def route1303 : Chain :=
  ⟨⟨7921089874, 9663676416⟩, 30, [], 30⟩

theorem line1303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7921089874 9663676416 :=
  path (face J) hinv route1303 (by decide +kernel)

/-- n = 6876116 (mod 8388608): B = 7921285714 (mod 9663676416), clock 30, endpoint 952702136 + 1162261467 z. -/
def route1304 : Chain :=
  ⟨⟨7921285714, 9663676416⟩, 30, [], 30⟩

theorem line1304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7921285714 9663676416 :=
  path (face J) hinv route1304 (by decide +kernel)

/-- n = 6876206 (mod 8388608): B = 7921389394 (mod 9663676416), clock 30, endpoint 317571536 + 387420489 z. -/
def route1305 : Chain :=
  ⟨⟨7921389394, 9663676416⟩, 30, [], 30⟩

theorem line1305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7921389394 9663676416 :=
  path (face J) hinv route1305 (by decide +kernel)

/-- n = 6876250 (mod 8388608): B = 7921440082 (mod 9663676416), clock 30, endpoint 2858162105 + 3486784401 z. -/
def route1306 : Chain :=
  ⟨⟨7921440082, 9663676416⟩, 30, [], 30⟩

theorem line1306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7921440082 9663676416 :=
  path (face J) hinv route1306 (by decide +kernel)

/-- n = 6876333 (mod 8388608): B = 7921535698 (mod 9663676416), clock 30, endpoint 317577401 + 387420489 z. -/
def route1307 : Chain :=
  ⟨⟨7921535698, 9663676416⟩, 30, [], 30⟩

theorem line1307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7921535698 9663676416 :=
  path (face J) hinv route1307 (by decide +kernel)

/-- n = 6876398 (mod 8388608): B = 7921610578 (mod 9663676416), clock 30, endpoint 105860135 + 129140163 z. -/
def route1308 : Chain :=
  ⟨⟨7921610578, 9663676416⟩, 30, [], 30⟩

theorem line1308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7921610578 9663676416 :=
  path (face J) hinv route1308 (by decide +kernel)

/-- n = 6876480 (mod 8388608): B = 7921705042 (mod 9663676416), clock 30, endpoint 317584190 + 387420489 z. -/
def route1309 : Chain :=
  ⟨⟨7921705042, 9663676416⟩, 30, [], 30⟩

theorem line1309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7921705042 9663676416 :=
  path (face J) hinv route1309 (by decide +kernel)

/-- n = 6876554 (mod 8388608): B = 7921790290 (mod 9663676416), clock 30, endpoint 2858288465 + 3486784401 z. -/
def route1310 : Chain :=
  ⟨⟨7921790290, 9663676416⟩, 30, [], 30⟩

theorem line1310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7921790290 9663676416 :=
  path (face J) hinv route1310 (by decide +kernel)

/-- n = 6876820 (mod 8388608): B = 7922096722 (mod 9663676416), clock 30, endpoint 2858399030 + 3486784401 z. -/
def route1311 : Chain :=
  ⟨⟨7922096722, 9663676416⟩, 30, [], 30⟩

theorem line1311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7922096722 9663676416 :=
  path (face J) hinv route1311 (by decide +kernel)

/-- n = 6877186 (mod 8388608): B = 7922518354 (mod 9663676416), clock 30, endpoint 952850387 + 1162261467 z. -/
def route1312 : Chain :=
  ⟨⟨7922518354, 9663676416⟩, 30, [], 30⟩

theorem line1312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7922518354 9663676416 :=
  path (face J) hinv route1312 (by decide +kernel)

/-- n = 6877217 (mod 8388608): B = 7922554066 (mod 9663676416), clock 30, endpoint 317618228 + 387420489 z. -/
def route1313 : Chain :=
  ⟨⟨7922554066, 9663676416⟩, 30, [], 30⟩

theorem line1313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7922554066 9663676416 :=
  path (face J) hinv route1313 (by decide +kernel)

/-- n = 6877431 (mod 8388608): B = 7922800594 (mod 9663676416), clock 30, endpoint 105876038 + 129140163 z. -/
def route1314 : Chain :=
  ⟨⟨7922800594, 9663676416⟩, 30, [], 30⟩

theorem line1314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7922800594 9663676416 :=
  path (face J) hinv route1314 (by decide +kernel)

/-- n = 6877624 (mod 8388608): B = 7923022930 (mod 9663676416), clock 30, endpoint 952911074 + 1162261467 z. -/
def route1315 : Chain :=
  ⟨⟨7923022930, 9663676416⟩, 30, [], 30⟩

theorem line1315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7923022930 9663676416 :=
  path (face J) hinv route1315 (by decide +kernel)

/-- n = 6877795 (mod 8388608): B = 7923219922 (mod 9663676416), clock 30, endpoint 2858804300 + 3486784401 z. -/
def route1316 : Chain :=
  ⟨⟨7923219922, 9663676416⟩, 30, [], 30⟩

theorem line1316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7923219922 9663676416 :=
  path (face J) hinv route1316 (by decide +kernel)

/-- n = 6878255 (mod 8388608): B = 7923749842 (mod 9663676416), clock 30, endpoint 952998500 + 1162261467 z. -/
def route1317 : Chain :=
  ⟨⟨7923749842, 9663676416⟩, 30, [], 30⟩

theorem line1317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7923749842 9663676416 :=
  path (face J) hinv route1317 (by decide +kernel)

/-- n = 6878334 (mod 8388608): B = 7923840850 (mod 9663676416), clock 30, endpoint 317669816 + 387420489 z. -/
def route1318 : Chain :=
  ⟨⟨7923840850, 9663676416⟩, 30, [], 30⟩

theorem line1318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7923840850 9663676416 :=
  path (face J) hinv route1318 (by decide +kernel)

/-- n = 6878559 (mod 8388608): B = 7924100050 (mod 9663676416), clock 30, endpoint 953040620 + 1162261467 z. -/
def route1319 : Chain :=
  ⟨⟨7924100050, 9663676416⟩, 30, [], 30⟩

theorem line1319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7924100050 9663676416 :=
  path (face J) hinv route1319 (by decide +kernel)

/-- n = 6878790 (mod 8388608): B = 7924366162 (mod 9663676416), clock 30, endpoint 317690876 + 387420489 z. -/
def route1320 : Chain :=
  ⟨⟨7924366162, 9663676416⟩, 30, [], 30⟩

theorem line1320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7924366162 9663676416 :=
  path (face J) hinv route1320 (by decide +kernel)

/-- n = 6878867 (mod 8388608): B = 7924454866 (mod 9663676416), clock 30, endpoint 2859249881 + 3486784401 z. -/
def route1321 : Chain :=
  ⟨⟨7924454866, 9663676416⟩, 30, [], 30⟩

theorem line1321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7924454866 9663676416 :=
  path (face J) hinv route1321 (by decide +kernel)

/-- n = 6879102 (mod 8388608): B = 7924725586 (mod 9663676416), clock 30, endpoint 317705285 + 387420489 z. -/
def route1322 : Chain :=
  ⟨⟨7924725586, 9663676416⟩, 30, [], 30⟩

theorem line1322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7924725586 9663676416 :=
  path (face J) hinv route1322 (by decide +kernel)

/-- n = 6879347 (mod 8388608): B = 7925007826 (mod 9663676416), clock 30, endpoint 953149799 + 1162261467 z. -/
def route1323 : Chain :=
  ⟨⟨7925007826, 9663676416⟩, 30, [], 30⟩

theorem line1323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7925007826 9663676416 :=
  path (face J) hinv route1323 (by decide +kernel)

/-- n = 6879679 (mod 8388608): B = 7925390290 (mod 9663676416), clock 30, endpoint 953195798 + 1162261467 z. -/
def route1324 : Chain :=
  ⟨⟨7925390290, 9663676416⟩, 30, [], 30⟩

theorem line1324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7925390290 9663676416 :=
  path (face J) hinv route1324 (by decide +kernel)

/-- n = 6880320 (mod 8388608): B = 7926128722 (mod 9663676416), clock 30, endpoint 953284610 + 1162261467 z. -/
def route1325 : Chain :=
  ⟨⟨7926128722, 9663676416⟩, 30, [], 30⟩

theorem line1325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7926128722 9663676416 :=
  path (face J) hinv route1325 (by decide +kernel)

/-- n = 6880342 (mod 8388608): B = 7926154066 (mod 9663676416), clock 30, endpoint 953287658 + 1162261467 z. -/
def route1326 : Chain :=
  ⟨⟨7926154066, 9663676416⟩, 30, [], 30⟩

theorem line1326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7926154066 9663676416 :=
  path (face J) hinv route1326 (by decide +kernel)

/-- n = 6880456 (mod 8388608): B = 7926285394 (mod 9663676416), clock 30, endpoint 953303453 + 1162261467 z. -/
def route1327 : Chain :=
  ⟨⟨7926285394, 9663676416⟩, 30, [], 30⟩

theorem line1327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7926285394 9663676416 :=
  path (face J) hinv route1327 (by decide +kernel)

/-- n = 6880488 (mod 8388608): B = 7926322258 (mod 9663676416), clock 30, endpoint 105923099 + 129140163 z. -/
def route1328 : Chain :=
  ⟨⟨7926322258, 9663676416⟩, 30, [], 30⟩

theorem line1328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7926322258 9663676416 :=
  path (face J) hinv route1328 (by decide +kernel)

/-- n = 6880533 (mod 8388608): B = 7926374098 (mod 9663676416), clock 30, endpoint 105923792 + 129140163 z. -/
def route1329 : Chain :=
  ⟨⟨7926374098, 9663676416⟩, 30, [], 30⟩

theorem line1329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7926374098 9663676416 :=
  path (face J) hinv route1329 (by decide +kernel)

/-- n = 6880706 (mod 8388608): B = 7926573394 (mod 9663676416), clock 30, endpoint 317779364 + 387420489 z. -/
def route1330 : Chain :=
  ⟨⟨7926573394, 9663676416⟩, 30, [], 30⟩

theorem line1330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7926573394 9663676416 :=
  path (face J) hinv route1330 (by decide +kernel)

/-- n = 6880934 (mod 8388608): B = 7926836050 (mod 9663676416), clock 30, endpoint 317789894 + 387420489 z. -/
def route1331 : Chain :=
  ⟨⟨7926836050, 9663676416⟩, 30, [], 30⟩

theorem line1331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7926836050 9663676416 :=
  path (face J) hinv route1331 (by decide +kernel)

/-- n = 6881086 (mod 8388608): B = 7927011154 (mod 9663676416), clock 30, endpoint 105932306 + 129140163 z. -/
def route1332 : Chain :=
  ⟨⟨7927011154, 9663676416⟩, 30, [], 30⟩

theorem line1332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7927011154 9663676416 :=
  path (face J) hinv route1332 (by decide +kernel)

/-- n = 6881438 (mod 8388608): B = 7927416658 (mod 9663676416), clock 30, endpoint 105937724 + 129140163 z. -/
def route1333 : Chain :=
  ⟨⟨7927416658, 9663676416⟩, 30, [], 30⟩

theorem line1333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7927416658 9663676416 :=
  path (face J) hinv route1333 (by decide +kernel)

/-- n = 6881512 (mod 8388608): B = 7927501906 (mod 9663676416), clock 30, endpoint 2860349294 + 3486784401 z. -/
def route1334 : Chain :=
  ⟨⟨7927501906, 9663676416⟩, 30, [], 30⟩

theorem line1334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7927501906 9663676416 :=
  path (face J) hinv route1334 (by decide +kernel)

/-- n = 6881699 (mod 8388608): B = 7927717330 (mod 9663676416), clock 30, endpoint 317825228 + 387420489 z. -/
def route1335 : Chain :=
  ⟨⟨7927717330, 9663676416⟩, 30, [], 30⟩

theorem line1335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7927717330 9663676416 :=
  path (face J) hinv route1335 (by decide +kernel)

/-- n = 6881955 (mod 8388608): B = 7928012242 (mod 9663676416), clock 30, endpoint 35315228 + 43046721 z. -/
def route1336 : Chain :=
  ⟨⟨7928012242, 9663676416⟩, 30, [], 30⟩

theorem line1336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7928012242 9663676416 :=
  path (face J) hinv route1336 (by decide +kernel)

/-- n = 6882094 (mod 8388608): B = 7928172370 (mod 9663676416), clock 30, endpoint 2860591205 + 3486784401 z. -/
def route1337 : Chain :=
  ⟨⟨7928172370, 9663676416⟩, 30, [], 30⟩

theorem line1337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7928172370 9663676416 :=
  path (face J) hinv route1337 (by decide +kernel)

/-- n = 6882186 (mod 8388608): B = 7928278354 (mod 9663676416), clock 30, endpoint 2860629446 + 3486784401 z. -/
def route1338 : Chain :=
  ⟨⟨7928278354, 9663676416⟩, 30, [], 30⟩

theorem line1338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7928278354 9663676416 :=
  path (face J) hinv route1338 (by decide +kernel)

/-- n = 6882782 (mod 8388608): B = 7928964946 (mod 9663676416), clock 30, endpoint 105958415 + 129140163 z. -/
def route1339 : Chain :=
  ⟨⟨7928964946, 9663676416⟩, 30, [], 30⟩

theorem line1339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7928964946 9663676416 :=
  path (face J) hinv route1339 (by decide +kernel)

/-- n = 6883039 (mod 8388608): B = 7929261010 (mod 9663676416), clock 30, endpoint 317887112 + 387420489 z. -/
def route1340 : Chain :=
  ⟨⟨7929261010, 9663676416⟩, 30, [], 30⟩

theorem line1340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7929261010 9663676416 :=
  path (face J) hinv route1340 (by decide +kernel)

/-- n = 6883654 (mod 8388608): B = 7929969490 (mod 9663676416), clock 30, endpoint 953746544 + 1162261467 z. -/
def route1341 : Chain :=
  ⟨⟨7929969490, 9663676416⟩, 30, [], 30⟩

theorem line1341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7929969490 9663676416 :=
  path (face J) hinv route1341 (by decide +kernel)

/-- n = 6883928 (mod 8388608): B = 7930285138 (mod 9663676416), clock 30, endpoint 2861353520 + 3486784401 z. -/
def route1342 : Chain :=
  ⟨⟨7930285138, 9663676416⟩, 30, [], 30⟩

theorem line1342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7930285138 9663676416 :=
  path (face J) hinv route1342 (by decide +kernel)

/-- n = 6884073 (mod 8388608): B = 7930452178 (mod 9663676416), clock 30, endpoint 317934866 + 387420489 z. -/
def route1343 : Chain :=
  ⟨⟨7930452178, 9663676416⟩, 30, [], 30⟩

theorem line1343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7930452178 9663676416 :=
  path (face J) hinv route1343 (by decide +kernel)

/-- n = 6884415 (mod 8388608): B = 7930846162 (mod 9663676416), clock 30, endpoint 317950661 + 387420489 z. -/
def route1344 : Chain :=
  ⟨⟨7930846162, 9663676416⟩, 30, [], 30⟩

theorem line1344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7930846162 9663676416 :=
  path (face J) hinv route1344 (by decide +kernel)

/-- n = 6884822 (mod 8388608): B = 7931315026 (mod 9663676416), clock 30, endpoint 953908373 + 1162261467 z. -/
def route1345 : Chain :=
  ⟨⟨7931315026, 9663676416⟩, 30, [], 30⟩

theorem line1345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7931315026 9663676416 :=
  path (face J) hinv route1345 (by decide +kernel)

/-- n = 6884934 (mod 8388608): B = 7931444050 (mod 9663676416), clock 30, endpoint 105991544 + 129140163 z. -/
def route1346 : Chain :=
  ⟨⟨7931444050, 9663676416⟩, 30, [], 30⟩

theorem line1346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7931444050 9663676416 :=
  path (face J) hinv route1346 (by decide +kernel)

/-- n = 6885167 (mod 8388608): B = 7931712466 (mod 9663676416), clock 30, endpoint 317985392 + 387420489 z. -/
def route1347 : Chain :=
  ⟨⟨7931712466, 9663676416⟩, 30, [], 30⟩

theorem line1347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7931712466 9663676416 :=
  path (face J) hinv route1347 (by decide +kernel)

/-- n = 6885202 (mod 8388608): B = 7931752786 (mod 9663676416), clock 30, endpoint 953961023 + 1162261467 z. -/
def route1348 : Chain :=
  ⟨⟨7931752786, 9663676416⟩, 30, [], 30⟩

theorem line1348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7931752786 9663676416 :=
  path (face J) hinv route1348 (by decide +kernel)

/-- n = 6885327 (mod 8388608): B = 7931896786 (mod 9663676416), clock 30, endpoint 317992781 + 387420489 z. -/
def route1349 : Chain :=
  ⟨⟨7931896786, 9663676416⟩, 30, [], 30⟩

theorem line1349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7931896786 9663676416 :=
  path (face J) hinv route1349 (by decide +kernel)

/-- n = 6885631 (mod 8388608): B = 7932246994 (mod 9663676416), clock 30, endpoint 318006821 + 387420489 z. -/
def route1350 : Chain :=
  ⟨⟨7932246994, 9663676416⟩, 30, [], 30⟩

theorem line1350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7932246994 9663676416 :=
  path (face J) hinv route1350 (by decide +kernel)

/-- n = 6885903 (mod 8388608): B = 7932560338 (mod 9663676416), clock 30, endpoint 318019385 + 387420489 z. -/
def route1351 : Chain :=
  ⟨⟨7932560338, 9663676416⟩, 30, [], 30⟩

theorem line1351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7932560338 9663676416 :=
  path (face J) hinv route1351 (by decide +kernel)

/-- n = 6885939 (mod 8388608): B = 7932601810 (mod 9663676416), clock 30, endpoint 954063137 + 1162261467 z. -/
def route1352 : Chain :=
  ⟨⟨7932601810, 9663676416⟩, 30, [], 30⟩

theorem line1352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7932601810 9663676416 :=
  path (face J) hinv route1352 (by decide +kernel)

/-- n = 6886319 (mod 8388608): B = 7933039570 (mod 9663676416), clock 30, endpoint 954115787 + 1162261467 z. -/
def route1353 : Chain :=
  ⟨⟨7933039570, 9663676416⟩, 30, [], 30⟩

theorem line1353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7933039570 9663676416 :=
  path (face J) hinv route1353 (by decide +kernel)

/-- n = 6886371 (mod 8388608): B = 7933099474 (mod 9663676416), clock 30, endpoint 35337890 + 43046721 z. -/
def route1354 : Chain :=
  ⟨⟨7933099474, 9663676416⟩, 30, [], 30⟩

theorem line1354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7933099474 9663676416 :=
  path (face J) hinv route1354 (by decide +kernel)

/-- n = 6886603 (mod 8388608): B = 7933366738 (mod 9663676416), clock 30, endpoint 954155135 + 1162261467 z. -/
def route1355 : Chain :=
  ⟨⟨7933366738, 9663676416⟩, 30, [], 30⟩

theorem line1355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7933366738 9663676416 :=
  path (face J) hinv route1355 (by decide +kernel)

/-- n = 6887489 (mod 8388608): B = 7934387410 (mod 9663676416), clock 30, endpoint 954277892 + 1162261467 z. -/
def route1356 : Chain :=
  ⟨⟨7934387410, 9663676416⟩, 30, [], 30⟩

theorem line1356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7934387410 9663676416 :=
  path (face J) hinv route1356 (by decide +kernel)

/-- n = 6888111 (mod 8388608): B = 7935103954 (mod 9663676416), clock 30, endpoint 35346818 + 43046721 z. -/
def route1357 : Chain :=
  ⟨⟨7935103954, 9663676416⟩, 30, [], 30⟩

theorem line1357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7935103954 9663676416 :=
  path (face J) hinv route1357 (by decide +kernel)

/-- n = 6888174 (mod 8388608): B = 7935176530 (mod 9663676416), clock 30, endpoint 8589355202 + 10460353203 z. -/
def route1358 : Chain :=
  ⟨⟨7935176530, 9663676416⟩, 30, [], 30⟩

theorem line1358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7935176530 9663676416 :=
  path (face J) hinv route1358 (by decide +kernel)

/-- n = 6888303 (mod 8388608): B = 7935325138 (mod 9663676416), clock 30, endpoint 954390674 + 1162261467 z. -/
def route1359 : Chain :=
  ⟨⟨7935325138, 9663676416⟩, 30, [], 30⟩

theorem line1359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7935325138 9663676416 :=
  path (face J) hinv route1359 (by decide +kernel)

/-- n = 6888440 (mod 8388608): B = 7935482962 (mod 9663676416), clock 30, endpoint 8589686897 + 10460353203 z. -/
def route1360 : Chain :=
  ⟨⟨7935482962, 9663676416⟩, 30, [], 30⟩

theorem line1360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7935482962 9663676416 :=
  path (face J) hinv route1360 (by decide +kernel)

/-- n = 6888863 (mod 8388608): B = 7935970258 (mod 9663676416), clock 30, endpoint 954468263 + 1162261467 z. -/
def route1361 : Chain :=
  ⟨⟨7935970258, 9663676416⟩, 30, [], 30⟩

theorem line1361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7935970258 9663676416 :=
  path (face J) hinv route1361 (by decide +kernel)

/-- n = 6888899 (mod 8388608): B = 7936011730 (mod 9663676416), clock 30, endpoint 318157751 + 387420489 z. -/
def route1362 : Chain :=
  ⟨⟨7936011730, 9663676416⟩, 30, [], 30⟩

theorem line1362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7936011730 9663676416 :=
  path (face J) hinv route1362 (by decide +kernel)

/-- n = 6889378 (mod 8388608): B = 7936563538 (mod 9663676416), clock 30, endpoint 318179873 + 387420489 z. -/
def route1363 : Chain :=
  ⟨⟨7936563538, 9663676416⟩, 30, [], 30⟩

theorem line1363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7936563538 9663676416 :=
  path (face J) hinv route1363 (by decide +kernel)

/-- n = 6889411 (mod 8388608): B = 7936601554 (mod 9663676416), clock 30, endpoint 106060466 + 129140163 z. -/
def route1364 : Chain :=
  ⟨⟨7936601554, 9663676416⟩, 30, [], 30⟩

theorem line1364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7936601554 9663676416 :=
  path (face J) hinv route1364 (by decide +kernel)

/-- n = 6889423 (mod 8388608): B = 7936615378 (mod 9663676416), clock 30, endpoint 318181952 + 387420489 z. -/
def route1365 : Chain :=
  ⟨⟨7936615378, 9663676416⟩, 30, [], 30⟩

theorem line1365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7936615378 9663676416 :=
  path (face J) hinv route1365 (by decide +kernel)

/-- n = 6889487 (mod 8388608): B = 7936689106 (mod 9663676416), clock 30, endpoint 106061636 + 129140163 z. -/
def route1366 : Chain :=
  ⟨⟨7936689106, 9663676416⟩, 30, [], 30⟩

theorem line1366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7936689106 9663676416 :=
  path (face J) hinv route1366 (by decide +kernel)

/-- n = 6889716 (mod 8388608): B = 7936952914 (mod 9663676416), clock 30, endpoint 954586448 + 1162261467 z. -/
def route1367 : Chain :=
  ⟨⟨7936952914, 9663676416⟩, 30, [], 30⟩

theorem line1367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7936952914 9663676416 :=
  path (face J) hinv route1367 (by decide +kernel)

/-- n = 6889925 (mod 8388608): B = 7937193682 (mod 9663676416), clock 30, endpoint 318205136 + 387420489 z. -/
def route1368 : Chain :=
  ⟨⟨7937193682, 9663676416⟩, 30, [], 30⟩

theorem line1368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7937193682 9663676416 :=
  path (face J) hinv route1368 (by decide +kernel)

/-- n = 6889943 (mod 8388608): B = 7937214418 (mod 9663676416), clock 30, endpoint 106068656 + 129140163 z. -/
def route1369 : Chain :=
  ⟨⟨7937214418, 9663676416⟩, 30, [], 30⟩

theorem line1369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7937214418 9663676416 :=
  path (face J) hinv route1369 (by decide +kernel)

/-- n = 6890074 (mod 8388608): B = 7937365330 (mod 9663676416), clock 30, endpoint 954636050 + 1162261467 z. -/
def route1370 : Chain :=
  ⟨⟨7937365330, 9663676416⟩, 30, [], 30⟩

theorem line1370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7937365330 9663676416 :=
  path (face J) hinv route1370 (by decide +kernel)

/-- n = 6890095 (mod 8388608): B = 7937389522 (mod 9663676416), clock 30, endpoint 106070996 + 129140163 z. -/
def route1371 : Chain :=
  ⟨⟨7937389522, 9663676416⟩, 30, [], 30⟩

theorem line1371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7937389522 9663676416 :=
  path (face J) hinv route1371 (by decide +kernel)

/-- n = 6890297 (mod 8388608): B = 7937622226 (mod 9663676416), clock 30, endpoint 318222317 + 387420489 z. -/
def route1372 : Chain :=
  ⟨⟨7937622226, 9663676416⟩, 30, [], 30⟩

theorem line1372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7937622226 9663676416 :=
  path (face J) hinv route1372 (by decide +kernel)

/-- n = 6890437 (mod 8388608): B = 7937783506 (mod 9663676416), clock 30, endpoint 106076261 + 129140163 z. -/
def route1373 : Chain :=
  ⟨⟨7937783506, 9663676416⟩, 30, [], 30⟩

theorem line1373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7937783506 9663676416 :=
  path (face J) hinv route1373 (by decide +kernel)

/-- n = 6890480 (mod 8388608): B = 7937833042 (mod 9663676416), clock 30, endpoint 318230768 + 387420489 z. -/
def route1374 : Chain :=
  ⟨⟨7937833042, 9663676416⟩, 30, [], 30⟩

theorem line1374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7937833042 9663676416 :=
  path (face J) hinv route1374 (by decide +kernel)

/-- n = 6890663 (mod 8388608): B = 7938043858 (mod 9663676416), clock 30, endpoint 2864152973 + 3486784401 z. -/
def route1375 : Chain :=
  ⟨⟨7938043858, 9663676416⟩, 30, [], 30⟩

theorem line1375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7938043858 9663676416 :=
  path (face J) hinv route1375 (by decide +kernel)

/-- n = 6890841 (mod 8388608): B = 7938248914 (mod 9663676416), clock 30, endpoint 954742322 + 1162261467 z. -/
def route1376 : Chain :=
  ⟨⟨7938248914, 9663676416⟩, 30, [], 30⟩

theorem line1376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7938248914 9663676416 :=
  path (face J) hinv route1376 (by decide +kernel)

/-- n = 6891057 (mod 8388608): B = 7938497746 (mod 9663676416), clock 30, endpoint 954772247 + 1162261467 z. -/
def route1377 : Chain :=
  ⟨⟨7938497746, 9663676416⟩, 30, [], 30⟩

theorem line1377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7938497746 9663676416 :=
  path (face J) hinv route1377 (by decide +kernel)

/-- n = 6891442 (mod 8388608): B = 7938941266 (mod 9663676416), clock 30, endpoint 954825590 + 1162261467 z. -/
def route1378 : Chain :=
  ⟨⟨7938941266, 9663676416⟩, 30, [], 30⟩

theorem line1378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7938941266 9663676416 :=
  path (face J) hinv route1378 (by decide +kernel)

/-- n = 6891475 (mod 8388608): B = 7938979282 (mod 9663676416), clock 30, endpoint 318276722 + 387420489 z. -/
def route1379 : Chain :=
  ⟨⟨7938979282, 9663676416⟩, 30, [], 30⟩

theorem line1379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7938979282 9663676416 :=
  path (face J) hinv route1379 (by decide +kernel)

/-- n = 6891577 (mod 8388608): B = 7939096786 (mod 9663676416), clock 30, endpoint 106093811 + 129140163 z. -/
def route1380 : Chain :=
  ⟨⟨7939096786, 9663676416⟩, 30, [], 30⟩

theorem line1380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7939096786 9663676416 :=
  path (face J) hinv route1380 (by decide +kernel)

/-- n = 6891759 (mod 8388608): B = 7939306450 (mod 9663676416), clock 30, endpoint 35365538 + 43046721 z. -/
def route1381 : Chain :=
  ⟨⟨7939306450, 9663676416⟩, 30, [], 30⟩

theorem line1381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7939306450 9663676416 :=
  path (face J) hinv route1381 (by decide +kernel)

/-- n = 6892046 (mod 8388608): B = 7939637074 (mod 9663676416), clock 30, endpoint 318303092 + 387420489 z. -/
def route1382 : Chain :=
  ⟨⟨7939637074, 9663676416⟩, 30, [], 30⟩

theorem line1382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7939637074 9663676416 :=
  path (face J) hinv route1382 (by decide +kernel)

/-- n = 6892088 (mod 8388608): B = 7939685458 (mod 9663676416), clock 30, endpoint 954915095 + 1162261467 z. -/
def route1383 : Chain :=
  ⟨⟨7939685458, 9663676416⟩, 30, [], 30⟩

theorem line1383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7939685458 9663676416 :=
  path (face J) hinv route1383 (by decide +kernel)

/-- n = 6892120 (mod 8388608): B = 7939722322 (mod 9663676416), clock 30, endpoint 2864758583 + 3486784401 z. -/
def route1384 : Chain :=
  ⟨⟨7939722322, 9663676416⟩, 30, [], 30⟩

theorem line1384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7939722322 9663676416 :=
  path (face J) hinv route1384 (by decide +kernel)

/-- n = 6892354 (mod 8388608): B = 7939991890 (mod 9663676416), clock 30, endpoint 954951950 + 1162261467 z. -/
def route1385 : Chain :=
  ⟨⟨7939991890, 9663676416⟩, 30, [], 30⟩

theorem line1385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7939991890 9663676416 :=
  path (face J) hinv route1385 (by decide +kernel)

/-- n = 6892456 (mod 8388608): B = 7940109394 (mod 9663676416), clock 30, endpoint 318322028 + 387420489 z. -/
def route1386 : Chain :=
  ⟨⟨7940109394, 9663676416⟩, 30, [], 30⟩

theorem line1386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7940109394 9663676416 :=
  path (face J) hinv route1386 (by decide +kernel)

/-- n = 6892538 (mod 8388608): B = 7940203858 (mod 9663676416), clock 30, endpoint 2864932328 + 3486784401 z. -/
def route1387 : Chain :=
  ⟨⟨7940203858, 9663676416⟩, 30, [], 30⟩

theorem line1387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7940203858 9663676416 :=
  path (face J) hinv route1387 (by decide +kernel)

/-- n = 6892582 (mod 8388608): B = 7940254546 (mod 9663676416), clock 30, endpoint 954983540 + 1162261467 z. -/
def route1388 : Chain :=
  ⟨⟨7940254546, 9663676416⟩, 30, [], 30⟩

theorem line1388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7940254546 9663676416 :=
  path (face J) hinv route1388 (by decide +kernel)

/-- n = 6892927 (mod 8388608): B = 7940651986 (mod 9663676416), clock 30, endpoint 35371532 + 43046721 z. -/
def route1389 : Chain :=
  ⟨⟨7940651986, 9663676416⟩, 30, [], 30⟩

theorem line1389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7940651986 9663676416 :=
  path (face J) hinv route1389 (by decide +kernel)

/-- n = 6893566 (mod 8388608): B = 7941388114 (mod 9663676416), clock 30, endpoint 318373292 + 387420489 z. -/
def route1390 : Chain :=
  ⟨⟨7941388114, 9663676416⟩, 30, [], 30⟩

theorem line1390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7941388114 9663676416 :=
  path (face J) hinv route1390 (by decide +kernel)

/-- n = 6893583 (mod 8388608): B = 7941407698 (mod 9663676416), clock 30, endpoint 35374898 + 43046721 z. -/
def route1391 : Chain :=
  ⟨⟨7941407698, 9663676416⟩, 30, [], 30⟩

theorem line1391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7941407698 9663676416 :=
  path (face J) hinv route1391 (by decide +kernel)

/-- n = 6893588 (mod 8388608): B = 7941413458 (mod 9663676416), clock 30, endpoint 955122923 + 1162261467 z. -/
def route1392 : Chain :=
  ⟨⟨7941413458, 9663676416⟩, 30, [], 30⟩

theorem line1392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7941413458 9663676416 :=
  path (face J) hinv route1392 (by decide +kernel)

/-- n = 6893631 (mod 8388608): B = 7941462994 (mod 9663676416), clock 30, endpoint 955128881 + 1162261467 z. -/
def route1393 : Chain :=
  ⟨⟨7941462994, 9663676416⟩, 30, [], 30⟩

theorem line1393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7941462994 9663676416 :=
  path (face J) hinv route1393 (by decide +kernel)

/-- n = 6893670 (mod 8388608): B = 7941507922 (mod 9663676416), clock 30, endpoint 318378095 + 387420489 z. -/
def route1394 : Chain :=
  ⟨⟨7941507922, 9663676416⟩, 30, [], 30⟩

theorem line1394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7941507922 9663676416 :=
  path (face J) hinv route1394 (by decide +kernel)

/-- n = 6893971 (mod 8388608): B = 7941854674 (mod 9663676416), clock 30, endpoint 106130666 + 129140163 z. -/
def route1395 : Chain :=
  ⟨⟨7941854674, 9663676416⟩, 30, [], 30⟩

theorem line1395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7941854674 9663676416 :=
  path (face J) hinv route1395 (by decide +kernel)

/-- n = 6894838 (mod 8388608): B = 7942853458 (mod 9663676416), clock 30, endpoint 106144013 + 129140163 z. -/
def route1396 : Chain :=
  ⟨⟨7942853458, 9663676416⟩, 30, [], 30⟩

theorem line1396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7942853458 9663676416 :=
  path (face J) hinv route1396 (by decide +kernel)

/-- n = 6894951 (mod 8388608): B = 7942983634 (mod 9663676416), clock 30, endpoint 955311770 + 1162261467 z. -/
def route1397 : Chain :=
  ⟨⟨7942983634, 9663676416⟩, 30, [], 30⟩

theorem line1397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7942983634 9663676416 :=
  path (face J) hinv route1397 (by decide +kernel)

/-- n = 6894995 (mod 8388608): B = 7943034322 (mod 9663676416), clock 30, endpoint 2865953603 + 3486784401 z. -/
def route1398 : Chain :=
  ⟨⟨7943034322, 9663676416⟩, 30, [], 30⟩

theorem line1398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7943034322 9663676416 :=
  path (face J) hinv route1398 (by decide +kernel)

/-- n = 6895379 (mod 8388608): B = 7943476690 (mod 9663676416), clock 30, endpoint 955371071 + 1162261467 z. -/
def route1399 : Chain :=
  ⟨⟨7943476690, 9663676416⟩, 30, [], 30⟩

theorem line1399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7943476690 9663676416 :=
  path (face J) hinv route1399 (by decide +kernel)

/-- n = 6896152 (mod 8388608): B = 7944367186 (mod 9663676416), clock 30, endpoint 955478171 + 1162261467 z. -/
def route1400 : Chain :=
  ⟨⟨7944367186, 9663676416⟩, 30, [], 30⟩

theorem line1400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7944367186 9663676416 :=
  path (face J) hinv route1400 (by decide +kernel)

/-- n = 6896220 (mod 8388608): B = 7944445522 (mod 9663676416), clock 30, endpoint 106165289 + 129140163 z. -/
def route1401 : Chain :=
  ⟨⟨7944445522, 9663676416⟩, 30, [], 30⟩

theorem line1401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7944445522 9663676416 :=
  path (face J) hinv route1401 (by decide +kernel)

/-- n = 6896472 (mod 8388608): B = 7944735826 (mod 9663676416), clock 30, endpoint 106169168 + 129140163 z. -/
def route1402 : Chain :=
  ⟨⟨7944735826, 9663676416⟩, 30, [], 30⟩

theorem line1402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7944735826 9663676416 :=
  path (face J) hinv route1402 (by decide +kernel)

/-- n = 6896494 (mod 8388608): B = 7944761170 (mod 9663676416), clock 30, endpoint 955525556 + 1162261467 z. -/
def route1403 : Chain :=
  ⟨⟨7944761170, 9663676416⟩, 30, [], 30⟩

theorem line1403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7944761170 9663676416 :=
  path (face J) hinv route1403 (by decide +kernel)

/-- n = 6896950 (mod 8388608): B = 7945286482 (mod 9663676416), clock 30, endpoint 955588736 + 1162261467 z. -/
def route1404 : Chain :=
  ⟨⟨7945286482, 9663676416⟩, 30, [], 30⟩

theorem line1404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7945286482 9663676416 :=
  path (face J) hinv route1404 (by decide +kernel)

/-- n = 6897002 (mod 8388608): B = 7945346386 (mod 9663676416), clock 30, endpoint 2866787822 + 3486784401 z. -/
def route1405 : Chain :=
  ⟨⟨7945346386, 9663676416⟩, 30, [], 30⟩

theorem line1405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7945346386 9663676416 :=
  path (face J) hinv route1405 (by decide +kernel)

/-- n = 6897111 (mod 8388608): B = 7945471954 (mod 9663676416), clock 30, endpoint 2866833128 + 3486784401 z. -/
def route1406 : Chain :=
  ⟨⟨7945471954, 9663676416⟩, 30, [], 30⟩

theorem line1406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7945471954 9663676416 :=
  path (face J) hinv route1406 (by decide +kernel)

/-- n = 6897714 (mod 8388608): B = 7946166610 (mod 9663676416), clock 30, endpoint 2867083769 + 3486784401 z. -/
def route1407 : Chain :=
  ⟨⟨7946166610, 9663676416⟩, 30, [], 30⟩

theorem line1407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7946166610 9663676416 :=
  path (face J) hinv route1407 (by decide +kernel)

/-- n = 6898138 (mod 8388608): B = 7946655058 (mod 9663676416), clock 30, endpoint 2867260007 + 3486784401 z. -/
def route1408 : Chain :=
  ⟨⟨7946655058, 9663676416⟩, 30, [], 30⟩

theorem line1408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7946655058 9663676416 :=
  path (face J) hinv route1408 (by decide +kernel)

/-- n = 6898524 (mod 8388608): B = 7947099730 (mod 9663676416), clock 30, endpoint 106200758 + 129140163 z. -/
def route1409 : Chain :=
  ⟨⟨7947099730, 9663676416⟩, 30, [], 30⟩

theorem line1409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7947099730 9663676416 :=
  path (face J) hinv route1409 (by decide +kernel)

/-- n = 6898670 (mod 8388608): B = 7947267922 (mod 9663676416), clock 30, endpoint 2867481137 + 3486784401 z. -/
def route1410 : Chain :=
  ⟨⟨7947267922, 9663676416⟩, 30, [], 30⟩

theorem line1410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7947267922 9663676416 :=
  path (face J) hinv route1410 (by decide +kernel)

/-- n = 6899367 (mod 8388608): B = 7948070866 (mod 9663676416), clock 30, endpoint 955923617 + 1162261467 z. -/
def route1411 : Chain :=
  ⟨⟨7948070866, 9663676416⟩, 30, [], 30⟩

theorem line1411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7948070866 9663676416 :=
  path (face J) hinv route1411 (by decide +kernel)

/-- n = 6899733 (mod 8388608): B = 7948492498 (mod 9663676416), clock 30, endpoint 955974332 + 1162261467 z. -/
def route1412 : Chain :=
  ⟨⟨7948492498, 9663676416⟩, 30, [], 30⟩

theorem line1412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7948492498 9663676416 :=
  path (face J) hinv route1412 (by decide +kernel)

/-- n = 6899870 (mod 8388608): B = 7948650322 (mod 9663676416), clock 30, endpoint 2867979926 + 3486784401 z. -/
def route1413 : Chain :=
  ⟨⟨7948650322, 9663676416⟩, 30, [], 30⟩

theorem line1413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7948650322 9663676416 :=
  path (face J) hinv route1413 (by decide +kernel)

/-- n = 6899905 (mod 8388608): B = 7948690642 (mod 9663676416), clock 30, endpoint 318666053 + 387420489 z. -/
def route1414 : Chain :=
  ⟨⟨7948690642, 9663676416⟩, 30, [], 30⟩

theorem line1414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7948690642 9663676416 :=
  path (face J) hinv route1414 (by decide +kernel)

/-- n = 6899985 (mod 8388608): B = 7948782802 (mod 9663676416), clock 30, endpoint 956009243 + 1162261467 z. -/
def route1415 : Chain :=
  ⟨⟨7948782802, 9663676416⟩, 30, [], 30⟩

theorem line1415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7948782802 9663676416 :=
  path (face J) hinv route1415 (by decide +kernel)

/-- n = 6900543 (mod 8388608): B = 7949425618 (mod 9663676416), clock 30, endpoint 318695519 + 387420489 z. -/
def route1416 : Chain :=
  ⟨⟨7949425618, 9663676416⟩, 30, [], 30⟩

theorem line1416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7949425618 9663676416 :=
  path (face J) hinv route1416 (by decide +kernel)

/-- n = 6900654 (mod 8388608): B = 7949553490 (mod 9663676416), clock 30, endpoint 956101934 + 1162261467 z. -/
def route1417 : Chain :=
  ⟨⟨7949553490, 9663676416⟩, 30, [], 30⟩

theorem line1417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7949553490 9663676416 :=
  path (face J) hinv route1417 (by decide +kernel)

/-- n = 6900659 (mod 8388608): B = 7949559250 (mod 9663676416), clock 30, endpoint 106233626 + 129140163 z. -/
def route1418 : Chain :=
  ⟨⟨7949559250, 9663676416⟩, 30, [], 30⟩

theorem line1418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7949559250 9663676416 :=
  path (face J) hinv route1418 (by decide +kernel)

/-- n = 6901034 (mod 8388608): B = 7949991250 (mod 9663676416), clock 30, endpoint 956154584 + 1162261467 z. -/
def route1419 : Chain :=
  ⟨⟨7949991250, 9663676416⟩, 30, [], 30⟩

theorem line1419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7949991250 9663676416 :=
  path (face J) hinv route1419 (by decide +kernel)

/-- n = 6901214 (mod 8388608): B = 7950198610 (mod 9663676416), clock 30, endpoint 35414057 + 43046721 z. -/
def route1420 : Chain :=
  ⟨⟨7950198610, 9663676416⟩, 30, [], 30⟩

theorem line1420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7950198610 9663676416 :=
  path (face J) hinv route1420 (by decide +kernel)

/-- n = 6901353 (mod 8388608): B = 7950358738 (mod 9663676416), clock 30, endpoint 956198783 + 1162261467 z. -/
def route1421 : Chain :=
  ⟨⟨7950358738, 9663676416⟩, 30, [], 30⟩

theorem line1421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7950358738 9663676416 :=
  path (face J) hinv route1421 (by decide +kernel)

/-- n = 6901490 (mod 8388608): B = 7950516562 (mod 9663676416), clock 30, endpoint 956217764 + 1162261467 z. -/
def route1422 : Chain :=
  ⟨⟨7950516562, 9663676416⟩, 30, [], 30⟩

theorem line1422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7950516562 9663676416 :=
  path (face J) hinv route1422 (by decide +kernel)

/-- n = 6901546 (mod 8388608): B = 7950581074 (mod 9663676416), clock 30, endpoint 8606029700 + 10460353203 z. -/
def route1423 : Chain :=
  ⟨⟨7950581074, 9663676416⟩, 30, [], 30⟩

theorem line1423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7950581074 9663676416 :=
  path (face J) hinv route1423 (by decide +kernel)

/-- n = 6901607 (mod 8388608): B = 7950651346 (mod 9663676416), clock 30, endpoint 318744659 + 387420489 z. -/
def route1424 : Chain :=
  ⟨⟨7950651346, 9663676416⟩, 30, [], 30⟩

theorem line1424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7950651346 9663676416 :=
  path (face J) hinv route1424 (by decide +kernel)

/-- n = 6901627 (mod 8388608): B = 7950674386 (mod 9663676416), clock 30, endpoint 106248530 + 129140163 z. -/
def route1425 : Chain :=
  ⟨⟨7950674386, 9663676416⟩, 30, [], 30⟩

theorem line1425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7950674386 9663676416 :=
  path (face J) hinv route1425 (by decide +kernel)

/-- n = 6902322 (mod 8388608): B = 7951475026 (mod 9663676416), clock 30, endpoint 318777680 + 387420489 z. -/
def route1426 : Chain :=
  ⟨⟨7951475026, 9663676416⟩, 30, [], 30⟩

theorem line1426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7951475026 9663676416 :=
  path (face J) hinv route1426 (by decide +kernel)

/-- n = 6902375 (mod 8388608): B = 7951536082 (mod 9663676416), clock 30, endpoint 318780128 + 387420489 z. -/
def route1427 : Chain :=
  ⟨⟨7951536082, 9663676416⟩, 30, [], 30⟩

theorem line1427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7951536082 9663676416 :=
  path (face J) hinv route1427 (by decide +kernel)

/-- n = 6902853 (mod 8388608): B = 7952086738 (mod 9663676416), clock 30, endpoint 106267403 + 129140163 z. -/
def route1428 : Chain :=
  ⟨⟨7952086738, 9663676416⟩, 30, [], 30⟩

theorem line1428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7952086738 9663676416 :=
  path (face J) hinv route1428 (by decide +kernel)

/-- n = 6903723 (mod 8388608): B = 7953088978 (mod 9663676416), clock 30, endpoint 106280795 + 129140163 z. -/
def route1429 : Chain :=
  ⟨⟨7953088978, 9663676416⟩, 30, [], 30⟩

theorem line1429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7953088978 9663676416 :=
  path (face J) hinv route1429 (by decide +kernel)

/-- n = 6903793 (mod 8388608): B = 7953169618 (mod 9663676416), clock 30, endpoint 956536850 + 1162261467 z. -/
def route1430 : Chain :=
  ⟨⟨7953169618, 9663676416⟩, 30, [], 30⟩

theorem line1430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7953169618 9663676416 :=
  path (face J) hinv route1430 (by decide +kernel)

/-- n = 6903854 (mod 8388608): B = 7953239890 (mod 9663676416), clock 30, endpoint 8608907711 + 10460353203 z. -/
def route1431 : Chain :=
  ⟨⟨7953239890, 9663676416⟩, 30, [], 30⟩

theorem line1431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7953239890 9663676416 :=
  path (face J) hinv route1431 (by decide +kernel)

/-- n = 6904165 (mod 8388608): B = 7953598162 (mod 9663676416), clock 30, endpoint 956588393 + 1162261467 z. -/
def route1432 : Chain :=
  ⟨⟨7953598162, 9663676416⟩, 30, [], 30⟩

theorem line1432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7953598162 9663676416 :=
  path (face J) hinv route1432 (by decide +kernel)

/-- n = 6905711 (mod 8388608): B = 7955379154 (mod 9663676416), clock 30, endpoint 318934199 + 387420489 z. -/
def route1433 : Chain :=
  ⟨⟨7955379154, 9663676416⟩, 30, [], 30⟩

theorem line1433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7955379154 9663676416 :=
  path (face J) hinv route1433 (by decide +kernel)

/-- n = 6906269 (mod 8388608): B = 7956021970 (mod 9663676416), clock 30, endpoint 106319990 + 129140163 z. -/
def route1434 : Chain :=
  ⟨⟨7956021970, 9663676416⟩, 30, [], 30⟩

theorem line1434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7956021970 9663676416 :=
  path (face J) hinv route1434 (by decide +kernel)

/-- n = 6906565 (mod 8388608): B = 7956362962 (mod 9663676416), clock 30, endpoint 35441516 + 43046721 z. -/
def route1435 : Chain :=
  ⟨⟨7956362962, 9663676416⟩, 30, [], 30⟩

theorem line1435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7956362962 9663676416 :=
  path (face J) hinv route1435 (by decide +kernel)

/-- n = 6906944 (mod 8388608): B = 7956799570 (mod 9663676416), clock 30, endpoint 956973428 + 1162261467 z. -/
def route1436 : Chain :=
  ⟨⟨7956799570, 9663676416⟩, 30, [], 30⟩

theorem line1436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7956799570 9663676416 :=
  path (face J) hinv route1436 (by decide +kernel)

/-- n = 6907506 (mod 8388608): B = 7957446994 (mod 9663676416), clock 30, endpoint 2871153884 + 3486784401 z. -/
def route1437 : Chain :=
  ⟨⟨7957446994, 9663676416⟩, 30, [], 30⟩

theorem line1437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7957446994 9663676416 :=
  path (face J) hinv route1437 (by decide +kernel)

/-- n = 6907751 (mod 8388608): B = 7957729234 (mod 9663676416), clock 30, endpoint 106342805 + 129140163 z. -/
def route1438 : Chain :=
  ⟨⟨7957729234, 9663676416⟩, 30, [], 30⟩

theorem line1438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7957729234 9663676416 :=
  path (face J) hinv route1438 (by decide +kernel)

/-- n = 6908034 (mod 8388608): B = 7958055250 (mod 9663676416), clock 30, endpoint 957124451 + 1162261467 z. -/
def route1439 : Chain :=
  ⟨⟨7958055250, 9663676416⟩, 30, [], 30⟩

theorem line1439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7958055250 9663676416 :=
  path (face J) hinv route1439 (by decide +kernel)

/-- n = 6908198 (mod 8388608): B = 7958244178 (mod 9663676416), clock 30, endpoint 957147173 + 1162261467 z. -/
def route1440 : Chain :=
  ⟨⟨7958244178, 9663676416⟩, 30, [], 30⟩

theorem line1440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7958244178 9663676416 :=
  path (face J) hinv route1440 (by decide +kernel)

/-- n = 6908370 (mod 8388608): B = 7958442322 (mod 9663676416), clock 30, endpoint 2871513011 + 3486784401 z. -/
def route1441 : Chain :=
  ⟨⟨7958442322, 9663676416⟩, 30, [], 30⟩

theorem line1441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7958442322 9663676416 :=
  path (face J) hinv route1441 (by decide +kernel)

/-- n = 6908372 (mod 8388608): B = 7958444626 (mod 9663676416), clock 30, endpoint 319057094 + 387420489 z. -/
def route1442 : Chain :=
  ⟨⟨7958444626, 9663676416⟩, 30, [], 30⟩

theorem line1442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7958444626 9663676416 :=
  path (face J) hinv route1442 (by decide +kernel)

/-- n = 6908984 (mod 8388608): B = 7959149650 (mod 9663676416), clock 30, endpoint 957256076 + 1162261467 z. -/
def route1443 : Chain :=
  ⟨⟨7959149650, 9663676416⟩, 30, [], 30⟩

theorem line1443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7959149650 9663676416 :=
  path (face J) hinv route1443 (by decide +kernel)

/-- n = 6909071 (mod 8388608): B = 7959249874 (mod 9663676416), clock 30, endpoint 319089377 + 387420489 z. -/
def route1444 : Chain :=
  ⟨⟨7959249874, 9663676416⟩, 30, [], 30⟩

theorem line1444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7959249874 9663676416 :=
  path (face J) hinv route1444 (by decide +kernel)

/-- n = 6909235 (mod 8388608): B = 7959438802 (mod 9663676416), clock 30, endpoint 957290852 + 1162261467 z. -/
def route1445 : Chain :=
  ⟨⟨7959438802, 9663676416⟩, 30, [], 30⟩

theorem line1445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7959438802 9663676416 :=
  path (face J) hinv route1445 (by decide +kernel)

/-- n = 6909778 (mod 8388608): B = 7960064338 (mod 9663676416), clock 30, endpoint 319122029 + 387420489 z. -/
def route1446 : Chain :=
  ⟨⟨7960064338, 9663676416⟩, 30, [], 30⟩

theorem line1446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7960064338 9663676416 :=
  path (face J) hinv route1446 (by decide +kernel)

/-- n = 6910093 (mod 8388608): B = 7960427218 (mod 9663676416), clock 30, endpoint 957409733 + 1162261467 z. -/
def route1447 : Chain :=
  ⟨⟨7960427218, 9663676416⟩, 30, [], 30⟩

theorem line1447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7960427218 9663676416 :=
  path (face J) hinv route1447 (by decide +kernel)

/-- n = 6910631 (mod 8388608): B = 7961046994 (mod 9663676416), clock 30, endpoint 957484271 + 1162261467 z. -/
def route1448 : Chain :=
  ⟨⟨7961046994, 9663676416⟩, 30, [], 30⟩

theorem line1448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7961046994 9663676416 :=
  path (face J) hinv route1448 (by decide +kernel)

/-- n = 6910777 (mod 8388608): B = 7961215186 (mod 9663676416), clock 30, endpoint 957504503 + 1162261467 z. -/
def route1449 : Chain :=
  ⟨⟨7961215186, 9663676416⟩, 30, [], 30⟩

theorem line1449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7961215186 9663676416 :=
  path (face J) hinv route1449 (by decide +kernel)

/-- n = 6911346 (mod 8388608): B = 7961870674 (mod 9663676416), clock 30, endpoint 35466050 + 43046721 z. -/
def route1450 : Chain :=
  ⟨⟨7961870674, 9663676416⟩, 30, [], 30⟩

theorem line1450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7961870674 9663676416 :=
  path (face J) hinv route1450 (by decide +kernel)

/-- n = 6911618 (mod 8388608): B = 7962184018 (mod 9663676416), clock 30, endpoint 25855767587 + 31381059609 z. -/
def route1451 : Chain :=
  ⟨⟨7962184018, 9663676416⟩, 30, [], 30⟩

theorem line1451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7962184018 9663676416 :=
  path (face J) hinv route1451 (by decide +kernel)

/-- n = 6912083 (mod 8388608): B = 7962719698 (mod 9663676416), clock 30, endpoint 106409495 + 129140163 z. -/
def route1452 : Chain :=
  ⟨⟨7962719698, 9663676416⟩, 30, [], 30⟩

theorem line1452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7962719698 9663676416 :=
  path (face J) hinv route1452 (by decide +kernel)

/-- n = 6912440 (mod 8388608): B = 7963130962 (mod 9663676416), clock 30, endpoint 957734912 + 1162261467 z. -/
def route1453 : Chain :=
  ⟨⟨7963130962, 9663676416⟩, 30, [], 30⟩

theorem line1453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7963130962 9663676416 :=
  path (face J) hinv route1453 (by decide +kernel)

/-- n = 6913221 (mod 8388608): B = 7964030674 (mod 9663676416), clock 30, endpoint 2873529371 + 3486784401 z. -/
def route1454 : Chain :=
  ⟨⟨7964030674, 9663676416⟩, 30, [], 30⟩

theorem line1454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7964030674 9663676416 :=
  path (face J) hinv route1454 (by decide +kernel)

/-- n = 6913278 (mod 8388608): B = 7964096338 (mod 9663676416), clock 30, endpoint 957851021 + 1162261467 z. -/
def route1455 : Chain :=
  ⟨⟨7964096338, 9663676416⟩, 30, [], 30⟩

theorem line1455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7964096338 9663676416 :=
  path (face J) hinv route1455 (by decide +kernel)

/-- n = 6913342 (mod 8388608): B = 7964170066 (mod 9663676416), clock 30, endpoint 319286630 + 387420489 z. -/
def route1456 : Chain :=
  ⟨⟨7964170066, 9663676416⟩, 30, [], 30⟩

theorem line1456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7964170066 9663676416 :=
  path (face J) hinv route1456 (by decide +kernel)

/-- n = 6913406 (mod 8388608): B = 7964243794 (mod 9663676416), clock 30, endpoint 106429862 + 129140163 z. -/
def route1457 : Chain :=
  ⟨⟨7964243794, 9663676416⟩, 30, [], 30⟩

theorem line1457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7964243794 9663676416 :=
  path (face J) hinv route1457 (by decide +kernel)

/-- n = 6915235 (mod 8388608): B = 7966350802 (mod 9663676416), clock 30, endpoint 319374056 + 387420489 z. -/
def route1458 : Chain :=
  ⟨⟨7966350802, 9663676416⟩, 30, [], 30⟩

theorem line1458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7966350802 9663676416 :=
  path (face J) hinv route1458 (by decide +kernel)

/-- n = 6915448 (mod 8388608): B = 7966596178 (mod 9663676416), clock 30, endpoint 319383893 + 387420489 z. -/
def route1459 : Chain :=
  ⟨⟨7966596178, 9663676416⟩, 30, [], 30⟩

theorem line1459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7966596178 9663676416 :=
  path (face J) hinv route1459 (by decide +kernel)

/-- n = 6915520 (mod 8388608): B = 7966679122 (mod 9663676416), clock 30, endpoint 958161653 + 1162261467 z. -/
def route1460 : Chain :=
  ⟨⟨7966679122, 9663676416⟩, 30, [], 30⟩

theorem line1460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7966679122 9663676416 :=
  path (face J) hinv route1460 (by decide +kernel)

/-- n = 6915751 (mod 8388608): B = 7966945234 (mod 9663676416), clock 30, endpoint 2874580976 + 3486784401 z. -/
def route1461 : Chain :=
  ⟨⟨7966945234, 9663676416⟩, 30, [], 30⟩

theorem line1461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7966945234 9663676416 :=
  path (face J) hinv route1461 (by decide +kernel)

/-- n = 6915919 (mod 8388608): B = 7967138770 (mod 9663676416), clock 30, endpoint 319405646 + 387420489 z. -/
def route1462 : Chain :=
  ⟨⟨7967138770, 9663676416⟩, 30, [], 30⟩

theorem line1462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7967138770 9663676416 :=
  path (face J) hinv route1462 (by decide +kernel)

/-- n = 6916142 (mod 8388608): B = 7967395666 (mod 9663676416), clock 30, endpoint 2874743498 + 3486784401 z. -/
def route1463 : Chain :=
  ⟨⟨7967395666, 9663676416⟩, 30, [], 30⟩

theorem line1463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7967395666 9663676416 :=
  path (face J) hinv route1463 (by decide +kernel)

/-- n = 6916163 (mod 8388608): B = 7967419858 (mod 9663676416), clock 30, endpoint 2874752228 + 3486784401 z. -/
def route1464 : Chain :=
  ⟨⟨7967419858, 9663676416⟩, 30, [], 30⟩

theorem line1464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7967419858 9663676416 :=
  path (face J) hinv route1464 (by decide +kernel)

/-- n = 6916408 (mod 8388608): B = 7967702098 (mod 9663676416), clock 30, endpoint 106476077 + 129140163 z. -/
def route1465 : Chain :=
  ⟨⟨7967702098, 9663676416⟩, 30, [], 30⟩

theorem line1465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7967702098 9663676416 :=
  path (face J) hinv route1465 (by decide +kernel)

/-- n = 6916451 (mod 8388608): B = 7967751634 (mod 9663676416), clock 30, endpoint 319430216 + 387420489 z. -/
def route1466 : Chain :=
  ⟨⟨7967751634, 9663676416⟩, 30, [], 30⟩

theorem line1466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7967751634 9663676416 :=
  path (face J) hinv route1466 (by decide +kernel)

/-- n = 6916591 (mod 8388608): B = 7967912914 (mod 9663676416), clock 30, endpoint 958310048 + 1162261467 z. -/
def route1467 : Chain :=
  ⟨⟨7967912914, 9663676416⟩, 30, [], 30⟩

theorem line1467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7967912914 9663676416 :=
  path (face J) hinv route1467 (by decide +kernel)

/-- n = 6916755 (mod 8388608): B = 7968101842 (mod 9663676416), clock 30, endpoint 319444256 + 387420489 z. -/
def route1468 : Chain :=
  ⟨⟨7968101842, 9663676416⟩, 30, [], 30⟩

theorem line1468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7968101842 9663676416 :=
  path (face J) hinv route1468 (by decide +kernel)

/-- n = 6916942 (mod 8388608): B = 7968317266 (mod 9663676416), clock 30, endpoint 958358675 + 1162261467 z. -/
def route1469 : Chain :=
  ⟨⟨7968317266, 9663676416⟩, 30, [], 30⟩

theorem line1469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7968317266 9663676416 :=
  path (face J) hinv route1469 (by decide +kernel)

/-- n = 6917059 (mod 8388608): B = 7968452050 (mod 9663676416), clock 30, endpoint 319458296 + 387420489 z. -/
def route1470 : Chain :=
  ⟨⟨7968452050, 9663676416⟩, 30, [], 30⟩

theorem line1470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7968452050 9663676416 :=
  path (face J) hinv route1470 (by decide +kernel)

/-- n = 6917143 (mod 8388608): B = 7968548818 (mod 9663676416), clock 30, endpoint 319462175 + 387420489 z. -/
def route1471 : Chain :=
  ⟨⟨7968548818, 9663676416⟩, 30, [], 30⟩

theorem line1471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7968548818 9663676416 :=
  path (face J) hinv route1471 (by decide +kernel)

/-- n = 6917299 (mod 8388608): B = 7968728530 (mod 9663676416), clock 30, endpoint 958408139 + 1162261467 z. -/
def route1472 : Chain :=
  ⟨⟨7968728530, 9663676416⟩, 30, [], 30⟩

theorem line1472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7968728530 9663676416 :=
  path (face J) hinv route1472 (by decide +kernel)

/-- n = 6917322 (mod 8388608): B = 7968755026 (mod 9663676416), clock 30, endpoint 958411325 + 1162261467 z. -/
def route1473 : Chain :=
  ⟨⟨7968755026, 9663676416⟩, 30, [], 30⟩

theorem line1473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7968755026 9663676416 :=
  path (face J) hinv route1473 (by decide +kernel)

/-- n = 6917507 (mod 8388608): B = 7968968146 (mod 9663676416), clock 30, endpoint 958436957 + 1162261467 z. -/
def route1474 : Chain :=
  ⟨⟨7968968146, 9663676416⟩, 30, [], 30⟩

theorem line1474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7968968146 9663676416 :=
  path (face J) hinv route1474 (by decide +kernel)

/-- n = 6918154 (mod 8388608): B = 7969713490 (mod 9663676416), clock 30, endpoint 319508867 + 387420489 z. -/
def route1475 : Chain :=
  ⟨⟨7969713490, 9663676416⟩, 30, [], 30⟩

theorem line1475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7969713490 9663676416 :=
  path (face J) hinv route1475 (by decide +kernel)

/-- n = 6918162 (mod 8388608): B = 7969722706 (mod 9663676416), clock 30, endpoint 2875583126 + 3486784401 z. -/
def route1476 : Chain :=
  ⟨⟨7969722706, 9663676416⟩, 30, [], 30⟩

theorem line1476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7969722706 9663676416 :=
  path (face J) hinv route1476 (by decide +kernel)

/-- n = 6918207 (mod 8388608): B = 7969774546 (mod 9663676416), clock 30, endpoint 319511315 + 387420489 z. -/
def route1477 : Chain :=
  ⟨⟨7969774546, 9663676416⟩, 30, [], 30⟩

theorem line1477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7969774546 9663676416 :=
  path (face J) hinv route1477 (by decide +kernel)

/-- n = 6918293 (mod 8388608): B = 7969873618 (mod 9663676416), clock 30, endpoint 35501699 + 43046721 z. -/
def route1478 : Chain :=
  ⟨⟨7969873618, 9663676416⟩, 30, [], 30⟩

theorem line1478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7969873618 9663676416 :=
  path (face J) hinv route1478 (by decide +kernel)

/-- n = 6918382 (mod 8388608): B = 7969976146 (mod 9663676416), clock 30, endpoint 319519397 + 387420489 z. -/
def route1479 : Chain :=
  ⟨⟨7969976146, 9663676416⟩, 30, [], 30⟩

theorem line1479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7969976146 9663676416 :=
  path (face J) hinv route1479 (by decide +kernel)

/-- n = 6918462 (mod 8388608): B = 7970068306 (mod 9663676416), clock 30, endpoint 958569275 + 1162261467 z. -/
def route1480 : Chain :=
  ⟨⟨7970068306, 9663676416⟩, 30, [], 30⟩

theorem line1480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7970068306 9663676416 :=
  path (face J) hinv route1480 (by decide +kernel)

/-- n = 6918511 (mod 8388608): B = 7970124754 (mod 9663676416), clock 30, endpoint 319525355 + 387420489 z. -/
def route1481 : Chain :=
  ⟨⟨7970124754, 9663676416⟩, 30, [], 30⟩

theorem line1481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7970124754 9663676416 :=
  path (face J) hinv route1481 (by decide +kernel)

/-- n = 6918610 (mod 8388608): B = 7970238802 (mod 9663676416), clock 30, endpoint 319529927 + 387420489 z. -/
def route1482 : Chain :=
  ⟨⟨7970238802, 9663676416⟩, 30, [], 30⟩

theorem line1482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7970238802 9663676416 :=
  path (face J) hinv route1482 (by decide +kernel)

/-- n = 6918742 (mod 8388608): B = 7970390866 (mod 9663676416), clock 30, endpoint 2875824206 + 3486784401 z. -/
def route1483 : Chain :=
  ⟨⟨7970390866, 9663676416⟩, 30, [], 30⟩

theorem line1483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7970390866 9663676416 :=
  path (face J) hinv route1483 (by decide +kernel)

/-- n = 6920153 (mod 8388608): B = 7972016338 (mod 9663676416), clock 30, endpoint 106533731 + 129140163 z. -/
def route1484 : Chain :=
  ⟨⟨7972016338, 9663676416⟩, 30, [], 30⟩

theorem line1484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7972016338 9663676416 :=
  path (face J) hinv route1484 (by decide +kernel)

/-- n = 6920358 (mod 8388608): B = 7972252498 (mod 9663676416), clock 30, endpoint 319610657 + 387420489 z. -/
def route1485 : Chain :=
  ⟨⟨7972252498, 9663676416⟩, 30, [], 30⟩

theorem line1485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7972252498 9663676416 :=
  path (face J) hinv route1485 (by decide +kernel)

/-- n = 6920581 (mod 8388608): B = 7972509394 (mod 9663676416), clock 30, endpoint 106540319 + 129140163 z. -/
def route1486 : Chain :=
  ⟨⟨7972509394, 9663676416⟩, 30, [], 30⟩

theorem line1486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7972509394 9663676416 :=
  path (face J) hinv route1486 (by decide +kernel)

/-- n = 6920625 (mod 8388608): B = 7972560082 (mod 9663676416), clock 30, endpoint 958868963 + 1162261467 z. -/
def route1487 : Chain :=
  ⟨⟨7972560082, 9663676416⟩, 30, [], 30⟩

theorem line1487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7972560082 9663676416 :=
  path (face J) hinv route1487 (by decide +kernel)

/-- n = 6921075 (mod 8388608): B = 7973078482 (mod 9663676416), clock 30, endpoint 106547924 + 129140163 z. -/
def route1488 : Chain :=
  ⟨⟨7973078482, 9663676416⟩, 30, [], 30⟩

theorem line1488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7973078482 9663676416 :=
  path (face J) hinv route1488 (by decide +kernel)

/-- n = 6921201 (mod 8388608): B = 7973223634 (mod 9663676416), clock 30, endpoint 319649591 + 387420489 z. -/
def route1489 : Chain :=
  ⟨⟨7973223634, 9663676416⟩, 30, [], 30⟩

theorem line1489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7973223634 9663676416 :=
  path (face J) hinv route1489 (by decide +kernel)

/-- n = 6921885 (mod 8388608): B = 7974011602 (mod 9663676416), clock 30, endpoint 319681181 + 387420489 z. -/
def route1490 : Chain :=
  ⟨⟨7974011602, 9663676416⟩, 30, [], 30⟩

theorem line1490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7974011602 9663676416 :=
  path (face J) hinv route1490 (by decide +kernel)

/-- n = 6922101 (mod 8388608): B = 7974260434 (mod 9663676416), clock 30, endpoint 106563719 + 129140163 z. -/
def route1491 : Chain :=
  ⟨⟨7974260434, 9663676416⟩, 30, [], 30⟩

theorem line1491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7974260434 9663676416 :=
  path (face J) hinv route1491 (by decide +kernel)

/-- n = 6922182 (mod 8388608): B = 7974353746 (mod 9663676416), clock 30, endpoint 319694897 + 387420489 z. -/
def route1492 : Chain :=
  ⟨⟨7974353746, 9663676416⟩, 30, [], 30⟩

theorem line1492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7974353746 9663676416 :=
  path (face J) hinv route1492 (by decide +kernel)

/-- n = 6922443 (mod 8388608): B = 7974654418 (mod 9663676416), clock 30, endpoint 106568984 + 129140163 z. -/
def route1493 : Chain :=
  ⟨⟨7974654418, 9663676416⟩, 30, [], 30⟩

theorem line1493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7974654418 9663676416 :=
  path (face J) hinv route1493 (by decide +kernel)

/-- n = 6922790 (mod 8388608): B = 7975054162 (mod 9663676416), clock 30, endpoint 319722977 + 387420489 z. -/
def route1494 : Chain :=
  ⟨⟨7975054162, 9663676416⟩, 30, [], 30⟩

theorem line1494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7975054162 9663676416 :=
  path (face J) hinv route1494 (by decide +kernel)

/-- n = 6922851 (mod 8388608): B = 7975124434 (mod 9663676416), clock 30, endpoint 319725794 + 387420489 z. -/
def route1495 : Chain :=
  ⟨⟨7975124434, 9663676416⟩, 30, [], 30⟩

theorem line1495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7975124434 9663676416 :=
  path (face J) hinv route1495 (by decide +kernel)

/-- n = 6923182 (mod 8388608): B = 7975505746 (mod 9663676416), clock 30, endpoint 959223242 + 1162261467 z. -/
def route1496 : Chain :=
  ⟨⟨7975505746, 9663676416⟩, 30, [], 30⟩

theorem line1496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7975505746 9663676416 :=
  path (face J) hinv route1496 (by decide +kernel)

/-- n = 6923447 (mod 8388608): B = 7975811026 (mod 9663676416), clock 30, endpoint 2877779873 + 3486784401 z. -/
def route1497 : Chain :=
  ⟨⟨7975811026, 9663676416⟩, 30, [], 30⟩

theorem line1497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7975811026 9663676416 :=
  path (face J) hinv route1497 (by decide +kernel)

/-- n = 6923664 (mod 8388608): B = 7976061010 (mod 9663676416), clock 30, endpoint 319763342 + 387420489 z. -/
def route1498 : Chain :=
  ⟨⟨7976061010, 9663676416⟩, 30, [], 30⟩

theorem line1498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7976061010 9663676416 :=
  path (face J) hinv route1498 (by decide +kernel)

/-- n = 6923824 (mod 8388608): B = 7976245330 (mod 9663676416), clock 30, endpoint 319770731 + 387420489 z. -/
def route1499 : Chain :=
  ⟨⟨7976245330, 9663676416⟩, 30, [], 30⟩

theorem line1499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7976245330 9663676416 :=
  path (face J) hinv route1499 (by decide +kernel)

/-- n = 6924246 (mod 8388608): B = 7976731474 (mod 9663676416), clock 30, endpoint 959370662 + 1162261467 z. -/
def route1500 : Chain :=
  ⟨⟨7976731474, 9663676416⟩, 30, [], 30⟩

theorem line1500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7976731474 9663676416 :=
  path (face J) hinv route1500 (by decide +kernel)

/-- n = 6924493 (mod 8388608): B = 7977016018 (mod 9663676416), clock 30, endpoint 2878214654 + 3486784401 z. -/
def route1501 : Chain :=
  ⟨⟨7977016018, 9663676416⟩, 30, [], 30⟩

theorem line1501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7977016018 9663676416 :=
  path (face J) hinv route1501 (by decide +kernel)

/-- n = 6924609 (mod 8388608): B = 7977149650 (mod 9663676416), clock 30, endpoint 106602329 + 129140163 z. -/
def route1502 : Chain :=
  ⟨⟨7977149650, 9663676416⟩, 30, [], 30⟩

theorem line1502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7977149650 9663676416 :=
  path (face J) hinv route1502 (by decide +kernel)

/-- n = 6924682 (mod 8388608): B = 7977233746 (mod 9663676416), clock 30, endpoint 959431070 + 1162261467 z. -/
def route1503 : Chain :=
  ⟨⟨7977233746, 9663676416⟩, 30, [], 30⟩

theorem line1503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7977233746 9663676416 :=
  path (face J) hinv route1503 (by decide +kernel)

/-- n = 6924723 (mod 8388608): B = 7977280978 (mod 9663676416), clock 30, endpoint 2878310252 + 3486784401 z. -/
def route1504 : Chain :=
  ⟨⟨7977280978, 9663676416⟩, 30, [], 30⟩

theorem line1504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7977280978 9663676416 :=
  path (face J) hinv route1504 (by decide +kernel)

/-- n = 6925126 (mod 8388608): B = 7977745234 (mod 9663676416), clock 30, endpoint 35536763 + 43046721 z. -/
def route1505 : Chain :=
  ⟨⟨7977745234, 9663676416⟩, 30, [], 30⟩

theorem line1505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7977745234 9663676416 :=
  path (face J) hinv route1505 (by decide +kernel)

/-- n = 6925158 (mod 8388608): B = 7977782098 (mod 9663676416), clock 30, endpoint 959497022 + 1162261467 z. -/
def route1506 : Chain :=
  ⟨⟨7977782098, 9663676416⟩, 30, [], 30⟩

theorem line1506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7977782098 9663676416 :=
  path (face J) hinv route1506 (by decide +kernel)

/-- n = 6925268 (mod 8388608): B = 7977908818 (mod 9663676416), clock 30, endpoint 319837421 + 387420489 z. -/
def route1507 : Chain :=
  ⟨⟨7977908818, 9663676416⟩, 30, [], 30⟩

theorem line1507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7977908818 9663676416 :=
  path (face J) hinv route1507 (by decide +kernel)

/-- n = 6925535 (mod 8388608): B = 7978216402 (mod 9663676416), clock 30, endpoint 959549255 + 1162261467 z. -/
def route1508 : Chain :=
  ⟨⟨7978216402, 9663676416⟩, 30, [], 30⟩

theorem line1508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7978216402 9663676416 :=
  path (face J) hinv route1508 (by decide +kernel)

/-- n = 6925670 (mod 8388608): B = 7978371922 (mod 9663676416), clock 30, endpoint 959567960 + 1162261467 z. -/
def route1509 : Chain :=
  ⟨⟨7978371922, 9663676416⟩, 30, [], 30⟩

theorem line1509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7978371922 9663676416 :=
  path (face J) hinv route1509 (by decide +kernel)

/-- n = 6925931 (mod 8388608): B = 7978672594 (mod 9663676416), clock 30, endpoint 35540894 + 43046721 z. -/
def route1510 : Chain :=
  ⟨⟨7978672594, 9663676416⟩, 30, [], 30⟩

theorem line1510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7978672594 9663676416 :=
  path (face J) hinv route1510 (by decide +kernel)

/-- n = 6925977 (mod 8388608): B = 7978725586 (mod 9663676416), clock 30, endpoint 106623389 + 129140163 z. -/
def route1511 : Chain :=
  ⟨⟨7978725586, 9663676416⟩, 30, [], 30⟩

theorem line1511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7978725586 9663676416 :=
  path (face J) hinv route1511 (by decide +kernel)

/-- n = 6926374 (mod 8388608): B = 7979182930 (mod 9663676416), clock 30, endpoint 959665502 + 1162261467 z. -/
def route1512 : Chain :=
  ⟨⟨7979182930, 9663676416⟩, 30, [], 30⟩

theorem line1512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7979182930 9663676416 :=
  path (face J) hinv route1512 (by decide +kernel)

/-- n = 6926776 (mod 8388608): B = 7979646034 (mod 9663676416), clock 30, endpoint 2879163596 + 3486784401 z. -/
def route1513 : Chain :=
  ⟨⟨7979646034, 9663676416⟩, 30, [], 30⟩

theorem line1513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7979646034 9663676416 :=
  path (face J) hinv route1513 (by decide +kernel)

/-- n = 6926819 (mod 8388608): B = 7979695570 (mod 9663676416), clock 30, endpoint 11848484 + 14348907 z. -/
def route1514 : Chain :=
  ⟨⟨7979695570, 9663676416⟩, 30, [], 30⟩

theorem line1514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7979695570 9663676416 :=
  path (face J) hinv route1514 (by decide +kernel)

/-- n = 6926942 (mod 8388608): B = 7979837266 (mod 9663676416), clock 30, endpoint 8637697784 + 10460353203 z. -/
def route1515 : Chain :=
  ⟨⟨7979837266, 9663676416⟩, 30, [], 30⟩

theorem line1515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7979837266 9663676416 :=
  path (face J) hinv route1515 (by decide +kernel)

/-- n = 6927566 (mod 8388608): B = 7980556114 (mod 9663676416), clock 30, endpoint 106647851 + 129140163 z. -/
def route1516 : Chain :=
  ⟨⟨7980556114, 9663676416⟩, 30, [], 30⟩

theorem line1516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7980556114 9663676416 :=
  path (face J) hinv route1516 (by decide +kernel)

/-- n = 6927635 (mod 8388608): B = 7980635602 (mod 9663676416), clock 30, endpoint 959840219 + 1162261467 z. -/
def route1517 : Chain :=
  ⟨⟨7980635602, 9663676416⟩, 30, [], 30⟩

theorem line1517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7980635602 9663676416 :=
  path (face J) hinv route1517 (by decide +kernel)

/-- n = 6927834 (mod 8388608): B = 7980864850 (mod 9663676416), clock 30, endpoint 2879603360 + 3486784401 z. -/
def route1518 : Chain :=
  ⟨⟨7980864850, 9663676416⟩, 30, [], 30⟩

theorem line1518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7980864850 9663676416 :=
  path (face J) hinv route1518 (by decide +kernel)

/-- n = 6928039 (mod 8388608): B = 7981101010 (mod 9663676416), clock 30, endpoint 8639065712 + 10460353203 z. -/
def route1519 : Chain :=
  ⟨⟨7981101010, 9663676416⟩, 30, [], 30⟩

theorem line1519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7981101010 9663676416 :=
  path (face J) hinv route1519 (by decide +kernel)

/-- n = 6928082 (mod 8388608): B = 7981150546 (mod 9663676416), clock 30, endpoint 959902148 + 1162261467 z. -/
def route1520 : Chain :=
  ⟨⟨7981150546, 9663676416⟩, 30, [], 30⟩

theorem line1520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7981150546 9663676416 :=
  path (face J) hinv route1520 (by decide +kernel)

/-- n = 6928343 (mod 8388608): B = 7981451218 (mod 9663676416), clock 30, endpoint 8639444792 + 10460353203 z. -/
def route1521 : Chain :=
  ⟨⟨7981451218, 9663676416⟩, 30, [], 30⟩

theorem line1521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7981451218 9663676416 :=
  path (face J) hinv route1521 (by decide +kernel)

/-- n = 6929464 (mod 8388608): B = 7982742610 (mod 9663676416), clock 30, endpoint 2880280883 + 3486784401 z. -/
def route1522 : Chain :=
  ⟨⟨7982742610, 9663676416⟩, 30, [], 30⟩

theorem line1522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7982742610 9663676416 :=
  path (face J) hinv route1522 (by decide +kernel)

/-- n = 6929471 (mod 8388608): B = 7982750674 (mod 9663676416), clock 30, endpoint 320031533 + 387420489 z. -/
def route1523 : Chain :=
  ⟨⟨7982750674, 9663676416⟩, 30, [], 30⟩

theorem line1523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7982750674 9663676416 :=
  path (face J) hinv route1523 (by decide +kernel)

/-- n = 6930302 (mod 8388608): B = 7983707986 (mod 9663676416), clock 30, endpoint 106689971 + 129140163 z. -/
def route1524 : Chain :=
  ⟨⟨7983707986, 9663676416⟩, 30, [], 30⟩

theorem line1524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7983707986 9663676416 :=
  path (face J) hinv route1524 (by decide +kernel)

/-- n = 6930338 (mod 8388608): B = 7983749458 (mod 9663676416), clock 30, endpoint 2880644168 + 3486784401 z. -/
def route1525 : Chain :=
  ⟨⟨7983749458, 9663676416⟩, 30, [], 30⟩

theorem line1525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7983749458 9663676416 :=
  path (face J) hinv route1525 (by decide +kernel)

/-- n = 6930466 (mod 8388608): B = 7983896914 (mod 9663676416), clock 30, endpoint 960232457 + 1162261467 z. -/
def route1526 : Chain :=
  ⟨⟨7983896914, 9663676416⟩, 30, [], 30⟩

theorem line1526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7983896914 9663676416 :=
  path (face J) hinv route1526 (by decide +kernel)

/-- n = 6931026 (mod 8388608): B = 7984542034 (mod 9663676416), clock 30, endpoint 960310046 + 1162261467 z. -/
def route1527 : Chain :=
  ⟨⟨7984542034, 9663676416⟩, 30, [], 30⟩

theorem line1527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7984542034 9663676416 :=
  path (face J) hinv route1527 (by decide +kernel)

/-- n = 6931397 (mod 8388608): B = 7984969426 (mod 9663676416), clock 30, endpoint 960361454 + 1162261467 z. -/
def route1528 : Chain :=
  ⟨⟨7984969426, 9663676416⟩, 30, [], 30⟩

theorem line1528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7984969426 9663676416 :=
  path (face J) hinv route1528 (by decide +kernel)

/-- n = 6931699 (mod 8388608): B = 7985317330 (mod 9663676416), clock 30, endpoint 960403292 + 1162261467 z. -/
def route1529 : Chain :=
  ⟨⟨7985317330, 9663676416⟩, 30, [], 30⟩

theorem line1529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7985317330 9663676416 :=
  path (face J) hinv route1529 (by decide +kernel)

/-- n = 6932126 (mod 8388608): B = 7985809234 (mod 9663676416), clock 30, endpoint 2881387361 + 3486784401 z. -/
def route1530 : Chain :=
  ⟨⟨7985809234, 9663676416⟩, 30, [], 30⟩

theorem line1530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7985809234 9663676416 :=
  path (face J) hinv route1530 (by decide +kernel)

/-- n = 6932459 (mod 8388608): B = 7986192850 (mod 9663676416), clock 30, endpoint 960508592 + 1162261467 z. -/
def route1531 : Chain :=
  ⟨⟨7986192850, 9663676416⟩, 30, [], 30⟩

theorem line1531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7986192850 9663676416 :=
  path (face J) hinv route1531 (by decide +kernel)

/-- n = 6932639 (mod 8388608): B = 7986400210 (mod 9663676416), clock 30, endpoint 960533531 + 1162261467 z. -/
def route1532 : Chain :=
  ⟨⟨7986400210, 9663676416⟩, 30, [], 30⟩

theorem line1532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7986400210 9663676416 :=
  path (face J) hinv route1532 (by decide +kernel)

/-- n = 6932709 (mod 8388608): B = 7986480850 (mod 9663676416), clock 30, endpoint 320181077 + 387420489 z. -/
def route1533 : Chain :=
  ⟨⟨7986480850, 9663676416⟩, 30, [], 30⟩

theorem line1533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7986480850 9663676416 :=
  path (face J) hinv route1533 (by decide +kernel)

/-- n = 6932760 (mod 8388608): B = 7986539602 (mod 9663676416), clock 30, endpoint 2881650887 + 3486784401 z. -/
def route1534 : Chain :=
  ⟨⟨7986539602, 9663676416⟩, 30, [], 30⟩

theorem line1534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7986539602 9663676416 :=
  path (face J) hinv route1534 (by decide +kernel)

/-- n = 6932871 (mod 8388608): B = 7986667474 (mod 9663676416), clock 30, endpoint 35576507 + 43046721 z. -/
def route1535 : Chain :=
  ⟨⟨7986667474, 9663676416⟩, 30, [], 30⟩

theorem line1535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7986667474 9663676416 :=
  path (face J) hinv route1535 (by decide +kernel)

/-- n = 6933073 (mod 8388608): B = 7986900178 (mod 9663676416), clock 30, endpoint 960593663 + 1162261467 z. -/
def route1536 : Chain :=
  ⟨⟨7986900178, 9663676416⟩, 30, [], 30⟩

theorem line1536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7986900178 9663676416 :=
  path (face J) hinv route1536 (by decide +kernel)

/-- n = 6933233 (mod 8388608): B = 7987084498 (mod 9663676416), clock 30, endpoint 320205278 + 387420489 z. -/
def route1537 : Chain :=
  ⟨⟨7987084498, 9663676416⟩, 30, [], 30⟩

theorem line1537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7987084498 9663676416 :=
  path (face J) hinv route1537 (by decide +kernel)

/-- n = 6933614 (mod 8388608): B = 7987523410 (mod 9663676416), clock 30, endpoint 2882005859 + 3486784401 z. -/
def route1538 : Chain :=
  ⟨⟨7987523410, 9663676416⟩, 30, [], 30⟩

theorem line1538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7987523410 9663676416 :=
  path (face J) hinv route1538 (by decide +kernel)

/-- n = 6933918 (mod 8388608): B = 7987873618 (mod 9663676416), clock 30, endpoint 2882132219 + 3486784401 z. -/
def route1539 : Chain :=
  ⟨⟨7987873618, 9663676416⟩, 30, [], 30⟩

theorem line1539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7987873618 9663676416 :=
  path (face J) hinv route1539 (by decide +kernel)

/-- n = 6934875 (mod 8388608): B = 7988976082 (mod 9663676416), clock 30, endpoint 320281112 + 387420489 z. -/
def route1540 : Chain :=
  ⟨⟨7988976082, 9663676416⟩, 30, [], 30⟩

theorem line1540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7988976082 9663676416 :=
  path (face J) hinv route1540 (by decide +kernel)

/-- n = 6934989 (mod 8388608): B = 7989107410 (mod 9663676416), clock 30, endpoint 320286377 + 387420489 z. -/
def route1541 : Chain :=
  ⟨⟨7989107410, 9663676416⟩, 30, [], 30⟩

theorem line1541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7989107410 9663676416 :=
  path (face J) hinv route1541 (by decide +kernel)

/-- n = 6935091 (mod 8388608): B = 7989224914 (mod 9663676416), clock 30, endpoint 2882619785 + 3486784401 z. -/
def route1542 : Chain :=
  ⟨⟨7989224914, 9663676416⟩, 30, [], 30⟩

theorem line1542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7989224914 9663676416 :=
  path (face J) hinv route1542 (by decide +kernel)

/-- n = 6935506 (mod 8388608): B = 7989702994 (mod 9663676416), clock 30, endpoint 320310254 + 387420489 z. -/
def route1543 : Chain :=
  ⟨⟨7989702994, 9663676416⟩, 30, [], 30⟩

theorem line1543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7989702994 9663676416 :=
  path (face J) hinv route1543 (by decide +kernel)

/-- n = 6936026 (mod 8388608): B = 7990302034 (mod 9663676416), clock 30, endpoint 2883008423 + 3486784401 z. -/
def route1544 : Chain :=
  ⟨⟨7990302034, 9663676416⟩, 30, [], 30⟩

theorem line1544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7990302034 9663676416 :=
  path (face J) hinv route1544 (by decide +kernel)

/-- n = 6936190 (mod 8388608): B = 7990490962 (mod 9663676416), clock 30, endpoint 320341844 + 387420489 z. -/
def route1545 : Chain :=
  ⟨⟨7990490962, 9663676416⟩, 30, [], 30⟩

theorem line1545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7990490962 9663676416 :=
  path (face J) hinv route1545 (by decide +kernel)

/-- n = 6936494 (mod 8388608): B = 7990841170 (mod 9663676416), clock 30, endpoint 8649608852 + 10460353203 z. -/
def route1546 : Chain :=
  ⟨⟨7990841170, 9663676416⟩, 30, [], 30⟩

theorem line1546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7990841170 9663676416 :=
  path (face J) hinv route1546 (by decide +kernel)

/-- n = 6936734 (mod 8388608): B = 7991117650 (mod 9663676416), clock 30, endpoint 8649908129 + 10460353203 z. -/
def route1547 : Chain :=
  ⟨⟨7991117650, 9663676416⟩, 30, [], 30⟩

theorem line1547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7991117650 9663676416 :=
  path (face J) hinv route1547 (by decide +kernel)

/-- n = 6936855 (mod 8388608): B = 7991257042 (mod 9663676416), clock 30, endpoint 961117670 + 1162261467 z. -/
def route1548 : Chain :=
  ⟨⟨7991257042, 9663676416⟩, 30, [], 30⟩

theorem line1548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7991257042 9663676416 :=
  path (face J) hinv route1548 (by decide +kernel)

/-- n = 6937043 (mod 8388608): B = 7991473618 (mod 9663676416), clock 30, endpoint 961143716 + 1162261467 z. -/
def route1549 : Chain :=
  ⟨⟨7991473618, 9663676416⟩, 30, [], 30⟩

theorem line1549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7991473618 9663676416 :=
  path (face J) hinv route1549 (by decide +kernel)

/-- n = 6937095 (mod 8388608): B = 7991533522 (mod 9663676416), clock 30, endpoint 2883452762 + 3486784401 z. -/
def route1550 : Chain :=
  ⟨⟨7991533522, 9663676416⟩, 30, [], 30⟩

theorem line1550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7991533522 9663676416 :=
  path (face J) hinv route1550 (by decide +kernel)

/-- n = 6937339 (mod 8388608): B = 7991814610 (mod 9663676416), clock 30, endpoint 106798304 + 129140163 z. -/
def route1551 : Chain :=
  ⟨⟨7991814610, 9663676416⟩, 30, [], 30⟩

theorem line1551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7991814610 9663676416 :=
  path (face J) hinv route1551 (by decide +kernel)

/-- n = 6937539 (mod 8388608): B = 7992045010 (mod 9663676416), clock 30, endpoint 961212440 + 1162261467 z. -/
def route1552 : Chain :=
  ⟨⟨7992045010, 9663676416⟩, 30, [], 30⟩

theorem line1552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7992045010 9663676416 :=
  path (face J) hinv route1552 (by decide +kernel)

/-- n = 6937713 (mod 8388608): B = 7992245458 (mod 9663676416), clock 30, endpoint 2883709637 + 3486784401 z. -/
def route1553 : Chain :=
  ⟨⟨7992245458, 9663676416⟩, 30, [], 30⟩

theorem line1553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7992245458 9663676416 :=
  path (face J) hinv route1553 (by decide +kernel)

/-- n = 6937779 (mod 8388608): B = 7992321490 (mod 9663676416), clock 30, endpoint 2883737072 + 3486784401 z. -/
def route1554 : Chain :=
  ⟨⟨7992321490, 9663676416⟩, 30, [], 30⟩

theorem line1554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7992321490 9663676416 :=
  path (face J) hinv route1554 (by decide +kernel)

/-- n = 6938624 (mod 8388608): B = 7993294930 (mod 9663676416), clock 30, endpoint 961362767 + 1162261467 z. -/
def route1555 : Chain :=
  ⟨⟨7993294930, 9663676416⟩, 30, [], 30⟩

theorem line1555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7993294930 9663676416 :=
  path (face J) hinv route1555 (by decide +kernel)

/-- n = 6938707 (mod 8388608): B = 7993390546 (mod 9663676416), clock 30, endpoint 106819364 + 129140163 z. -/
def route1556 : Chain :=
  ⟨⟨7993390546, 9663676416⟩, 30, [], 30⟩

theorem line1556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7993390546 9663676416 :=
  path (face J) hinv route1556 (by decide +kernel)

/-- n = 6938959 (mod 8388608): B = 7993680850 (mod 9663676416), clock 30, endpoint 106823243 + 129140163 z. -/
def route1557 : Chain :=
  ⟨⟨7993680850, 9663676416⟩, 30, [], 30⟩

theorem line1557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7993680850 9663676416 :=
  path (face J) hinv route1557 (by decide +kernel)

/-- n = 6939415 (mod 8388608): B = 7994206162 (mod 9663676416), clock 30, endpoint 106830263 + 129140163 z. -/
def route1558 : Chain :=
  ⟨⟨7994206162, 9663676416⟩, 30, [], 30⟩

theorem line1558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7994206162 9663676416 :=
  path (face J) hinv route1558 (by decide +kernel)

/-- n = 6939558 (mod 8388608): B = 7994370898 (mod 9663676416), clock 30, endpoint 961492175 + 1162261467 z. -/
def route1559 : Chain :=
  ⟨⟨7994370898, 9663676416⟩, 30, [], 30⟩

theorem line1559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7994370898 9663676416 :=
  path (face J) hinv route1559 (by decide +kernel)

/-- n = 6939619 (mod 8388608): B = 7994441170 (mod 9663676416), clock 30, endpoint 106833404 + 129140163 z. -/
def route1560 : Chain :=
  ⟨⟨7994441170, 9663676416⟩, 30, [], 30⟩

theorem line1560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7994441170 9663676416 :=
  path (face J) hinv route1560 (by decide +kernel)

/-- n = 6939850 (mod 8388608): B = 7994707282 (mod 9663676416), clock 30, endpoint 961532633 + 1162261467 z. -/
def route1561 : Chain :=
  ⟨⟨7994707282, 9663676416⟩, 30, [], 30⟩

theorem line1561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7994707282 9663676416 :=
  path (face J) hinv route1561 (by decide +kernel)

/-- n = 6940096 (mod 8388608): B = 7994990674 (mod 9663676416), clock 30, endpoint 961566716 + 1162261467 z. -/
def route1562 : Chain :=
  ⟨⟨7994990674, 9663676416⟩, 30, [], 30⟩

theorem line1562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7994990674 9663676416 :=
  path (face J) hinv route1562 (by decide +kernel)

/-- n = 6940150 (mod 8388608): B = 7995052882 (mod 9663676416), clock 30, endpoint 320524733 + 387420489 z. -/
def route1563 : Chain :=
  ⟨⟨7995052882, 9663676416⟩, 30, [], 30⟩

theorem line1563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7995052882 9663676416 :=
  path (face J) hinv route1563 (by decide +kernel)

/-- n = 6940357 (mod 8388608): B = 7995291346 (mod 9663676416), clock 30, endpoint 11871641 + 14348907 z. -/
def route1564 : Chain :=
  ⟨⟨7995291346, 9663676416⟩, 30, [], 30⟩

theorem line1564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7995291346 9663676416 :=
  path (face J) hinv route1564 (by decide +kernel)

/-- n = 6940674 (mod 8388608): B = 7995656530 (mod 9663676416), clock 30, endpoint 320548934 + 387420489 z. -/
def route1565 : Chain :=
  ⟨⟨7995656530, 9663676416⟩, 30, [], 30⟩

theorem line1565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7995656530 9663676416 :=
  path (face J) hinv route1565 (by decide +kernel)

/-- n = 6940785 (mod 8388608): B = 7995784402 (mod 9663676416), clock 30, endpoint 961662179 + 1162261467 z. -/
def route1566 : Chain :=
  ⟨⟨7995784402, 9663676416⟩, 30, [], 30⟩

theorem line1566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7995784402 9663676416 :=
  path (face J) hinv route1566 (by decide +kernel)

/-- n = 6940795 (mod 8388608): B = 7995795922 (mod 9663676416), clock 30, endpoint 320554523 + 387420489 z. -/
def route1567 : Chain :=
  ⟨⟨7995795922, 9663676416⟩, 30, [], 30⟩

theorem line1567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7995795922 9663676416 :=
  path (face J) hinv route1567 (by decide +kernel)

/-- n = 6940823 (mod 8388608): B = 7995828178 (mod 9663676416), clock 30, endpoint 961667444 + 1162261467 z. -/
def route1568 : Chain :=
  ⟨⟨7995828178, 9663676416⟩, 30, [], 30⟩

theorem line1568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7995828178 9663676416 :=
  path (face J) hinv route1568 (by decide +kernel)

/-- n = 6941127 (mod 8388608): B = 7996178386 (mod 9663676416), clock 30, endpoint 961709564 + 1162261467 z. -/
def route1569 : Chain :=
  ⟨⟨7996178386, 9663676416⟩, 30, [], 30⟩

theorem line1569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7996178386 9663676416 :=
  path (face J) hinv route1569 (by decide +kernel)

/-- n = 6941545 (mod 8388608): B = 7996659922 (mod 9663676416), clock 30, endpoint 961767479 + 1162261467 z. -/
def route1570 : Chain :=
  ⟨⟨7996659922, 9663676416⟩, 30, [], 30⟩

theorem line1570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7996659922 9663676416 :=
  path (face J) hinv route1570 (by decide +kernel)

/-- n = 6941746 (mod 8388608): B = 7996891474 (mod 9663676416), clock 30, endpoint 320598443 + 387420489 z. -/
def route1571 : Chain :=
  ⟨⟨7996891474, 9663676416⟩, 30, [], 30⟩

theorem line1571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7996891474 9663676416 :=
  path (face J) hinv route1571 (by decide +kernel)

/-- n = 6942119 (mod 8388608): B = 7997321170 (mod 9663676416), clock 30, endpoint 2885541023 + 3486784401 z. -/
def route1572 : Chain :=
  ⟨⟨7997321170, 9663676416⟩, 30, [], 30⟩

theorem line1572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7997321170 9663676416 :=
  path (face J) hinv route1572 (by decide +kernel)

/-- n = 6942149 (mod 8388608): B = 7997355730 (mod 9663676416), clock 30, endpoint 2885553497 + 3486784401 z. -/
def route1573 : Chain :=
  ⟨⟨7997355730, 9663676416⟩, 30, [], 30⟩

theorem line1573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7997355730 9663676416 :=
  path (face J) hinv route1573 (by decide +kernel)

/-- n = 6942469 (mod 8388608): B = 7997724370 (mod 9663676416), clock 30, endpoint 106877279 + 129140163 z. -/
def route1574 : Chain :=
  ⟨⟨7997724370, 9663676416⟩, 30, [], 30⟩

theorem line1574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7997724370 9663676416 :=
  path (face J) hinv route1574 (by decide +kernel)

/-- n = 6942600 (mod 8388608): B = 7997875282 (mod 9663676416), clock 30, endpoint 106879295 + 129140163 z. -/
def route1575 : Chain :=
  ⟨⟨7997875282, 9663676416⟩, 30, [], 30⟩

theorem line1575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7997875282 9663676416 :=
  path (face J) hinv route1575 (by decide +kernel)

/-- n = 6942643 (mod 8388608): B = 7997924818 (mod 9663676416), clock 30, endpoint 320639870 + 387420489 z. -/
def route1576 : Chain :=
  ⟨⟨7997924818, 9663676416⟩, 30, [], 30⟩

theorem line1576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7997924818 9663676416 :=
  path (face J) hinv route1576 (by decide +kernel)

/-- n = 6943473 (mod 8388608): B = 7998880978 (mod 9663676416), clock 30, endpoint 962034608 + 1162261467 z. -/
def route1577 : Chain :=
  ⟨⟨7998880978, 9663676416⟩, 30, [], 30⟩

theorem line1577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7998880978 9663676416 :=
  path (face J) hinv route1577 (by decide +kernel)

/-- n = 6944258 (mod 8388608): B = 7999785298 (mod 9663676416), clock 30, endpoint 962143373 + 1162261467 z. -/
def route1578 : Chain :=
  ⟨⟨7999785298, 9663676416⟩, 30, [], 30⟩

theorem line1578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7999785298 9663676416 :=
  path (face J) hinv route1578 (by decide +kernel)

/-- n = 6944391 (mod 8388608): B = 7999938514 (mod 9663676416), clock 30, endpoint 320720600 + 387420489 z. -/
def route1579 : Chain :=
  ⟨⟨7999938514, 9663676416⟩, 30, [], 30⟩

theorem line1579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7999938514 9663676416 :=
  path (face J) hinv route1579 (by decide +kernel)

/-- n = 6944847 (mod 8388608): B = 8000463826 (mod 9663676416), clock 30, endpoint 320741660 + 387420489 z. -/
def route1580 : Chain :=
  ⟨⟨8000463826, 9663676416⟩, 30, [], 30⟩

theorem line1580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8000463826 9663676416 :=
  path (face J) hinv route1580 (by decide +kernel)

/-- n = 6944963 (mod 8388608): B = 8000597458 (mod 9663676416), clock 30, endpoint 106915673 + 129140163 z. -/
def route1581 : Chain :=
  ⟨⟨8000597458, 9663676416⟩, 30, [], 30⟩

theorem line1581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8000597458 9663676416 :=
  path (face J) hinv route1581 (by decide +kernel)

/-- n = 6945182 (mod 8388608): B = 8000849746 (mod 9663676416), clock 30, endpoint 2886814181 + 3486784401 z. -/
def route1582 : Chain :=
  ⟨⟨8000849746, 9663676416⟩, 30, [], 30⟩

theorem line1582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8000849746 9663676416 :=
  path (face J) hinv route1582 (by decide +kernel)

/-- n = 6945856 (mod 8388608): B = 8001626194 (mod 9663676416), clock 30, endpoint 2887094333 + 3486784401 z. -/
def route1583 : Chain :=
  ⟨⟨8001626194, 9663676416⟩, 30, [], 30⟩

theorem line1583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8001626194 9663676416 :=
  path (face J) hinv route1583 (by decide +kernel)

/-- n = 6945873 (mod 8388608): B = 8001645778 (mod 9663676416), clock 30, endpoint 320789045 + 387420489 z. -/
def route1584 : Chain :=
  ⟨⟨8001645778, 9663676416⟩, 30, [], 30⟩

theorem line1584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8001645778 9663676416 :=
  path (face J) hinv route1584 (by decide +kernel)

/-- n = 6946367 (mod 8388608): B = 8002214866 (mod 9663676416), clock 30, endpoint 320811860 + 387420489 z. -/
def route1585 : Chain :=
  ⟨⟨8002214866, 9663676416⟩, 30, [], 30⟩

theorem line1585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8002214866 9663676416 :=
  path (face J) hinv route1585 (by decide +kernel)

/-- n = 6946374 (mod 8388608): B = 8002222930 (mod 9663676416), clock 30, endpoint 320812184 + 387420489 z. -/
def route1586 : Chain :=
  ⟨⟨8002222930, 9663676416⟩, 30, [], 30⟩

theorem line1586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8002222930 9663676416 :=
  path (face J) hinv route1586 (by decide +kernel)

/-- n = 6946552 (mod 8388608): B = 8002427986 (mod 9663676416), clock 30, endpoint 106940135 + 129140163 z. -/
def route1587 : Chain :=
  ⟨⟨8002427986, 9663676416⟩, 30, [], 30⟩

theorem line1587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8002427986 9663676416 :=
  path (face J) hinv route1587 (by decide +kernel)

/-- n = 6946858 (mod 8388608): B = 8002780498 (mod 9663676416), clock 30, endpoint 962503607 + 1162261467 z. -/
def route1588 : Chain :=
  ⟨⟨8002780498, 9663676416⟩, 30, [], 30⟩

theorem line1588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8002780498 9663676416 :=
  path (face J) hinv route1588 (by decide +kernel)

/-- n = 6947229 (mod 8388608): B = 8003207890 (mod 9663676416), clock 30, endpoint 962555015 + 1162261467 z. -/
def route1589 : Chain :=
  ⟨⟨8003207890, 9663676416⟩, 30, [], 30⟩

theorem line1589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8003207890 9663676416 :=
  path (face J) hinv route1589 (by decide +kernel)

/-- n = 6947235 (mod 8388608): B = 8003214802 (mod 9663676416), clock 30, endpoint 35650217 + 43046721 z. -/
def route1590 : Chain :=
  ⟨⟨8003214802, 9663676416⟩, 30, [], 30⟩

theorem line1590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8003214802 9663676416 :=
  path (face J) hinv route1590 (by decide +kernel)

/-- n = 6947367 (mod 8388608): B = 8003366866 (mod 9663676416), clock 30, endpoint 962574131 + 1162261467 z. -/
def route1591 : Chain :=
  ⟨⟨8003366866, 9663676416⟩, 30, [], 30⟩

theorem line1591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8003366866 9663676416 :=
  path (face J) hinv route1591 (by decide +kernel)

/-- n = 6947623 (mod 8388608): B = 8003661778 (mod 9663676416), clock 30, endpoint 962609600 + 1162261467 z. -/
def route1592 : Chain :=
  ⟨⟨8003661778, 9663676416⟩, 30, [], 30⟩

theorem line1592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8003661778 9663676416 :=
  path (face J) hinv route1592 (by decide +kernel)

/-- n = 6947842 (mod 8388608): B = 8003914066 (mod 9663676416), clock 30, endpoint 2887919831 + 3486784401 z. -/
def route1593 : Chain :=
  ⟨⟨8003914066, 9663676416⟩, 30, [], 30⟩

theorem line1593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8003914066 9663676416 :=
  path (face J) hinv route1593 (by decide +kernel)

/-- n = 6948072 (mod 8388608): B = 8004179026 (mod 9663676416), clock 30, endpoint 106963535 + 129140163 z. -/
def route1594 : Chain :=
  ⟨⟨8004179026, 9663676416⟩, 30, [], 30⟩

theorem line1594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8004179026 9663676416 :=
  path (face J) hinv route1594 (by decide +kernel)

/-- n = 6948153 (mod 8388608): B = 8004272338 (mod 9663676416), clock 30, endpoint 320894345 + 387420489 z. -/
def route1595 : Chain :=
  ⟨⟨8004272338, 9663676416⟩, 30, [], 30⟩

theorem line1595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8004272338 9663676416 :=
  path (face J) hinv route1595 (by decide +kernel)

/-- n = 6948416 (mod 8388608): B = 8004575314 (mod 9663676416), clock 30, endpoint 962719472 + 1162261467 z. -/
def route1596 : Chain :=
  ⟨⟨8004575314, 9663676416⟩, 30, [], 30⟩

theorem line1596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8004575314 9663676416 :=
  path (face J) hinv route1596 (by decide +kernel)

/-- n = 6948773 (mod 8388608): B = 8004986578 (mod 9663676416), clock 30, endpoint 962768936 + 1162261467 z. -/
def route1597 : Chain :=
  ⟨⟨8004986578, 9663676416⟩, 30, [], 30⟩

theorem line1597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8004986578 9663676416 :=
  path (face J) hinv route1597 (by decide +kernel)

/-- n = 6948837 (mod 8388608): B = 8005060306 (mod 9663676416), clock 30, endpoint 320925935 + 387420489 z. -/
def route1598 : Chain :=
  ⟨⟨8005060306, 9663676416⟩, 30, [], 30⟩

theorem line1598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8005060306 9663676416 :=
  path (face J) hinv route1598 (by decide +kernel)

/-- n = 6948870 (mod 8388608): B = 8005098322 (mod 9663676416), clock 30, endpoint 106975820 + 129140163 z. -/
def route1599 : Chain :=
  ⟨⟨8005098322, 9663676416⟩, 30, [], 30⟩

theorem line1599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8005098322 9663676416 :=
  path (face J) hinv route1599 (by decide +kernel)

/-- n = 6948997 (mod 8388608): B = 8005244626 (mod 9663676416), clock 30, endpoint 320933324 + 387420489 z. -/
def route1600 : Chain :=
  ⟨⟨8005244626, 9663676416⟩, 30, [], 30⟩

theorem line1600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8005244626 9663676416 :=
  path (face J) hinv route1600 (by decide +kernel)

/-- n = 6949415 (mod 8388608): B = 8005726162 (mod 9663676416), clock 30, endpoint 320952629 + 387420489 z. -/
def route1601 : Chain :=
  ⟨⟨8005726162, 9663676416⟩, 30, [], 30⟩

theorem line1601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8005726162 9663676416 :=
  path (face J) hinv route1601 (by decide +kernel)

/-- n = 6949491 (mod 8388608): B = 8005813714 (mod 9663676416), clock 30, endpoint 320956139 + 387420489 z. -/
def route1602 : Chain :=
  ⟨⟨8005813714, 9663676416⟩, 30, [], 30⟩

theorem line1602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8005813714 9663676416 :=
  path (face J) hinv route1602 (by decide +kernel)

/-- n = 6949502 (mod 8388608): B = 8005826386 (mod 9663676416), clock 30, endpoint 962869943 + 1162261467 z. -/
def route1603 : Chain :=
  ⟨⟨8005826386, 9663676416⟩, 30, [], 30⟩

theorem line1603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8005826386 9663676416 :=
  path (face J) hinv route1603 (by decide +kernel)

/-- n = 6949522 (mod 8388608): B = 8005849426 (mod 9663676416), clock 30, endpoint 2888618132 + 3486784401 z. -/
def route1604 : Chain :=
  ⟨⟨8005849426, 9663676416⟩, 30, [], 30⟩

theorem line1604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8005849426 9663676416 :=
  path (face J) hinv route1604 (by decide +kernel)

/-- n = 6950430 (mod 8388608): B = 8006895442 (mod 9663676416), clock 30, endpoint 962998517 + 1162261467 z. -/
def route1605 : Chain :=
  ⟨⟨8006895442, 9663676416⟩, 30, [], 30⟩

theorem line1605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8006895442 9663676416 :=
  path (face J) hinv route1605 (by decide +kernel)

/-- n = 6950654 (mod 8388608): B = 8007153490 (mod 9663676416), clock 30, endpoint 321009851 + 387420489 z. -/
def route1606 : Chain :=
  ⟨⟨8007153490, 9663676416⟩, 30, [], 30⟩

theorem line1606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8007153490 9663676416 :=
  path (face J) hinv route1606 (by decide +kernel)

/-- n = 6950687 (mod 8388608): B = 8007191506 (mod 9663676416), clock 30, endpoint 107003792 + 129140163 z. -/
def route1607 : Chain :=
  ⟨⟨8007191506, 9663676416⟩, 30, [], 30⟩

theorem line1607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8007191506 9663676416 :=
  path (face J) hinv route1607 (by decide +kernel)

/-- n = 6950695 (mod 8388608): B = 8007200722 (mod 9663676416), clock 30, endpoint 2889105698 + 3486784401 z. -/
def route1608 : Chain :=
  ⟨⟨8007200722, 9663676416⟩, 30, [], 30⟩

theorem line1608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8007200722 9663676416 :=
  path (face J) hinv route1608 (by decide +kernel)

/-- n = 6950725 (mod 8388608): B = 8007235282 (mod 9663676416), clock 30, endpoint 35668127 + 43046721 z. -/
def route1609 : Chain :=
  ⟨⟨8007235282, 9663676416⟩, 30, [], 30⟩

theorem line1609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8007235282 9663676416 :=
  path (face J) hinv route1609 (by decide +kernel)

/-- n = 6950977 (mod 8388608): B = 8007525586 (mod 9663676416), clock 30, endpoint 963074306 + 1162261467 z. -/
def route1610 : Chain :=
  ⟨⟨8007525586, 9663676416⟩, 30, [], 30⟩

theorem line1610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8007525586 9663676416 :=
  path (face J) hinv route1610 (by decide +kernel)

/-- n = 6951447 (mod 8388608): B = 8008067026 (mod 9663676416), clock 30, endpoint 107015492 + 129140163 z. -/
def route1611 : Chain :=
  ⟨⟨8008067026, 9663676416⟩, 30, [], 30⟩

theorem line1611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8008067026 9663676416 :=
  path (face J) hinv route1611 (by decide +kernel)

/-- n = 6952305 (mod 8388608): B = 8009055442 (mod 9663676416), clock 30, endpoint 963258302 + 1162261467 z. -/
def route1612 : Chain :=
  ⟨⟨8009055442, 9663676416⟩, 30, [], 30⟩

theorem line1612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8009055442 9663676416 :=
  path (face J) hinv route1612 (by decide +kernel)

/-- n = 6952691 (mod 8388608): B = 8009500114 (mod 9663676416), clock 30, endpoint 321103928 + 387420489 z. -/
def route1613 : Chain :=
  ⟨⟨8009500114, 9663676416⟩, 30, [], 30⟩

theorem line1613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8009500114 9663676416 :=
  path (face J) hinv route1613 (by decide +kernel)

/-- n = 6952927 (mod 8388608): B = 8009771986 (mod 9663676416), clock 30, endpoint 2890033445 + 3486784401 z. -/
def route1614 : Chain :=
  ⟨⟨8009771986, 9663676416⟩, 30, [], 30⟩

theorem line1614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8009771986 9663676416 :=
  path (face J) hinv route1614 (by decide +kernel)

/-- n = 6953171 (mod 8388608): B = 8010053074 (mod 9663676416), clock 30, endpoint 107042033 + 129140163 z. -/
def route1615 : Chain :=
  ⟨⟨8010053074, 9663676416⟩, 30, [], 30⟩

theorem line1615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8010053074 9663676416 :=
  path (face J) hinv route1615 (by decide +kernel)

/-- n = 6953891 (mod 8388608): B = 8010882514 (mod 9663676416), clock 30, endpoint 321159350 + 387420489 z. -/
def route1616 : Chain :=
  ⟨⟨8010882514, 9663676416⟩, 30, [], 30⟩

theorem line1616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8010882514 9663676416 :=
  path (face J) hinv route1616 (by decide +kernel)

/-- n = 6954197 (mod 8388608): B = 8011235026 (mod 9663676416), clock 30, endpoint 107057828 + 129140163 z. -/
def route1617 : Chain :=
  ⟨⟨8011235026, 9663676416⟩, 30, [], 30⟩

theorem line1617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8011235026 9663676416 :=
  path (face J) hinv route1617 (by decide +kernel)

/-- n = 6954859 (mod 8388608): B = 8011997650 (mod 9663676416), clock 30, endpoint 35689340 + 43046721 z. -/
def route1618 : Chain :=
  ⟨⟨8011997650, 9663676416⟩, 30, [], 30⟩

theorem line1618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8011997650 9663676416 :=
  path (face J) hinv route1618 (by decide +kernel)

/-- n = 6954910 (mod 8388608): B = 8012056402 (mod 9663676416), clock 30, endpoint 321206411 + 387420489 z. -/
def route1619 : Chain :=
  ⟨⟨8012056402, 9663676416⟩, 30, [], 30⟩

theorem line1619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8012056402 9663676416 :=
  path (face J) hinv route1619 (by decide +kernel)

/-- n = 6954981 (mod 8388608): B = 8012138194 (mod 9663676416), clock 30, endpoint 107069897 + 129140163 z. -/
def route1620 : Chain :=
  ⟨⟨8012138194, 9663676416⟩, 30, [], 30⟩

theorem line1620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8012138194 9663676416 :=
  path (face J) hinv route1620 (by decide +kernel)

/-- n = 6955064 (mod 8388608): B = 8012233810 (mod 9663676416), clock 30, endpoint 963640568 + 1162261467 z. -/
def route1621 : Chain :=
  ⟨⟨8012233810, 9663676416⟩, 30, [], 30⟩

theorem line1621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8012233810 9663676416 :=
  path (face J) hinv route1621 (by decide +kernel)

/-- n = 6955298 (mod 8388608): B = 8012503378 (mod 9663676416), clock 30, endpoint 321224330 + 387420489 z. -/
def route1622 : Chain :=
  ⟨⟨8012503378, 9663676416⟩, 30, [], 30⟩

theorem line1622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8012503378 9663676416 :=
  path (face J) hinv route1622 (by decide +kernel)

/-- n = 6955359 (mod 8388608): B = 8012573650 (mod 9663676416), clock 30, endpoint 2891044325 + 3486784401 z. -/
def route1623 : Chain :=
  ⟨⟨8012573650, 9663676416⟩, 30, [], 30⟩

theorem line1623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8012573650 9663676416 :=
  path (face J) hinv route1623 (by decide +kernel)

/-- n = 6955406 (mod 8388608): B = 8012627794 (mod 9663676416), clock 30, endpoint 963687953 + 1162261467 z. -/
def route1624 : Chain :=
  ⟨⟨8012627794, 9663676416⟩, 30, [], 30⟩

theorem line1624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8012627794 9663676416 :=
  path (face J) hinv route1624 (by decide +kernel)

/-- n = 6955758 (mod 8388608): B = 8013033298 (mod 9663676416), clock 30, endpoint 963736724 + 1162261467 z. -/
def route1625 : Chain :=
  ⟨⟨8013033298, 9663676416⟩, 30, [], 30⟩

theorem line1625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8013033298 9663676416 :=
  path (face J) hinv route1625 (by decide +kernel)

/-- n = 6955986 (mod 8388608): B = 8013295954 (mod 9663676416), clock 30, endpoint 963768314 + 1162261467 z. -/
def route1626 : Chain :=
  ⟨⟨8013295954, 9663676416⟩, 30, [], 30⟩

theorem line1626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8013295954 9663676416 :=
  path (face J) hinv route1626 (by decide +kernel)

/-- n = 6956118 (mod 8388608): B = 8013448018 (mod 9663676416), clock 30, endpoint 963786602 + 1162261467 z. -/
def route1627 : Chain :=
  ⟨⟨8013448018, 9663676416⟩, 30, [], 30⟩

theorem line1627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8013448018 9663676416 :=
  path (face J) hinv route1627 (by decide +kernel)

/-- n = 6956232 (mod 8388608): B = 8013579346 (mod 9663676416), clock 30, endpoint 963802397 + 1162261467 z. -/
def route1628 : Chain :=
  ⟨⟨8013579346, 9663676416⟩, 30, [], 30⟩

theorem line1628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8013579346 9663676416 :=
  path (face J) hinv route1628 (by decide +kernel)

/-- n = 6956248 (mod 8388608): B = 8013597778 (mod 9663676416), clock 30, endpoint 321268205 + 387420489 z. -/
def route1629 : Chain :=
  ⟨⟨8013597778, 9663676416⟩, 30, [], 30⟩

theorem line1629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8013597778 9663676416 :=
  path (face J) hinv route1629 (by decide +kernel)

/-- n = 6956286 (mod 8388608): B = 8013641554 (mod 9663676416), clock 30, endpoint 321269960 + 387420489 z. -/
def route1630 : Chain :=
  ⟨⟨8013641554, 9663676416⟩, 30, [], 30⟩

theorem line1630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8013641554 9663676416 :=
  path (face J) hinv route1630 (by decide +kernel)

/-- n = 6956503 (mod 8388608): B = 8013891538 (mod 9663676416), clock 30, endpoint 963839945 + 1162261467 z. -/
def route1631 : Chain :=
  ⟨⟨8013891538, 9663676416⟩, 30, [], 30⟩

theorem line1631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8013891538 9663676416 :=
  path (face J) hinv route1631 (by decide +kernel)

/-- n = 6956670 (mod 8388608): B = 8014083922 (mod 9663676416), clock 30, endpoint 963863084 + 1162261467 z. -/
def route1632 : Chain :=
  ⟨⟨8014083922, 9663676416⟩, 30, [], 30⟩

theorem line1632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8014083922 9663676416 :=
  path (face J) hinv route1632 (by decide +kernel)

/-- n = 6956810 (mod 8388608): B = 8014245202 (mod 9663676416), clock 30, endpoint 321294161 + 387420489 z. -/
def route1633 : Chain :=
  ⟨⟨8014245202, 9663676416⟩, 30, [], 30⟩

theorem line1633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8014245202 9663676416 :=
  path (face J) hinv route1633 (by decide +kernel)

/-- n = 6957139 (mod 8388608): B = 8014624210 (mod 9663676416), clock 30, endpoint 35701040 + 43046721 z. -/
def route1634 : Chain :=
  ⟨⟨8014624210, 9663676416⟩, 30, [], 30⟩

theorem line1634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8014624210 9663676416 :=
  path (face J) hinv route1634 (by decide +kernel)

/-- n = 6957187 (mod 8388608): B = 8014679506 (mod 9663676416), clock 30, endpoint 963934715 + 1162261467 z. -/
def route1635 : Chain :=
  ⟨⟨8014679506, 9663676416⟩, 30, [], 30⟩

theorem line1635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8014679506 9663676416 :=
  path (face J) hinv route1635 (by decide +kernel)

/-- n = 6957415 (mod 8388608): B = 8014942162 (mod 9663676416), clock 30, endpoint 963966305 + 1162261467 z. -/
def route1636 : Chain :=
  ⟨⟨8014942162, 9663676416⟩, 30, [], 30⟩

theorem line1636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8014942162 9663676416 :=
  path (face J) hinv route1636 (by decide +kernel)

/-- n = 6957883 (mod 8388608): B = 8015481298 (mod 9663676416), clock 30, endpoint 11901620 + 14348907 z. -/
def route1637 : Chain :=
  ⟨⟨8015481298, 9663676416⟩, 30, [], 30⟩

theorem line1637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8015481298 9663676416 :=
  path (face J) hinv route1637 (by decide +kernel)

/-- n = 6957950 (mod 8388608): B = 8015558482 (mod 9663676416), clock 30, endpoint 321346811 + 387420489 z. -/
def route1638 : Chain :=
  ⟨⟨8015558482, 9663676416⟩, 30, [], 30⟩

theorem line1638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8015558482 9663676416 :=
  path (face J) hinv route1638 (by decide +kernel)

/-- n = 6958213 (mod 8388608): B = 8015861458 (mod 9663676416), clock 30, endpoint 964076870 + 1162261467 z. -/
def route1639 : Chain :=
  ⟨⟨8015861458, 9663676416⟩, 30, [], 30⟩

theorem line1639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8015861458 9663676416 :=
  path (face J) hinv route1639 (by decide +kernel)

/-- n = 6958399 (mod 8388608): B = 8016075730 (mod 9663676416), clock 30, endpoint 321367547 + 387420489 z. -/
def route1640 : Chain :=
  ⟨⟨8016075730, 9663676416⟩, 30, [], 30⟩

theorem line1640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8016075730 9663676416 :=
  path (face J) hinv route1640 (by decide +kernel)

/-- n = 6958707 (mod 8388608): B = 8016430546 (mod 9663676416), clock 30, endpoint 964145315 + 1162261467 z. -/
def route1641 : Chain :=
  ⟨⟨8016430546, 9663676416⟩, 30, [], 30⟩

theorem line1641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8016430546 9663676416 :=
  path (face J) hinv route1641 (by decide +kernel)

/-- n = 6958935 (mod 8388608): B = 8016693202 (mod 9663676416), clock 30, endpoint 964176905 + 1162261467 z. -/
def route1642 : Chain :=
  ⟨⟨8016693202, 9663676416⟩, 30, [], 30⟩

theorem line1642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8016693202 9663676416 :=
  path (face J) hinv route1642 (by decide +kernel)

/-- n = 6959174 (mod 8388608): B = 8016968530 (mod 9663676416), clock 30, endpoint 321403340 + 387420489 z. -/
def route1643 : Chain :=
  ⟨⟨8016968530, 9663676416⟩, 30, [], 30⟩

theorem line1643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8016968530 9663676416 :=
  path (face J) hinv route1643 (by decide +kernel)

/-- n = 6959351 (mod 8388608): B = 8017172434 (mod 9663676416), clock 30, endpoint 107137172 + 129140163 z. -/
def route1644 : Chain :=
  ⟨⟨8017172434, 9663676416⟩, 30, [], 30⟩

theorem line1644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8017172434 9663676416 :=
  path (face J) hinv route1644 (by decide +kernel)

/-- n = 6959572 (mod 8388608): B = 8017427026 (mod 9663676416), clock 30, endpoint 107140574 + 129140163 z. -/
def route1645 : Chain :=
  ⟨⟨8017427026, 9663676416⟩, 30, [], 30⟩

theorem line1645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8017427026 9663676416 :=
  path (face J) hinv route1645 (by decide +kernel)

/-- n = 6959746 (mod 8388608): B = 8017627474 (mod 9663676416), clock 30, endpoint 964289270 + 1162261467 z. -/
def route1646 : Chain :=
  ⟨⟨8017627474, 9663676416⟩, 30, [], 30⟩

theorem line1646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8017627474 9663676416 :=
  path (face J) hinv route1646 (by decide +kernel)

/-- n = 6959958 (mod 8388608): B = 8017871698 (mod 9663676416), clock 30, endpoint 964318643 + 1162261467 z. -/
def route1647 : Chain :=
  ⟨⟨8017871698, 9663676416⟩, 30, [], 30⟩

theorem line1647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8017871698 9663676416 :=
  path (face J) hinv route1647 (by decide +kernel)

/-- n = 6960126 (mod 8388608): B = 8018065234 (mod 9663676416), clock 30, endpoint 964341920 + 1162261467 z. -/
def route1648 : Chain :=
  ⟨⟨8018065234, 9663676416⟩, 30, [], 30⟩

theorem line1648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8018065234 9663676416 :=
  path (face J) hinv route1648 (by decide +kernel)

/-- n = 6960786 (mod 8388608): B = 8018825554 (mod 9663676416), clock 30, endpoint 2893300094 + 3486784401 z. -/
def route1649 : Chain :=
  ⟨⟨8018825554, 9663676416⟩, 30, [], 30⟩

theorem line1649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8018825554 9663676416 :=
  path (face J) hinv route1649 (by decide +kernel)

/-- n = 6962534 (mod 8388608): B = 8020839250 (mod 9663676416), clock 30, endpoint 2894026664 + 3486784401 z. -/
def route1650 : Chain :=
  ⟨⟨8020839250, 9663676416⟩, 30, [], 30⟩

theorem line1650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8020839250 9663676416 :=
  path (face J) hinv route1650 (by decide +kernel)

/-- n = 6963423 (mod 8388608): B = 8021863378 (mod 9663676416), clock 30, endpoint 321599576 + 387420489 z. -/
def route1651 : Chain :=
  ⟨⟨8021863378, 9663676416⟩, 30, [], 30⟩

theorem line1651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8021863378 9663676416 :=
  path (face J) hinv route1651 (by decide +kernel)

/-- n = 6963871 (mod 8388608): B = 8022379474 (mod 9663676416), clock 30, endpoint 321620267 + 387420489 z. -/
def route1652 : Chain :=
  ⟨⟨8022379474, 9663676416⟩, 30, [], 30⟩

theorem line1652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8022379474 9663676416 :=
  path (face J) hinv route1652 (by decide +kernel)

/-- n = 6964327 (mod 8388608): B = 8022904786 (mod 9663676416), clock 30, endpoint 321641327 + 387420489 z. -/
def route1653 : Chain :=
  ⟨⟨8022904786, 9663676416⟩, 30, [], 30⟩

theorem line1653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8022904786 9663676416 :=
  path (face J) hinv route1653 (by decide +kernel)

/-- n = 6964339 (mod 8388608): B = 8022918610 (mod 9663676416), clock 30, endpoint 964925642 + 1162261467 z. -/
def route1654 : Chain :=
  ⟨⟨8022918610, 9663676416⟩, 30, [], 30⟩

theorem line1654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8022918610 9663676416 :=
  path (face J) hinv route1654 (by decide +kernel)

/-- n = 6964590 (mod 8388608): B = 8023207762 (mod 9663676416), clock 30, endpoint 964960418 + 1162261467 z. -/
def route1655 : Chain :=
  ⟨⟨8023207762, 9663676416⟩, 30, [], 30⟩

theorem line1655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8023207762 9663676416 :=
  path (face J) hinv route1655 (by decide +kernel)

/-- n = 6964702 (mod 8388608): B = 8023336786 (mod 9663676416), clock 30, endpoint 107219549 + 129140163 z. -/
def route1656 : Chain :=
  ⟨⟨8023336786, 9663676416⟩, 30, [], 30⟩

theorem line1656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8023336786 9663676416 :=
  path (face J) hinv route1656 (by decide +kernel)

/-- n = 6964775 (mod 8388608): B = 8023420882 (mod 9663676416), clock 30, endpoint 964986050 + 1162261467 z. -/
def route1657 : Chain :=
  ⟨⟨8023420882, 9663676416⟩, 30, [], 30⟩

theorem line1657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8023420882 9663676416 :=
  path (face J) hinv route1657 (by decide +kernel)

/-- n = 6964899 (mod 8388608): B = 8023563730 (mod 9663676416), clock 30, endpoint 107222582 + 129140163 z. -/
def route1658 : Chain :=
  ⟨⟨8023563730, 9663676416⟩, 30, [], 30⟩

theorem line1658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8023563730 9663676416 :=
  path (face J) hinv route1658 (by decide +kernel)

/-- n = 6965011 (mod 8388608): B = 8023692754 (mod 9663676416), clock 30, endpoint 321672917 + 387420489 z. -/
def route1659 : Chain :=
  ⟨⟨8023692754, 9663676416⟩, 30, [], 30⟩

theorem line1659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8023692754 9663676416 :=
  path (face J) hinv route1659 (by decide +kernel)

/-- n = 6965013 (mod 8388608): B = 8023695058 (mod 9663676416), clock 30, endpoint 107224337 + 129140163 z. -/
def route1660 : Chain :=
  ⟨⟨8023695058, 9663676416⟩, 30, [], 30⟩

theorem line1660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8023695058 9663676416 :=
  path (face J) hinv route1660 (by decide +kernel)

/-- n = 6965095 (mod 8388608): B = 8023789522 (mod 9663676416), clock 30, endpoint 321676796 + 387420489 z. -/
def route1661 : Chain :=
  ⟨⟨8023789522, 9663676416⟩, 30, [], 30⟩

theorem line1661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8023789522 9663676416 :=
  path (face J) hinv route1661 (by decide +kernel)

/-- n = 6965202 (mod 8388608): B = 8023912786 (mod 9663676416), clock 30, endpoint 2895135635 + 3486784401 z. -/
def route1662 : Chain :=
  ⟨⟨8023912786, 9663676416⟩, 30, [], 30⟩

theorem line1662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8023912786 9663676416 :=
  path (face J) hinv route1662 (by decide +kernel)

/-- n = 6965355 (mod 8388608): B = 8024089042 (mod 9663676416), clock 30, endpoint 107229602 + 129140163 z. -/
def route1663 : Chain :=
  ⟨⟨8024089042, 9663676416⟩, 30, [], 30⟩

theorem line1663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8024089042 9663676416 :=
  path (face J) hinv route1663 (by decide +kernel)

/-- n = 6965502 (mod 8388608): B = 8024258386 (mod 9663676416), clock 30, endpoint 965086778 + 1162261467 z. -/
def route1664 : Chain :=
  ⟨⟨8024258386, 9663676416⟩, 30, [], 30⟩

theorem line1664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8024258386 9663676416 :=
  path (face J) hinv route1664 (by decide +kernel)

/-- n = 6965523 (mod 8388608): B = 8024282578 (mod 9663676416), clock 30, endpoint 11914688 + 14348907 z. -/
def route1665 : Chain :=
  ⟨⟨8024282578, 9663676416⟩, 30, [], 30⟩

theorem line1665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8024282578 9663676416 :=
  path (face J) hinv route1665 (by decide +kernel)

/-- n = 6965779 (mod 8388608): B = 8024577490 (mod 9663676416), clock 30, endpoint 321708386 + 387420489 z. -/
def route1666 : Chain :=
  ⟨⟨8024577490, 9663676416⟩, 30, [], 30⟩

theorem line1666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8024577490 9663676416 :=
  path (face J) hinv route1666 (by decide +kernel)

/-- n = 6965806 (mod 8388608): B = 8024608594 (mod 9663676416), clock 30, endpoint 965128898 + 1162261467 z. -/
def route1667 : Chain :=
  ⟨⟨8024608594, 9663676416⟩, 30, [], 30⟩

theorem line1667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8024608594 9663676416 :=
  path (face J) hinv route1667 (by decide +kernel)

/-- n = 6966039 (mod 8388608): B = 8024877010 (mod 9663676416), clock 30, endpoint 107240132 + 129140163 z. -/
def route1668 : Chain :=
  ⟨⟨8024877010, 9663676416⟩, 30, [], 30⟩

theorem line1668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8024877010 9663676416 :=
  path (face J) hinv route1668 (by decide +kernel)

/-- n = 6966522 (mod 8388608): B = 8025433426 (mod 9663676416), clock 30, endpoint 2895684302 + 3486784401 z. -/
def route1669 : Chain :=
  ⟨⟨8025433426, 9663676416⟩, 30, [], 30⟩

theorem line1669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8025433426 9663676416 :=
  path (face J) hinv route1669 (by decide +kernel)

/-- n = 6966615 (mod 8388608): B = 8025540562 (mod 9663676416), clock 30, endpoint 321746996 + 387420489 z. -/
def route1670 : Chain :=
  ⟨⟨8025540562, 9663676416⟩, 30, [], 30⟩

theorem line1670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8025540562 9663676416 :=
  path (face J) hinv route1670 (by decide +kernel)

/-- n = 6966904 (mod 8388608): B = 8025873490 (mod 9663676416), clock 30, endpoint 321760343 + 387420489 z. -/
def route1671 : Chain :=
  ⟨⟨8025873490, 9663676416⟩, 30, [], 30⟩

theorem line1671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8025873490 9663676416 :=
  path (face J) hinv route1671 (by decide +kernel)

/-- n = 6967659 (mod 8388608): B = 8026743250 (mod 9663676416), clock 30, endpoint 107265071 + 129140163 z. -/
def route1672 : Chain :=
  ⟨⟨8026743250, 9663676416⟩, 30, [], 30⟩

theorem line1672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8026743250 9663676416 :=
  path (face J) hinv route1672 (by decide +kernel)

/-- n = 6967781 (mod 8388608): B = 8026883794 (mod 9663676416), clock 30, endpoint 2896207616 + 3486784401 z. -/
def route1673 : Chain :=
  ⟨⟨8026883794, 9663676416⟩, 30, [], 30⟩

theorem line1673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8026883794 9663676416 :=
  path (face J) hinv route1673 (by decide +kernel)

/-- n = 6967821 (mod 8388608): B = 8026929874 (mod 9663676416), clock 30, endpoint 321802694 + 387420489 z. -/
def route1674 : Chain :=
  ⟨⟨8026929874, 9663676416⟩, 30, [], 30⟩

theorem line1674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8026929874 9663676416 :=
  path (face J) hinv route1674 (by decide +kernel)

/-- n = 6967835 (mod 8388608): B = 8026946002 (mod 9663676416), clock 30, endpoint 965410022 + 1162261467 z. -/
def route1675 : Chain :=
  ⟨⟨8026946002, 9663676416⟩, 30, [], 30⟩

theorem line1675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8026946002 9663676416 :=
  path (face J) hinv route1675 (by decide +kernel)

/-- n = 6967854 (mod 8388608): B = 8026967890 (mod 9663676416), clock 30, endpoint 321804218 + 387420489 z. -/
def route1676 : Chain :=
  ⟨⟨8026967890, 9663676416⟩, 30, [], 30⟩

theorem line1676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8026967890 9663676416 :=
  path (face J) hinv route1676 (by decide +kernel)

/-- n = 6968229 (mod 8388608): B = 8027399890 (mod 9663676416), clock 30, endpoint 107273846 + 129140163 z. -/
def route1677 : Chain :=
  ⟨⟨8027399890, 9663676416⟩, 30, [], 30⟩

theorem line1677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8027399890 9663676416 :=
  path (face J) hinv route1677 (by decide +kernel)

/-- n = 6968327 (mod 8388608): B = 8027512786 (mod 9663676416), clock 30, endpoint 965478188 + 1162261467 z. -/
def route1678 : Chain :=
  ⟨⟨8027512786, 9663676416⟩, 30, [], 30⟩

theorem line1678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8027512786 9663676416 :=
  path (face J) hinv route1678 (by decide +kernel)

/-- n = 6968675 (mod 8388608): B = 8027913682 (mod 9663676416), clock 30, endpoint 107280713 + 129140163 z. -/
def route1679 : Chain :=
  ⟨⟨8027913682, 9663676416⟩, 30, [], 30⟩

theorem line1679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8027913682 9663676416 :=
  path (face J) hinv route1679 (by decide +kernel)

/-- n = 6969139 (mod 8388608): B = 8028448210 (mod 9663676416), clock 30, endpoint 2896772078 + 3486784401 z. -/
def route1680 : Chain :=
  ⟨⟨8028448210, 9663676416⟩, 30, [], 30⟩

theorem line1680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8028448210 9663676416 :=
  path (face J) hinv route1680 (by decide +kernel)

/-- n = 6970704 (mod 8388608): B = 8030251090 (mod 9663676416), clock 30, endpoint 321935843 + 387420489 z. -/
def route1681 : Chain :=
  ⟨⟨8030251090, 9663676416⟩, 30, [], 30⟩

theorem line1681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8030251090 9663676416 :=
  path (face J) hinv route1681 (by decide +kernel)

/-- n = 6970872 (mod 8388608): B = 8030444626 (mod 9663676416), clock 30, endpoint 2897492411 + 3486784401 z. -/
def route1682 : Chain :=
  ⟨⟨8030444626, 9663676416⟩, 30, [], 30⟩

theorem line1682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8030444626 9663676416 :=
  path (face J) hinv route1682 (by decide +kernel)

/-- n = 6971010 (mod 8388608): B = 8030603602 (mod 9663676416), clock 30, endpoint 965849924 + 1162261467 z. -/
def route1683 : Chain :=
  ⟨⟨8030603602, 9663676416⟩, 30, [], 30⟩

theorem line1683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8030603602 9663676416 :=
  path (face J) hinv route1683 (by decide +kernel)

/-- n = 6971055 (mod 8388608): B = 8030655442 (mod 9663676416), clock 30, endpoint 107317352 + 129140163 z. -/
def route1684 : Chain :=
  ⟨⟨8030655442, 9663676416⟩, 30, [], 30⟩

theorem line1684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8030655442 9663676416 :=
  path (face J) hinv route1684 (by decide +kernel)

/-- n = 6971108 (mod 8388608): B = 8030716498 (mod 9663676416), clock 30, endpoint 965863502 + 1162261467 z. -/
def route1685 : Chain :=
  ⟨⟨8030716498, 9663676416⟩, 30, [], 30⟩

theorem line1685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8030716498 9663676416 :=
  path (face J) hinv route1685 (by decide +kernel)

/-- n = 6971497 (mod 8388608): B = 8031164626 (mod 9663676416), clock 30, endpoint 107324156 + 129140163 z. -/
def route1686 : Chain :=
  ⟨⟨8031164626, 9663676416⟩, 30, [], 30⟩

theorem line1686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8031164626 9663676416 :=
  path (face J) hinv route1686 (by decide +kernel)

/-- n = 6971662 (mod 8388608): B = 8031354706 (mod 9663676416), clock 30, endpoint 321980087 + 387420489 z. -/
def route1687 : Chain :=
  ⟨⟨8031354706, 9663676416⟩, 30, [], 30⟩

theorem line1687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8031354706 9663676416 :=
  path (face J) hinv route1687 (by decide +kernel)

/-- n = 6972040 (mod 8388608): B = 8031790162 (mod 9663676416), clock 30, endpoint 2897977898 + 3486784401 z. -/
def route1688 : Chain :=
  ⟨⟨8031790162, 9663676416⟩, 30, [], 30⟩

theorem line1688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8031790162 9663676416 :=
  path (face J) hinv route1688 (by decide +kernel)

/-- n = 6972046 (mod 8388608): B = 8031797074 (mod 9663676416), clock 30, endpoint 965993465 + 1162261467 z. -/
def route1689 : Chain :=
  ⟨⟨8031797074, 9663676416⟩, 30, [], 30⟩

theorem line1689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8031797074 9663676416 :=
  path (face J) hinv route1689 (by decide +kernel)

/-- n = 6972118 (mod 8388608): B = 8031880018 (mod 9663676416), clock 30, endpoint 322001147 + 387420489 z. -/
def route1690 : Chain :=
  ⟨⟨8031880018, 9663676416⟩, 30, [], 30⟩

theorem line1690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8031880018 9663676416 :=
  path (face J) hinv route1690 (by decide +kernel)

/-- n = 6972520 (mod 8388608): B = 8032343122 (mod 9663676416), clock 30, endpoint 966059138 + 1162261467 z. -/
def route1691 : Chain :=
  ⟨⟨8032343122, 9663676416⟩, 30, [], 30⟩

theorem line1691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8032343122 9663676416 :=
  path (face J) hinv route1691 (by decide +kernel)

/-- n = 6972654 (mod 8388608): B = 8032497490 (mod 9663676416), clock 30, endpoint 966077705 + 1162261467 z. -/
def route1692 : Chain :=
  ⟨⟨8032497490, 9663676416⟩, 30, [], 30⟩

theorem line1692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8032497490 9663676416 :=
  path (face J) hinv route1692 (by decide +kernel)

/-- n = 6972688 (mod 8388608): B = 8032536658 (mod 9663676416), clock 30, endpoint 322027472 + 387420489 z. -/
def route1693 : Chain :=
  ⟨⟨8032536658, 9663676416⟩, 30, [], 30⟩

theorem line1693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8032536658 9663676416 :=
  path (face J) hinv route1693 (by decide +kernel)

/-- n = 6972901 (mod 8388608): B = 8032782034 (mod 9663676416), clock 30, endpoint 2898335783 + 3486784401 z. -/
def route1694 : Chain :=
  ⟨⟨8032782034, 9663676416⟩, 30, [], 30⟩

theorem line1694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8032782034 9663676416 :=
  path (face J) hinv route1694 (by decide +kernel)

/-- n = 6973030 (mod 8388608): B = 8032930642 (mod 9663676416), clock 30, endpoint 322043267 + 387420489 z. -/
def route1695 : Chain :=
  ⟨⟨8032930642, 9663676416⟩, 30, [], 30⟩

theorem line1695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8032930642 9663676416 :=
  path (face J) hinv route1695 (by decide +kernel)

/-- n = 6973247 (mod 8388608): B = 8033180626 (mod 9663676416), clock 30, endpoint 966159866 + 1162261467 z. -/
def route1696 : Chain :=
  ⟨⟨8033180626, 9663676416⟩, 30, [], 30⟩

theorem line1696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8033180626 9663676416 :=
  path (face J) hinv route1696 (by decide +kernel)

/-- n = 6973305 (mod 8388608): B = 8033247442 (mod 9663676416), clock 30, endpoint 107351993 + 129140163 z. -/
def route1697 : Chain :=
  ⟨⟨8033247442, 9663676416⟩, 30, [], 30⟩

theorem line1697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8033247442 9663676416 :=
  path (face J) hinv route1697 (by decide +kernel)

/-- n = 6973703 (mod 8388608): B = 8033705938 (mod 9663676416), clock 30, endpoint 966223046 + 1162261467 z. -/
def route1698 : Chain :=
  ⟨⟨8033705938, 9663676416⟩, 30, [], 30⟩

theorem line1698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8033705938 9663676416 :=
  path (face J) hinv route1698 (by decide +kernel)

/-- n = 6974022 (mod 8388608): B = 8034073426 (mod 9663676416), clock 30, endpoint 966267245 + 1162261467 z. -/
def route1699 : Chain :=
  ⟨⟨8034073426, 9663676416⟩, 30, [], 30⟩

theorem line1699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8034073426 9663676416 :=
  path (face J) hinv route1699 (by decide +kernel)

/-- n = 6974676 (mod 8388608): B = 8034826834 (mod 9663676416), clock 30, endpoint 966357857 + 1162261467 z. -/
def route1700 : Chain :=
  ⟨⟨8034826834, 9663676416⟩, 30, [], 30⟩

theorem line1700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8034826834 9663676416 :=
  path (face J) hinv route1700 (by decide +kernel)

/-- n = 6974800 (mod 8388608): B = 8034969682 (mod 9663676416), clock 30, endpoint 966375038 + 1162261467 z. -/
def route1701 : Chain :=
  ⟨⟨8034969682, 9663676416⟩, 30, [], 30⟩

theorem line1701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8034969682 9663676416 :=
  path (face J) hinv route1701 (by decide +kernel)

/-- n = 6974919 (mod 8388608): B = 8035106770 (mod 9663676416), clock 30, endpoint 966391526 + 1162261467 z. -/
def route1702 : Chain :=
  ⟨⟨8035106770, 9663676416⟩, 30, [], 30⟩

theorem line1702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8035106770 9663676416 :=
  path (face J) hinv route1702 (by decide +kernel)

/-- n = 6976282 (mod 8388608): B = 8036676946 (mod 9663676416), clock 30, endpoint 2899741115 + 3486784401 z. -/
def route1703 : Chain :=
  ⟨⟨8036676946, 9663676416⟩, 30, [], 30⟩

theorem line1703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8036676946 9663676416 :=
  path (face J) hinv route1703 (by decide +kernel)

/-- n = 6976322 (mod 8388608): B = 8036723026 (mod 9663676416), clock 30, endpoint 966585914 + 1162261467 z. -/
def route1704 : Chain :=
  ⟨⟨8036723026, 9663676416⟩, 30, [], 30⟩

theorem line1704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8036723026 9663676416 :=
  path (face J) hinv route1704 (by decide +kernel)

/-- n = 6976414 (mod 8388608): B = 8036829010 (mod 9663676416), clock 30, endpoint 966598661 + 1162261467 z. -/
def route1705 : Chain :=
  ⟨⟨8036829010, 9663676416⟩, 30, [], 30⟩

theorem line1705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8036829010 9663676416 :=
  path (face J) hinv route1705 (by decide +kernel)

/-- n = 6976550 (mod 8388608): B = 8036985682 (mod 9663676416), clock 30, endpoint 966617504 + 1162261467 z. -/
def route1706 : Chain :=
  ⟨⟨8036985682, 9663676416⟩, 30, [], 30⟩

theorem line1706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8036985682 9663676416 :=
  path (face J) hinv route1706 (by decide +kernel)

/-- n = 6976606 (mod 8388608): B = 8037050194 (mod 9663676416), clock 30, endpoint 966625265 + 1162261467 z. -/
def route1707 : Chain :=
  ⟨⟨8037050194, 9663676416⟩, 30, [], 30⟩

theorem line1707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8037050194 9663676416 :=
  path (face J) hinv route1707 (by decide +kernel)

/-- n = 6977240 (mod 8388608): B = 8037780562 (mod 9663676416), clock 30, endpoint 966713105 + 1162261467 z. -/
def route1708 : Chain :=
  ⟨⟨8037780562, 9663676416⟩, 30, [], 30⟩

theorem line1708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8037780562 9663676416 :=
  path (face J) hinv route1708 (by decide +kernel)

/-- n = 6978140 (mod 8388608): B = 8038817362 (mod 9663676416), clock 30, endpoint 107426423 + 129140163 z. -/
def route1709 : Chain :=
  ⟨⟨8038817362, 9663676416⟩, 30, [], 30⟩

theorem line1709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8038817362 9663676416 :=
  path (face J) hinv route1709 (by decide +kernel)

/-- n = 6979312 (mod 8388608): B = 8040167506 (mod 9663676416), clock 30, endpoint 967000187 + 1162261467 z. -/
def route1710 : Chain :=
  ⟨⟨8040167506, 9663676416⟩, 30, [], 30⟩

theorem line1710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8040167506 9663676416 :=
  path (face J) hinv route1710 (by decide +kernel)

/-- n = 6979537 (mod 8388608): B = 8040426706 (mod 9663676416), clock 30, endpoint 967031360 + 1162261467 z. -/
def route1711 : Chain :=
  ⟨⟨8040426706, 9663676416⟩, 30, [], 30⟩

theorem line1711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8040426706 9663676416 :=
  path (face J) hinv route1711 (by decide +kernel)

/-- n = 6979651 (mod 8388608): B = 8040558034 (mod 9663676416), clock 30, endpoint 967047155 + 1162261467 z. -/
def route1712 : Chain :=
  ⟨⟨8040558034, 9663676416⟩, 30, [], 30⟩

theorem line1712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8040558034 9663676416 :=
  path (face J) hinv route1712 (by decide +kernel)

/-- n = 6979749 (mod 8388608): B = 8040670930 (mod 9663676416), clock 30, endpoint 322353578 + 387420489 z. -/
def route1713 : Chain :=
  ⟨⟨8040670930, 9663676416⟩, 30, [], 30⟩

theorem line1713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8040670930 9663676416 :=
  path (face J) hinv route1713 (by decide +kernel)

/-- n = 6979817 (mod 8388608): B = 8040749266 (mod 9663676416), clock 30, endpoint 322356719 + 387420489 z. -/
def route1714 : Chain :=
  ⟨⟨8040749266, 9663676416⟩, 30, [], 30⟩

theorem line1714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8040749266 9663676416 :=
  path (face J) hinv route1714 (by decide +kernel)

/-- n = 6979931 (mod 8388608): B = 8040880594 (mod 9663676416), clock 30, endpoint 322361984 + 387420489 z. -/
def route1715 : Chain :=
  ⟨⟨8040880594, 9663676416⟩, 30, [], 30⟩

theorem line1715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8040880594 9663676416 :=
  path (face J) hinv route1715 (by decide +kernel)

/-- n = 6980199 (mod 8388608): B = 8041189330 (mod 9663676416), clock 30, endpoint 967123082 + 1162261467 z. -/
def route1716 : Chain :=
  ⟨⟨8041189330, 9663676416⟩, 30, [], 30⟩

theorem line1716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8041189330 9663676416 :=
  path (face J) hinv route1716 (by decide +kernel)

/-- n = 6980308 (mod 8388608): B = 8041314898 (mod 9663676416), clock 30, endpoint 967138184 + 1162261467 z. -/
def route1717 : Chain :=
  ⟨⟨8041314898, 9663676416⟩, 30, [], 30⟩

theorem line1717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8041314898 9663676416 :=
  path (face J) hinv route1717 (by decide +kernel)

/-- n = 6980395 (mod 8388608): B = 8041415122 (mod 9663676416), clock 30, endpoint 322383413 + 387420489 z. -/
def route1718 : Chain :=
  ⟨⟨8041415122, 9663676416⟩, 30, [], 30⟩

theorem line1718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8041415122 9663676416 :=
  path (face J) hinv route1718 (by decide +kernel)

/-- n = 6980498 (mod 8388608): B = 8041533778 (mod 9663676416), clock 30, endpoint 967164509 + 1162261467 z. -/
def route1719 : Chain :=
  ⟨⟨8041533778, 9663676416⟩, 30, [], 30⟩

theorem line1719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8041533778 9663676416 :=
  path (face J) hinv route1719 (by decide +kernel)

/-- n = 6980805 (mod 8388608): B = 8041887442 (mod 9663676416), clock 30, endpoint 322402349 + 387420489 z. -/
def route1720 : Chain :=
  ⟨⟨8041887442, 9663676416⟩, 30, [], 30⟩

theorem line1720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8041887442 9663676416 :=
  path (face J) hinv route1720 (by decide +kernel)

/-- n = 6980906 (mod 8388608): B = 8042003794 (mod 9663676416), clock 30, endpoint 967221038 + 1162261467 z. -/
def route1721 : Chain :=
  ⟨⟨8042003794, 9663676416⟩, 30, [], 30⟩

theorem line1721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8042003794 9663676416 :=
  path (face J) hinv route1721 (by decide +kernel)

/-- n = 6981071 (mod 8388608): B = 8042193874 (mod 9663676416), clock 30, endpoint 322414634 + 387420489 z. -/
def route1722 : Chain :=
  ⟨⟨8042193874, 9663676416⟩, 30, [], 30⟩

theorem line1722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8042193874 9663676416 :=
  path (face J) hinv route1722 (by decide +kernel)

/-- n = 6981166 (mod 8388608): B = 8042303314 (mod 9663676416), clock 30, endpoint 967257065 + 1162261467 z. -/
def route1723 : Chain :=
  ⟨⟨8042303314, 9663676416⟩, 30, [], 30⟩

theorem line1723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8042303314 9663676416 :=
  path (face J) hinv route1723 (by decide +kernel)

/-- n = 6981291 (mod 8388608): B = 8042447314 (mod 9663676416), clock 30, endpoint 967274381 + 1162261467 z. -/
def route1724 : Chain :=
  ⟨⟨8042447314, 9663676416⟩, 30, [], 30⟩

theorem line1724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8042447314 9663676416 :=
  path (face J) hinv route1724 (by decide +kernel)

/-- n = 6981383 (mod 8388608): B = 8042553298 (mod 9663676416), clock 30, endpoint 322429043 + 387420489 z. -/
def route1725 : Chain :=
  ⟨⟨8042553298, 9663676416⟩, 30, [], 30⟩

theorem line1725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8042553298 9663676416 :=
  path (face J) hinv route1725 (by decide +kernel)

/-- n = 6981460 (mod 8388608): B = 8042642002 (mod 9663676416), clock 30, endpoint 967297796 + 1162261467 z. -/
def route1726 : Chain :=
  ⟨⟨8042642002, 9663676416⟩, 30, [], 30⟩

theorem line1726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8042642002 9663676416 :=
  path (face J) hinv route1726 (by decide +kernel)

/-- n = 6981486 (mod 8388608): B = 8042671954 (mod 9663676416), clock 30, endpoint 967301399 + 1162261467 z. -/
def route1727 : Chain :=
  ⟨⟨8042671954, 9663676416⟩, 30, [], 30⟩

theorem line1727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8042671954 9663676416 :=
  path (face J) hinv route1727 (by decide +kernel)

/-- n = 6981527 (mod 8388608): B = 8042719186 (mod 9663676416), clock 30, endpoint 322435694 + 387420489 z. -/
def route1728 : Chain :=
  ⟨⟨8042719186, 9663676416⟩, 30, [], 30⟩

theorem line1728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8042719186 9663676416 :=
  path (face J) hinv route1728 (by decide +kernel)

/-- n = 6981871 (mod 8388608): B = 8043115474 (mod 9663676416), clock 30, endpoint 107483861 + 129140163 z. -/
def route1729 : Chain :=
  ⟨⟨8043115474, 9663676416⟩, 30, [], 30⟩

theorem line1729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8043115474 9663676416 :=
  path (face J) hinv route1729 (by decide +kernel)

/-- n = 6982067 (mod 8388608): B = 8043341266 (mod 9663676416), clock 30, endpoint 322460633 + 387420489 z. -/
def route1730 : Chain :=
  ⟨⟨8043341266, 9663676416⟩, 30, [], 30⟩

theorem line1730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8043341266 9663676416 :=
  path (face J) hinv route1730 (by decide +kernel)

/-- n = 6982427 (mod 8388608): B = 8043755986 (mod 9663676416), clock 30, endpoint 107492420 + 129140163 z. -/
def route1731 : Chain :=
  ⟨⟨8043755986, 9663676416⟩, 30, [], 30⟩

theorem line1731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8043755986 9663676416 :=
  path (face J) hinv route1731 (by decide +kernel)

/-- n = 6983105 (mod 8388608): B = 8044537042 (mod 9663676416), clock 30, endpoint 967525715 + 1162261467 z. -/
def route1732 : Chain :=
  ⟨⟨8044537042, 9663676416⟩, 30, [], 30⟩

theorem line1732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8044537042 9663676416 :=
  path (face J) hinv route1732 (by decide +kernel)

/-- n = 6983698 (mod 8388608): B = 8045220178 (mod 9663676416), clock 30, endpoint 8708470886 + 10460353203 z. -/
def route1733 : Chain :=
  ⟨⟨8045220178, 9663676416⟩, 30, [], 30⟩

theorem line1733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8045220178 9663676416 :=
  path (face J) hinv route1733 (by decide +kernel)

/-- n = 6983831 (mod 8388608): B = 8045373394 (mod 9663676416), clock 30, endpoint 26125910201 + 31381059609 z. -/
def route1734 : Chain :=
  ⟨⟨8045373394, 9663676416⟩, 30, [], 30⟩

theorem line1734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8045373394 9663676416 :=
  path (face J) hinv route1734 (by decide +kernel)

/-- n = 6984159 (mod 8388608): B = 8045751250 (mod 9663676416), clock 30, endpoint 967671749 + 1162261467 z. -/
def route1735 : Chain :=
  ⟨⟨8045751250, 9663676416⟩, 30, [], 30⟩

theorem line1735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8045751250 9663676416 :=
  path (face J) hinv route1735 (by decide +kernel)

/-- n = 6984807 (mod 8388608): B = 8046497746 (mod 9663676416), clock 30, endpoint 967761533 + 1162261467 z. -/
def route1736 : Chain :=
  ⟨⟨8046497746, 9663676416⟩, 30, [], 30⟩

theorem line1736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8046497746 9663676416 :=
  path (face J) hinv route1736 (by decide +kernel)

/-- n = 6984917 (mod 8388608): B = 8046624466 (mod 9663676416), clock 30, endpoint 322592258 + 387420489 z. -/
def route1737 : Chain :=
  ⟨⟨8046624466, 9663676416⟩, 30, [], 30⟩

theorem line1737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8046624466 9663676416 :=
  path (face J) hinv route1737 (by decide +kernel)

/-- n = 6985087 (mod 8388608): B = 8046820306 (mod 9663676416), clock 30, endpoint 107533370 + 129140163 z. -/
def route1738 : Chain :=
  ⟨⟨8046820306, 9663676416⟩, 30, [], 30⟩

theorem line1738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8046820306 9663676416 :=
  path (face J) hinv route1738 (by decide +kernel)

/-- n = 6985429 (mod 8388608): B = 8047214290 (mod 9663676416), clock 30, endpoint 107538635 + 129140163 z. -/
def route1739 : Chain :=
  ⟨⟨8047214290, 9663676416⟩, 30, [], 30⟩

theorem line1739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8047214290 9663676416 :=
  path (face J) hinv route1739 (by decide +kernel)

/-- n = 6985657 (mod 8388608): B = 8047476946 (mod 9663676416), clock 30, endpoint 107542145 + 129140163 z. -/
def route1740 : Chain :=
  ⟨⟨8047476946, 9663676416⟩, 30, [], 30⟩

theorem line1740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8047476946 9663676416 :=
  path (face J) hinv route1740 (by decide +kernel)

/-- n = 6985738 (mod 8388608): B = 8047570258 (mod 9663676416), clock 30, endpoint 322630175 + 387420489 z. -/
def route1741 : Chain :=
  ⟨⟨8047570258, 9663676416⟩, 30, [], 30⟩

theorem line1741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8047570258 9663676416 :=
  path (face J) hinv route1741 (by decide +kernel)

/-- n = 6985975 (mod 8388608): B = 8047843282 (mod 9663676416), clock 30, endpoint 107547041 + 129140163 z. -/
def route1742 : Chain :=
  ⟨⟨8047843282, 9663676416⟩, 30, [], 30⟩

theorem line1742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8047843282 9663676416 :=
  path (face J) hinv route1742 (by decide +kernel)

/-- n = 6986335 (mod 8388608): B = 8048258002 (mod 9663676416), clock 30, endpoint 2903919716 + 3486784401 z. -/
def route1743 : Chain :=
  ⟨⟨8048258002, 9663676416⟩, 30, [], 30⟩

theorem line1743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8048258002 9663676416 :=
  path (face J) hinv route1743 (by decide +kernel)

/-- n = 6986455 (mod 8388608): B = 8048396242 (mod 9663676416), clock 30, endpoint 107554430 + 129140163 z. -/
def route1744 : Chain :=
  ⟨⟨8048396242, 9663676416⟩, 30, [], 30⟩

theorem line1744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8048396242 9663676416 :=
  path (face J) hinv route1744 (by decide +kernel)

/-- n = 6986751 (mod 8388608): B = 8048737234 (mod 9663676416), clock 30, endpoint 35852996 + 43046721 z. -/
def route1745 : Chain :=
  ⟨⟨8048737234, 9663676416⟩, 30, [], 30⟩

theorem line1745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8048737234 9663676416 :=
  path (face J) hinv route1745 (by decide +kernel)

/-- n = 6986893 (mod 8388608): B = 8048900818 (mod 9663676416), clock 30, endpoint 35853725 + 43046721 z. -/
def route1746 : Chain :=
  ⟨⟨8048900818, 9663676416⟩, 30, [], 30⟩

theorem line1746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8048900818 9663676416 :=
  path (face J) hinv route1746 (by decide +kernel)

/-- n = 6986902 (mod 8388608): B = 8048911186 (mod 9663676416), clock 30, endpoint 968051798 + 1162261467 z. -/
def route1747 : Chain :=
  ⟨⟨8048911186, 9663676416⟩, 30, [], 30⟩

theorem line1747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8048911186 9663676416 :=
  path (face J) hinv route1747 (by decide +kernel)

/-- n = 6987075 (mod 8388608): B = 8049110482 (mod 9663676416), clock 30, endpoint 968075768 + 1162261467 z. -/
def route1748 : Chain :=
  ⟨⟨8049110482, 9663676416⟩, 30, [], 30⟩

theorem line1748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8049110482 9663676416 :=
  path (face J) hinv route1748 (by decide +kernel)

/-- n = 6987114 (mod 8388608): B = 8049155410 (mod 9663676416), clock 30, endpoint 322693724 + 387420489 z. -/
def route1749 : Chain :=
  ⟨⟨8049155410, 9663676416⟩, 30, [], 30⟩

theorem line1749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8049155410 9663676416 :=
  path (face J) hinv route1749 (by decide +kernel)

/-- n = 6987118 (mod 8388608): B = 8049160018 (mod 9663676416), clock 30, endpoint 968081726 + 1162261467 z. -/
def route1750 : Chain :=
  ⟨⟨8049160018, 9663676416⟩, 30, [], 30⟩

theorem line1750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8049160018 9663676416 :=
  path (face J) hinv route1750 (by decide +kernel)

/-- n = 6987205 (mod 8388608): B = 8049260242 (mod 9663676416), clock 30, endpoint 322697927 + 387420489 z. -/
def route1751 : Chain :=
  ⟨⟨8049260242, 9663676416⟩, 30, [], 30⟩

theorem line1751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8049260242 9663676416 :=
  path (face J) hinv route1751 (by decide +kernel)

/-- n = 6987494 (mod 8388608): B = 8049593170 (mod 9663676416), clock 30, endpoint 322711274 + 387420489 z. -/
def route1752 : Chain :=
  ⟨⟨8049593170, 9663676416⟩, 30, [], 30⟩

theorem line1752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8049593170 9663676416 :=
  path (face J) hinv route1752 (by decide +kernel)

/-- n = 6987624 (mod 8388608): B = 8049742930 (mod 9663676416), clock 30, endpoint 968151833 + 1162261467 z. -/
def route1753 : Chain :=
  ⟨⟨8049742930, 9663676416⟩, 30, [], 30⟩

theorem line1753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8049742930 9663676416 :=
  path (face J) hinv route1753 (by decide +kernel)

/-- n = 6987949 (mod 8388608): B = 8050117330 (mod 9663676416), clock 30, endpoint 322732289 + 387420489 z. -/
def route1754 : Chain :=
  ⟨⟨8050117330, 9663676416⟩, 30, [], 30⟩

theorem line1754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8050117330 9663676416 :=
  path (face J) hinv route1754 (by decide +kernel)

/-- n = 6988030 (mod 8388608): B = 8050210642 (mod 9663676416), clock 30, endpoint 968208086 + 1162261467 z. -/
def route1755 : Chain :=
  ⟨⟨8050210642, 9663676416⟩, 30, [], 30⟩

theorem line1755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8050210642 9663676416 :=
  path (face J) hinv route1755 (by decide +kernel)

/-- n = 6988548 (mod 8388608): B = 8050807378 (mod 9663676416), clock 30, endpoint 322759952 + 387420489 z. -/
def route1756 : Chain :=
  ⟨⟨8050807378, 9663676416⟩, 30, [], 30⟩

theorem line1756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8050807378 9663676416 :=
  path (face J) hinv route1756 (by decide +kernel)

/-- n = 6988662 (mod 8388608): B = 8050938706 (mod 9663676416), clock 30, endpoint 322765217 + 387420489 z. -/
def route1757 : Chain :=
  ⟨⟨8050938706, 9663676416⟩, 30, [], 30⟩

theorem line1757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8050938706 9663676416 :=
  path (face J) hinv route1757 (by decide +kernel)

/-- n = 6988710 (mod 8388608): B = 8050994002 (mod 9663676416), clock 30, endpoint 322767434 + 387420489 z. -/
def route1758 : Chain :=
  ⟨⟨8050994002, 9663676416⟩, 30, [], 30⟩

theorem line1758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8050994002 9663676416 :=
  path (face J) hinv route1758 (by decide +kernel)

/-- n = 6988786 (mod 8388608): B = 8051081554 (mod 9663676416), clock 30, endpoint 322770944 + 387420489 z. -/
def route1759 : Chain :=
  ⟨⟨8051081554, 9663676416⟩, 30, [], 30⟩

theorem line1759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8051081554 9663676416 :=
  path (face J) hinv route1759 (by decide +kernel)

/-- n = 6988798 (mod 8388608): B = 8051095378 (mod 9663676416), clock 30, endpoint 8714830439 + 10460353203 z. -/
def route1760 : Chain :=
  ⟨⟨8051095378, 9663676416⟩, 30, [], 30⟩

theorem line1760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8051095378 9663676416 :=
  path (face J) hinv route1760 (by decide +kernel)

/-- n = 6988938 (mod 8388608): B = 8051256658 (mod 9663676416), clock 30, endpoint 322777964 + 387420489 z. -/
def route1761 : Chain :=
  ⟨⟨8051256658, 9663676416⟩, 30, [], 30⟩

theorem line1761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8051256658 9663676416 :=
  path (face J) hinv route1761 (by decide +kernel)

/-- n = 6988975 (mod 8388608): B = 8051299282 (mod 9663676416), clock 30, endpoint 322779674 + 387420489 z. -/
def route1762 : Chain :=
  ⟨⟨8051299282, 9663676416⟩, 30, [], 30⟩

theorem line1762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8051299282 9663676416 :=
  path (face J) hinv route1762 (by decide +kernel)

/-- n = 6989041 (mod 8388608): B = 8051375314 (mod 9663676416), clock 30, endpoint 968348162 + 1162261467 z. -/
def route1763 : Chain :=
  ⟨⟨8051375314, 9663676416⟩, 30, [], 30⟩

theorem line1763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8051375314 9663676416 :=
  path (face J) hinv route1763 (by decide +kernel)

/-- n = 6989191 (mod 8388608): B = 8051548114 (mod 9663676416), clock 30, endpoint 107596550 + 129140163 z. -/
def route1764 : Chain :=
  ⟨⟨8051548114, 9663676416⟩, 30, [], 30⟩

theorem line1764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8051548114 9663676416 :=
  path (face J) hinv route1764 (by decide +kernel)

/-- n = 6989535 (mod 8388608): B = 8051944402 (mod 9663676416), clock 30, endpoint 968416607 + 1162261467 z. -/
def route1765 : Chain :=
  ⟨⟨8051944402, 9663676416⟩, 30, [], 30⟩

theorem line1765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8051944402 9663676416 :=
  path (face J) hinv route1765 (by decide +kernel)

/-- n = 6989563 (mod 8388608): B = 8051976658 (mod 9663676416), clock 30, endpoint 11955809 + 14348907 z. -/
def route1766 : Chain :=
  ⟨⟨8051976658, 9663676416⟩, 30, [], 30⟩

theorem line1766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8051976658 9663676416 :=
  path (face J) hinv route1766 (by decide +kernel)

/-- n = 6989965 (mod 8388608): B = 8052439762 (mod 9663676416), clock 30, endpoint 107608466 + 129140163 z. -/
def route1767 : Chain :=
  ⟨⟨8052439762, 9663676416⟩, 30, [], 30⟩

theorem line1767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8052439762 9663676416 :=
  path (face J) hinv route1767 (by decide +kernel)

/-- n = 6990438 (mod 8388608): B = 8052984658 (mod 9663676416), clock 30, endpoint 107615747 + 129140163 z. -/
def route1768 : Chain :=
  ⟨⟨8052984658, 9663676416⟩, 30, [], 30⟩

theorem line1768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8052984658 9663676416 :=
  path (face J) hinv route1768 (by decide +kernel)

/-- n = 6990632 (mod 8388608): B = 8053208146 (mod 9663676416), clock 30, endpoint 968568599 + 1162261467 z. -/
def route1769 : Chain :=
  ⟨⟨8053208146, 9663676416⟩, 30, [], 30⟩

theorem line1769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8053208146 9663676416 :=
  path (face J) hinv route1769 (by decide +kernel)

/-- n = 6991154 (mod 8388608): B = 8053809490 (mod 9663676416), clock 30, endpoint 968640923 + 1162261467 z. -/
def route1770 : Chain :=
  ⟨⟨8053809490, 9663676416⟩, 30, [], 30⟩

theorem line1770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8053809490 9663676416 :=
  path (face J) hinv route1770 (by decide +kernel)

/-- n = 6991173 (mod 8388608): B = 8053831378 (mod 9663676416), clock 30, endpoint 11958563 + 14348907 z. -/
def route1771 : Chain :=
  ⟨⟨8053831378, 9663676416⟩, 30, [], 30⟩

theorem line1771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8053831378 9663676416 :=
  path (face J) hinv route1771 (by decide +kernel)

/-- n = 6991258 (mod 8388608): B = 8053929298 (mod 9663676416), clock 30, endpoint 968655332 + 1162261467 z. -/
def route1772 : Chain :=
  ⟨⟨8053929298, 9663676416⟩, 30, [], 30⟩

theorem line1772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8053929298 9663676416 :=
  path (face J) hinv route1772 (by decide +kernel)

/-- n = 6991326 (mod 8388608): B = 8054007634 (mod 9663676416), clock 30, endpoint 107629418 + 129140163 z. -/
def route1773 : Chain :=
  ⟨⟨8054007634, 9663676416⟩, 30, [], 30⟩

theorem line1773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8054007634 9663676416 :=
  path (face J) hinv route1773 (by decide +kernel)

/-- n = 6992115 (mod 8388608): B = 8054916562 (mod 9663676416), clock 30, endpoint 322924691 + 387420489 z. -/
def route1774 : Chain :=
  ⟨⟨8054916562, 9663676416⟩, 30, [], 30⟩

theorem line1774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8054916562 9663676416 :=
  path (face J) hinv route1774 (by decide +kernel)

/-- n = 6992640 (mod 8388608): B = 8055521362 (mod 9663676416), clock 30, endpoint 2906540435 + 3486784401 z. -/
def route1775 : Chain :=
  ⟨⟨8055521362, 9663676416⟩, 30, [], 30⟩

theorem line1775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8055521362 9663676416 :=
  path (face J) hinv route1775 (by decide +kernel)

/-- n = 6992958 (mod 8388608): B = 8055887698 (mod 9663676416), clock 30, endpoint 322963625 + 387420489 z. -/
def route1776 : Chain :=
  ⟨⟨8055887698, 9663676416⟩, 30, [], 30⟩

theorem line1776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8055887698 9663676416 :=
  path (face J) hinv route1776 (by decide +kernel)

/-- n = 6993022 (mod 8388608): B = 8055961426 (mod 9663676416), clock 30, endpoint 107655527 + 129140163 z. -/
def route1777 : Chain :=
  ⟨⟨8055961426, 9663676416⟩, 30, [], 30⟩

theorem line1777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8055961426 9663676416 :=
  path (face J) hinv route1777 (by decide +kernel)

/-- n = 6993083 (mod 8388608): B = 8056031698 (mod 9663676416), clock 30, endpoint 11961830 + 14348907 z. -/
def route1778 : Chain :=
  ⟨⟨8056031698, 9663676416⟩, 30, [], 30⟩

theorem line1778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8056031698 9663676416 :=
  path (face J) hinv route1778 (by decide +kernel)

/-- n = 6993524 (mod 8388608): B = 8056539730 (mod 9663676416), clock 30, endpoint 2906907875 + 3486784401 z. -/
def route1779 : Chain :=
  ⟨⟨8056539730, 9663676416⟩, 30, [], 30⟩

theorem line1779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8056539730 9663676416 :=
  path (face J) hinv route1779 (by decide +kernel)

/-- n = 6993582 (mod 8388608): B = 8056606546 (mod 9663676416), clock 30, endpoint 322992443 + 387420489 z. -/
def route1780 : Chain :=
  ⟨⟨8056606546, 9663676416⟩, 30, [], 30⟩

theorem line1780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8056606546 9663676416 :=
  path (face J) hinv route1780 (by decide +kernel)

/-- n = 6993630 (mod 8388608): B = 8056661842 (mod 9663676416), clock 30, endpoint 107664887 + 129140163 z. -/
def route1781 : Chain :=
  ⟨⟨8056661842, 9663676416⟩, 30, [], 30⟩

theorem line1781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8056661842 9663676416 :=
  path (face J) hinv route1781 (by decide +kernel)

/-- n = 6993991 (mod 8388608): B = 8057077714 (mod 9663676416), clock 30, endpoint 323011334 + 387420489 z. -/
def route1782 : Chain :=
  ⟨⟨8057077714, 9663676416⟩, 30, [], 30⟩

theorem line1782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8057077714 9663676416 :=
  path (face J) hinv route1782 (by decide +kernel)

/-- n = 6994661 (mod 8388608): B = 8057849554 (mod 9663676416), clock 30, endpoint 323042276 + 387420489 z. -/
def route1783 : Chain :=
  ⟨⟨8057849554, 9663676416⟩, 30, [], 30⟩

theorem line1783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8057849554 9663676416 :=
  path (face J) hinv route1783 (by decide +kernel)

/-- n = 6994862 (mod 8388608): B = 8058081106 (mod 9663676416), clock 30, endpoint 2907464024 + 3486784401 z. -/
def route1784 : Chain :=
  ⟨⟨8058081106, 9663676416⟩, 30, [], 30⟩

theorem line1784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8058081106 9663676416 :=
  path (face J) hinv route1784 (by decide +kernel)

/-- n = 6995095 (mod 8388608): B = 8058349522 (mod 9663676416), clock 30, endpoint 2907560873 + 3486784401 z. -/
def route1785 : Chain :=
  ⟨⟨8058349522, 9663676416⟩, 30, [], 30⟩

theorem line1785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8058349522 9663676416 :=
  path (face J) hinv route1785 (by decide +kernel)

/-- n = 6995315 (mod 8388608): B = 8058602962 (mod 9663676416), clock 30, endpoint 323072480 + 387420489 z. -/
def route1786 : Chain :=
  ⟨⟨8058602962, 9663676416⟩, 30, [], 30⟩

theorem line1786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8058602962 9663676416 :=
  path (face J) hinv route1786 (by decide +kernel)

/-- n = 6996227 (mod 8388608): B = 8059653586 (mod 9663676416), clock 30, endpoint 323114600 + 387420489 z. -/
def route1787 : Chain :=
  ⟨⟨8059653586, 9663676416⟩, 30, [], 30⟩

theorem line1787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8059653586 9663676416 :=
  path (face J) hinv route1787 (by decide +kernel)

/-- n = 6996841 (mod 8388608): B = 8060360914 (mod 9663676416), clock 30, endpoint 969428870 + 1162261467 z. -/
def route1788 : Chain :=
  ⟨⟨8060360914, 9663676416⟩, 30, [], 30⟩

theorem line1788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8060360914 9663676416 :=
  path (face J) hinv route1788 (by decide +kernel)

/-- n = 6996903 (mod 8388608): B = 8060432338 (mod 9663676416), clock 30, endpoint 323145821 + 387420489 z. -/
def route1789 : Chain :=
  ⟨⟨8060432338, 9663676416⟩, 30, [], 30⟩

theorem line1789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8060432338 9663676416 :=
  path (face J) hinv route1789 (by decide +kernel)

/-- n = 6996915 (mod 8388608): B = 8060446162 (mod 9663676416), clock 30, endpoint 969439124 + 1162261467 z. -/
def route1790 : Chain :=
  ⟨⟨8060446162, 9663676416⟩, 30, [], 30⟩

theorem line1790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8060446162 9663676416 :=
  path (face J) hinv route1790 (by decide +kernel)

/-- n = 6997040 (mod 8388608): B = 8060590162 (mod 9663676416), clock 30, endpoint 107717384 + 129140163 z. -/
def route1791 : Chain :=
  ⟨⟨8060590162, 9663676416⟩, 30, [], 30⟩

theorem line1791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8060590162 9663676416 :=
  path (face J) hinv route1791 (by decide +kernel)

/-- n = 6997062 (mod 8388608): B = 8060615506 (mod 9663676416), clock 30, endpoint 323153165 + 387420489 z. -/
def route1792 : Chain :=
  ⟨⟨8060615506, 9663676416⟩, 30, [], 30⟩

theorem line1792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8060615506 9663676416 :=
  path (face J) hinv route1792 (by decide +kernel)

/-- n = 6997123 (mod 8388608): B = 8060685778 (mod 9663676416), clock 30, endpoint 969467942 + 1162261467 z. -/
def route1793 : Chain :=
  ⟨⟨8060685778, 9663676416⟩, 30, [], 30⟩

theorem line1793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8060685778 9663676416 :=
  path (face J) hinv route1793 (by decide +kernel)

/-- n = 6997139 (mod 8388608): B = 8060704210 (mod 9663676416), clock 30, endpoint 323156720 + 387420489 z. -/
def route1794 : Chain :=
  ⟨⟨8060704210, 9663676416⟩, 30, [], 30⟩

theorem line1794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8060704210 9663676416 :=
  path (face J) hinv route1794 (by decide +kernel)

/-- n = 6997143 (mod 8388608): B = 8060708818 (mod 9663676416), clock 30, endpoint 969470714 + 1162261467 z. -/
def route1795 : Chain :=
  ⟨⟨8060708818, 9663676416⟩, 30, [], 30⟩

theorem line1795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8060708818 9663676416 :=
  path (face J) hinv route1795 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow1Depth23O
