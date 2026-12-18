import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,1) depth 23 B: 1796 of 32315 merged classes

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

namespace CollatzConjecture.UnifiedMergedRow1Depth23B
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 458931 (mod 8388608): B = 528688594 (mod 9663676416), clock 30, endpoint 7065110 + 129140163 z. -/
def route0 : Chain :=
  ⟨⟨528688594, 9663676416⟩, 30, [], 30⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 528688594 9663676416 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 459031 (mod 8388608): B = 528803794 (mod 9663676416), clock 30, endpoint 63599843 + 1162261467 z. -/
def route1 : Chain :=
  ⟨⟨528803794, 9663676416⟩, 30, [], 30⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 528803794 9663676416 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 459767 (mod 8388608): B = 529651666 (mod 9663676416), clock 30, endpoint 7077980 + 129140163 z. -/
def route2 : Chain :=
  ⟨⟨529651666, 9663676416⟩, 30, [], 30⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 529651666 9663676416 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 460126 (mod 8388608): B = 530065234 (mod 9663676416), clock 30, endpoint 63751556 + 1162261467 z. -/
def route3 : Chain :=
  ⟨⟨530065234, 9663676416⟩, 30, [], 30⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 530065234 9663676416 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 460138 (mod 8388608): B = 530079058 (mod 9663676416), clock 30, endpoint 63753218 + 1162261467 z. -/
def route4 : Chain :=
  ⟨⟨530079058, 9663676416⟩, 30, [], 30⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 530079058 9663676416 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 460183 (mod 8388608): B = 530130898 (mod 9663676416), clock 30, endpoint 191278361 + 3486784401 z. -/
def route5 : Chain :=
  ⟨⟨530130898, 9663676416⟩, 30, [], 30⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 530130898 9663676416 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 460223 (mod 8388608): B = 530176978 (mod 9663676416), clock 30, endpoint 7085000 + 129140163 z. -/
def route6 : Chain :=
  ⟨⟨530176978, 9663676416⟩, 30, [], 30⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 530176978 9663676416 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 460451 (mod 8388608): B = 530439634 (mod 9663676416), clock 30, endpoint 7088510 + 129140163 z. -/
def route7 : Chain :=
  ⟨⟨530439634, 9663676416⟩, 30, [], 30⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 530439634 9663676416 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 460506 (mod 8388608): B = 530502994 (mod 9663676416), clock 30, endpoint 63804206 + 1162261467 z. -/
def route8 : Chain :=
  ⟨⟨530502994, 9663676416⟩, 30, [], 30⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 530502994 9663676416 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 460589 (mod 8388608): B = 530598610 (mod 9663676416), clock 30, endpoint 63815708 + 1162261467 z. -/
def route9 : Chain :=
  ⟨⟨530598610, 9663676416⟩, 30, [], 30⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 530598610 9663676416 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 460883 (mod 8388608): B = 530937298 (mod 9663676416), clock 30, endpoint 7095161 + 129140163 z. -/
def route10 : Chain :=
  ⟨⟨530937298, 9663676416⟩, 30, [], 30⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 530937298 9663676416 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 460907 (mod 8388608): B = 530964946 (mod 9663676416), clock 30, endpoint 7095530 + 129140163 z. -/
def route11 : Chain :=
  ⟨⟨530964946, 9663676416⟩, 30, [], 30⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 530964946 9663676416 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 461598 (mod 8388608): B = 531760978 (mod 9663676416), clock 30, endpoint 63955505 + 1162261467 z. -/
def route12 : Chain :=
  ⟨⟨531760978, 9663676416⟩, 30, [], 30⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 531760978 9663676416 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 461642 (mod 8388608): B = 531811666 (mod 9663676416), clock 30, endpoint 21320534 + 387420489 z. -/
def route13 : Chain :=
  ⟨⟨531811666, 9663676416⟩, 30, [], 30⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 531811666 9663676416 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 461778 (mod 8388608): B = 531968338 (mod 9663676416), clock 30, endpoint 63980444 + 1162261467 z. -/
def route14 : Chain :=
  ⟨⟨531968338, 9663676416⟩, 30, [], 30⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 531968338 9663676416 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 462136 (mod 8388608): B = 532380754 (mod 9663676416), clock 30, endpoint 21343349 + 387420489 z. -/
def route15 : Chain :=
  ⟨⟨532380754, 9663676416⟩, 30, [], 30⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 532380754 9663676416 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 462229 (mod 8388608): B = 532487890 (mod 9663676416), clock 30, endpoint 2371961 + 43046721 z. -/
def route16 : Chain :=
  ⟨⟨532487890, 9663676416⟩, 30, [], 30⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 532487890 9663676416 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 462239 (mod 8388608): B = 532499410 (mod 9663676416), clock 30, endpoint 64044317 + 1162261467 z. -/
def route17 : Chain :=
  ⟨⟨532499410, 9663676416⟩, 30, [], 30⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 532499410 9663676416 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 462275 (mod 8388608): B = 532540882 (mod 9663676416), clock 30, endpoint 7116590 + 129140163 z. -/
def route18 : Chain :=
  ⟨⟨532540882, 9663676416⟩, 30, [], 30⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 532540882 9663676416 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 462440 (mod 8388608): B = 532730962 (mod 9663676416), clock 30, endpoint 21357389 + 387420489 z. -/
def route19 : Chain :=
  ⟨⟨532730962, 9663676416⟩, 30, [], 30⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 532730962 9663676416 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 462478 (mod 8388608): B = 532774738 (mod 9663676416), clock 30, endpoint 21359144 + 387420489 z. -/
def route20 : Chain :=
  ⟨⟨532774738, 9663676416⟩, 30, [], 30⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 532774738 9663676416 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 462554 (mod 8388608): B = 532862290 (mod 9663676416), clock 30, endpoint 21362654 + 387420489 z. -/
def route21 : Chain :=
  ⟨⟨532862290, 9663676416⟩, 30, [], 30⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 532862290 9663676416 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 462584 (mod 8388608): B = 532896850 (mod 9663676416), clock 30, endpoint 21364040 + 387420489 z. -/
def route22 : Chain :=
  ⟨⟨532896850, 9663676416⟩, 30, [], 30⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 532896850 9663676416 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 463166 (mod 8388608): B = 533567314 (mod 9663676416), clock 30, endpoint 64172756 + 1162261467 z. -/
def route23 : Chain :=
  ⟨⟨533567314, 9663676416⟩, 30, [], 30⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 533567314 9663676416 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 463301 (mod 8388608): B = 533722834 (mod 9663676416), clock 30, endpoint 7132385 + 129140163 z. -/
def route24 : Chain :=
  ⟨⟨533722834, 9663676416⟩, 30, [], 30⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 533722834 9663676416 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 463538 (mod 8388608): B = 533995858 (mod 9663676416), clock 30, endpoint 64224296 + 1162261467 z. -/
def route25 : Chain :=
  ⟨⟨533995858, 9663676416⟩, 30, [], 30⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 533995858 9663676416 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 463793 (mod 8388608): B = 534289618 (mod 9663676416), clock 30, endpoint 21419876 + 387420489 z. -/
def route26 : Chain :=
  ⟨⟨534289618, 9663676416⟩, 30, [], 30⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 534289618 9663676416 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 464135 (mod 8388608): B = 534683602 (mod 9663676416), clock 30, endpoint 21435671 + 387420489 z. -/
def route27 : Chain :=
  ⟨⟨534683602, 9663676416⟩, 30, [], 30⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 534683602 9663676416 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 464206 (mod 8388608): B = 534765394 (mod 9663676416), clock 30, endpoint 7146317 + 129140163 z. -/
def route28 : Chain :=
  ⟨⟨534765394, 9663676416⟩, 30, [], 30⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 534765394 9663676416 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 464466 (mod 8388608): B = 535064914 (mod 9663676416), clock 30, endpoint 64352873 + 1162261467 z. -/
def route29 : Chain :=
  ⟨⟨535064914, 9663676416⟩, 30, [], 30⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 535064914 9663676416 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 464519 (mod 8388608): B = 535125970 (mod 9663676416), clock 30, endpoint 64360217 + 1162261467 z. -/
def route30 : Chain :=
  ⟨⟨535125970, 9663676416⟩, 30, [], 30⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 535125970 9663676416 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 465113 (mod 8388608): B = 535810258 (mod 9663676416), clock 30, endpoint 21480839 + 387420489 z. -/
def route31 : Chain :=
  ⟨⟨535810258, 9663676416⟩, 30, [], 30⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 535810258 9663676416 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 465330 (mod 8388608): B = 536060242 (mod 9663676416), clock 30, endpoint 64472582 + 1162261467 z. -/
def route32 : Chain :=
  ⟨⟨536060242, 9663676416⟩, 30, [], 30⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 536060242 9663676416 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 465436 (mod 8388608): B = 536182354 (mod 9663676416), clock 30, endpoint 7165253 + 129140163 z. -/
def route33 : Chain :=
  ⟨⟨536182354, 9663676416⟩, 30, [], 30⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 536182354 9663676416 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 465971 (mod 8388608): B = 536798674 (mod 9663676416), clock 30, endpoint 581052548 + 10460353203 z. -/
def route34 : Chain :=
  ⟨⟨536798674, 9663676416⟩, 30, [], 30⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 536798674 9663676416 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 466036 (mod 8388608): B = 536873554 (mod 9663676416), clock 30, endpoint 64570400 + 1162261467 z. -/
def route35 : Chain :=
  ⟨⟨536873554, 9663676416⟩, 30, [], 30⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 536873554 9663676416 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 466104 (mod 8388608): B = 536951890 (mod 9663676416), clock 30, endpoint 193739465 + 3486784401 z. -/
def route36 : Chain :=
  ⟨⟨536951890, 9663676416⟩, 30, [], 30⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 536951890 9663676416 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 466218 (mod 8388608): B = 537083218 (mod 9663676416), clock 30, endpoint 193786850 + 3486784401 z. -/
def route37 : Chain :=
  ⟨⟨537083218, 9663676416⟩, 30, [], 30⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 537083218 9663676416 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 466434 (mod 8388608): B = 537332050 (mod 9663676416), clock 30, endpoint 64625546 + 1162261467 z. -/
def route38 : Chain :=
  ⟨⟨537332050, 9663676416⟩, 30, [], 30⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 537332050 9663676416 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 466480 (mod 8388608): B = 537385042 (mod 9663676416), clock 30, endpoint 64631918 + 1162261467 z. -/
def route39 : Chain :=
  ⟨⟨537385042, 9663676416⟩, 30, [], 30⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 537385042 9663676416 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 466674 (mod 8388608): B = 537608530 (mod 9663676416), clock 30, endpoint 193976390 + 3486784401 z. -/
def route40 : Chain :=
  ⟨⟨537608530, 9663676416⟩, 30, [], 30⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 537608530 9663676416 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 466840 (mod 8388608): B = 537799762 (mod 9663676416), clock 30, endpoint 64681796 + 1162261467 z. -/
def route41 : Chain :=
  ⟨⟨537799762, 9663676416⟩, 30, [], 30⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 537799762 9663676416 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 467357 (mod 8388608): B = 538395346 (mod 9663676416), clock 30, endpoint 21584477 + 387420489 z. -/
def route42 : Chain :=
  ⟨⟨538395346, 9663676416⟩, 30, [], 30⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 538395346 9663676416 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 467701 (mod 8388608): B = 538791634 (mod 9663676416), clock 30, endpoint 2400041 + 43046721 z. -/
def route43 : Chain :=
  ⟨⟨538791634, 9663676416⟩, 30, [], 30⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 538791634 9663676416 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 468589 (mod 8388608): B = 539814610 (mod 9663676416), clock 30, endpoint 801533 + 14348907 z. -/
def route44 : Chain :=
  ⟨⟨539814610, 9663676416⟩, 30, [], 30⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 539814610 9663676416 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 468782 (mod 8388608): B = 540036946 (mod 9663676416), clock 30, endpoint 194852594 + 3486784401 z. -/
def route45 : Chain :=
  ⟨⟨540036946, 9663676416⟩, 30, [], 30⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 540036946 9663676416 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 468977 (mod 8388608): B = 540261586 (mod 9663676416), clock 30, endpoint 194933648 + 3486784401 z. -/
def route46 : Chain :=
  ⟨⟨540261586, 9663676416⟩, 30, [], 30⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 540261586 9663676416 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 469013 (mod 8388608): B = 540303058 (mod 9663676416), clock 30, endpoint 21660959 + 387420489 z. -/
def route47 : Chain :=
  ⟨⟨540303058, 9663676416⟩, 30, [], 30⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 540303058 9663676416 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 469397 (mod 8388608): B = 540745426 (mod 9663676416), clock 30, endpoint 2408744 + 43046721 z. -/
def route48 : Chain :=
  ⟨⟨540745426, 9663676416⟩, 30, [], 30⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 540745426 9663676416 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 469911 (mod 8388608): B = 541337554 (mod 9663676416), clock 30, endpoint 21702431 + 387420489 z. -/
def route49 : Chain :=
  ⟨⟨541337554, 9663676416⟩, 30, [], 30⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 541337554 9663676416 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 470122 (mod 8388608): B = 541580626 (mod 9663676416), clock 30, endpoint 195409574 + 3486784401 z. -/
def route50 : Chain :=
  ⟨⟨541580626, 9663676416⟩, 30, [], 30⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 541580626 9663676416 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 470326 (mod 8388608): B = 541815634 (mod 9663676416), clock 30, endpoint 65164790 + 1162261467 z. -/
def route51 : Chain :=
  ⟨⟨541815634, 9663676416⟩, 30, [], 30⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 541815634 9663676416 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 470478 (mod 8388608): B = 541990738 (mod 9663676416), clock 30, endpoint 65185850 + 1162261467 z. -/
def route52 : Chain :=
  ⟨⟨541990738, 9663676416⟩, 30, [], 30⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 541990738 9663676416 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 470782 (mod 8388608): B = 542340946 (mod 9663676416), clock 30, endpoint 65227970 + 1162261467 z. -/
def route53 : Chain :=
  ⟨⟨542340946, 9663676416⟩, 30, [], 30⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 542340946 9663676416 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 471013 (mod 8388608): B = 542607058 (mod 9663676416), clock 30, endpoint 21753326 + 387420489 z. -/
def route54 : Chain :=
  ⟨⟨542607058, 9663676416⟩, 30, [], 30⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 542607058 9663676416 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 471591 (mod 8388608): B = 543272914 (mod 9663676416), clock 30, endpoint 21780020 + 387420489 z. -/
def route55 : Chain :=
  ⟨⟨543272914, 9663676416⟩, 30, [], 30⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 543272914 9663676416 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 471667 (mod 8388608): B = 543360466 (mod 9663676416), clock 30, endpoint 21783530 + 387420489 z. -/
def route56 : Chain :=
  ⟨⟨543360466, 9663676416⟩, 30, [], 30⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 543360466 9663676416 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 472415 (mod 8388608): B = 544222162 (mod 9663676416), clock 30, endpoint 196362677 + 3486784401 z. -/
def route57 : Chain :=
  ⟨⟨544222162, 9663676416⟩, 30, [], 30⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 544222162 9663676416 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 472931 (mod 8388608): B = 544816594 (mod 9663676416), clock 30, endpoint 2426879 + 43046721 z. -/
def route58 : Chain :=
  ⟨⟨544816594, 9663676416⟩, 30, [], 30⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 544816594 9663676416 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 473298 (mod 8388608): B = 545239378 (mod 9663676416), clock 30, endpoint 590189105 + 10460353203 z. -/
def route59 : Chain :=
  ⟨⟨545239378, 9663676416⟩, 30, [], 30⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 545239378 9663676416 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 473607 (mod 8388608): B = 545595346 (mod 9663676416), clock 30, endpoint 65619380 + 1162261467 z. -/
def route60 : Chain :=
  ⟨⟨545595346, 9663676416⟩, 30, [], 30⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 545595346 9663676416 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 473637 (mod 8388608): B = 545629906 (mod 9663676416), clock 30, endpoint 7291505 + 129140163 z. -/
def route61 : Chain :=
  ⟨⟨545629906, 9663676416⟩, 30, [], 30⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 545629906 9663676416 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 473678 (mod 8388608): B = 545677138 (mod 9663676416), clock 30, endpoint 65629217 + 1162261467 z. -/
def route62 : Chain :=
  ⟨⟨545677138, 9663676416⟩, 30, [], 30⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 545677138 9663676416 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 474069 (mod 8388608): B = 546127570 (mod 9663676416), clock 30, endpoint 21894464 + 387420489 z. -/
def route63 : Chain :=
  ⟨⟨546127570, 9663676416⟩, 30, [], 30⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 546127570 9663676416 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 474291 (mod 8388608): B = 546383314 (mod 9663676416), clock 30, endpoint 65714150 + 1162261467 z. -/
def route64 : Chain :=
  ⟨⟨546383314, 9663676416⟩, 30, [], 30⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 546383314 9663676416 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 474367 (mod 8388608): B = 546470866 (mod 9663676416), clock 30, endpoint 65724680 + 1162261467 z. -/
def route65 : Chain :=
  ⟨⟨546470866, 9663676416⟩, 30, [], 30⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 546470866 9663676416 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 474419 (mod 8388608): B = 546530770 (mod 9663676416), clock 30, endpoint 197195654 + 3486784401 z. -/
def route66 : Chain :=
  ⟨⟨546530770, 9663676416⟩, 30, [], 30⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 546530770 9663676416 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 474671 (mod 8388608): B = 546821074 (mod 9663676416), clock 30, endpoint 65766800 + 1162261467 z. -/
def route67 : Chain :=
  ⟨⟨546821074, 9663676416⟩, 30, [], 30⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 546821074 9663676416 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 474863 (mod 8388608): B = 547042258 (mod 9663676416), clock 30, endpoint 65793404 + 1162261467 z. -/
def route68 : Chain :=
  ⟨⟨547042258, 9663676416⟩, 30, [], 30⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 547042258 9663676416 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 475103 (mod 8388608): B = 547318738 (mod 9663676416), clock 30, endpoint 197479964 + 3486784401 z. -/
def route69 : Chain :=
  ⟨⟨547318738, 9663676416⟩, 30, [], 30⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 547318738 9663676416 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 475333 (mod 8388608): B = 547583698 (mod 9663676416), clock 30, endpoint 7317614 + 129140163 z. -/
def route70 : Chain :=
  ⟨⟨547583698, 9663676416⟩, 30, [], 30⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 547583698 9663676416 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 475416 (mod 8388608): B = 547679314 (mod 9663676416), clock 30, endpoint 65870021 + 1162261467 z. -/
def route71 : Chain :=
  ⟨⟨547679314, 9663676416⟩, 30, [], 30⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 547679314 9663676416 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 475734 (mod 8388608): B = 548045650 (mod 9663676416), clock 30, endpoint 197742242 + 3486784401 z. -/
def route72 : Chain :=
  ⟨⟨548045650, 9663676416⟩, 30, [], 30⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 548045650 9663676416 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 475941 (mod 8388608): B = 548284114 (mod 9663676416), clock 30, endpoint 7326974 + 129140163 z. -/
def route73 : Chain :=
  ⟨⟨548284114, 9663676416⟩, 30, [], 30⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 548284114 9663676416 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 476031 (mod 8388608): B = 548387794 (mod 9663676416), clock 30, endpoint 7328360 + 129140163 z. -/
def route74 : Chain :=
  ⟨⟨548387794, 9663676416⟩, 30, [], 30⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 548387794 9663676416 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 476167 (mod 8388608): B = 548544466 (mod 9663676416), clock 30, endpoint 197922224 + 3486784401 z. -/
def route75 : Chain :=
  ⟨⟨548544466, 9663676416⟩, 30, [], 30⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 548544466 9663676416 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 476351 (mod 8388608): B = 548756434 (mod 9663676416), clock 30, endpoint 2444429 + 43046721 z. -/
def route76 : Chain :=
  ⟨⟨548756434, 9663676416⟩, 30, [], 30⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 548756434 9663676416 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 476402 (mod 8388608): B = 548815186 (mod 9663676416), clock 30, endpoint 22002212 + 387420489 z. -/
def route77 : Chain :=
  ⟨⟨548815186, 9663676416⟩, 30, [], 30⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 548815186 9663676416 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 476579 (mod 8388608): B = 549019090 (mod 9663676416), clock 30, endpoint 2445599 + 43046721 z. -/
def route78 : Chain :=
  ⟨⟨549019090, 9663676416⟩, 30, [], 30⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 549019090 9663676416 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 476670 (mod 8388608): B = 549123922 (mod 9663676416), clock 30, endpoint 66043766 + 1162261467 z. -/
def route79 : Chain :=
  ⟨⟨549123922, 9663676416⟩, 30, [], 30⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 549123922 9663676416 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 476739 (mod 8388608): B = 549203410 (mod 9663676416), clock 30, endpoint 7339259 + 129140163 z. -/
def route80 : Chain :=
  ⟨⟨549203410, 9663676416⟩, 30, [], 30⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 549203410 9663676416 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 477610 (mod 8388608): B = 550206802 (mod 9663676416), clock 30, endpoint 66174005 + 1162261467 z. -/
def route81 : Chain :=
  ⟨⟨550206802, 9663676416⟩, 30, [], 30⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 550206802 9663676416 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 477630 (mod 8388608): B = 550229842 (mod 9663676416), clock 30, endpoint 66176777 + 1162261467 z. -/
def route82 : Chain :=
  ⟨⟨550229842, 9663676416⟩, 30, [], 30⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 550229842 9663676416 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 477962 (mod 8388608): B = 550612306 (mod 9663676416), clock 30, endpoint 7358087 + 129140163 z. -/
def route83 : Chain :=
  ⟨⟨550612306, 9663676416⟩, 30, [], 30⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 550612306 9663676416 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 478375 (mod 8388608): B = 551088082 (mod 9663676416), clock 30, endpoint 66279998 + 1162261467 z. -/
def route84 : Chain :=
  ⟨⟨551088082, 9663676416⟩, 30, [], 30⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 551088082 9663676416 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 478451 (mod 8388608): B = 551175634 (mod 9663676416), clock 30, endpoint 66290528 + 1162261467 z. -/
def route85 : Chain :=
  ⟨⟨551175634, 9663676416⟩, 30, [], 30⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 551175634 9663676416 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 478864 (mod 8388608): B = 551651410 (mod 9663676416), clock 30, endpoint 66347750 + 1162261467 z. -/
def route86 : Chain :=
  ⟨⟨551651410, 9663676416⟩, 30, [], 30⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 551651410 9663676416 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 479109 (mod 8388608): B = 551933650 (mod 9663676416), clock 30, endpoint 7375745 + 129140163 z. -/
def route87 : Chain :=
  ⟨⟨551933650, 9663676416⟩, 30, [], 30⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 551933650 9663676416 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 479291 (mod 8388608): B = 552143314 (mod 9663676416), clock 30, endpoint 819839 + 14348907 z. -/
def route88 : Chain :=
  ⟨⟨552143314, 9663676416⟩, 30, [], 30⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 552143314 9663676416 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 479429 (mod 8388608): B = 552302290 (mod 9663676416), clock 30, endpoint 2460224 + 43046721 z. -/
def route89 : Chain :=
  ⟨⟨552302290, 9663676416⟩, 30, [], 30⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 552302290 9663676416 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 480151 (mod 8388608): B = 553134034 (mod 9663676416), clock 30, endpoint 66526067 + 1162261467 z. -/
def route90 : Chain :=
  ⟨⟨553134034, 9663676416⟩, 30, [], 30⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 553134034 9663676416 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 480298 (mod 8388608): B = 553303378 (mod 9663676416), clock 30, endpoint 66546434 + 1162261467 z. -/
def route91 : Chain :=
  ⟨⟨553303378, 9663676416⟩, 30, [], 30⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 553303378 9663676416 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 480982 (mod 8388608): B = 554091346 (mod 9663676416), clock 30, endpoint 66641204 + 1162261467 z. -/
def route92 : Chain :=
  ⟨⟨554091346, 9663676416⟩, 30, [], 30⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 554091346 9663676416 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 481335 (mod 8388608): B = 554498002 (mod 9663676416), clock 30, endpoint 22230038 + 387420489 z. -/
def route93 : Chain :=
  ⟨⟨554498002, 9663676416⟩, 30, [], 30⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 554498002 9663676416 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 481406 (mod 8388608): B = 554579794 (mod 9663676416), clock 30, endpoint 7411106 + 129140163 z. -/
def route94 : Chain :=
  ⟨⟨554579794, 9663676416⟩, 30, [], 30⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 554579794 9663676416 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 481640 (mod 8388608): B = 554849362 (mod 9663676416), clock 30, endpoint 66732371 + 1162261467 z. -/
def route95 : Chain :=
  ⟨⟨554849362, 9663676416⟩, 30, [], 30⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 554849362 9663676416 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 481715 (mod 8388608): B = 554935762 (mod 9663676416), clock 30, endpoint 22247588 + 387420489 z. -/
def route96 : Chain :=
  ⟨⟨554935762, 9663676416⟩, 30, [], 30⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 554935762 9663676416 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 481866 (mod 8388608): B = 555109714 (mod 9663676416), clock 30, endpoint 200291051 + 3486784401 z. -/
def route97 : Chain :=
  ⟨⟨555109714, 9663676416⟩, 30, [], 30⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 555109714 9663676416 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 482392 (mod 8388608): B = 555715666 (mod 9663676416), clock 30, endpoint 200509688 + 3486784401 z. -/
def route98 : Chain :=
  ⟨⟨555715666, 9663676416⟩, 30, [], 30⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 555715666 9663676416 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 482506 (mod 8388608): B = 555846994 (mod 9663676416), clock 30, endpoint 200557073 + 3486784401 z. -/
def route99 : Chain :=
  ⟨⟨555846994, 9663676416⟩, 30, [], 30⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 555846994 9663676416 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 482627 (mod 8388608): B = 555986386 (mod 9663676416), clock 30, endpoint 22289708 + 387420489 z. -/
def route100 : Chain :=
  ⟨⟨555986386, 9663676416⟩, 30, [], 30⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 555986386 9663676416 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 483192 (mod 8388608): B = 556637266 (mod 9663676416), clock 30, endpoint 7438601 + 129140163 z. -/
def route101 : Chain :=
  ⟨⟨556637266, 9663676416⟩, 30, [], 30⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 556637266 9663676416 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 483238 (mod 8388608): B = 556690258 (mod 9663676416), clock 30, endpoint 200861333 + 3486784401 z. -/
def route102 : Chain :=
  ⟨⟨556690258, 9663676416⟩, 30, [], 30⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 556690258 9663676416 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 484007 (mod 8388608): B = 557576146 (mod 9663676416), clock 30, endpoint 67060325 + 1162261467 z. -/
def route103 : Chain :=
  ⟨⟨557576146, 9663676416⟩, 30, [], 30⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 557576146 9663676416 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 484165 (mod 8388608): B = 557758162 (mod 9663676416), clock 30, endpoint 276059 + 4782969 z. -/
def route104 : Chain :=
  ⟨⟨557758162, 9663676416⟩, 30, [], 30⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 557758162 9663676416 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 484209 (mod 8388608): B = 557808850 (mod 9663676416), clock 30, endpoint 67088312 + 1162261467 z. -/
def route105 : Chain :=
  ⟨⟨557808850, 9663676416⟩, 30, [], 30⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 557808850 9663676416 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 484902 (mod 8388608): B = 558607186 (mod 9663676416), clock 30, endpoint 7464926 + 129140163 z. -/
def route106 : Chain :=
  ⟨⟨558607186, 9663676416⟩, 30, [], 30⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 558607186 9663676416 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 485001 (mod 8388608): B = 558721234 (mod 9663676416), clock 30, endpoint 2488817 + 43046721 z. -/
def route107 : Chain :=
  ⟨⟨558721234, 9663676416⟩, 30, [], 30⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 558721234 9663676416 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 485311 (mod 8388608): B = 559078354 (mod 9663676416), clock 30, endpoint 67240997 + 1162261467 z. -/
def route108 : Chain :=
  ⟨⟨559078354, 9663676416⟩, 30, [], 30⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 559078354 9663676416 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 485489 (mod 8388608): B = 559283410 (mod 9663676416), clock 30, endpoint 67265660 + 1162261467 z. -/
def route109 : Chain :=
  ⟨⟨559283410, 9663676416⟩, 30, [], 30⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 559283410 9663676416 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 485626 (mod 8388608): B = 559441234 (mod 9663676416), clock 30, endpoint 67284641 + 1162261467 z. -/
def route110 : Chain :=
  ⟨⟨559441234, 9663676416⟩, 30, [], 30⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 559441234 9663676416 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 485713 (mod 8388608): B = 559541458 (mod 9663676416), clock 30, endpoint 22432232 + 387420489 z. -/
def route111 : Chain :=
  ⟨⟨559541458, 9663676416⟩, 30, [], 30⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 559541458 9663676416 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 485831 (mod 8388608): B = 559677394 (mod 9663676416), clock 30, endpoint 67313045 + 1162261467 z. -/
def route112 : Chain :=
  ⟨⟨559677394, 9663676416⟩, 30, [], 30⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 559677394 9663676416 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 485871 (mod 8388608): B = 559723474 (mod 9663676416), clock 30, endpoint 22439531 + 387420489 z. -/
def route113 : Chain :=
  ⟨⟨559723474, 9663676416⟩, 30, [], 30⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 559723474 9663676416 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 486082 (mod 8388608): B = 559966546 (mod 9663676416), clock 30, endpoint 67347821 + 1162261467 z. -/
def route114 : Chain :=
  ⟨⟨559966546, 9663676416⟩, 30, [], 30⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 559966546 9663676416 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 486206 (mod 8388608): B = 560109394 (mod 9663676416), clock 30, endpoint 22455002 + 387420489 z. -/
def route115 : Chain :=
  ⟨⟨560109394, 9663676416⟩, 30, [], 30⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 560109394 9663676416 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 486391 (mod 8388608): B = 560322514 (mod 9663676416), clock 30, endpoint 7487849 + 129140163 z. -/
def route116 : Chain :=
  ⟨⟨560322514, 9663676416⟩, 30, [], 30⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 560322514 9663676416 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 486739 (mod 8388608): B = 560723410 (mod 9663676416), clock 30, endpoint 22479617 + 387420489 z. -/
def route117 : Chain :=
  ⟨⟨560723410, 9663676416⟩, 30, [], 30⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 560723410 9663676416 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 487032 (mod 8388608): B = 561060946 (mod 9663676416), clock 30, endpoint 67479446 + 1162261467 z. -/
def route118 : Chain :=
  ⟨⟨561060946, 9663676416⟩, 30, [], 30⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 561060946 9663676416 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 487187 (mod 8388608): B = 561239506 (mod 9663676416), clock 30, endpoint 22500308 + 387420489 z. -/
def route119 : Chain :=
  ⟨⟨561239506, 9663676416⟩, 30, [], 30⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 561239506 9663676416 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 487416 (mod 8388608): B = 561503314 (mod 9663676416), clock 30, endpoint 202597949 + 3486784401 z. -/
def route120 : Chain :=
  ⟨⟨561503314, 9663676416⟩, 30, [], 30⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 561503314 9663676416 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 488231 (mod 8388608): B = 562442194 (mod 9663676416), clock 30, endpoint 202936709 + 3486784401 z. -/
def route121 : Chain :=
  ⟨⟨562442194, 9663676416⟩, 30, [], 30⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 562442194 9663676416 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 488339 (mod 8388608): B = 562566610 (mod 9663676416), clock 30, endpoint 67660535 + 1162261467 z. -/
def route122 : Chain :=
  ⟨⟨562566610, 9663676416⟩, 30, [], 30⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 562566610 9663676416 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 488415 (mod 8388608): B = 562654162 (mod 9663676416), clock 30, endpoint 67671065 + 1162261467 z. -/
def route123 : Chain :=
  ⟨⟨562654162, 9663676416⟩, 30, [], 30⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 562654162 9663676416 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 489113 (mod 8388608): B = 563458258 (mod 9663676416), clock 30, endpoint 7529753 + 129140163 z. -/
def route124 : Chain :=
  ⟨⟨563458258, 9663676416⟩, 30, [], 30⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 563458258 9663676416 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 489439 (mod 8388608): B = 563833810 (mod 9663676416), clock 30, endpoint 67812941 + 1162261467 z. -/
def route125 : Chain :=
  ⟨⟨563833810, 9663676416⟩, 30, [], 30⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 563833810 9663676416 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 489895 (mod 8388608): B = 564359122 (mod 9663676416), clock 30, endpoint 67876121 + 1162261467 z. -/
def route126 : Chain :=
  ⟨⟨564359122, 9663676416⟩, 30, [], 30⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 564359122 9663676416 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 489997 (mod 8388608): B = 564476626 (mod 9663676416), clock 30, endpoint 22630085 + 387420489 z. -/
def route127 : Chain :=
  ⟨⟨564476626, 9663676416⟩, 30, [], 30⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 564476626 9663676416 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 490015 (mod 8388608): B = 564497362 (mod 9663676416), clock 30, endpoint 22630916 + 387420489 z. -/
def route128 : Chain :=
  ⟨⟨564497362, 9663676416⟩, 30, [], 30⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 564497362 9663676416 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 490093 (mod 8388608): B = 564587218 (mod 9663676416), clock 30, endpoint 838316 + 14348907 z. -/
def route129 : Chain :=
  ⟨⟨564587218, 9663676416⟩, 30, [], 30⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 564587218 9663676416 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 490495 (mod 8388608): B = 565050322 (mod 9663676416), clock 30, endpoint 7551029 + 129140163 z. -/
def route130 : Chain :=
  ⟨⟨565050322, 9663676416⟩, 30, [], 30⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 565050322 9663676416 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 490531 (mod 8388608): B = 565091794 (mod 9663676416), clock 30, endpoint 22654748 + 387420489 z. -/
def route131 : Chain :=
  ⟨⟨565091794, 9663676416⟩, 30, [], 30⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 565091794 9663676416 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 490843 (mod 8388608): B = 565451218 (mod 9663676416), clock 30, endpoint 2518796 + 43046721 z. -/
def route132 : Chain :=
  ⟨⟨565451218, 9663676416⟩, 30, [], 30⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 565451218 9663676416 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 490851 (mod 8388608): B = 565460434 (mod 9663676416), clock 30, endpoint 7556510 + 129140163 z. -/
def route133 : Chain :=
  ⟨⟨565460434, 9663676416⟩, 30, [], 30⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 565460434 9663676416 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 492115 (mod 8388608): B = 566916562 (mod 9663676416), clock 30, endpoint 7575968 + 129140163 z. -/
def route134 : Chain :=
  ⟨⟨566916562, 9663676416⟩, 30, [], 30⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 566916562 9663676416 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 492502 (mod 8388608): B = 567362386 (mod 9663676416), clock 30, endpoint 68237327 + 1162261467 z. -/
def route135 : Chain :=
  ⟨⟨567362386, 9663676416⟩, 30, [], 30⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 567362386 9663676416 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 492880 (mod 8388608): B = 567797842 (mod 9663676416), clock 30, endpoint 22763234 + 387420489 z. -/
def route136 : Chain :=
  ⟨⟨567797842, 9663676416⟩, 30, [], 30⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 567797842 9663676416 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 493222 (mod 8388608): B = 568191826 (mod 9663676416), clock 30, endpoint 22779029 + 387420489 z. -/
def route137 : Chain :=
  ⟨⟨568191826, 9663676416⟩, 30, [], 30⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 568191826 9663676416 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 493331 (mod 8388608): B = 568317394 (mod 9663676416), clock 30, endpoint 7594688 + 129140163 z. -/
def route138 : Chain :=
  ⟨⟨568317394, 9663676416⟩, 30, [], 30⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 568317394 9663676416 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 493442 (mod 8388608): B = 568445266 (mod 9663676416), clock 30, endpoint 68367566 + 1162261467 z. -/
def route139 : Chain :=
  ⟨⟨568445266, 9663676416⟩, 30, [], 30⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 568445266 9663676416 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 493876 (mod 8388608): B = 568945234 (mod 9663676416), clock 30, endpoint 22809233 + 387420489 z. -/
def route140 : Chain :=
  ⟨⟨568945234, 9663676416⟩, 30, [], 30⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 568945234 9663676416 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 493893 (mod 8388608): B = 568964818 (mod 9663676416), clock 30, endpoint 2534447 + 43046721 z. -/
def route141 : Chain :=
  ⟨⟨568964818, 9663676416⟩, 30, [], 30⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 568964818 9663676416 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 493937 (mod 8388608): B = 569015506 (mod 9663676416), clock 30, endpoint 205308452 + 3486784401 z. -/
def route142 : Chain :=
  ⟨⟨569015506, 9663676416⟩, 30, [], 30⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 569015506 9663676416 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 494134 (mod 8388608): B = 569242450 (mod 9663676416), clock 30, endpoint 22821149 + 387420489 z. -/
def route143 : Chain :=
  ⟨⟨569242450, 9663676416⟩, 30, [], 30⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 569242450 9663676416 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 494446 (mod 8388608): B = 569601874 (mod 9663676416), clock 30, endpoint 22835558 + 387420489 z. -/
def route144 : Chain :=
  ⟨⟨569601874, 9663676416⟩, 30, [], 30⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 569601874 9663676416 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 494463 (mod 8388608): B = 569621458 (mod 9663676416), clock 30, endpoint 2537372 + 43046721 z. -/
def route145 : Chain :=
  ⟨⟨569621458, 9663676416⟩, 30, [], 30⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 569621458 9663676416 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 494684 (mod 8388608): B = 569876050 (mod 9663676416), clock 30, endpoint 2538506 + 43046721 z. -/
def route146 : Chain :=
  ⟨⟨569876050, 9663676416⟩, 30, [], 30⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 569876050 9663676416 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 495255 (mod 8388608): B = 570533842 (mod 9663676416), clock 30, endpoint 68618765 + 1162261467 z. -/
def route147 : Chain :=
  ⟨⟨570533842, 9663676416⟩, 30, [], 30⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 570533842 9663676416 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 495575 (mod 8388608): B = 570902482 (mod 9663676416), clock 30, endpoint 68663099 + 1162261467 z. -/
def route148 : Chain :=
  ⟨⟨570902482, 9663676416⟩, 30, [], 30⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 570902482 9663676416 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 496244 (mod 8388608): B = 571673170 (mod 9663676416), clock 30, endpoint 68755790 + 1162261467 z. -/
def route149 : Chain :=
  ⟨⟨571673170, 9663676416⟩, 30, [], 30⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 571673170 9663676416 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 496662 (mod 8388608): B = 572154706 (mod 9663676416), clock 30, endpoint 68813705 + 1162261467 z. -/
def route150 : Chain :=
  ⟨⟨572154706, 9663676416⟩, 30, [], 30⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 572154706 9663676416 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 497314 (mod 8388608): B = 572905810 (mod 9663676416), clock 30, endpoint 7656005 + 129140163 z. -/
def route151 : Chain :=
  ⟨⟨572905810, 9663676416⟩, 30, [], 30⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 572905810 9663676416 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 497319 (mod 8388608): B = 572911570 (mod 9663676416), clock 30, endpoint 22968245 + 387420489 z. -/
def route152 : Chain :=
  ⟨⟨572911570, 9663676416⟩, 30, [], 30⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 572911570 9663676416 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 497349 (mod 8388608): B = 572946130 (mod 9663676416), clock 30, endpoint 7656545 + 129140163 z. -/
def route153 : Chain :=
  ⟨⟨572946130, 9663676416⟩, 30, [], 30⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 572946130 9663676416 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 497472 (mod 8388608): B = 573087826 (mod 9663676416), clock 30, endpoint 68925932 + 1162261467 z. -/
def route154 : Chain :=
  ⟨⟨573087826, 9663676416⟩, 30, [], 30⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 573087826 9663676416 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 497906 (mod 8388608): B = 573587794 (mod 9663676416), clock 30, endpoint 68986064 + 1162261467 z. -/
def route155 : Chain :=
  ⟨⟨573587794, 9663676416⟩, 30, [], 30⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 573587794 9663676416 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 498281 (mod 8388608): B = 574019794 (mod 9663676416), clock 30, endpoint 621342191 + 10460353203 z. -/
def route156 : Chain :=
  ⟨⟨574019794, 9663676416⟩, 30, [], 30⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 574019794 9663676416 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 498680 (mod 8388608): B = 574479442 (mod 9663676416), clock 30, endpoint 207279911 + 3486784401 z. -/
def route157 : Chain :=
  ⟨⟨574479442, 9663676416⟩, 30, [], 30⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 574479442 9663676416 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 498770 (mod 8388608): B = 574583122 (mod 9663676416), clock 30, endpoint 69105773 + 1162261467 z. -/
def route158 : Chain :=
  ⟨⟨574583122, 9663676416⟩, 30, [], 30⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 574583122 9663676416 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 498834 (mod 8388608): B = 574656850 (mod 9663676416), clock 30, endpoint 7679405 + 129140163 z. -/
def route159 : Chain :=
  ⟨⟨574656850, 9663676416⟩, 30, [], 30⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 574656850 9663676416 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 499085 (mod 8388608): B = 574946002 (mod 9663676416), clock 30, endpoint 853697 + 14348907 z. -/
def route160 : Chain :=
  ⟨⟨574946002, 9663676416⟩, 30, [], 30⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 574946002 9663676416 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 499365 (mod 8388608): B = 575268562 (mod 9663676416), clock 30, endpoint 2562527 + 43046721 z. -/
def route161 : Chain :=
  ⟨⟨575268562, 9663676416⟩, 30, [], 30⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 575268562 9663676416 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 499518 (mod 8388608): B = 575444818 (mod 9663676416), clock 30, endpoint 7689935 + 129140163 z. -/
def route162 : Chain :=
  ⟨⟨575444818, 9663676416⟩, 30, [], 30⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 575444818 9663676416 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 499934 (mod 8388608): B = 575924050 (mod 9663676416), clock 30, endpoint 207801146 + 3486784401 z. -/
def route163 : Chain :=
  ⟨⟨575924050, 9663676416⟩, 30, [], 30⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 575924050 9663676416 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 500209 (mod 8388608): B = 576240850 (mod 9663676416), clock 30, endpoint 69305150 + 1162261467 z. -/
def route164 : Chain :=
  ⟨⟨576240850, 9663676416⟩, 30, [], 30⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 576240850 9663676416 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 500335 (mod 8388608): B = 576386002 (mod 9663676416), clock 30, endpoint 23107538 + 387420489 z. -/
def route165 : Chain :=
  ⟨⟨576386002, 9663676416⟩, 30, [], 30⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 576386002 9663676416 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 500677 (mod 8388608): B = 576779986 (mod 9663676416), clock 30, endpoint 23123333 + 387420489 z. -/
def route166 : Chain :=
  ⟨⟨576779986, 9663676416⟩, 30, [], 30⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 576779986 9663676416 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 501318 (mod 8388608): B = 577518418 (mod 9663676416), clock 30, endpoint 7717646 + 129140163 z. -/
def route167 : Chain :=
  ⟨⟨577518418, 9663676416⟩, 30, [], 30⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 577518418 9663676416 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 501342 (mod 8388608): B = 577546066 (mod 9663676416), clock 30, endpoint 7718015 + 129140163 z. -/
def route168 : Chain :=
  ⟨⟨577546066, 9663676416⟩, 30, [], 30⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 577546066 9663676416 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 501891 (mod 8388608): B = 578178514 (mod 9663676416), clock 30, endpoint 69538196 + 1162261467 z. -/
def route169 : Chain :=
  ⟨⟨578178514, 9663676416⟩, 30, [], 30⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 578178514 9663676416 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 502039 (mod 8388608): B = 578349010 (mod 9663676416), clock 30, endpoint 23186234 + 387420489 z. -/
def route170 : Chain :=
  ⟨⟨578349010, 9663676416⟩, 30, [], 30⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 578349010 9663676416 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 502104 (mod 8388608): B = 578423890 (mod 9663676416), clock 30, endpoint 69567707 + 1162261467 z. -/
def route171 : Chain :=
  ⟨⟨578423890, 9663676416⟩, 30, [], 30⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 578423890 9663676416 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 502223 (mod 8388608): B = 578560978 (mod 9663676416), clock 30, endpoint 7731578 + 129140163 z. -/
def route172 : Chain :=
  ⟨⟨578560978, 9663676416⟩, 30, [], 30⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 578560978 9663676416 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 502370 (mod 8388608): B = 578730322 (mod 9663676416), clock 30, endpoint 69604562 + 1162261467 z. -/
def route173 : Chain :=
  ⟨⟨578730322, 9663676416⟩, 30, [], 30⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 578730322 9663676416 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 502419 (mod 8388608): B = 578786770 (mod 9663676416), clock 30, endpoint 23203784 + 387420489 z. -/
def route174 : Chain :=
  ⟨⟨578786770, 9663676416⟩, 30, [], 30⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 578786770 9663676416 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 502484 (mod 8388608): B = 578861650 (mod 9663676416), clock 30, endpoint 69620357 + 1162261467 z. -/
def route175 : Chain :=
  ⟨⟨578861650, 9663676416⟩, 30, [], 30⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 578861650 9663676416 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 502702 (mod 8388608): B = 579112786 (mod 9663676416), clock 30, endpoint 69650561 + 1162261467 z. -/
def route176 : Chain :=
  ⟨⟨579112786, 9663676416⟩, 30, [], 30⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 579112786 9663676416 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 502723 (mod 8388608): B = 579136978 (mod 9663676416), clock 30, endpoint 23217824 + 387420489 z. -/
def route177 : Chain :=
  ⟨⟨579136978, 9663676416⟩, 30, [], 30⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 579136978 9663676416 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 503141 (mod 8388608): B = 579618514 (mod 9663676416), clock 30, endpoint 23237129 + 387420489 z. -/
def route178 : Chain :=
  ⟨⟨579618514, 9663676416⟩, 30, [], 30⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 579618514 9663676416 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 503245 (mod 8388608): B = 579738322 (mod 9663676416), clock 30, endpoint 23241932 + 387420489 z. -/
def route179 : Chain :=
  ⟨⟨579738322, 9663676416⟩, 30, [], 30⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 579738322 9663676416 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 503247 (mod 8388608): B = 579740626 (mod 9663676416), clock 30, endpoint 23242025 + 387420489 z. -/
def route180 : Chain :=
  ⟨⟨579740626, 9663676416⟩, 30, [], 30⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 579740626 9663676416 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 503559 (mod 8388608): B = 580100050 (mod 9663676416), clock 30, endpoint 23256434 + 387420489 z. -/
def route181 : Chain :=
  ⟨⟨580100050, 9663676416⟩, 30, [], 30⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 580100050 9663676416 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 503605 (mod 8388608): B = 580153042 (mod 9663676416), clock 30, endpoint 7752854 + 129140163 z. -/
def route182 : Chain :=
  ⟨⟨580153042, 9663676416⟩, 30, [], 30⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 580153042 9663676416 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 503635 (mod 8388608): B = 580187602 (mod 9663676416), clock 30, endpoint 23259944 + 387420489 z. -/
def route183 : Chain :=
  ⟨⟨580187602, 9663676416⟩, 30, [], 30⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 580187602 9663676416 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 503690 (mod 8388608): B = 580250962 (mod 9663676416), clock 30, endpoint 69787451 + 1162261467 z. -/
def route184 : Chain :=
  ⟨⟨580250962, 9663676416⟩, 30, [], 30⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 580250962 9663676416 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 503810 (mod 8388608): B = 580389202 (mod 9663676416), clock 30, endpoint 23268026 + 387420489 z. -/
def route185 : Chain :=
  ⟨⟨580389202, 9663676416⟩, 30, [], 30⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 580389202 9663676416 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 504592 (mod 8388608): B = 581290066 (mod 9663676416), clock 30, endpoint 69912425 + 1162261467 z. -/
def route186 : Chain :=
  ⟨⟨581290066, 9663676416⟩, 30, [], 30⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 581290066 9663676416 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 504619 (mod 8388608): B = 581321170 (mod 9663676416), clock 30, endpoint 69916166 + 1162261467 z. -/
def route187 : Chain :=
  ⟨⟨581321170, 9663676416⟩, 30, [], 30⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 581321170 9663676416 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 505092 (mod 8388608): B = 581866066 (mod 9663676416), clock 30, endpoint 23327234 + 387420489 z. -/
def route188 : Chain :=
  ⟨⟨581866066, 9663676416⟩, 30, [], 30⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 581866066 9663676416 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 505145 (mod 8388608): B = 581927122 (mod 9663676416), clock 30, endpoint 23329682 + 387420489 z. -/
def route189 : Chain :=
  ⟨⟨581927122, 9663676416⟩, 30, [], 30⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 581927122 9663676416 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 505159 (mod 8388608): B = 581943250 (mod 9663676416), clock 30, endpoint 69990986 + 1162261467 z. -/
def route190 : Chain :=
  ⟨⟨581943250, 9663676416⟩, 30, [], 30⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 581943250 9663676416 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 505342 (mod 8388608): B = 582154066 (mod 9663676416), clock 30, endpoint 630147053 + 10460353203 z. -/
def route191 : Chain :=
  ⟨⟨582154066, 9663676416⟩, 30, [], 30⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 582154066 9663676416 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 505608 (mod 8388608): B = 582460498 (mod 9663676416), clock 30, endpoint 630478748 + 10460353203 z. -/
def route192 : Chain :=
  ⟨⟨582460498, 9663676416⟩, 30, [], 30⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 582460498 9663676416 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 505621 (mod 8388608): B = 582475474 (mod 9663676416), clock 30, endpoint 2594630 + 43046721 z. -/
def route193 : Chain :=
  ⟨⟨582475474, 9663676416⟩, 30, [], 30⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 582475474 9663676416 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 505717 (mod 8388608): B = 582586066 (mod 9663676416), clock 30, endpoint 23356100 + 387420489 z. -/
def route194 : Chain :=
  ⟨⟨582586066, 9663676416⟩, 30, [], 30⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 582586066 9663676416 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 505879 (mod 8388608): B = 582772690 (mod 9663676416), clock 30, endpoint 70090742 + 1162261467 z. -/
def route195 : Chain :=
  ⟨⟨582772690, 9663676416⟩, 30, [], 30⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 582772690 9663676416 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 506029 (mod 8388608): B = 582945490 (mod 9663676416), clock 30, endpoint 23370509 + 387420489 z. -/
def route196 : Chain :=
  ⟨⟨582945490, 9663676416⟩, 30, [], 30⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 582945490 9663676416 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 506279 (mod 8388608): B = 583233490 (mod 9663676416), clock 30, endpoint 210438488 + 3486784401 z. -/
def route197 : Chain :=
  ⟨⟨583233490, 9663676416⟩, 30, [], 30⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 583233490 9663676416 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 506463 (mod 8388608): B = 583445458 (mod 9663676416), clock 30, endpoint 210514970 + 3486784401 z. -/
def route198 : Chain :=
  ⟨⟨583445458, 9663676416⟩, 30, [], 30⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 583445458 9663676416 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 507149 (mod 8388608): B = 584235730 (mod 9663676416), clock 30, endpoint 7807412 + 129140163 z. -/
def route199 : Chain :=
  ⟨⟨584235730, 9663676416⟩, 30, [], 30⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 584235730 9663676416 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 507313 (mod 8388608): B = 584424658 (mod 9663676416), clock 30, endpoint 70289426 + 1162261467 z. -/
def route200 : Chain :=
  ⟨⟨584424658, 9663676416⟩, 30, [], 30⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 584424658 9663676416 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 508230 (mod 8388608): B = 585481042 (mod 9663676416), clock 30, endpoint 633748313 + 10460353203 z. -/
def route201 : Chain :=
  ⟨⟨585481042, 9663676416⟩, 30, [], 30⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 585481042 9663676416 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 508562 (mod 8388608): B = 585863506 (mod 9663676416), clock 30, endpoint 70462478 + 1162261467 z. -/
def route202 : Chain :=
  ⟨⟨585863506, 9663676416⟩, 30, [], 30⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 585863506 9663676416 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 508631 (mod 8388608): B = 585942994 (mod 9663676416), clock 30, endpoint 7830227 + 129140163 z. -/
def route203 : Chain :=
  ⟨⟨585942994, 9663676416⟩, 30, [], 30⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 585942994 9663676416 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 508774 (mod 8388608): B = 586107730 (mod 9663676416), clock 30, endpoint 70491851 + 1162261467 z. -/
def route204 : Chain :=
  ⟨⟨586107730, 9663676416⟩, 30, [], 30⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 586107730 9663676416 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 508978 (mod 8388608): B = 586342738 (mod 9663676416), clock 30, endpoint 23506706 + 387420489 z. -/
def route205 : Chain :=
  ⟨⟨586342738, 9663676416⟩, 30, [], 30⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 586342738 9663676416 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 509054 (mod 8388608): B = 586430290 (mod 9663676416), clock 30, endpoint 23510216 + 387420489 z. -/
def route206 : Chain :=
  ⟨⟨586430290, 9663676416⟩, 30, [], 30⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 586430290 9663676416 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 509442 (mod 8388608): B = 586877266 (mod 9663676416), clock 30, endpoint 23528135 + 387420489 z. -/
def route207 : Chain :=
  ⟨⟨586877266, 9663676416⟩, 30, [], 30⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 586877266 9663676416 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 509543 (mod 8388608): B = 586993618 (mod 9663676416), clock 30, endpoint 211795193 + 3486784401 z. -/
def route208 : Chain :=
  ⟨⟨586993618, 9663676416⟩, 30, [], 30⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 586993618 9663676416 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 509864 (mod 8388608): B = 587363410 (mod 9663676416), clock 30, endpoint 70642874 + 1162261467 z. -/
def route209 : Chain :=
  ⟨⟨587363410, 9663676416⟩, 30, [], 30⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 587363410 9663676416 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 509936 (mod 8388608): B = 587446354 (mod 9663676416), clock 30, endpoint 23550950 + 387420489 z. -/
def route210 : Chain :=
  ⟨⟨587446354, 9663676416⟩, 30, [], 30⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 587446354 9663676416 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 510072 (mod 8388608): B = 587603026 (mod 9663676416), clock 30, endpoint 70671692 + 1162261467 z. -/
def route211 : Chain :=
  ⟨⟨587603026, 9663676416⟩, 30, [], 30⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 587603026 9663676416 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 510392 (mod 8388608): B = 587971666 (mod 9663676416), clock 30, endpoint 23572010 + 387420489 z. -/
def route212 : Chain :=
  ⟨⟨587971666, 9663676416⟩, 30, [], 30⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 587971666 9663676416 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 510510 (mod 8388608): B = 588107602 (mod 9663676416), clock 30, endpoint 70732379 + 1162261467 z. -/
def route213 : Chain :=
  ⟨⟨588107602, 9663676416⟩, 30, [], 30⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 588107602 9663676416 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 510746 (mod 8388608): B = 588379474 (mod 9663676416), clock 30, endpoint 70765076 + 1162261467 z. -/
def route214 : Chain :=
  ⟨⟨588379474, 9663676416⟩, 30, [], 30⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 588379474 9663676416 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 511255 (mod 8388608): B = 588965842 (mod 9663676416), clock 30, endpoint 70835600 + 1162261467 z. -/
def route215 : Chain :=
  ⟨⟨588965842, 9663676416⟩, 30, [], 30⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 588965842 9663676416 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 511335 (mod 8388608): B = 589058002 (mod 9663676416), clock 30, endpoint 212540051 + 3486784401 z. -/
def route216 : Chain :=
  ⟨⟨589058002, 9663676416⟩, 30, [], 30⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 589058002 9663676416 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 511338 (mod 8388608): B = 589061458 (mod 9663676416), clock 30, endpoint 70847099 + 1162261467 z. -/
def route217 : Chain :=
  ⟨⟨589061458, 9663676416⟩, 30, [], 30⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 589061458 9663676416 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 511367 (mod 8388608): B = 589094866 (mod 9663676416), clock 30, endpoint 7872347 + 129140163 z. -/
def route218 : Chain :=
  ⟨⟨589094866, 9663676416⟩, 30, [], 30⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 589094866 9663676416 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 511455 (mod 8388608): B = 589196242 (mod 9663676416), clock 30, endpoint 212589929 + 3486784401 z. -/
def route219 : Chain :=
  ⟨⟨589196242, 9663676416⟩, 30, [], 30⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 589196242 9663676416 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 511463 (mod 8388608): B = 589205458 (mod 9663676416), clock 30, endpoint 2624609 + 43046721 z. -/
def route220 : Chain :=
  ⟨⟨589205458, 9663676416⟩, 30, [], 30⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 589205458 9663676416 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 511479 (mod 8388608): B = 589223890 (mod 9663676416), clock 30, endpoint 212599910 + 3486784401 z. -/
def route221 : Chain :=
  ⟨⟨589223890, 9663676416⟩, 30, [], 30⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 589223890 9663676416 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 511595 (mod 8388608): B = 589357522 (mod 9663676416), clock 30, endpoint 7875857 + 129140163 z. -/
def route222 : Chain :=
  ⟨⟨589357522, 9663676416⟩, 30, [], 30⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 589357522 9663676416 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 511823 (mod 8388608): B = 589620178 (mod 9663676416), clock 30, endpoint 7879367 + 129140163 z. -/
def route223 : Chain :=
  ⟨⟨589620178, 9663676416⟩, 30, [], 30⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 589620178 9663676416 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 512022 (mod 8388608): B = 589849426 (mod 9663676416), clock 30, endpoint 70941869 + 1162261467 z. -/
def route224 : Chain :=
  ⟨⟨589849426, 9663676416⟩, 30, [], 30⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 589849426 9663676416 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 512243 (mod 8388608): B = 590104018 (mod 9663676416), clock 30, endpoint 70972490 + 1162261467 z. -/
def route225 : Chain :=
  ⟨⟨590104018, 9663676416⟩, 30, [], 30⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 590104018 9663676416 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 512695 (mod 8388608): B = 590624722 (mod 9663676416), clock 30, endpoint 23678372 + 387420489 z. -/
def route226 : Chain :=
  ⟨⟨590624722, 9663676416⟩, 30, [], 30⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 590624722 9663676416 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 512710 (mod 8388608): B = 590642002 (mod 9663676416), clock 30, endpoint 2631008 + 43046721 z. -/
def route227 : Chain :=
  ⟨⟨590642002, 9663676416⟩, 30, [], 30⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 590642002 9663676416 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 513016 (mod 8388608): B = 590994514 (mod 9663676416), clock 30, endpoint 71079590 + 1162261467 z. -/
def route228 : Chain :=
  ⟨⟨590994514, 9663676416⟩, 30, [], 30⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 590994514 9663676416 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 513075 (mod 8388608): B = 591062482 (mod 9663676416), clock 30, endpoint 23695922 + 387420489 z. -/
def route229 : Chain :=
  ⟨⟨591062482, 9663676416⟩, 30, [], 30⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 591062482 9663676416 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 513282 (mod 8388608): B = 591300946 (mod 9663676416), clock 30, endpoint 71116445 + 1162261467 z. -/
def route230 : Chain :=
  ⟨⟨591300946, 9663676416⟩, 30, [], 30⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 591300946 9663676416 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 513298 (mod 8388608): B = 591319378 (mod 9663676416), clock 30, endpoint 7902074 + 129140163 z. -/
def route231 : Chain :=
  ⟨⟨591319378, 9663676416⟩, 30, [], 30⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 591319378 9663676416 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 513624 (mod 8388608): B = 591694930 (mod 9663676416), clock 30, endpoint 71163830 + 1162261467 z. -/
def route232 : Chain :=
  ⟨⟨591694930, 9663676416⟩, 30, [], 30⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 591694930 9663676416 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 513670 (mod 8388608): B = 591747922 (mod 9663676416), clock 30, endpoint 878645 + 14348907 z. -/
def route233 : Chain :=
  ⟨⟨591747922, 9663676416⟩, 30, [], 30⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 591747922 9663676416 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 513834 (mod 8388608): B = 591936850 (mod 9663676416), clock 30, endpoint 213578777 + 3486784401 z. -/
def route234 : Chain :=
  ⟨⟨591936850, 9663676416⟩, 30, [], 30⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 591936850 9663676416 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 513982 (mod 8388608): B = 592107346 (mod 9663676416), clock 30, endpoint 7912604 + 129140163 z. -/
def route235 : Chain :=
  ⟨⟨592107346, 9663676416⟩, 30, [], 30⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 592107346 9663676416 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 514602 (mod 8388608): B = 592821586 (mod 9663676416), clock 30, endpoint 71299334 + 1162261467 z. -/
def route236 : Chain :=
  ⟨⟨592821586, 9663676416⟩, 30, [], 30⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 592821586 9663676416 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 514899 (mod 8388608): B = 593163730 (mod 9663676416), clock 30, endpoint 214021460 + 3486784401 z. -/
def route237 : Chain :=
  ⟨⟨593163730, 9663676416⟩, 30, [], 30⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 593163730 9663676416 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 515286 (mod 8388608): B = 593609554 (mod 9663676416), clock 30, endpoint 71394104 + 1162261467 z. -/
def route238 : Chain :=
  ⟨⟨593609554, 9663676416⟩, 30, [], 30⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 593609554 9663676416 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 516343 (mod 8388608): B = 594827218 (mod 9663676416), clock 30, endpoint 23846852 + 387420489 z. -/
def route239 : Chain :=
  ⟨⟨594827218, 9663676416⟩, 30, [], 30⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 594827218 9663676416 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 517187 (mod 8388608): B = 595799506 (mod 9663676416), clock 30, endpoint 23885831 + 387420489 z. -/
def route240 : Chain :=
  ⟨⟨595799506, 9663676416⟩, 30, [], 30⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 595799506 9663676416 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 517225 (mod 8388608): B = 595843282 (mod 9663676416), clock 30, endpoint 23887586 + 387420489 z. -/
def route241 : Chain :=
  ⟨⟨595843282, 9663676416⟩, 30, [], 30⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 595843282 9663676416 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 517567 (mod 8388608): B = 596237266 (mod 9663676416), clock 30, endpoint 23903381 + 387420489 z. -/
def route242 : Chain :=
  ⟨⟨596237266, 9663676416⟩, 30, [], 30⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 596237266 9663676416 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 517746 (mod 8388608): B = 596443474 (mod 9663676416), clock 30, endpoint 71734943 + 1162261467 z. -/
def route243 : Chain :=
  ⟨⟨596443474, 9663676416⟩, 30, [], 30⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 596443474 9663676416 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 517784 (mod 8388608): B = 596487250 (mod 9663676416), clock 30, endpoint 71740208 + 1162261467 z. -/
def route244 : Chain :=
  ⟨⟨596487250, 9663676416⟩, 30, [], 30⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 596487250 9663676416 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 517871 (mod 8388608): B = 596587474 (mod 9663676416), clock 30, endpoint 23917421 + 387420489 z. -/
def route245 : Chain :=
  ⟨⟨596587474, 9663676416⟩, 30, [], 30⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 596587474 9663676416 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 518086 (mod 8388608): B = 596835154 (mod 9663676416), clock 30, endpoint 7975784 + 129140163 z. -/
def route246 : Chain :=
  ⟨⟨596835154, 9663676416⟩, 30, [], 30⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 596835154 9663676416 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 518126 (mod 8388608): B = 596881234 (mod 9663676416), clock 30, endpoint 71787593 + 1162261467 z. -/
def route247 : Chain :=
  ⟨⟨596881234, 9663676416⟩, 30, [], 30⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 596881234 9663676416 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 518403 (mod 8388608): B = 597200338 (mod 9663676416), clock 30, endpoint 23941991 + 387420489 z. -/
def route248 : Chain :=
  ⟨⟨597200338, 9663676416⟩, 30, [], 30⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 597200338 9663676416 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 518407 (mod 8388608): B = 597204946 (mod 9663676416), clock 30, endpoint 71826527 + 1162261467 z. -/
def route249 : Chain :=
  ⟨⟨597204946, 9663676416⟩, 30, [], 30⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 597204946 9663676416 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 518582 (mod 8388608): B = 597406546 (mod 9663676416), clock 30, endpoint 71850773 + 1162261467 z. -/
def route250 : Chain :=
  ⟨⟨597406546, 9663676416⟩, 30, [], 30⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 597406546 9663676416 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 518658 (mod 8388608): B = 597494098 (mod 9663676416), clock 30, endpoint 71861303 + 1162261467 z. -/
def route251 : Chain :=
  ⟨⟨597494098, 9663676416⟩, 30, [], 30⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 597494098 9663676416 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 518707 (mod 8388608): B = 597550546 (mod 9663676416), clock 30, endpoint 23956031 + 387420489 z. -/
def route252 : Chain :=
  ⟨⟨597550546, 9663676416⟩, 30, [], 30⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 597550546 9663676416 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 518738 (mod 8388608): B = 597586258 (mod 9663676416), clock 30, endpoint 215617160 + 3486784401 z. -/
def route253 : Chain :=
  ⟨⟨597586258, 9663676416⟩, 30, [], 30⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 597586258 9663676416 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 519535 (mod 8388608): B = 598504402 (mod 9663676416), clock 30, endpoint 23994272 + 387420489 z. -/
def route254 : Chain :=
  ⟨⟨598504402, 9663676416⟩, 30, [], 30⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 598504402 9663676416 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 519623 (mod 8388608): B = 598605778 (mod 9663676416), clock 30, endpoint 71995007 + 1162261467 z. -/
def route255 : Chain :=
  ⟨⟨598605778, 9663676416⟩, 30, [], 30⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 598605778 9663676416 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 519779 (mod 8388608): B = 598785490 (mod 9663676416), clock 30, endpoint 8001848 + 129140163 z. -/
def route256 : Chain :=
  ⟨⟨598785490, 9663676416⟩, 30, [], 30⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 598785490 9663676416 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 520333 (mod 8388608): B = 599423698 (mod 9663676416), clock 30, endpoint 24031127 + 387420489 z. -/
def route257 : Chain :=
  ⟨⟨599423698, 9663676416⟩, 30, [], 30⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 599423698 9663676416 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 520424 (mod 8388608): B = 599528530 (mod 9663676416), clock 30, endpoint 72105986 + 1162261467 z. -/
def route258 : Chain :=
  ⟨⟨599528530, 9663676416⟩, 30, [], 30⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 599528530 9663676416 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 520451 (mod 8388608): B = 599559634 (mod 9663676416), clock 30, endpoint 72109727 + 1162261467 z. -/
def route259 : Chain :=
  ⟨⟨599559634, 9663676416⟩, 30, [], 30⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 599559634 9663676416 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 520634 (mod 8388608): B = 599770450 (mod 9663676416), clock 30, endpoint 216405245 + 3486784401 z. -/
def route260 : Chain :=
  ⟨⟨599770450, 9663676416⟩, 30, [], 30⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 599770450 9663676416 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 521174 (mod 8388608): B = 600392530 (mod 9663676416), clock 30, endpoint 649889102 + 10460353203 z. -/
def route261 : Chain :=
  ⟨⟨600392530, 9663676416⟩, 30, [], 30⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 600392530 9663676416 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 522297 (mod 8388608): B = 601686226 (mod 9663676416), clock 30, endpoint 8040611 + 129140163 z. -/
def route262 : Chain :=
  ⟨⟨601686226, 9663676416⟩, 30, [], 30⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 601686226 9663676416 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 522405 (mod 8388608): B = 601810642 (mod 9663676416), clock 30, endpoint 72380459 + 1162261467 z. -/
def route263 : Chain :=
  ⟨⟨601810642, 9663676416⟩, 30, [], 30⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 601810642 9663676416 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 522501 (mod 8388608): B = 601921234 (mod 9663676416), clock 30, endpoint 8043752 + 129140163 z. -/
def route264 : Chain :=
  ⟨⟨601921234, 9663676416⟩, 30, [], 30⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 601921234 9663676416 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 522656 (mod 8388608): B = 602099794 (mod 9663676416), clock 30, endpoint 72415235 + 1162261467 z. -/
def route265 : Chain :=
  ⟨⟨602099794, 9663676416⟩, 30, [], 30⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 602099794 9663676416 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 522770 (mod 8388608): B = 602231122 (mod 9663676416), clock 30, endpoint 72431030 + 1162261467 z. -/
def route266 : Chain :=
  ⟨⟨602231122, 9663676416⟩, 30, [], 30⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 602231122 9663676416 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 523288 (mod 8388608): B = 602827858 (mod 9663676416), clock 30, endpoint 217508399 + 3486784401 z. -/
def route267 : Chain :=
  ⟨⟨602827858, 9663676416⟩, 30, [], 30⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 602827858 9663676416 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 523587 (mod 8388608): B = 603172306 (mod 9663676416), clock 30, endpoint 217632683 + 3486784401 z. -/
def route268 : Chain :=
  ⟨⟨603172306, 9663676416⟩, 30, [], 30⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 603172306 9663676416 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 523601 (mod 8388608): B = 603188434 (mod 9663676416), clock 30, endpoint 72546167 + 1162261467 z. -/
def route269 : Chain :=
  ⟨⟨603188434, 9663676416⟩, 30, [], 30⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 603188434 9663676416 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 523784 (mod 8388608): B = 603399250 (mod 9663676416), clock 30, endpoint 24190508 + 387420489 z. -/
def route270 : Chain :=
  ⟨⟨603399250, 9663676416⟩, 30, [], 30⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 603399250 9663676416 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 524121 (mod 8388608): B = 603787474 (mod 9663676416), clock 30, endpoint 8068691 + 129140163 z. -/
def route271 : Chain :=
  ⟨⟨603787474, 9663676416⟩, 30, [], 30⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 603787474 9663676416 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 524213 (mod 8388608): B = 603893458 (mod 9663676416), clock 30, endpoint 72630962 + 1162261467 z. -/
def route272 : Chain :=
  ⟨⟨603893458, 9663676416⟩, 30, [], 30⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 603893458 9663676416 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 524399 (mod 8388608): B = 604107730 (mod 9663676416), clock 30, endpoint 72656732 + 1162261467 z. -/
def route273 : Chain :=
  ⟨⟨604107730, 9663676416⟩, 30, [], 30⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 604107730 9663676416 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 524432 (mod 8388608): B = 604145746 (mod 9663676416), clock 30, endpoint 8073479 + 129140163 z. -/
def route274 : Chain :=
  ⟨⟨604145746, 9663676416⟩, 30, [], 30⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 604145746 9663676416 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 524867 (mod 8388608): B = 604646866 (mod 9663676416), clock 30, endpoint 72721577 + 1162261467 z. -/
def route275 : Chain :=
  ⟨⟨604646866, 9663676416⟩, 30, [], 30⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 604646866 9663676416 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 525082 (mod 8388608): B = 604894546 (mod 9663676416), clock 30, endpoint 218254088 + 3486784401 z. -/
def route276 : Chain :=
  ⟨⟨604894546, 9663676416⟩, 30, [], 30⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 604894546 9663676416 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 525160 (mod 8388608): B = 604984402 (mod 9663676416), clock 30, endpoint 24254057 + 387420489 z. -/
def route277 : Chain :=
  ⟨⟨604984402, 9663676416⟩, 30, [], 30⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 604984402 9663676416 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 525177 (mod 8388608): B = 605003986 (mod 9663676416), clock 30, endpoint 898328 + 14348907 z. -/
def route278 : Chain :=
  ⟨⟨605003986, 9663676416⟩, 30, [], 30⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 605003986 9663676416 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 525202 (mod 8388608): B = 605032786 (mod 9663676416), clock 30, endpoint 72767990 + 1162261467 z. -/
def route279 : Chain :=
  ⟨⟨605032786, 9663676416⟩, 30, [], 30⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 605032786 9663676416 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 525679 (mod 8388608): B = 605582290 (mod 9663676416), clock 30, endpoint 8092676 + 129140163 z. -/
def route280 : Chain :=
  ⟨⟨605582290, 9663676416⟩, 30, [], 30⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 605582290 9663676416 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 525700 (mod 8388608): B = 605606482 (mod 9663676416), clock 30, endpoint 218510966 + 3486784401 z. -/
def route281 : Chain :=
  ⟨⟨605606482, 9663676416⟩, 30, [], 30⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 605606482 9663676416 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 525957 (mod 8388608): B = 605902546 (mod 9663676416), clock 30, endpoint 24290867 + 387420489 z. -/
def route282 : Chain :=
  ⟨⟨605902546, 9663676416⟩, 30, [], 30⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 605902546 9663676416 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 526171 (mod 8388608): B = 606149074 (mod 9663676416), clock 30, endpoint 218706743 + 3486784401 z. -/
def route283 : Chain :=
  ⟨⟨606149074, 9663676416⟩, 30, [], 30⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 606149074 9663676416 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 526203 (mod 8388608): B = 606185938 (mod 9663676416), clock 30, endpoint 900083 + 14348907 z. -/
def route284 : Chain :=
  ⟨⟨606185938, 9663676416⟩, 30, [], 30⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 606185938 9663676416 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 526287 (mod 8388608): B = 606282706 (mod 9663676416), clock 30, endpoint 8102036 + 129140163 z. -/
def route285 : Chain :=
  ⟨⟨606282706, 9663676416⟩, 30, [], 30⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 606282706 9663676416 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 526403 (mod 8388608): B = 606416338 (mod 9663676416), clock 30, endpoint 72934391 + 1162261467 z. -/
def route286 : Chain :=
  ⟨⟨606416338, 9663676416⟩, 30, [], 30⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 606416338 9663676416 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 526783 (mod 8388608): B = 606854098 (mod 9663676416), clock 30, endpoint 72987041 + 1162261467 z. -/
def route287 : Chain :=
  ⟨⟨606854098, 9663676416⟩, 30, [], 30⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 606854098 9663676416 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 527015 (mod 8388608): B = 607121362 (mod 9663676416), clock 30, endpoint 219057554 + 3486784401 z. -/
def route288 : Chain :=
  ⟨⟨607121362, 9663676416⟩, 30, [], 30⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 607121362 9663676416 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 527311 (mod 8388608): B = 607462354 (mod 9663676416), clock 30, endpoint 219180593 + 3486784401 z. -/
def route289 : Chain :=
  ⟨⟨607462354, 9663676416⟩, 30, [], 30⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 607462354 9663676416 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 527729 (mod 8388608): B = 607943890 (mod 9663676416), clock 30, endpoint 24372704 + 387420489 z. -/
def route290 : Chain :=
  ⟨⟨607943890, 9663676416⟩, 30, [], 30⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 607943890 9663676416 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 529064 (mod 8388608): B = 609481810 (mod 9663676416), clock 30, endpoint 24434360 + 387420489 z. -/
def route291 : Chain :=
  ⟨⟨609481810, 9663676416⟩, 30, [], 30⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 609481810 9663676416 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 529598 (mod 8388608): B = 610096978 (mod 9663676416), clock 30, endpoint 24459023 + 387420489 z. -/
def route292 : Chain :=
  ⟨⟨610096978, 9663676416⟩, 30, [], 30⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 610096978 9663676416 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 529608 (mod 8388608): B = 610108498 (mod 9663676416), clock 30, endpoint 73378451 + 1162261467 z. -/
def route293 : Chain :=
  ⟨⟨610108498, 9663676416⟩, 30, [], 30⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 610108498 9663676416 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 529662 (mod 8388608): B = 610170706 (mod 9663676416), clock 30, endpoint 8153993 + 129140163 z. -/
def route294 : Chain :=
  ⟨⟨610170706, 9663676416⟩, 30, [], 30⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 610170706 9663676416 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 529766 (mod 8388608): B = 610290514 (mod 9663676416), clock 30, endpoint 24466781 + 387420489 z. -/
def route295 : Chain :=
  ⟨⟨610290514, 9663676416⟩, 30, [], 30⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 610290514 9663676416 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 530686 (mod 8388608): B = 611350354 (mod 9663676416), clock 30, endpoint 220583432 + 3486784401 z. -/
def route296 : Chain :=
  ⟨⟨611350354, 9663676416⟩, 30, [], 30⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 611350354 9663676416 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 531357 (mod 8388608): B = 612123346 (mod 9663676416), clock 30, endpoint 2726696 + 43046721 z. -/
def route297 : Chain :=
  ⟨⟨612123346, 9663676416⟩, 30, [], 30⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 612123346 9663676416 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 531598 (mod 8388608): B = 612400978 (mod 9663676416), clock 30, endpoint 220962512 + 3486784401 z. -/
def route298 : Chain :=
  ⟨⟨612400978, 9663676416⟩, 30, [], 30⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 612400978 9663676416 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 532091 (mod 8388608): B = 612968914 (mod 9663676416), clock 30, endpoint 8191388 + 129140163 z. -/
def route299 : Chain :=
  ⟨⟨612968914, 9663676416⟩, 30, [], 30⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 612968914 9663676416 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 532186 (mod 8388608): B = 613078354 (mod 9663676416), clock 30, endpoint 221206916 + 3486784401 z. -/
def route300 : Chain :=
  ⟨⟨613078354, 9663676416⟩, 30, [], 30⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 613078354 9663676416 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 532208 (mod 8388608): B = 613103698 (mod 9663676416), clock 30, endpoint 8193188 + 129140163 z. -/
def route301 : Chain :=
  ⟨⟨613103698, 9663676416⟩, 30, [], 30⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 613103698 9663676416 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 532550 (mod 8388608): B = 613497682 (mod 9663676416), clock 30, endpoint 8198453 + 129140163 z. -/
def route302 : Chain :=
  ⟨⟨613497682, 9663676416⟩, 30, [], 30⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 613497682 9663676416 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 532595 (mod 8388608): B = 613549522 (mod 9663676416), clock 30, endpoint 73792307 + 1162261467 z. -/
def route303 : Chain :=
  ⟨⟨613549522, 9663676416⟩, 30, [], 30⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 613549522 9663676416 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 532612 (mod 8388608): B = 613569106 (mod 9663676416), clock 30, endpoint 73794665 + 1162261467 z. -/
def route304 : Chain :=
  ⟨⟨613569106, 9663676416⟩, 30, [], 30⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 613569106 9663676416 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 532639 (mod 8388608): B = 613600210 (mod 9663676416), clock 30, endpoint 24599468 + 387420489 z. -/
def route305 : Chain :=
  ⟨⟨613600210, 9663676416⟩, 30, [], 30⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 613600210 9663676416 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 532745 (mod 8388608): B = 613722322 (mod 9663676416), clock 30, endpoint 24604364 + 387420489 z. -/
def route306 : Chain :=
  ⟨⟨613722322, 9663676416⟩, 30, [], 30⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 613722322 9663676416 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 533019 (mod 8388608): B = 614037970 (mod 9663676416), clock 30, endpoint 24617018 + 387420489 z. -/
def route307 : Chain :=
  ⟨⟨614037970, 9663676416⟩, 30, [], 30⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 614037970 9663676416 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 533075 (mod 8388608): B = 614102482 (mod 9663676416), clock 30, endpoint 73858817 + 1162261467 z. -/
def route308 : Chain :=
  ⟨⟨614102482, 9663676416⟩, 30, [], 30⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 614102482 9663676416 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 533702 (mod 8388608): B = 614824786 (mod 9663676416), clock 30, endpoint 24648563 + 387420489 z. -/
def route309 : Chain :=
  ⟨⟨614824786, 9663676416⟩, 30, [], 30⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 614824786 9663676416 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 533751 (mod 8388608): B = 614881234 (mod 9663676416), clock 30, endpoint 2738981 + 43046721 z. -/
def route310 : Chain :=
  ⟨⟨614881234, 9663676416⟩, 30, [], 30⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 614881234 9663676416 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 533783 (mod 8388608): B = 614918098 (mod 9663676416), clock 30, endpoint 73956908 + 1162261467 z. -/
def route311 : Chain :=
  ⟨⟨614918098, 9663676416⟩, 30, [], 30⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 614918098 9663676416 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 534239 (mod 8388608): B = 615443410 (mod 9663676416), clock 30, endpoint 74020088 + 1162261467 z. -/
def route312 : Chain :=
  ⟨⟨615443410, 9663676416⟩, 30, [], 30⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 615443410 9663676416 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 534273 (mod 8388608): B = 615482578 (mod 9663676416), clock 30, endpoint 24674933 + 387420489 z. -/
def route313 : Chain :=
  ⟨⟨615482578, 9663676416⟩, 30, [], 30⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 615482578 9663676416 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 534376 (mod 8388608): B = 615601234 (mod 9663676416), clock 30, endpoint 74039069 + 1162261467 z. -/
def route314 : Chain :=
  ⟨⟨615601234, 9663676416⟩, 30, [], 30⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 615601234 9663676416 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 534414 (mod 8388608): B = 615645010 (mod 9663676416), clock 30, endpoint 74044334 + 1162261467 z. -/
def route315 : Chain :=
  ⟨⟨615645010, 9663676416⟩, 30, [], 30⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 615645010 9663676416 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 534418 (mod 8388608): B = 615649618 (mod 9663676416), clock 30, endpoint 222134663 + 3486784401 z. -/
def route316 : Chain :=
  ⟨⟨615649618, 9663676416⟩, 30, [], 30⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 615649618 9663676416 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 534549 (mod 8388608): B = 615800530 (mod 9663676416), clock 30, endpoint 2743076 + 43046721 z. -/
def route317 : Chain :=
  ⟨⟨615800530, 9663676416⟩, 30, [], 30⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 615800530 9663676416 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 534570 (mod 8388608): B = 615824722 (mod 9663676416), clock 30, endpoint 222197843 + 3486784401 z. -/
def route318 : Chain :=
  ⟨⟨615824722, 9663676416⟩, 30, [], 30⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 615824722 9663676416 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 534607 (mod 8388608): B = 615867346 (mod 9663676416), clock 30, endpoint 24690359 + 387420489 z. -/
def route319 : Chain :=
  ⟨⟨615867346, 9663676416⟩, 30, [], 30⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 615867346 9663676416 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 534733 (mod 8388608): B = 616012498 (mod 9663676416), clock 30, endpoint 74088533 + 1162261467 z. -/
def route320 : Chain :=
  ⟨⟨616012498, 9663676416⟩, 30, [], 30⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 616012498 9663676416 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 534949 (mod 8388608): B = 616261330 (mod 9663676416), clock 30, endpoint 24706154 + 387420489 z. -/
def route321 : Chain :=
  ⟨⟨616261330, 9663676416⟩, 30, [], 30⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 616261330 9663676416 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 535582 (mod 8388608): B = 616990546 (mod 9663676416), clock 30, endpoint 74206163 + 1162261467 z. -/
def route322 : Chain :=
  ⟨⟨616990546, 9663676416⟩, 30, [], 30⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 616990546 9663676416 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 535597 (mod 8388608): B = 617007826 (mod 9663676416), clock 30, endpoint 8245361 + 129140163 z. -/
def route323 : Chain :=
  ⟨⟨617007826, 9663676416⟩, 30, [], 30⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 617007826 9663676416 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 536023 (mod 8388608): B = 617498578 (mod 9663676416), clock 30, endpoint 668405378 + 10460353203 z. -/
def route324 : Chain :=
  ⟨⟨617498578, 9663676416⟩, 30, [], 30⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 617498578 9663676416 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 536759 (mod 8388608): B = 618346450 (mod 9663676416), clock 30, endpoint 2007969446 + 31381059609 z. -/
def route325 : Chain :=
  ⟨⟨618346450, 9663676416⟩, 30, [], 30⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 618346450 9663676416 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 537285 (mod 8388608): B = 618952402 (mod 9663676416), clock 30, endpoint 2757116 + 43046721 z. -/
def route326 : Chain :=
  ⟨⟨618952402, 9663676416⟩, 30, [], 30⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 618952402 9663676416 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 537635 (mod 8388608): B = 619355602 (mod 9663676416), clock 30, endpoint 8276735 + 129140163 z. -/
def route327 : Chain :=
  ⟨⟨619355602, 9663676416⟩, 30, [], 30⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 619355602 9663676416 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 538027 (mod 8388608): B = 619807186 (mod 9663676416), clock 30, endpoint 24848309 + 387420489 z. -/
def route328 : Chain :=
  ⟨⟨619807186, 9663676416⟩, 30, [], 30⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 619807186 9663676416 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 538191 (mod 8388608): B = 619996114 (mod 9663676416), clock 30, endpoint 74567648 + 1162261467 z. -/
def route329 : Chain :=
  ⟨⟨619996114, 9663676416⟩, 30, [], 30⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 619996114 9663676416 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 538431 (mod 8388608): B = 620272594 (mod 9663676416), clock 30, endpoint 223802696 + 3486784401 z. -/
def route330 : Chain :=
  ⟨⟨620272594, 9663676416⟩, 30, [], 30⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 620272594 9663676416 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 538489 (mod 8388608): B = 620339410 (mod 9663676416), clock 30, endpoint 8289884 + 129140163 z. -/
def route331 : Chain :=
  ⟨⟨620339410, 9663676416⟩, 30, [], 30⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 620339410 9663676416 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 538585 (mod 8388608): B = 620450002 (mod 9663676416), clock 30, endpoint 8291360 + 129140163 z. -/
def route332 : Chain :=
  ⟨⟨620450002, 9663676416⟩, 30, [], 30⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 620450002 9663676416 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 538747 (mod 8388608): B = 620636626 (mod 9663676416), clock 30, endpoint 24881561 + 387420489 z. -/
def route333 : Chain :=
  ⟨⟨620636626, 9663676416⟩, 30, [], 30⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 620636626 9663676416 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 539143 (mod 8388608): B = 621092818 (mod 9663676416), clock 30, endpoint 224098643 + 3486784401 z. -/
def route334 : Chain :=
  ⟨⟨621092818, 9663676416⟩, 30, [], 30⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 621092818 9663676416 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 539269 (mod 8388608): B = 621237970 (mod 9663676416), clock 30, endpoint 8301890 + 129140163 z. -/
def route335 : Chain :=
  ⟨⟨621237970, 9663676416⟩, 30, [], 30⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 621237970 9663676416 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 540079 (mod 8388608): B = 622171090 (mod 9663676416), clock 30, endpoint 24943079 + 387420489 z. -/
def route336 : Chain :=
  ⟨⟨622171090, 9663676416⟩, 30, [], 30⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 622171090 9663676416 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 540171 (mod 8388608): B = 622277074 (mod 9663676416), clock 30, endpoint 24947327 + 387420489 z. -/
def route337 : Chain :=
  ⟨⟨622277074, 9663676416⟩, 30, [], 30⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 622277074 9663676416 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 540478 (mod 8388608): B = 622630738 (mod 9663676416), clock 30, endpoint 74884520 + 1162261467 z. -/
def route338 : Chain :=
  ⟨⟨622630738, 9663676416⟩, 30, [], 30⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 622630738 9663676416 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 540606 (mod 8388608): B = 622778194 (mod 9663676416), clock 30, endpoint 8322473 + 129140163 z. -/
def route339 : Chain :=
  ⟨⟨622778194, 9663676416⟩, 30, [], 30⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 622778194 9663676416 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 540720 (mod 8388608): B = 622909522 (mod 9663676416), clock 30, endpoint 8324228 + 129140163 z. -/
def route340 : Chain :=
  ⟨⟨622909522, 9663676416⟩, 30, [], 30⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 622909522 9663676416 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 540992 (mod 8388608): B = 623222866 (mod 9663676416), clock 30, endpoint 24985244 + 387420489 z. -/
def route341 : Chain :=
  ⟨⟨623222866, 9663676416⟩, 30, [], 30⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 623222866 9663676416 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 541093 (mod 8388608): B = 623339218 (mod 9663676416), clock 30, endpoint 8329970 + 129140163 z. -/
def route342 : Chain :=
  ⟨⟨623339218, 9663676416⟩, 30, [], 30⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 623339218 9663676416 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 541186 (mod 8388608): B = 623446354 (mod 9663676416), clock 30, endpoint 74982611 + 1162261467 z. -/
def route343 : Chain :=
  ⟨⟨623446354, 9663676416⟩, 30, [], 30⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 623446354 9663676416 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 541288 (mod 8388608): B = 623563858 (mod 9663676416), clock 30, endpoint 24998915 + 387420489 z. -/
def route344 : Chain :=
  ⟨⟨623563858, 9663676416⟩, 30, [], 30⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 623563858 9663676416 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 541528 (mod 8388608): B = 623840338 (mod 9663676416), clock 30, endpoint 75029996 + 1162261467 z. -/
def route345 : Chain :=
  ⟨⟨623840338, 9663676416⟩, 30, [], 30⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 623840338 9663676416 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 541954 (mod 8388608): B = 624331090 (mod 9663676416), clock 30, endpoint 675801164 + 10460353203 z. -/
def route346 : Chain :=
  ⟨⟨624331090, 9663676416⟩, 30, [], 30⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 624331090 9663676416 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 542022 (mod 8388608): B = 624409426 (mod 9663676416), clock 30, endpoint 75098441 + 1162261467 z. -/
def route347 : Chain :=
  ⟨⟨624409426, 9663676416⟩, 30, [], 30⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 624409426 9663676416 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 542117 (mod 8388608): B = 624518866 (mod 9663676416), clock 30, endpoint 225334811 + 3486784401 z. -/
def route348 : Chain :=
  ⟨⟨624518866, 9663676416⟩, 30, [], 30⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 624518866 9663676416 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 542420 (mod 8388608): B = 624867922 (mod 9663676416), clock 30, endpoint 75153584 + 1162261467 z. -/
def route349 : Chain :=
  ⟨⟨624867922, 9663676416⟩, 30, [], 30⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 624867922 9663676416 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 543006 (mod 8388608): B = 625542994 (mod 9663676416), clock 30, endpoint 25078259 + 387420489 z. -/
def route350 : Chain :=
  ⟨⟨625542994, 9663676416⟩, 30, [], 30⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 625542994 9663676416 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 543071 (mod 8388608): B = 625617874 (mod 9663676416), clock 30, endpoint 75243782 + 1162261467 z. -/
def route351 : Chain :=
  ⟨⟨625617874, 9663676416⟩, 30, [], 30⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 625617874 9663676416 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 543154 (mod 8388608): B = 625713490 (mod 9663676416), clock 30, endpoint 75255281 + 1162261467 z. -/
def route352 : Chain :=
  ⟨⟨625713490, 9663676416⟩, 30, [], 30⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 625713490 9663676416 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 543223 (mod 8388608): B = 625792978 (mod 9663676416), clock 30, endpoint 75264842 + 1162261467 z. -/
def route353 : Chain :=
  ⟨⟨625792978, 9663676416⟩, 30, [], 30⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 625792978 9663676416 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 543599 (mod 8388608): B = 626226130 (mod 9663676416), clock 30, endpoint 25105646 + 387420489 z. -/
def route354 : Chain :=
  ⟨⟨626226130, 9663676416⟩, 30, [], 30⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 626226130 9663676416 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 543783 (mod 8388608): B = 626438098 (mod 9663676416), clock 30, endpoint 75342431 + 1162261467 z. -/
def route355 : Chain :=
  ⟨⟨626438098, 9663676416⟩, 30, [], 30⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 626438098 9663676416 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 543892 (mod 8388608): B = 626563666 (mod 9663676416), clock 30, endpoint 75357533 + 1162261467 z. -/
def route356 : Chain :=
  ⟨⟨626563666, 9663676416⟩, 30, [], 30⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 626563666 9663676416 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 544910 (mod 8388608): B = 627736402 (mod 9663676416), clock 30, endpoint 75498581 + 1162261467 z. -/
def route357 : Chain :=
  ⟨⟨627736402, 9663676416⟩, 30, [], 30⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 627736402 9663676416 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 545076 (mod 8388608): B = 627927634 (mod 9663676416), clock 30, endpoint 8391287 + 129140163 z. -/
def route358 : Chain :=
  ⟨⟨627927634, 9663676416⟩, 30, [], 30⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 627927634 9663676416 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 545098 (mod 8388608): B = 627952978 (mod 9663676416), clock 30, endpoint 75524627 + 1162261467 z. -/
def route359 : Chain :=
  ⟨⟨627952978, 9663676416⟩, 30, [], 30⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 627952978 9663676416 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 545763 (mod 8388608): B = 628719058 (mod 9663676416), clock 30, endpoint 2800622 + 43046721 z. -/
def route360 : Chain :=
  ⟨⟨628719058, 9663676416⟩, 30, [], 30⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 628719058 9663676416 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 545815 (mod 8388608): B = 628778962 (mod 9663676416), clock 30, endpoint 680615723 + 10460353203 z. -/
def route361 : Chain :=
  ⟨⟨628778962, 9663676416⟩, 30, [], 30⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 628778962 9663676416 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 546114 (mod 8388608): B = 629123410 (mod 9663676416), clock 30, endpoint 25221800 + 387420489 z. -/
def route362 : Chain :=
  ⟨⟨629123410, 9663676416⟩, 30, [], 30⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 629123410 9663676416 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 546974 (mod 8388608): B = 630114130 (mod 9663676416), clock 30, endpoint 227353655 + 3486784401 z. -/
def route363 : Chain :=
  ⟨⟨630114130, 9663676416⟩, 30, [], 30⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 630114130 9663676416 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 547582 (mod 8388608): B = 630814546 (mod 9663676416), clock 30, endpoint 227606375 + 3486784401 z. -/
def route364 : Chain :=
  ⟨⟨630814546, 9663676416⟩, 30, [], 30⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 630814546 9663676416 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 547923 (mod 8388608): B = 631207378 (mod 9663676416), clock 30, endpoint 8435117 + 129140163 z. -/
def route365 : Chain :=
  ⟨⟨631207378, 9663676416⟩, 30, [], 30⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 631207378 9663676416 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 548019 (mod 8388608): B = 631317970 (mod 9663676416), clock 30, endpoint 75929339 + 1162261467 z. -/
def route366 : Chain :=
  ⟨⟨631317970, 9663676416⟩, 30, [], 30⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 631317970 9663676416 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 548166 (mod 8388608): B = 631487314 (mod 9663676416), clock 30, endpoint 25316570 + 387420489 z. -/
def route367 : Chain :=
  ⟨⟨631487314, 9663676416⟩, 30, [], 30⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 631487314 9663676416 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 548395 (mod 8388608): B = 631751122 (mod 9663676416), clock 30, endpoint 25327145 + 387420489 z. -/
def route368 : Chain :=
  ⟨⟨631751122, 9663676416⟩, 30, [], 30⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 631751122 9663676416 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 548703 (mod 8388608): B = 632105938 (mod 9663676416), clock 30, endpoint 76024109 + 1162261467 z. -/
def route369 : Chain :=
  ⟨⟨632105938, 9663676416⟩, 30, [], 30⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 632105938 9663676416 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 548805 (mod 8388608): B = 632223442 (mod 9663676416), clock 30, endpoint 25346081 + 387420489 z. -/
def route370 : Chain :=
  ⟨⟨632223442, 9663676416⟩, 30, [], 30⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 632223442 9663676416 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 548817 (mod 8388608): B = 632237266 (mod 9663676416), clock 30, endpoint 76039904 + 1162261467 z. -/
def route371 : Chain :=
  ⟨⟨632237266, 9663676416⟩, 30, [], 30⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 632237266 9663676416 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 549486 (mod 8388608): B = 633007954 (mod 9663676416), clock 30, endpoint 76132595 + 1162261467 z. -/
def route372 : Chain :=
  ⟨⟨633007954, 9663676416⟩, 30, [], 30⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 633007954 9663676416 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 549535 (mod 8388608): B = 633064402 (mod 9663676416), clock 30, endpoint 25379795 + 387420489 z. -/
def route373 : Chain :=
  ⟨⟨633064402, 9663676416⟩, 30, [], 30⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 633064402 9663676416 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 549953 (mod 8388608): B = 633545938 (mod 9663676416), clock 30, endpoint 25399100 + 387420489 z. -/
def route374 : Chain :=
  ⟨⟨633545938, 9663676416⟩, 30, [], 30⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 633545938 9663676416 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 550018 (mod 8388608): B = 633620818 (mod 9663676416), clock 30, endpoint 76206305 + 1162261467 z. -/
def route375 : Chain :=
  ⟨⟨633620818, 9663676416⟩, 30, [], 30⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 633620818 9663676416 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 550208 (mod 8388608): B = 633839698 (mod 9663676416), clock 30, endpoint 76232630 + 1162261467 z. -/
def route376 : Chain :=
  ⟨⟨633839698, 9663676416⟩, 30, [], 30⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 633839698 9663676416 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 550826 (mod 8388608): B = 634551634 (mod 9663676416), clock 30, endpoint 228954764 + 3486784401 z. -/
def route377 : Chain :=
  ⟨⟨634551634, 9663676416⟩, 30, [], 30⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 634551634 9663676416 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 551085 (mod 8388608): B = 634850002 (mod 9663676416), clock 30, endpoint 25451381 + 387420489 z. -/
def route378 : Chain :=
  ⟨⟨634850002, 9663676416⟩, 30, [], 30⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 634850002 9663676416 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 551306 (mod 8388608): B = 635104594 (mod 9663676416), clock 30, endpoint 25461587 + 387420489 z. -/
def route379 : Chain :=
  ⟨⟨635104594, 9663676416⟩, 30, [], 30⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 635104594 9663676416 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 551397 (mod 8388608): B = 635209426 (mod 9663676416), clock 30, endpoint 25465790 + 387420489 z. -/
def route380 : Chain :=
  ⟨⟨635209426, 9663676416⟩, 30, [], 30⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 635209426 9663676416 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 551407 (mod 8388608): B = 635220946 (mod 9663676416), clock 30, endpoint 2829584 + 43046721 z. -/
def route381 : Chain :=
  ⟨⟨635220946, 9663676416⟩, 30, [], 30⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 635220946 9663676416 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 551990 (mod 8388608): B = 635892562 (mod 9663676416), clock 30, endpoint 25493177 + 387420489 z. -/
def route382 : Chain :=
  ⟨⟨635892562, 9663676416⟩, 30, [], 30⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 635892562 9663676416 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 552099 (mod 8388608): B = 636018130 (mod 9663676416), clock 30, endpoint 8499404 + 129140163 z. -/
def route383 : Chain :=
  ⟨⟨636018130, 9663676416⟩, 30, [], 30⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 636018130 9663676416 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 552109 (mod 8388608): B = 636029650 (mod 9663676416), clock 30, endpoint 25498673 + 387420489 z. -/
def route384 : Chain :=
  ⟨⟨636029650, 9663676416⟩, 30, [], 30⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 636029650 9663676416 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 552319 (mod 8388608): B = 636271570 (mod 9663676416), clock 30, endpoint 2834264 + 43046721 z. -/
def route385 : Chain :=
  ⟨⟨636271570, 9663676416⟩, 30, [], 30⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 636271570 9663676416 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 552419 (mod 8388608): B = 636386770 (mod 9663676416), clock 30, endpoint 25512995 + 387420489 z. -/
def route386 : Chain :=
  ⟨⟨636386770, 9663676416⟩, 30, [], 30⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 636386770 9663676416 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 552803 (mod 8388608): B = 636829138 (mod 9663676416), clock 30, endpoint 2836748 + 43046721 z. -/
def route387 : Chain :=
  ⟨⟨636829138, 9663676416⟩, 30, [], 30⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 636829138 9663676416 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 552952 (mod 8388608): B = 637000786 (mod 9663676416), clock 30, endpoint 689515355 + 10460353203 z. -/
def route388 : Chain :=
  ⟨⟨637000786, 9663676416⟩, 30, [], 30⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 637000786 9663676416 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 553218 (mod 8388608): B = 637307218 (mod 9663676416), clock 30, endpoint 689847050 + 10460353203 z. -/
def route389 : Chain :=
  ⟨⟨637307218, 9663676416⟩, 30, [], 30⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 637307218 9663676416 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 553375 (mod 8388608): B = 637488082 (mod 9663676416), clock 30, endpoint 76671425 + 1162261467 z. -/
def route390 : Chain :=
  ⟨⟨637488082, 9663676416⟩, 30, [], 30⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 637488082 9663676416 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 554225 (mod 8388608): B = 638467282 (mod 9663676416), clock 30, endpoint 230367584 + 3486784401 z. -/
def route391 : Chain :=
  ⟨⟨638467282, 9663676416⟩, 30, [], 30⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 638467282 9663676416 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 554759 (mod 8388608): B = 639082450 (mod 9663676416), clock 30, endpoint 8540354 + 129140163 z. -/
def route392 : Chain :=
  ⟨⟨639082450, 9663676416⟩, 30, [], 30⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 639082450 9663676416 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 554825 (mod 8388608): B = 639158482 (mod 9663676416), clock 30, endpoint 25624109 + 387420489 z. -/
def route393 : Chain :=
  ⟨⟨639158482, 9663676416⟩, 30, [], 30⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 639158482 9663676416 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 554934 (mod 8388608): B = 639284050 (mod 9663676416), clock 30, endpoint 2847683 + 43046721 z. -/
def route394 : Chain :=
  ⟨⟨639284050, 9663676416⟩, 30, [], 30⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 639284050 9663676416 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 554975 (mod 8388608): B = 639331282 (mod 9663676416), clock 30, endpoint 230679326 + 3486784401 z. -/
def route395 : Chain :=
  ⟨⟨639331282, 9663676416⟩, 30, [], 30⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 639331282 9663676416 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 555205 (mod 8388608): B = 639596242 (mod 9663676416), clock 30, endpoint 8547221 + 129140163 z. -/
def route396 : Chain :=
  ⟨⟨639596242, 9663676416⟩, 30, [], 30⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 639596242 9663676416 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 555296 (mod 8388608): B = 639701074 (mod 9663676416), clock 30, endpoint 25645862 + 387420489 z. -/
def route397 : Chain :=
  ⟨⟨639701074, 9663676416⟩, 30, [], 30⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 639701074 9663676416 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 555379 (mod 8388608): B = 639796690 (mod 9663676416), clock 30, endpoint 76949084 + 1162261467 z. -/
def route398 : Chain :=
  ⟨⟨639796690, 9663676416⟩, 30, [], 30⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 639796690 9663676416 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 555557 (mod 8388608): B = 640001746 (mod 9663676416), clock 30, endpoint 8552639 + 129140163 z. -/
def route399 : Chain :=
  ⟨⟨640001746, 9663676416⟩, 30, [], 30⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 640001746 9663676416 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 555636 (mod 8388608): B = 640092754 (mod 9663676416), clock 30, endpoint 230954075 + 3486784401 z. -/
def route400 : Chain :=
  ⟨⟨640092754, 9663676416⟩, 30, [], 30⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 640092754 9663676416 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 555785 (mod 8388608): B = 640264402 (mod 9663676416), clock 30, endpoint 8556149 + 129140163 z. -/
def route401 : Chain :=
  ⟨⟨640264402, 9663676416⟩, 30, [], 30⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 640264402 9663676416 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 556026 (mod 8388608): B = 640542034 (mod 9663676416), clock 30, endpoint 25679576 + 387420489 z. -/
def route402 : Chain :=
  ⟨⟨640542034, 9663676416⟩, 30, [], 30⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 640542034 9663676416 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 556338 (mod 8388608): B = 640901458 (mod 9663676416), clock 30, endpoint 231245867 + 3486784401 z. -/
def route403 : Chain :=
  ⟨⟨640901458, 9663676416⟩, 30, [], 30⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 640901458 9663676416 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 556976 (mod 8388608): B = 641636434 (mod 9663676416), clock 30, endpoint 25723451 + 387420489 z. -/
def route404 : Chain :=
  ⟨⟨641636434, 9663676416⟩, 30, [], 30⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 641636434 9663676416 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 557364 (mod 8388608): B = 642083410 (mod 9663676416), clock 30, endpoint 231672332 + 3486784401 z. -/
def route405 : Chain :=
  ⟨⟨642083410, 9663676416⟩, 30, [], 30⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 642083410 9663676416 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 557638 (mod 8388608): B = 642399058 (mod 9663676416), clock 30, endpoint 77262074 + 1162261467 z. -/
def route406 : Chain :=
  ⟨⟨642399058, 9663676416⟩, 30, [], 30⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 642399058 9663676416 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 557918 (mod 8388608): B = 642721618 (mod 9663676416), clock 30, endpoint 25766957 + 387420489 z. -/
def route407 : Chain :=
  ⟨⟨642721618, 9663676416⟩, 30, [], 30⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 642721618 9663676416 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 557951 (mod 8388608): B = 642759634 (mod 9663676416), clock 30, endpoint 8589494 + 129140163 z. -/
def route408 : Chain :=
  ⟨⟨642759634, 9663676416⟩, 30, [], 30⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 642759634 9663676416 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 558024 (mod 8388608): B = 642843730 (mod 9663676416), clock 30, endpoint 77315555 + 1162261467 z. -/
def route409 : Chain :=
  ⟨⟨642843730, 9663676416⟩, 30, [], 30⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 642843730 9663676416 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 558293 (mod 8388608): B = 643153618 (mod 9663676416), clock 30, endpoint 8594759 + 129140163 z. -/
def route410 : Chain :=
  ⟨⟨643153618, 9663676416⟩, 30, [], 30⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 643153618 9663676416 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 558759 (mod 8388608): B = 643690450 (mod 9663676416), clock 30, endpoint 232252172 + 3486784401 z. -/
def route411 : Chain :=
  ⟨⟨643690450, 9663676416⟩, 30, [], 30⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 643690450 9663676416 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 558952 (mod 8388608): B = 643912786 (mod 9663676416), clock 30, endpoint 25814711 + 387420489 z. -/
def route412 : Chain :=
  ⟨⟨643912786, 9663676416⟩, 30, [], 30⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 643912786 9663676416 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 559089 (mod 8388608): B = 644070610 (mod 9663676416), clock 30, endpoint 25821038 + 387420489 z. -/
def route413 : Chain :=
  ⟨⟨644070610, 9663676416⟩, 30, [], 30⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 644070610 9663676416 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 559511 (mod 8388608): B = 644556754 (mod 9663676416), clock 30, endpoint 77521583 + 1162261467 z. -/
def route414 : Chain :=
  ⟨⟨644556754, 9663676416⟩, 30, [], 30⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 644556754 9663676416 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 559662 (mod 8388608): B = 644730706 (mod 9663676416), clock 30, endpoint 232627511 + 3486784401 z. -/
def route415 : Chain :=
  ⟨⟨644730706, 9663676416⟩, 30, [], 30⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 644730706 9663676416 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 559864 (mod 8388608): B = 644963410 (mod 9663676416), clock 30, endpoint 25856831 + 387420489 z. -/
def route416 : Chain :=
  ⟨⟨644963410, 9663676416⟩, 30, [], 30⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 644963410 9663676416 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 559951 (mod 8388608): B = 645063634 (mod 9663676416), clock 30, endpoint 77582549 + 1162261467 z. -/
def route417 : Chain :=
  ⟨⟨645063634, 9663676416⟩, 30, [], 30⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 645063634 9663676416 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 559977 (mod 8388608): B = 645093586 (mod 9663676416), clock 30, endpoint 232758443 + 3486784401 z. -/
def route418 : Chain :=
  ⟨⟨645093586, 9663676416⟩, 30, [], 30⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 645093586 9663676416 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 560147 (mod 8388608): B = 645289426 (mod 9663676416), clock 30, endpoint 77609702 + 1162261467 z. -/
def route419 : Chain :=
  ⟨⟨645289426, 9663676416⟩, 30, [], 30⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 645289426 9663676416 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 561029 (mod 8388608): B = 646305490 (mod 9663676416), clock 30, endpoint 8636879 + 129140163 z. -/
def route420 : Chain :=
  ⟨⟨646305490, 9663676416⟩, 30, [], 30⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 646305490 9663676416 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 561054 (mod 8388608): B = 646334290 (mod 9663676416), clock 30, endpoint 77735369 + 1162261467 z. -/
def route421 : Chain :=
  ⟨⟨646334290, 9663676416⟩, 30, [], 30⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 646334290 9663676416 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 561267 (mod 8388608): B = 646579666 (mod 9663676416), clock 30, endpoint 699883922 + 10460353203 z. -/
def route422 : Chain :=
  ⟨⟨646579666, 9663676416⟩, 30, [], 30⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 646579666 9663676416 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 561462 (mod 8388608): B = 646804306 (mod 9663676416), clock 30, endpoint 77791898 + 1162261467 z. -/
def route423 : Chain :=
  ⟨⟨646804306, 9663676416⟩, 30, [], 30⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 646804306 9663676416 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 561478 (mod 8388608): B = 646822738 (mod 9663676416), clock 30, endpoint 8643791 + 129140163 z. -/
def route424 : Chain :=
  ⟨⟨646822738, 9663676416⟩, 30, [], 30⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 646822738 9663676416 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 561601 (mod 8388608): B = 646964434 (mod 9663676416), clock 30, endpoint 233433470 + 3486784401 z. -/
def route425 : Chain :=
  ⟨⟨646964434, 9663676416⟩, 30, [], 30⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 646964434 9663676416 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 561970 (mod 8388608): B = 647389522 (mod 9663676416), clock 30, endpoint 233586848 + 3486784401 z. -/
def route426 : Chain :=
  ⟨⟨647389522, 9663676416⟩, 30, [], 30⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 647389522 9663676416 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 562243 (mod 8388608): B = 647704018 (mod 9663676416), clock 30, endpoint 25966703 + 387420489 z. -/
def route427 : Chain :=
  ⟨⟨647704018, 9663676416⟩, 30, [], 30⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 647704018 9663676416 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 562927 (mod 8388608): B = 648491986 (mod 9663676416), clock 30, endpoint 25998293 + 387420489 z. -/
def route428 : Chain :=
  ⟨⟨648491986, 9663676416⟩, 30, [], 30⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 648491986 9663676416 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 563466 (mod 8388608): B = 649112914 (mod 9663676416), clock 30, endpoint 78069557 + 1162261467 z. -/
def route429 : Chain :=
  ⟨⟨649112914, 9663676416⟩, 30, [], 30⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 649112914 9663676416 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 564062 (mod 8388608): B = 649799506 (mod 9663676416), clock 30, endpoint 8683571 + 129140163 z. -/
def route430 : Chain :=
  ⟨⟨649799506, 9663676416⟩, 30, [], 30⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 649799506 9663676416 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 564585 (mod 8388608): B = 650402002 (mod 9663676416), clock 30, endpoint 78224597 + 1162261467 z. -/
def route431 : Chain :=
  ⟨⟨650402002, 9663676416⟩, 30, [], 30⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 650402002 9663676416 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 564827 (mod 8388608): B = 650680786 (mod 9663676416), clock 30, endpoint 26086043 + 387420489 z. -/
def route432 : Chain :=
  ⟨⟨650680786, 9663676416⟩, 30, [], 30⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 650680786 9663676416 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 564979 (mod 8388608): B = 650855890 (mod 9663676416), clock 30, endpoint 26093063 + 387420489 z. -/
def route433 : Chain :=
  ⟨⟨650855890, 9663676416⟩, 30, [], 30⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 650855890 9663676416 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 565093 (mod 8388608): B = 650987218 (mod 9663676416), clock 30, endpoint 26098328 + 387420489 z. -/
def route434 : Chain :=
  ⟨⟨650987218, 9663676416⟩, 30, [], 30⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 650987218 9663676416 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 565105 (mod 8388608): B = 651001042 (mod 9663676416), clock 30, endpoint 78296645 + 1162261467 z. -/
def route435 : Chain :=
  ⟨⟨651001042, 9663676416⟩, 30, [], 30⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 651001042 9663676416 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 565115 (mod 8388608): B = 651012562 (mod 9663676416), clock 30, endpoint 2899928 + 43046721 z. -/
def route436 : Chain :=
  ⟨⟨651012562, 9663676416⟩, 30, [], 30⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 651012562 9663676416 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 565366 (mod 8388608): B = 651301714 (mod 9663676416), clock 30, endpoint 26110937 + 387420489 z. -/
def route437 : Chain :=
  ⟨⟨651301714, 9663676416⟩, 30, [], 30⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 651301714 9663676416 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 565383 (mod 8388608): B = 651321298 (mod 9663676416), clock 30, endpoint 78335162 + 1162261467 z. -/
def route438 : Chain :=
  ⟨⟨651321298, 9663676416⟩, 30, [], 30⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 651321298 9663676416 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 565394 (mod 8388608): B = 651333970 (mod 9663676416), clock 30, endpoint 78336686 + 1162261467 z. -/
def route439 : Chain :=
  ⟨⟨651333970, 9663676416⟩, 30, [], 30⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 651333970 9663676416 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 565694 (mod 8388608): B = 651679570 (mod 9663676416), clock 30, endpoint 235134758 + 3486784401 z. -/
def route440 : Chain :=
  ⟨⟨651679570, 9663676416⟩, 30, [], 30⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 651679570 9663676416 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 565745 (mod 8388608): B = 651738322 (mod 9663676416), clock 30, endpoint 235155953 + 3486784401 z. -/
def route441 : Chain :=
  ⟨⟨651738322, 9663676416⟩, 30, [], 30⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 651738322 9663676416 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 565871 (mod 8388608): B = 651883474 (mod 9663676416), clock 30, endpoint 2903807 + 43046721 z. -/
def route442 : Chain :=
  ⟨⟨651883474, 9663676416⟩, 30, [], 30⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 651883474 9663676416 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 566051 (mod 8388608): B = 652090834 (mod 9663676416), clock 30, endpoint 26142572 + 387420489 z. -/
def route443 : Chain :=
  ⟨⟨652090834, 9663676416⟩, 30, [], 30⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 652090834 9663676416 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 566099 (mod 8388608): B = 652146130 (mod 9663676416), clock 30, endpoint 2904977 + 43046721 z. -/
def route444 : Chain :=
  ⟨⟨652146130, 9663676416⟩, 30, [], 30⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 652146130 9663676416 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 566127 (mod 8388608): B = 652178386 (mod 9663676416), clock 30, endpoint 26146082 + 387420489 z. -/
def route445 : Chain :=
  ⟨⟨652178386, 9663676416⟩, 30, [], 30⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 652178386 9663676416 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 566154 (mod 8388608): B = 652209490 (mod 9663676416), clock 30, endpoint 78441986 + 1162261467 z. -/
def route446 : Chain :=
  ⟨⟨652209490, 9663676416⟩, 30, [], 30⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 652209490 9663676416 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 566213 (mod 8388608): B = 652277458 (mod 9663676416), clock 30, endpoint 2905562 + 43046721 z. -/
def route447 : Chain :=
  ⟨⟨652277458, 9663676416⟩, 30, [], 30⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 652277458 9663676416 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 566280 (mod 8388608): B = 652354642 (mod 9663676416), clock 30, endpoint 78459443 + 1162261467 z. -/
def route448 : Chain :=
  ⟨⟨652354642, 9663676416⟩, 30, [], 30⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 652354642 9663676416 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 566691 (mod 8388608): B = 652828114 (mod 9663676416), clock 30, endpoint 8724044 + 129140163 z. -/
def route449 : Chain :=
  ⟨⟨652828114, 9663676416⟩, 30, [], 30⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 652828114 9663676416 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 566914 (mod 8388608): B = 653085010 (mod 9663676416), clock 30, endpoint 78547286 + 1162261467 z. -/
def route450 : Chain :=
  ⟨⟨653085010, 9663676416⟩, 30, [], 30⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 653085010 9663676416 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 566986 (mod 8388608): B = 653167954 (mod 9663676416), clock 30, endpoint 26185754 + 387420489 z. -/
def route451 : Chain :=
  ⟨⟨653167954, 9663676416⟩, 30, [], 30⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 653167954 9663676416 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 567032 (mod 8388608): B = 653220946 (mod 9663676416), clock 30, endpoint 235690904 + 3486784401 z. -/
def route452 : Chain :=
  ⟨⟨653220946, 9663676416⟩, 30, [], 30⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 653220946 9663676416 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 567343 (mod 8388608): B = 653579218 (mod 9663676416), clock 30, endpoint 26202242 + 387420489 z. -/
def route453 : Chain :=
  ⟨⟨653579218, 9663676416⟩, 30, [], 30⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 653579218 9663676416 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 567640 (mod 8388608): B = 653921362 (mod 9663676416), clock 30, endpoint 235943624 + 3486784401 z. -/
def route454 : Chain :=
  ⟨⟨653921362, 9663676416⟩, 30, [], 30⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 653921362 9663676416 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 567913 (mod 8388608): B = 654235858 (mod 9663676416), clock 30, endpoint 26228567 + 387420489 z. -/
def route455 : Chain :=
  ⟨⟨654235858, 9663676416⟩, 30, [], 30⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 654235858 9663676416 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 568293 (mod 8388608): B = 654673618 (mod 9663676416), clock 30, endpoint 26246117 + 387420489 z. -/
def route456 : Chain :=
  ⟨⟨654673618, 9663676416⟩, 30, [], 30⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 654673618 9663676416 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 568430 (mod 8388608): B = 654831442 (mod 9663676416), clock 30, endpoint 26252444 + 387420489 z. -/
def route457 : Chain :=
  ⟨⟨654831442, 9663676416⟩, 30, [], 30⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 654831442 9663676416 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 568473 (mod 8388608): B = 654880978 (mod 9663676416), clock 30, endpoint 26254430 + 387420489 z. -/
def route458 : Chain :=
  ⟨⟨654880978, 9663676416⟩, 30, [], 30⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 654880978 9663676416 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 568635 (mod 8388608): B = 655067602 (mod 9663676416), clock 30, endpoint 2917991 + 43046721 z. -/
def route459 : Chain :=
  ⟨⟨655067602, 9663676416⟩, 30, [], 30⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 655067602 9663676416 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 568711 (mod 8388608): B = 655155154 (mod 9663676416), clock 30, endpoint 26265422 + 387420489 z. -/
def route460 : Chain :=
  ⟨⟨655155154, 9663676416⟩, 30, [], 30⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 655155154 9663676416 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 568734 (mod 8388608): B = 655181650 (mod 9663676416), clock 30, endpoint 26266484 + 387420489 z. -/
def route461 : Chain :=
  ⟨⟨655181650, 9663676416⟩, 30, [], 30⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 655181650 9663676416 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 568971 (mod 8388608): B = 655454674 (mod 9663676416), clock 30, endpoint 8759144 + 129140163 z. -/
def route462 : Chain :=
  ⟨⟨655454674, 9663676416⟩, 30, [], 30⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 655454674 9663676416 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 569171 (mod 8388608): B = 655685074 (mod 9663676416), clock 30, endpoint 78860000 + 1162261467 z. -/
def route463 : Chain :=
  ⟨⟨655685074, 9663676416⟩, 30, [], 30⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 655685074 9663676416 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 569445 (mod 8388608): B = 656000722 (mod 9663676416), clock 30, endpoint 78897962 + 1162261467 z. -/
def route464 : Chain :=
  ⟨⟨656000722, 9663676416⟩, 30, [], 30⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 656000722 9663676416 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 569457 (mod 8388608): B = 656014546 (mod 9663676416), clock 30, endpoint 78899624 + 1162261467 z. -/
def route465 : Chain :=
  ⟨⟨656014546, 9663676416⟩, 30, [], 30⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 656014546 9663676416 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 569595 (mod 8388608): B = 656173522 (mod 9663676416), clock 30, endpoint 974306 + 14348907 z. -/
def route466 : Chain :=
  ⟨⟨656173522, 9663676416⟩, 30, [], 30⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 656173522 9663676416 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 569663 (mod 8388608): B = 656251858 (mod 9663676416), clock 30, endpoint 78928166 + 1162261467 z. -/
def route467 : Chain :=
  ⟨⟨656251858, 9663676416⟩, 30, [], 30⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 656251858 9663676416 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 569799 (mod 8388608): B = 656408530 (mod 9663676416), clock 30, endpoint 78947009 + 1162261467 z. -/
def route468 : Chain :=
  ⟨⟨656408530, 9663676416⟩, 30, [], 30⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 656408530 9663676416 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 569983 (mod 8388608): B = 656620498 (mod 9663676416), clock 30, endpoint 8774723 + 129140163 z. -/
def route469 : Chain :=
  ⟨⟨656620498, 9663676416⟩, 30, [], 30⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 656620498 9663676416 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 570216 (mod 8388608): B = 656888914 (mod 9663676416), clock 30, endpoint 26334929 + 387420489 z. -/
def route470 : Chain :=
  ⟨⟨656888914, 9663676416⟩, 30, [], 30⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 656888914 9663676416 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 570627 (mod 8388608): B = 657362386 (mod 9663676416), clock 30, endpoint 237185192 + 3486784401 z. -/
def route471 : Chain :=
  ⟨⟨657362386, 9663676416⟩, 30, [], 30⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 657362386 9663676416 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 571287 (mod 8388608): B = 658122706 (mod 9663676416), clock 30, endpoint 26384393 + 387420489 z. -/
def route472 : Chain :=
  ⟨⟨658122706, 9663676416⟩, 30, [], 30⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 658122706 9663676416 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 571565 (mod 8388608): B = 658442962 (mod 9663676416), clock 30, endpoint 79191695 + 1162261467 z. -/
def route473 : Chain :=
  ⟨⟨658442962, 9663676416⟩, 30, [], 30⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 658442962 9663676416 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 571722 (mod 8388608): B = 658623826 (mod 9663676416), clock 30, endpoint 79213445 + 1162261467 z. -/
def route474 : Chain :=
  ⟨⟨658623826, 9663676416⟩, 30, [], 30⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 658623826 9663676416 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 572504 (mod 8388608): B = 659524690 (mod 9663676416), clock 30, endpoint 26440598 + 387420489 z. -/
def route475 : Chain :=
  ⟨⟨659524690, 9663676416⟩, 30, [], 30⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 659524690 9663676416 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 572926 (mod 8388608): B = 660010834 (mod 9663676416), clock 30, endpoint 79380263 + 1162261467 z. -/
def route476 : Chain :=
  ⟨⟨660010834, 9663676416⟩, 30, [], 30⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 660010834 9663676416 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 573066 (mod 8388608): B = 660172114 (mod 9663676416), clock 30, endpoint 26466554 + 387420489 z. -/
def route477 : Chain :=
  ⟨⟨660172114, 9663676416⟩, 30, [], 30⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 660172114 9663676416 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 573294 (mod 8388608): B = 660434770 (mod 9663676416), clock 30, endpoint 26477084 + 387420489 z. -/
def route478 : Chain :=
  ⟨⟨660434770, 9663676416⟩, 30, [], 30⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 660434770 9663676416 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 573492 (mod 8388608): B = 660662866 (mod 9663676416), clock 30, endpoint 26486228 + 387420489 z. -/
def route479 : Chain :=
  ⟨⟨660662866, 9663676416⟩, 30, [], 30⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 660662866 9663676416 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 573638 (mod 8388608): B = 660831058 (mod 9663676416), clock 30, endpoint 8830991 + 129140163 z. -/
def route480 : Chain :=
  ⟨⟨660831058, 9663676416⟩, 30, [], 30⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 660831058 9663676416 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 573750 (mod 8388608): B = 660960082 (mod 9663676416), clock 30, endpoint 26498144 + 387420489 z. -/
def route481 : Chain :=
  ⟨⟨660960082, 9663676416⟩, 30, [], 30⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 660960082 9663676416 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 573770 (mod 8388608): B = 660983122 (mod 9663676416), clock 30, endpoint 715474802 + 10460353203 z. -/
def route482 : Chain :=
  ⟨⟨660983122, 9663676416⟩, 30, [], 30⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 660983122 9663676416 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 573783 (mod 8388608): B = 660998098 (mod 9663676416), clock 30, endpoint 8833223 + 129140163 z. -/
def route483 : Chain :=
  ⟨⟨660998098, 9663676416⟩, 30, [], 30⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 660998098 9663676416 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 573795 (mod 8388608): B = 661011922 (mod 9663676416), clock 30, endpoint 26500223 + 387420489 z. -/
def route484 : Chain :=
  ⟨⟨661011922, 9663676416⟩, 30, [], 30⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 661011922 9663676416 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 573990 (mod 8388608): B = 661236562 (mod 9663676416), clock 30, endpoint 79527683 + 1162261467 z. -/
def route485 : Chain :=
  ⟨⟨661236562, 9663676416⟩, 30, [], 30⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 661236562 9663676416 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 574367 (mod 8388608): B = 661670866 (mod 9663676416), clock 30, endpoint 79579916 + 1162261467 z. -/
def route486 : Chain :=
  ⟨⟨661670866, 9663676416⟩, 30, [], 30⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 661670866 9663676416 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 574784 (mod 8388608): B = 662151250 (mod 9663676416), clock 30, endpoint 26545898 + 387420489 z. -/
def route487 : Chain :=
  ⟨⟨662151250, 9663676416⟩, 30, [], 30⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 662151250 9663676416 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 575447 (mod 8388608): B = 662915026 (mod 9663676416), clock 30, endpoint 79729553 + 1162261467 z. -/
def route488 : Chain :=
  ⟨⟨662915026, 9663676416⟩, 30, [], 30⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 662915026 9663676416 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 576255 (mod 8388608): B = 663845842 (mod 9663676416), clock 30, endpoint 79841504 + 1162261467 z. -/
def route489 : Chain :=
  ⟨⟨663845842, 9663676416⟩, 30, [], 30⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 663845842 9663676416 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 576544 (mod 8388608): B = 664178770 (mod 9663676416), clock 30, endpoint 79881545 + 1162261467 z. -/
def route490 : Chain :=
  ⟨⟨664178770, 9663676416⟩, 30, [], 30⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 664178770 9663676416 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 576560 (mod 8388608): B = 664197202 (mod 9663676416), clock 30, endpoint 26627921 + 387420489 z. -/
def route491 : Chain :=
  ⟨⟨664197202, 9663676416⟩, 30, [], 30⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 664197202 9663676416 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 576626 (mod 8388608): B = 664273234 (mod 9663676416), clock 30, endpoint 8876990 + 129140163 z. -/
def route492 : Chain :=
  ⟨⟨664273234, 9663676416⟩, 30, [], 30⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 664273234 9663676416 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 576815 (mod 8388608): B = 664490962 (mod 9663676416), clock 30, endpoint 79919093 + 1162261467 z. -/
def route493 : Chain :=
  ⟨⟨664490962, 9663676416⟩, 30, [], 30⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 664490962 9663676416 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 576914 (mod 8388608): B = 664605010 (mod 9663676416), clock 30, endpoint 79932809 + 1162261467 z. -/
def route494 : Chain :=
  ⟨⟨664605010, 9663676416⟩, 30, [], 30⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 664605010 9663676416 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 576935 (mod 8388608): B = 664629202 (mod 9663676416), clock 30, endpoint 26645240 + 387420489 z. -/
def route495 : Chain :=
  ⟨⟨664629202, 9663676416⟩, 30, [], 30⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 664629202 9663676416 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 576952 (mod 8388608): B = 664648786 (mod 9663676416), clock 30, endpoint 79938074 + 1162261467 z. -/
def route496 : Chain :=
  ⟨⟨664648786, 9663676416⟩, 30, [], 30⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 664648786 9663676416 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 577042 (mod 8388608): B = 664752466 (mod 9663676416), clock 30, endpoint 239851631 + 3486784401 z. -/
def route497 : Chain :=
  ⟨⟨664752466, 9663676416⟩, 30, [], 30⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 664752466 9663676416 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 577446 (mod 8388608): B = 665217874 (mod 9663676416), clock 30, endpoint 80006519 + 1162261467 z. -/
def route498 : Chain :=
  ⟨⟨665217874, 9663676416⟩, 30, [], 30⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 665217874 9663676416 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 577652 (mod 8388608): B = 665455186 (mod 9663676416), clock 30, endpoint 8892785 + 129140163 z. -/
def route499 : Chain :=
  ⟨⟨665455186, 9663676416⟩, 30, [], 30⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 665455186 9663676416 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 578296 (mod 8388608): B = 666197074 (mod 9663676416), clock 30, endpoint 240372866 + 3486784401 z. -/
def route500 : Chain :=
  ⟨⟨666197074, 9663676416⟩, 30, [], 30⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 666197074 9663676416 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 578402 (mod 8388608): B = 666319186 (mod 9663676416), clock 30, endpoint 26712992 + 387420489 z. -/
def route501 : Chain :=
  ⟨⟨666319186, 9663676416⟩, 30, [], 30⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 666319186 9663676416 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 578552 (mod 8388608): B = 666491986 (mod 9663676416), clock 30, endpoint 240479273 + 3486784401 z. -/
def route502 : Chain :=
  ⟨⟨666491986, 9663676416⟩, 30, [], 30⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 666491986 9663676416 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 579545 (mod 8388608): B = 667635922 (mod 9663676416), clock 30, endpoint 80297345 + 1162261467 z. -/
def route503 : Chain :=
  ⟨⟨667635922, 9663676416⟩, 30, [], 30⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 667635922 9663676416 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 579590 (mod 8388608): B = 667687762 (mod 9663676416), clock 30, endpoint 8922620 + 129140163 z. -/
def route504 : Chain :=
  ⟨⟨667687762, 9663676416⟩, 30, [], 30⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 667687762 9663676416 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 579829 (mod 8388608): B = 667963090 (mod 9663676416), clock 30, endpoint 8926301 + 129140163 z. -/
def route505 : Chain :=
  ⟨⟨667963090, 9663676416⟩, 30, [], 30⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 667963090 9663676416 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 579879 (mod 8388608): B = 668020690 (mod 9663676416), clock 30, endpoint 2975690 + 43046721 z. -/
def route506 : Chain :=
  ⟨⟨668020690, 9663676416⟩, 30, [], 30⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 668020690 9663676416 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 581127 (mod 8388608): B = 669458386 (mod 9663676416), clock 30, endpoint 80516531 + 1162261467 z. -/
def route507 : Chain :=
  ⟨⟨669458386, 9663676416⟩, 30, [], 30⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 669458386 9663676416 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 581247 (mod 8388608): B = 669596626 (mod 9663676416), clock 30, endpoint 2982710 + 43046721 z. -/
def route508 : Chain :=
  ⟨⟨669596626, 9663676416⟩, 30, [], 30⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 669596626 9663676416 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 581279 (mod 8388608): B = 669633490 (mod 9663676416), clock 30, endpoint 80537591 + 1162261467 z. -/
def route509 : Chain :=
  ⟨⟨669633490, 9663676416⟩, 30, [], 30⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 669633490 9663676416 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 581378 (mod 8388608): B = 669747538 (mod 9663676416), clock 30, endpoint 80551307 + 1162261467 z. -/
def route510 : Chain :=
  ⟨⟨669747538, 9663676416⟩, 30, [], 30⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 669747538 9663676416 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 581383 (mod 8388608): B = 669753298 (mod 9663676416), clock 30, endpoint 80552000 + 1162261467 z. -/
def route511 : Chain :=
  ⟨⟨669753298, 9663676416⟩, 30, [], 30⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 669753298 9663676416 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 581541 (mod 8388608): B = 669935314 (mod 9663676416), clock 30, endpoint 26857964 + 387420489 z. -/
def route512 : Chain :=
  ⟨⟨669935314, 9663676416⟩, 30, [], 30⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 669935314 9663676416 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 581617 (mod 8388608): B = 670022866 (mod 9663676416), clock 30, endpoint 26861474 + 387420489 z. -/
def route513 : Chain :=
  ⟨⟨670022866, 9663676416⟩, 30, [], 30⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 670022866 9663676416 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 581703 (mod 8388608): B = 670121938 (mod 9663676416), clock 30, endpoint 2985050 + 43046721 z. -/
def route514 : Chain :=
  ⟨⟨670121938, 9663676416⟩, 30, [], 30⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 670121938 9663676416 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 582446 (mod 8388608): B = 670977874 (mod 9663676416), clock 30, endpoint 242097842 + 3486784401 z. -/
def route515 : Chain :=
  ⟨⟨670977874, 9663676416⟩, 30, [], 30⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 670977874 9663676416 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 582647 (mod 8388608): B = 671209426 (mod 9663676416), clock 30, endpoint 80727131 + 1162261467 z. -/
def route516 : Chain :=
  ⟨⟨671209426, 9663676416⟩, 30, [], 30⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 671209426 9663676416 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 582708 (mod 8388608): B = 671279698 (mod 9663676416), clock 30, endpoint 80735582 + 1162261467 z. -/
def route517 : Chain :=
  ⟨⟨671279698, 9663676416⟩, 30, [], 30⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 671279698 9663676416 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 583060 (mod 8388608): B = 671685202 (mod 9663676416), clock 30, endpoint 242353055 + 3486784401 z. -/
def route518 : Chain :=
  ⟨⟨671685202, 9663676416⟩, 30, [], 30⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 671685202 9663676416 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 583160 (mod 8388608): B = 671800402 (mod 9663676416), clock 30, endpoint 26932736 + 387420489 z. -/
def route519 : Chain :=
  ⟨⟨671800402, 9663676416⟩, 30, [], 30⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 671800402 9663676416 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 583238 (mod 8388608): B = 671890258 (mod 9663676416), clock 30, endpoint 8978780 + 129140163 z. -/
def route520 : Chain :=
  ⟨⟨671890258, 9663676416⟩, 30, [], 30⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 671890258 9663676416 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 583471 (mod 8388608): B = 672158674 (mod 9663676416), clock 30, endpoint 26947100 + 387420489 z. -/
def route521 : Chain :=
  ⟨⟨672158674, 9663676416⟩, 30, [], 30⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 672158674 9663676416 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 583534 (mod 8388608): B = 672231250 (mod 9663676416), clock 30, endpoint 80850026 + 1162261467 z. -/
def route522 : Chain :=
  ⟨⟨672231250, 9663676416⟩, 30, [], 30⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 672231250 9663676416 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 583635 (mod 8388608): B = 672347602 (mod 9663676416), clock 30, endpoint 80864021 + 1162261467 z. -/
def route523 : Chain :=
  ⟨⟨672347602, 9663676416⟩, 30, [], 30⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 672347602 9663676416 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 584367 (mod 8388608): B = 673190866 (mod 9663676416), clock 30, endpoint 2998721 + 43046721 z. -/
def route524 : Chain :=
  ⟨⟨673190866, 9663676416⟩, 30, [], 30⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 673190866 9663676416 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 584433 (mod 8388608): B = 673266898 (mod 9663676416), clock 30, endpoint 80974586 + 1162261467 z. -/
def route525 : Chain :=
  ⟨⟨673266898, 9663676416⟩, 30, [], 30⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 673266898 9663676416 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 584485 (mod 8388608): B = 673326802 (mod 9663676416), clock 30, endpoint 8997977 + 129140163 z. -/
def route526 : Chain :=
  ⟨⟨673326802, 9663676416⟩, 30, [], 30⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 673326802 9663676416 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 584575 (mod 8388608): B = 673430482 (mod 9663676416), clock 30, endpoint 8999363 + 129140163 z. -/
def route527 : Chain :=
  ⟨⟨673430482, 9663676416⟩, 30, [], 30⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 673430482 9663676416 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 584711 (mod 8388608): B = 673587154 (mod 9663676416), clock 30, endpoint 2187353747 + 31381059609 z. -/
def route528 : Chain :=
  ⟨⟨673587154, 9663676416⟩, 30, [], 30⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 673587154 9663676416 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 585145 (mod 8388608): B = 674087122 (mod 9663676416), clock 30, endpoint 9008138 + 129140163 z. -/
def route529 : Chain :=
  ⟨⟨674087122, 9663676416⟩, 30, [], 30⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 674087122 9663676416 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 586048 (mod 8388608): B = 675127378 (mod 9663676416), clock 30, endpoint 27066116 + 387420489 z. -/
def route530 : Chain :=
  ⟨⟨675127378, 9663676416⟩, 30, [], 30⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 675127378 9663676416 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 586611 (mod 8388608): B = 675775954 (mod 9663676416), clock 30, endpoint 243829055 + 3486784401 z. -/
def route531 : Chain :=
  ⟨⟨675775954, 9663676416⟩, 30, [], 30⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 675775954 9663676416 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 587055 (mod 8388608): B = 676287442 (mod 9663676416), clock 30, endpoint 81337871 + 1162261467 z. -/
def route532 : Chain :=
  ⟨⟨676287442, 9663676416⟩, 30, [], 30⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 676287442 9663676416 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 587107 (mod 8388608): B = 676347346 (mod 9663676416), clock 30, endpoint 9038342 + 129140163 z. -/
def route533 : Chain :=
  ⟨⟨676347346, 9663676416⟩, 30, [], 30⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 676347346 9663676416 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 587112 (mod 8388608): B = 676353106 (mod 9663676416), clock 30, endpoint 27115256 + 387420489 z. -/
def route534 : Chain :=
  ⟨⟨676353106, 9663676416⟩, 30, [], 30⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 676353106 9663676416 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 587114 (mod 8388608): B = 676355410 (mod 9663676416), clock 30, endpoint 81346043 + 1162261467 z. -/
def route535 : Chain :=
  ⟨⟨676355410, 9663676416⟩, 30, [], 30⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 676355410 9663676416 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 587119 (mod 8388608): B = 676361170 (mod 9663676416), clock 30, endpoint 27115580 + 387420489 z. -/
def route536 : Chain :=
  ⟨⟨676361170, 9663676416⟩, 30, [], 30⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 676361170 9663676416 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 587173 (mod 8388608): B = 676423378 (mod 9663676416), clock 30, endpoint 27118073 + 387420489 z. -/
def route537 : Chain :=
  ⟨⟨676423378, 9663676416⟩, 30, [], 30⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 676423378 9663676416 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 587653 (mod 8388608): B = 676976338 (mod 9663676416), clock 30, endpoint 9046748 + 129140163 z. -/
def route538 : Chain :=
  ⟨⟨676976338, 9663676416⟩, 30, [], 30⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 676976338 9663676416 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 587698 (mod 8388608): B = 677028178 (mod 9663676416), clock 30, endpoint 244280873 + 3486784401 z. -/
def route539 : Chain :=
  ⟨⟨677028178, 9663676416⟩, 30, [], 30⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 677028178 9663676416 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 587917 (mod 8388608): B = 677280466 (mod 9663676416), clock 30, endpoint 27152435 + 387420489 z. -/
def route540 : Chain :=
  ⟨⟨677280466, 9663676416⟩, 30, [], 30⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 677280466 9663676416 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 587986 (mod 8388608): B = 677359954 (mod 9663676416), clock 30, endpoint 244400582 + 3486784401 z. -/
def route541 : Chain :=
  ⟨⟨677359954, 9663676416⟩, 30, [], 30⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 677359954 9663676416 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 588017 (mod 8388608): B = 677395666 (mod 9663676416), clock 30, endpoint 244413470 + 3486784401 z. -/
def route542 : Chain :=
  ⟨⟨677395666, 9663676416⟩, 30, [], 30⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 677395666 9663676416 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 588133 (mod 8388608): B = 677529298 (mod 9663676416), clock 30, endpoint 9054137 + 129140163 z. -/
def route543 : Chain :=
  ⟨⟨677529298, 9663676416⟩, 30, [], 30⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 677529298 9663676416 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 588214 (mod 8388608): B = 677622610 (mod 9663676416), clock 30, endpoint 27166151 + 387420489 z. -/
def route544 : Chain :=
  ⟨⟨677622610, 9663676416⟩, 30, [], 30⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 677622610 9663676416 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 588298 (mod 8388608): B = 677719378 (mod 9663676416), clock 30, endpoint 27170030 + 387420489 z. -/
def route545 : Chain :=
  ⟨⟨677719378, 9663676416⟩, 30, [], 30⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 677719378 9663676416 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 588601 (mod 8388608): B = 678068434 (mod 9663676416), clock 30, endpoint 27184025 + 387420489 z. -/
def route546 : Chain :=
  ⟨⟨678068434, 9663676416⟩, 30, [], 30⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 678068434 9663676416 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 589126 (mod 8388608): B = 678673234 (mod 9663676416), clock 30, endpoint 27208271 + 387420489 z. -/
def route547 : Chain :=
  ⟨⟨678673234, 9663676416⟩, 30, [], 30⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 678673234 9663676416 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 589214 (mod 8388608): B = 678774610 (mod 9663676416), clock 30, endpoint 81637004 + 1162261467 z. -/
def route548 : Chain :=
  ⟨⟨678774610, 9663676416⟩, 30, [], 30⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 678774610 9663676416 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 589221 (mod 8388608): B = 678782674 (mod 9663676416), clock 30, endpoint 81637976 + 1162261467 z. -/
def route549 : Chain :=
  ⟨⟨678782674, 9663676416⟩, 30, [], 30⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 678782674 9663676416 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 589615 (mod 8388608): B = 679236562 (mod 9663676416), clock 30, endpoint 9076952 + 129140163 z. -/
def route550 : Chain :=
  ⟨⟨679236562, 9663676416⟩, 30, [], 30⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 679236562 9663676416 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 589822 (mod 8388608): B = 679475026 (mod 9663676416), clock 30, endpoint 81721244 + 1162261467 z. -/
def route551 : Chain :=
  ⟨⟨679475026, 9663676416⟩, 30, [], 30⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 679475026 9663676416 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 590311 (mod 8388608): B = 680038354 (mod 9663676416), clock 30, endpoint 27263000 + 387420489 z. -/
def route552 : Chain :=
  ⟨⟨680038354, 9663676416⟩, 30, [], 30⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 680038354 9663676416 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 590340 (mod 8388608): B = 680071762 (mod 9663676416), clock 30, endpoint 27264338 + 387420489 z. -/
def route553 : Chain :=
  ⟨⟨680071762, 9663676416⟩, 30, [], 30⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 680071762 9663676416 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 590362 (mod 8388608): B = 680097106 (mod 9663676416), clock 30, endpoint 81796061 + 1162261467 z. -/
def route554 : Chain :=
  ⟨⟨680097106, 9663676416⟩, 30, [], 30⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 680097106 9663676416 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 590388 (mod 8388608): B = 680127058 (mod 9663676416), clock 30, endpoint 27266555 + 387420489 z. -/
def route555 : Chain :=
  ⟨⟨680127058, 9663676416⟩, 30, [], 30⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 680127058 9663676416 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 590578 (mod 8388608): B = 680345938 (mod 9663676416), clock 30, endpoint 27275330 + 387420489 z. -/
def route556 : Chain :=
  ⟨⟨680345938, 9663676416⟩, 30, [], 30⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 680345938 9663676416 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 590654 (mod 8388608): B = 680433490 (mod 9663676416), clock 30, endpoint 27278840 + 387420489 z. -/
def route557 : Chain :=
  ⟨⟨680433490, 9663676416⟩, 30, [], 30⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 680433490 9663676416 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 591027 (mod 8388608): B = 680863186 (mod 9663676416), clock 30, endpoint 245664596 + 3486784401 z. -/
def route558 : Chain :=
  ⟨⟨680863186, 9663676416⟩, 30, [], 30⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 680863186 9663676416 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 591224 (mod 8388608): B = 681090130 (mod 9663676416), clock 30, endpoint 27305165 + 387420489 z. -/
def route559 : Chain :=
  ⟨⟨681090130, 9663676416⟩, 30, [], 30⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 681090130 9663676416 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 592021 (mod 8388608): B = 682008274 (mod 9663676416), clock 30, endpoint 27341975 + 387420489 z. -/
def route560 : Chain :=
  ⟨⟨682008274, 9663676416⟩, 30, [], 30⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 682008274 9663676416 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 592311 (mod 8388608): B = 682342354 (mod 9663676416), clock 30, endpoint 27355367 + 387420489 z. -/
def route561 : Chain :=
  ⟨⟨682342354, 9663676416⟩, 30, [], 30⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 682342354 9663676416 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 593240 (mod 8388608): B = 683412562 (mod 9663676416), clock 30, endpoint 82194815 + 1162261467 z. -/
def route562 : Chain :=
  ⟨⟨683412562, 9663676416⟩, 30, [], 30⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 683412562 9663676416 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 593672 (mod 8388608): B = 683910226 (mod 9663676416), clock 30, endpoint 246764009 + 3486784401 z. -/
def route563 : Chain :=
  ⟨⟨683910226, 9663676416⟩, 30, [], 30⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 683910226 9663676416 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 594688 (mod 8388608): B = 685080658 (mod 9663676416), clock 30, endpoint 247186316 + 3486784401 z. -/
def route564 : Chain :=
  ⟨⟨685080658, 9663676416⟩, 30, [], 30⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 685080658 9663676416 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 594819 (mod 8388608): B = 685231570 (mod 9663676416), clock 30, endpoint 27471197 + 387420489 z. -/
def route565 : Chain :=
  ⟨⟨685231570, 9663676416⟩, 30, [], 30⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 685231570 9663676416 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 595669 (mod 8388608): B = 686210770 (mod 9663676416), clock 30, endpoint 27510455 + 387420489 z. -/
def route566 : Chain :=
  ⟨⟨686210770, 9663676416⟩, 30, [], 30⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 686210770 9663676416 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 596127 (mod 8388608): B = 686738386 (mod 9663676416), clock 30, endpoint 247784447 + 3486784401 z. -/
def route567 : Chain :=
  ⟨⟨686738386, 9663676416⟩, 30, [], 30⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 686738386 9663676416 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 596430 (mod 8388608): B = 687087442 (mod 9663676416), clock 30, endpoint 247910390 + 3486784401 z. -/
def route568 : Chain :=
  ⟨⟨687087442, 9663676416⟩, 30, [], 30⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 687087442 9663676416 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 596643 (mod 8388608): B = 687332818 (mod 9663676416), clock 30, endpoint 27555437 + 387420489 z. -/
def route569 : Chain :=
  ⟨⟨687332818, 9663676416⟩, 30, [], 30⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 687332818 9663676416 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 596645 (mod 8388608): B = 687335122 (mod 9663676416), clock 30, endpoint 9185177 + 129140163 z. -/
def route570 : Chain :=
  ⟨⟨687335122, 9663676416⟩, 30, [], 30⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 687335122 9663676416 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 596959 (mod 8388608): B = 687696850 (mod 9663676416), clock 30, endpoint 82710092 + 1162261467 z. -/
def route571 : Chain :=
  ⟨⟨687696850, 9663676416⟩, 30, [], 30⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 687696850 9663676416 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 597246 (mod 8388608): B = 688027474 (mod 9663676416), clock 30, endpoint 9194429 + 129140163 z. -/
def route572 : Chain :=
  ⟨⟨688027474, 9663676416⟩, 30, [], 30⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 688027474 9663676416 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 597327 (mod 8388608): B = 688120786 (mod 9663676416), clock 30, endpoint 27587027 + 387420489 z. -/
def route573 : Chain :=
  ⟨⟨688120786, 9663676416⟩, 30, [], 30⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 688120786 9663676416 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 597415 (mod 8388608): B = 688222162 (mod 9663676416), clock 30, endpoint 82773272 + 1162261467 z. -/
def route574 : Chain :=
  ⟨⟨688222162, 9663676416⟩, 30, [], 30⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 688222162 9663676416 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 597555 (mod 8388608): B = 688383442 (mod 9663676416), clock 30, endpoint 27597557 + 387420489 z. -/
def route575 : Chain :=
  ⟨⟨688383442, 9663676416⟩, 30, [], 30⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 688383442 9663676416 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 597567 (mod 8388608): B = 688397266 (mod 9663676416), clock 30, endpoint 82794332 + 1162261467 z. -/
def route576 : Chain :=
  ⟨⟨688397266, 9663676416⟩, 30, [], 30⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 688397266 9663676416 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 597605 (mod 8388608): B = 688441042 (mod 9663676416), clock 30, endpoint 82799597 + 1162261467 z. -/
def route577 : Chain :=
  ⟨⟨688441042, 9663676416⟩, 30, [], 30⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 688441042 9663676416 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 598126 (mod 8388608): B = 689041234 (mod 9663676416), clock 30, endpoint 248615345 + 3486784401 z. -/
def route578 : Chain :=
  ⟨⟨689041234, 9663676416⟩, 30, [], 30⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 689041234 9663676416 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 598354 (mod 8388608): B = 689303890 (mod 9663676416), clock 30, endpoint 248710115 + 3486784401 z. -/
def route579 : Chain :=
  ⟨⟨689303890, 9663676416⟩, 30, [], 30⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 689303890 9663676416 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 598627 (mod 8388608): B = 689618386 (mod 9663676416), clock 30, endpoint 27647066 + 387420489 z. -/
def route580 : Chain :=
  ⟨⟨689618386, 9663676416⟩, 30, [], 30⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 689618386 9663676416 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 599144 (mod 8388608): B = 690213970 (mod 9663676416), clock 30, endpoint 27670943 + 387420489 z. -/
def route581 : Chain :=
  ⟨⟨690213970, 9663676416⟩, 30, [], 30⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 690213970 9663676416 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 599432 (mod 8388608): B = 690545746 (mod 9663676416), clock 30, endpoint 83052731 + 1162261467 z. -/
def route582 : Chain :=
  ⟨⟨690545746, 9663676416⟩, 30, [], 30⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 690545746 9663676416 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 599486 (mod 8388608): B = 690607954 (mod 9663676416), clock 30, endpoint 27686738 + 387420489 z. -/
def route583 : Chain :=
  ⟨⟨690607954, 9663676416⟩, 30, [], 30⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 690607954 9663676416 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 599523 (mod 8388608): B = 690650578 (mod 9663676416), clock 30, endpoint 9229484 + 129140163 z. -/
def route584 : Chain :=
  ⟨⟨690650578, 9663676416⟩, 30, [], 30⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 690650578 9663676416 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 599809 (mod 8388608): B = 690980050 (mod 9663676416), clock 30, endpoint 83104967 + 1162261467 z. -/
def route585 : Chain :=
  ⟨⟨690980050, 9663676416⟩, 30, [], 30⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 690980050 9663676416 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 599919 (mod 8388608): B = 691106770 (mod 9663676416), clock 30, endpoint 27706736 + 387420489 z. -/
def route586 : Chain :=
  ⟨⟨691106770, 9663676416⟩, 30, [], 30⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 691106770 9663676416 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 599975 (mod 8388608): B = 691171282 (mod 9663676416), clock 30, endpoint 9236441 + 129140163 z. -/
def route587 : Chain :=
  ⟨⟨691171282, 9663676416⟩, 30, [], 30⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 691171282 9663676416 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 600322 (mod 8388608): B = 691571026 (mod 9663676416), clock 30, endpoint 27725348 + 387420489 z. -/
def route588 : Chain :=
  ⟨⟨691571026, 9663676416⟩, 30, [], 30⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 691571026 9663676416 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 600942 (mod 8388608): B = 692285266 (mod 9663676416), clock 30, endpoint 749357507 + 10460353203 z. -/
def route589 : Chain :=
  ⟨⟨692285266, 9663676416⟩, 30, [], 30⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 692285266 9663676416 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 602777 (mod 8388608): B = 694399186 (mod 9663676416), clock 30, endpoint 27838730 + 387420489 z. -/
def route590 : Chain :=
  ⟨⟨694399186, 9663676416⟩, 30, [], 30⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 694399186 9663676416 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 602944 (mod 8388608): B = 694591570 (mod 9663676416), clock 30, endpoint 27846443 + 387420489 z. -/
def route591 : Chain :=
  ⟨⟨694591570, 9663676416⟩, 30, [], 30⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 694591570 9663676416 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 603386 (mod 8388608): B = 695100754 (mod 9663676416), clock 30, endpoint 83600567 + 1162261467 z. -/
def route592 : Chain :=
  ⟨⟨695100754, 9663676416⟩, 30, [], 30⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 695100754 9663676416 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 603471 (mod 8388608): B = 695198674 (mod 9663676416), clock 30, endpoint 9290261 + 129140163 z. -/
def route593 : Chain :=
  ⟨⟨695198674, 9663676416⟩, 30, [], 30⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 695198674 9663676416 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 604168 (mod 8388608): B = 696001618 (mod 9663676416), clock 30, endpoint 27902972 + 387420489 z. -/
def route594 : Chain :=
  ⟨⟨696001618, 9663676416⟩, 30, [], 30⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 696001618 9663676416 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 604307 (mod 8388608): B = 696161746 (mod 9663676416), clock 30, endpoint 9303131 + 129140163 z. -/
def route595 : Chain :=
  ⟨⟨696161746, 9663676416⟩, 30, [], 30⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 696161746 9663676416 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 604450 (mod 8388608): B = 696326482 (mod 9663676416), clock 30, endpoint 83747987 + 1162261467 z. -/
def route596 : Chain :=
  ⟨⟨696326482, 9663676416⟩, 30, [], 30⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 696326482 9663676416 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 604622 (mod 8388608): B = 696524626 (mod 9663676416), clock 30, endpoint 251315453 + 3486784401 z. -/
def route597 : Chain :=
  ⟨⟨696524626, 9663676416⟩, 30, [], 30⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 696524626 9663676416 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 604814 (mod 8388608): B = 696745810 (mod 9663676416), clock 30, endpoint 27932807 + 387420489 z. -/
def route598 : Chain :=
  ⟨⟨696745810, 9663676416⟩, 30, [], 30⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 696745810 9663676416 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 604818 (mod 8388608): B = 696750418 (mod 9663676416), clock 30, endpoint 83798975 + 1162261467 z. -/
def route599 : Chain :=
  ⟨⟨696750418, 9663676416⟩, 30, [], 30⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 696750418 9663676416 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 604888 (mod 8388608): B = 696831058 (mod 9663676416), clock 30, endpoint 251426018 + 3486784401 z. -/
def route600 : Chain :=
  ⟨⟨696831058, 9663676416⟩, 30, [], 30⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 696831058 9663676416 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 605042 (mod 8388608): B = 697008466 (mod 9663676416), clock 30, endpoint 27943337 + 387420489 z. -/
def route601 : Chain :=
  ⟨⟨697008466, 9663676416⟩, 30, [], 30⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 697008466 9663676416 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 605080 (mod 8388608): B = 697052242 (mod 9663676416), clock 30, endpoint 27945092 + 387420489 z. -/
def route602 : Chain :=
  ⟨⟨697052242, 9663676416⟩, 30, [], 30⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 697052242 9663676416 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 605118 (mod 8388608): B = 697096018 (mod 9663676416), clock 30, endpoint 27946847 + 387420489 z. -/
def route603 : Chain :=
  ⟨⟨697096018, 9663676416⟩, 30, [], 30⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 697096018 9663676416 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 605287 (mod 8388608): B = 697290706 (mod 9663676416), clock 30, endpoint 3106073 + 43046721 z. -/
def route604 : Chain :=
  ⟨⟨697290706, 9663676416⟩, 30, [], 30⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 697290706 9663676416 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 605423 (mod 8388608): B = 697447378 (mod 9663676416), clock 30, endpoint 9320312 + 129140163 z. -/
def route605 : Chain :=
  ⟨⟨697447378, 9663676416⟩, 30, [], 30⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 697447378 9663676416 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 605624 (mod 8388608): B = 697678930 (mod 9663676416), clock 30, endpoint 755195825 + 10460353203 z. -/
def route606 : Chain :=
  ⟨⟨697678930, 9663676416⟩, 30, [], 30⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 697678930 9663676416 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 606150 (mod 8388608): B = 698284882 (mod 9663676416), clock 30, endpoint 27994511 + 387420489 z. -/
def route607 : Chain :=
  ⟨⟨698284882, 9663676416⟩, 30, [], 30⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 698284882 9663676416 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 606471 (mod 8388608): B = 698654674 (mod 9663676416), clock 30, endpoint 252084008 + 3486784401 z. -/
def route608 : Chain :=
  ⟨⟨698654674, 9663676416⟩, 30, [], 30⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 698654674 9663676416 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 606638 (mod 8388608): B = 698847058 (mod 9663676416), clock 30, endpoint 28017047 + 387420489 z. -/
def route609 : Chain :=
  ⟨⟨698847058, 9663676416⟩, 30, [], 30⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 698847058 9663676416 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 606790 (mod 8388608): B = 699022162 (mod 9663676416), clock 30, endpoint 28024067 + 387420489 z. -/
def route610 : Chain :=
  ⟨⟨699022162, 9663676416⟩, 30, [], 30⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 699022162 9663676416 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 606851 (mod 8388608): B = 699092434 (mod 9663676416), clock 30, endpoint 28026884 + 387420489 z. -/
def route611 : Chain :=
  ⟨⟨699092434, 9663676416⟩, 30, [], 30⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 699092434 9663676416 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 607727 (mod 8388608): B = 700101586 (mod 9663676416), clock 30, endpoint 9355781 + 129140163 z. -/
def route612 : Chain :=
  ⟨⟨700101586, 9663676416⟩, 30, [], 30⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 700101586 9663676416 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 607795 (mod 8388608): B = 700179922 (mod 9663676416), clock 30, endpoint 84211445 + 1162261467 z. -/
def route613 : Chain :=
  ⟨⟨700179922, 9663676416⟩, 30, [], 30⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 700179922 9663676416 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 607917 (mod 8388608): B = 700320466 (mod 9663676416), clock 30, endpoint 9358706 + 129140163 z. -/
def route614 : Chain :=
  ⟨⟨700320466, 9663676416⟩, 30, [], 30⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 700320466 9663676416 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 608052 (mod 8388608): B = 700475986 (mod 9663676416), clock 30, endpoint 9360785 + 129140163 z. -/
def route615 : Chain :=
  ⟨⟨700475986, 9663676416⟩, 30, [], 30⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 700475986 9663676416 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 608402 (mod 8388608): B = 700879186 (mod 9663676416), clock 30, endpoint 2275979735 + 31381059609 z. -/
def route616 : Chain :=
  ⟨⟨700879186, 9663676416⟩, 30, [], 30⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 700879186 9663676416 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 608550 (mod 8388608): B = 701049682 (mod 9663676416), clock 30, endpoint 84316052 + 1162261467 z. -/
def route617 : Chain :=
  ⟨⟨701049682, 9663676416⟩, 30, [], 30⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 701049682 9663676416 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 608822 (mod 8388608): B = 701363026 (mod 9663676416), clock 30, endpoint 9372638 + 129140163 z. -/
def route618 : Chain :=
  ⟨⟨701363026, 9663676416⟩, 30, [], 30⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 701363026 9663676416 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 608866 (mod 8388608): B = 701413714 (mod 9663676416), clock 30, endpoint 84359834 + 1162261467 z. -/
def route619 : Chain :=
  ⟨⟨701413714, 9663676416⟩, 30, [], 30⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 701413714 9663676416 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 608980 (mod 8388608): B = 701545042 (mod 9663676416), clock 30, endpoint 84375629 + 1162261467 z. -/
def route620 : Chain :=
  ⟨⟨701545042, 9663676416⟩, 30, [], 30⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 701545042 9663676416 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 609862 (mod 8388608): B = 702561106 (mod 9663676416), clock 30, endpoint 9388649 + 129140163 z. -/
def route621 : Chain :=
  ⟨⟨702561106, 9663676416⟩, 30, [], 30⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 702561106 9663676416 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 610117 (mod 8388608): B = 702854866 (mod 9663676416), clock 30, endpoint 3130859 + 43046721 z. -/
def route622 : Chain :=
  ⟨⟨702854866, 9663676416⟩, 30, [], 30⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 702854866 9663676416 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 610126 (mod 8388608): B = 702865234 (mod 9663676416), clock 30, endpoint 84534410 + 1162261467 z. -/
def route623 : Chain :=
  ⟨⟨702865234, 9663676416⟩, 30, [], 30⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 702865234 9663676416 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 610294 (mod 8388608): B = 703058770 (mod 9663676416), clock 30, endpoint 28185896 + 387420489 z. -/
def route624 : Chain :=
  ⟨⟨703058770, 9663676416⟩, 30, [], 30⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 703058770 9663676416 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 610302 (mod 8388608): B = 703067986 (mod 9663676416), clock 30, endpoint 253676387 + 3486784401 z. -/
def route625 : Chain :=
  ⟨⟨703067986, 9663676416⟩, 30, [], 30⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 703067986 9663676416 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 610631 (mod 8388608): B = 703446994 (mod 9663676416), clock 30, endpoint 3133496 + 43046721 z. -/
def route626 : Chain :=
  ⟨⟨703446994, 9663676416⟩, 30, [], 30⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 703446994 9663676416 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 610906 (mod 8388608): B = 703763794 (mod 9663676416), clock 30, endpoint 253927442 + 3486784401 z. -/
def route627 : Chain :=
  ⟨⟨703763794, 9663676416⟩, 30, [], 30⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 703763794 9663676416 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 610910 (mod 8388608): B = 703768402 (mod 9663676416), clock 30, endpoint 253929107 + 3486784401 z. -/
def route628 : Chain :=
  ⟨⟨703768402, 9663676416⟩, 30, [], 30⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 703768402 9663676416 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 610967 (mod 8388608): B = 703834066 (mod 9663676416), clock 30, endpoint 761858399 + 10460353203 z. -/
def route629 : Chain :=
  ⟨⟨703834066, 9663676416⟩, 30, [], 30⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 703834066 9663676416 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 611487 (mod 8388608): B = 704433106 (mod 9663676416), clock 30, endpoint 28240994 + 387420489 z. -/
def route630 : Chain :=
  ⟨⟨704433106, 9663676416⟩, 30, [], 30⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 704433106 9663676416 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 612255 (mod 8388608): B = 705317842 (mod 9663676416), clock 30, endpoint 28276463 + 387420489 z. -/
def route631 : Chain :=
  ⟨⟨705317842, 9663676416⟩, 30, [], 30⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 705317842 9663676416 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 612331 (mod 8388608): B = 705405394 (mod 9663676416), clock 30, endpoint 28279973 + 387420489 z. -/
def route632 : Chain :=
  ⟨⟨705405394, 9663676416⟩, 30, [], 30⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 705405394 9663676416 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 612841 (mod 8388608): B = 705992914 (mod 9663676416), clock 30, endpoint 84910580 + 1162261467 z. -/
def route633 : Chain :=
  ⟨⟨705992914, 9663676416⟩, 30, [], 30⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 705992914 9663676416 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 612863 (mod 8388608): B = 706018258 (mod 9663676416), clock 30, endpoint 28304543 + 387420489 z. -/
def route634 : Chain :=
  ⟨⟨706018258, 9663676416⟩, 30, [], 30⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 706018258 9663676416 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 613194 (mod 8388608): B = 706399570 (mod 9663676416), clock 30, endpoint 84959489 + 1162261467 z. -/
def route635 : Chain :=
  ⟨⟨706399570, 9663676416⟩, 30, [], 30⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 706399570 9663676416 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 613843 (mod 8388608): B = 707147218 (mod 9663676416), clock 30, endpoint 28349804 + 387420489 z. -/
def route636 : Chain :=
  ⟨⟨707147218, 9663676416⟩, 30, [], 30⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 707147218 9663676416 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 613927 (mod 8388608): B = 707243986 (mod 9663676416), clock 30, endpoint 28353683 + 387420489 z. -/
def route637 : Chain :=
  ⟨⟨707243986, 9663676416⟩, 30, [], 30⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 707243986 9663676416 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 613992 (mod 8388608): B = 707318866 (mod 9663676416), clock 30, endpoint 85070054 + 1162261467 z. -/
def route638 : Chain :=
  ⟨⟨707318866, 9663676416⟩, 30, [], 30⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 707318866 9663676416 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 614535 (mod 8388608): B = 707944402 (mod 9663676416), clock 30, endpoint 28381763 + 387420489 z. -/
def route639 : Chain :=
  ⟨⟨707944402, 9663676416⟩, 30, [], 30⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 707944402 9663676416 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 614615 (mod 8388608): B = 708036562 (mod 9663676416), clock 30, endpoint 85156373 + 1162261467 z. -/
def route640 : Chain :=
  ⟨⟨708036562, 9663676416⟩, 30, [], 30⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 708036562 9663676416 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 614755 (mod 8388608): B = 708197842 (mod 9663676416), clock 30, endpoint 28391924 + 387420489 z. -/
def route641 : Chain :=
  ⟨⟨708197842, 9663676416⟩, 30, [], 30⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 708197842 9663676416 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 614767 (mod 8388608): B = 708211666 (mod 9663676416), clock 30, endpoint 85177433 + 1162261467 z. -/
def route642 : Chain :=
  ⟨⟨708211666, 9663676416⟩, 30, [], 30⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 708211666 9663676416 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 615022 (mod 8388608): B = 708505426 (mod 9663676416), clock 30, endpoint 255638288 + 3486784401 z. -/
def route643 : Chain :=
  ⟨⟨708505426, 9663676416⟩, 30, [], 30⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 708505426 9663676416 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 615203 (mod 8388608): B = 708713938 (mod 9663676416), clock 30, endpoint 85237841 + 1162261467 z. -/
def route644 : Chain :=
  ⟨⟨708713938, 9663676416⟩, 30, [], 30⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 708713938 9663676416 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 615409 (mod 8388608): B = 708951250 (mod 9663676416), clock 30, endpoint 28422128 + 387420489 z. -/
def route645 : Chain :=
  ⟨⟨708951250, 9663676416⟩, 30, [], 30⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 708951250 9663676416 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 615426 (mod 8388608): B = 708970834 (mod 9663676416), clock 30, endpoint 85268738 + 1162261467 z. -/
def route646 : Chain :=
  ⟨⟨708970834, 9663676416⟩, 30, [], 30⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 708970834 9663676416 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 616131 (mod 8388608): B = 709782994 (mod 9663676416), clock 30, endpoint 3161720 + 43046721 z. -/
def route647 : Chain :=
  ⟨⟨709782994, 9663676416⟩, 30, [], 30⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 709782994 9663676416 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 616773 (mod 8388608): B = 710522578 (mod 9663676416), clock 30, endpoint 28485128 + 387420489 z. -/
def route648 : Chain :=
  ⟨⟨710522578, 9663676416⟩, 30, [], 30⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 710522578 9663676416 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 616795 (mod 8388608): B = 710547922 (mod 9663676416), clock 30, endpoint 9495380 + 129140163 z. -/
def route649 : Chain :=
  ⟨⟨710547922, 9663676416⟩, 30, [], 30⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 710547922 9663676416 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 616888 (mod 8388608): B = 710655058 (mod 9663676416), clock 30, endpoint 769241711 + 10460353203 z. -/
def route650 : Chain :=
  ⟨⟨710655058, 9663676416⟩, 30, [], 30⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 710655058 9663676416 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 617415 (mod 8388608): B = 711262162 (mod 9663676416), clock 30, endpoint 28514774 + 387420489 z. -/
def route651 : Chain :=
  ⟨⟨711262162, 9663676416⟩, 30, [], 30⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 711262162 9663676416 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 617493 (mod 8388608): B = 711352018 (mod 9663676416), clock 30, endpoint 9506126 + 129140163 z. -/
def route652 : Chain :=
  ⟨⟨711352018, 9663676416⟩, 30, [], 30⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 711352018 9663676416 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 617751 (mod 8388608): B = 711649234 (mod 9663676416), clock 30, endpoint 85590872 + 1162261467 z. -/
def route653 : Chain :=
  ⟨⟨711649234, 9663676416⟩, 30, [], 30⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 711649234 9663676416 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 618305 (mod 8388608): B = 712287442 (mod 9663676416), clock 30, endpoint 28555877 + 387420489 z. -/
def route654 : Chain :=
  ⟨⟨712287442, 9663676416⟩, 30, [], 30⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 712287442 9663676416 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 618543 (mod 8388608): B = 712561618 (mod 9663676416), clock 30, endpoint 9522290 + 129140163 z. -/
def route655 : Chain :=
  ⟨⟨712561618, 9663676416⟩, 30, [], 30⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 712561618 9663676416 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 619415 (mod 8388608): B = 713566162 (mod 9663676416), clock 30, endpoint 257464271 + 3486784401 z. -/
def route656 : Chain :=
  ⟨⟨713566162, 9663676416⟩, 30, [], 30⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 713566162 9663676416 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 619574 (mod 8388608): B = 713749330 (mod 9663676416), clock 30, endpoint 28614485 + 387420489 z. -/
def route657 : Chain :=
  ⟨⟨713749330, 9663676416⟩, 30, [], 30⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 713749330 9663676416 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 619797 (mod 8388608): B = 714006226 (mod 9663676416), clock 30, endpoint 9541595 + 129140163 z. -/
def route658 : Chain :=
  ⟨⟨714006226, 9663676416⟩, 30, [], 30⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 714006226 9663676416 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 619923 (mod 8388608): B = 714151378 (mod 9663676416), clock 30, endpoint 28630604 + 387420489 z. -/
def route659 : Chain :=
  ⟨⟨714151378, 9663676416⟩, 30, [], 30⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 714151378 9663676416 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 620114 (mod 8388608): B = 714371410 (mod 9663676416), clock 30, endpoint 28639424 + 387420489 z. -/
def route660 : Chain :=
  ⟨⟨714371410, 9663676416⟩, 30, [], 30⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 714371410 9663676416 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 620201 (mod 8388608): B = 714471634 (mod 9663676416), clock 30, endpoint 85930328 + 1162261467 z. -/
def route661 : Chain :=
  ⟨⟨714471634, 9663676416⟩, 30, [], 30⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 714471634 9663676416 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 620229 (mod 8388608): B = 714503890 (mod 9663676416), clock 30, endpoint 9548246 + 129140163 z. -/
def route662 : Chain :=
  ⟨⟨714503890, 9663676416⟩, 30, [], 30⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 714503890 9663676416 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 620383 (mod 8388608): B = 714681298 (mod 9663676416), clock 30, endpoint 257866625 + 3486784401 z. -/
def route663 : Chain :=
  ⟨⟨714681298, 9663676416⟩, 30, [], 30⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 714681298 9663676416 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 620486 (mod 8388608): B = 714799954 (mod 9663676416), clock 30, endpoint 28656605 + 387420489 z. -/
def route664 : Chain :=
  ⟨⟨714799954, 9663676416⟩, 30, [], 30⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 714799954 9663676416 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 620671 (mod 8388608): B = 715013074 (mod 9663676416), clock 30, endpoint 9555050 + 129140163 z. -/
def route665 : Chain :=
  ⟨⟨715013074, 9663676416⟩, 30, [], 30⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 715013074 9663676416 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 620874 (mod 8388608): B = 715246930 (mod 9663676416), clock 30, endpoint 28674524 + 387420489 z. -/
def route666 : Chain :=
  ⟨⟨715246930, 9663676416⟩, 30, [], 30⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 715246930 9663676416 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 621010 (mod 8388608): B = 715403602 (mod 9663676416), clock 30, endpoint 86042414 + 1162261467 z. -/
def route667 : Chain :=
  ⟨⟨715403602, 9663676416⟩, 30, [], 30⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 715403602 9663676416 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 621507 (mod 8388608): B = 715976146 (mod 9663676416), clock 30, endpoint 9567920 + 129140163 z. -/
def route668 : Chain :=
  ⟨⟨715976146, 9663676416⟩, 30, [], 30⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 715976146 9663676416 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 621816 (mod 8388608): B = 716332114 (mod 9663676416), clock 30, endpoint 28718030 + 387420489 z. -/
def route669 : Chain :=
  ⟨⟨716332114, 9663676416⟩, 30, [], 30⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 716332114 9663676416 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 622003 (mod 8388608): B = 716547538 (mod 9663676416), clock 30, endpoint 86179997 + 1162261467 z. -/
def route670 : Chain :=
  ⟨⟨716547538, 9663676416⟩, 30, [], 30⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 716547538 9663676416 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 622036 (mod 8388608): B = 716585554 (mod 9663676416), clock 30, endpoint 86184569 + 1162261467 z. -/
def route671 : Chain :=
  ⟨⟨716585554, 9663676416⟩, 30, [], 30⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 716585554 9663676416 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 622253 (mod 8388608): B = 716835538 (mod 9663676416), clock 30, endpoint 86214638 + 1162261467 z. -/
def route672 : Chain :=
  ⟨⟨716835538, 9663676416⟩, 30, [], 30⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 716835538 9663676416 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 622584 (mod 8388608): B = 717216850 (mod 9663676416), clock 30, endpoint 28753499 + 387420489 z. -/
def route673 : Chain :=
  ⟨⟨717216850, 9663676416⟩, 30, [], 30⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 717216850 9663676416 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 622615 (mod 8388608): B = 717252562 (mod 9663676416), clock 30, endpoint 258794372 + 3486784401 z. -/
def route674 : Chain :=
  ⟨⟨717252562, 9663676416⟩, 30, [], 30⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 717252562 9663676416 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 623508 (mod 8388608): B = 718281298 (mod 9663676416), clock 30, endpoint 86388518 + 1162261467 z. -/
def route675 : Chain :=
  ⟨⟨718281298, 9663676416⟩, 30, [], 30⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 718281298 9663676416 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 624562 (mod 8388608): B = 719495506 (mod 9663676416), clock 30, endpoint 86534552 + 1162261467 z. -/
def route676 : Chain :=
  ⟨⟨719495506, 9663676416⟩, 30, [], 30⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 719495506 9663676416 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 624659 (mod 8388608): B = 719607250 (mod 9663676416), clock 30, endpoint 28849331 + 387420489 z. -/
def route677 : Chain :=
  ⟨⟨719607250, 9663676416⟩, 30, [], 30⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 719607250 9663676416 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 624904 (mod 8388608): B = 719889490 (mod 9663676416), clock 30, endpoint 86581937 + 1162261467 z. -/
def route678 : Chain :=
  ⟨⟨719889490, 9663676416⟩, 30, [], 30⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 719889490 9663676416 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 625154 (mod 8388608): B = 720177490 (mod 9663676416), clock 30, endpoint 86616575 + 1162261467 z. -/
def route679 : Chain :=
  ⟨⟨720177490, 9663676416⟩, 30, [], 30⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 720177490 9663676416 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 625490 (mod 8388608): B = 720564562 (mod 9663676416), clock 30, endpoint 9629237 + 129140163 z. -/
def route680 : Chain :=
  ⟨⟨720564562, 9663676416⟩, 30, [], 30⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 720564562 9663676416 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 625702 (mod 8388608): B = 720808786 (mod 9663676416), clock 30, endpoint 86692502 + 1162261467 z. -/
def route681 : Chain :=
  ⟨⟨720808786, 9663676416⟩, 30, [], 30⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 720808786 9663676416 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 626072 (mod 8388608): B = 721235026 (mod 9663676416), clock 30, endpoint 86743766 + 1162261467 z. -/
def route682 : Chain :=
  ⟨⟨721235026, 9663676416⟩, 30, [], 30⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 721235026 9663676416 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 626452 (mod 8388608): B = 721672786 (mod 9663676416), clock 30, endpoint 86796416 + 1162261467 z. -/
def route683 : Chain :=
  ⟨⟨721672786, 9663676416⟩, 30, [], 30⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 721672786 9663676416 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 627952 (mod 8388608): B = 723400786 (mod 9663676416), clock 30, endpoint 3222380 + 43046721 z. -/
def route684 : Chain :=
  ⟨⟨723400786, 9663676416⟩, 30, [], 30⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 723400786 9663676416 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 628049 (mod 8388608): B = 723512530 (mod 9663676416), clock 30, endpoint 29005895 + 387420489 z. -/
def route685 : Chain :=
  ⟨⟨723512530, 9663676416⟩, 30, [], 30⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 723512530 9663676416 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 628067 (mod 8388608): B = 723533266 (mod 9663676416), clock 30, endpoint 87020183 + 1162261467 z. -/
def route686 : Chain :=
  ⟨⟨723533266, 9663676416⟩, 30, [], 30⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 723533266 9663676416 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 628309 (mod 8388608): B = 723812050 (mod 9663676416), clock 30, endpoint 9672635 + 129140163 z. -/
def route687 : Chain :=
  ⟨⟨723812050, 9663676416⟩, 30, [], 30⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 723812050 9663676416 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 628950 (mod 8388608): B = 724550482 (mod 9663676416), clock 30, endpoint 87142520 + 1162261467 z. -/
def route688 : Chain :=
  ⟨⟨724550482, 9663676416⟩, 30, [], 30⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 724550482 9663676416 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 628991 (mod 8388608): B = 724597714 (mod 9663676416), clock 30, endpoint 29049401 + 387420489 z. -/
def route689 : Chain :=
  ⟨⟨724597714, 9663676416⟩, 30, [], 30⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 724597714 9663676416 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 629075 (mod 8388608): B = 724694482 (mod 9663676416), clock 30, endpoint 29053280 + 387420489 z. -/
def route690 : Chain :=
  ⟨⟨724694482, 9663676416⟩, 30, [], 30⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 724694482 9663676416 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 629140 (mod 8388608): B = 724769362 (mod 9663676416), clock 30, endpoint 87168845 + 1162261467 z. -/
def route691 : Chain :=
  ⟨⟨724769362, 9663676416⟩, 30, [], 30⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 724769362 9663676416 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 629330 (mod 8388608): B = 724988242 (mod 9663676416), clock 30, endpoint 87195170 + 1162261467 z. -/
def route692 : Chain :=
  ⟨⟨724988242, 9663676416⟩, 30, [], 30⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 724988242 9663676416 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 629558 (mod 8388608): B = 725250898 (mod 9663676416), clock 30, endpoint 87226760 + 1162261467 z. -/
def route693 : Chain :=
  ⟨⟨725250898, 9663676416⟩, 30, [], 30⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 725250898 9663676416 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 629824 (mod 8388608): B = 725557330 (mod 9663676416), clock 30, endpoint 87263615 + 1162261467 z. -/
def route694 : Chain :=
  ⟨⟨725557330, 9663676416⟩, 30, [], 30⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 725557330 9663676416 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 630280 (mod 8388608): B = 726082642 (mod 9663676416), clock 30, endpoint 87326795 + 1162261467 z. -/
def route695 : Chain :=
  ⟨⟨726082642, 9663676416⟩, 30, [], 30⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 726082642 9663676416 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 630360 (mod 8388608): B = 726174802 (mod 9663676416), clock 30, endpoint 262013636 + 3486784401 z. -/
def route696 : Chain :=
  ⟨⟨726174802, 9663676416⟩, 30, [], 30⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 726174802 9663676416 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 630405 (mod 8388608): B = 726226642 (mod 9663676416), clock 30, endpoint 29114705 + 387420489 z. -/
def route697 : Chain :=
  ⟨⟨726226642, 9663676416⟩, 30, [], 30⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 726226642 9663676416 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 630802 (mod 8388608): B = 726683986 (mod 9663676416), clock 30, endpoint 87399119 + 1162261467 z. -/
def route698 : Chain :=
  ⟨⟨726683986, 9663676416⟩, 30, [], 30⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 726683986 9663676416 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 630808 (mod 8388608): B = 726690898 (mod 9663676416), clock 30, endpoint 29133317 + 387420489 z. -/
def route699 : Chain :=
  ⟨⟨726690898, 9663676416⟩, 30, [], 30⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 726690898 9663676416 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 631271 (mod 8388608): B = 727224274 (mod 9663676416), clock 30, endpoint 29154701 + 387420489 z. -/
def route700 : Chain :=
  ⟨⟨727224274, 9663676416⟩, 30, [], 30⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 727224274 9663676416 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 631341 (mod 8388608): B = 727304914 (mod 9663676416), clock 30, endpoint 359975 + 4782969 z. -/
def route701 : Chain :=
  ⟨⟨727304914, 9663676416⟩, 30, [], 30⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 727304914 9663676416 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 632485 (mod 8388608): B = 728622802 (mod 9663676416), clock 30, endpoint 29210768 + 387420489 z. -/
def route702 : Chain :=
  ⟨⟨728622802, 9663676416⟩, 30, [], 30⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 728622802 9663676416 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 632632 (mod 8388608): B = 728792146 (mod 9663676416), clock 30, endpoint 29217557 + 387420489 z. -/
def route703 : Chain :=
  ⟨⟨728792146, 9663676416⟩, 30, [], 30⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 728792146 9663676416 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 632665 (mod 8388608): B = 728830162 (mod 9663676416), clock 30, endpoint 9739694 + 129140163 z. -/
def route704 : Chain :=
  ⟨⟨728830162, 9663676416⟩, 30, [], 30⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 728830162 9663676416 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 632827 (mod 8388608): B = 729016786 (mod 9663676416), clock 30, endpoint 29226563 + 387420489 z. -/
def route705 : Chain :=
  ⟨⟨729016786, 9663676416⟩, 30, [], 30⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 729016786 9663676416 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 632839 (mod 8388608): B = 729030610 (mod 9663676416), clock 30, endpoint 87681350 + 1162261467 z. -/
def route706 : Chain :=
  ⟨⟨729030610, 9663676416⟩, 30, [], 30⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 729030610 9663676416 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 632991 (mod 8388608): B = 729205714 (mod 9663676416), clock 30, endpoint 87702410 + 1162261467 z. -/
def route707 : Chain :=
  ⟨⟨729205714, 9663676416⟩, 30, [], 30⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 729205714 9663676416 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 633065 (mod 8388608): B = 729290962 (mod 9663676416), clock 30, endpoint 29237555 + 387420489 z. -/
def route708 : Chain :=
  ⟨⟨729290962, 9663676416⟩, 30, [], 30⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 729290962 9663676416 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 633874 (mod 8388608): B = 730222930 (mod 9663676416), clock 30, endpoint 263474255 + 3486784401 z. -/
def route709 : Chain :=
  ⟨⟨730222930, 9663676416⟩, 30, [], 30⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 730222930 9663676416 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 634570 (mod 8388608): B = 731024722 (mod 9663676416), clock 30, endpoint 29307062 + 387420489 z. -/
def route710 : Chain :=
  ⟨⟨731024722, 9663676416⟩, 30, [], 30⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 731024722 9663676416 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 634603 (mod 8388608): B = 731062738 (mod 9663676416), clock 30, endpoint 9769529 + 129140163 z. -/
def route711 : Chain :=
  ⟨⟨731062738, 9663676416⟩, 30, [], 30⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 731062738 9663676416 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 634912 (mod 8388608): B = 731418706 (mod 9663676416), clock 30, endpoint 29322857 + 387420489 z. -/
def route712 : Chain :=
  ⟨⟨731418706, 9663676416⟩, 30, [], 30⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 731418706 9663676416 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 634981 (mod 8388608): B = 731498194 (mod 9663676416), clock 30, endpoint 263934389 + 3486784401 z. -/
def route713 : Chain :=
  ⟨⟨731498194, 9663676416⟩, 30, [], 30⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 731498194 9663676416 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 635135 (mod 8388608): B = 731675602 (mod 9663676416), clock 30, endpoint 9777719 + 129140163 z. -/
def route714 : Chain :=
  ⟨⟨731675602, 9663676416⟩, 30, [], 30⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 731675602 9663676416 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 635522 (mod 8388608): B = 732121426 (mod 9663676416), clock 30, endpoint 88053086 + 1162261467 z. -/
def route715 : Chain :=
  ⟨⟨732121426, 9663676416⟩, 30, [], 30⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 732121426 9663676416 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 635710 (mod 8388608): B = 732338002 (mod 9663676416), clock 30, endpoint 29359712 + 387420489 z. -/
def route716 : Chain :=
  ⟨⟨732338002, 9663676416⟩, 30, [], 30⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 732338002 9663676416 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 635755 (mod 8388608): B = 732389842 (mod 9663676416), clock 30, endpoint 29361791 + 387420489 z. -/
def route717 : Chain :=
  ⟨⟨732389842, 9663676416⟩, 30, [], 30⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 732389842 9663676416 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 635902 (mod 8388608): B = 732559186 (mod 9663676416), clock 30, endpoint 88105736 + 1162261467 z. -/
def route718 : Chain :=
  ⟨⟨732559186, 9663676416⟩, 30, [], 30⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 732559186 9663676416 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 635925 (mod 8388608): B = 732585682 (mod 9663676416), clock 30, endpoint 3263294 + 43046721 z. -/
def route719 : Chain :=
  ⟨⟨732585682, 9663676416⟩, 30, [], 30⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 732585682 9663676416 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 635946 (mod 8388608): B = 732609874 (mod 9663676416), clock 30, endpoint 29370611 + 387420489 z. -/
def route720 : Chain :=
  ⟨⟨732609874, 9663676416⟩, 30, [], 30⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 732609874 9663676416 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 636406 (mod 8388608): B = 733139794 (mod 9663676416), clock 30, endpoint 88175567 + 1162261467 z. -/
def route721 : Chain :=
  ⟨⟨733139794, 9663676416⟩, 30, [], 30⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 733139794 9663676416 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 636538 (mod 8388608): B = 733291858 (mod 9663676416), clock 30, endpoint 88193855 + 1162261467 z. -/
def route722 : Chain :=
  ⟨⟨733291858, 9663676416⟩, 30, [], 30⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 733291858 9663676416 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 636546 (mod 8388608): B = 733301074 (mod 9663676416), clock 30, endpoint 29398322 + 387420489 z. -/
def route723 : Chain :=
  ⟨⟨733301074, 9663676416⟩, 30, [], 30⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 733301074 9663676416 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 637123 (mod 8388608): B = 733965778 (mod 9663676416), clock 30, endpoint 29424971 + 387420489 z. -/
def route724 : Chain :=
  ⟨⟨733965778, 9663676416⟩, 30, [], 30⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 733965778 9663676416 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 637743 (mod 8388608): B = 734680018 (mod 9663676416), clock 30, endpoint 88360814 + 1162261467 z. -/
def route725 : Chain :=
  ⟨⟨734680018, 9663676416⟩, 30, [], 30⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 734680018 9663676416 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 638149 (mod 8388608): B = 735147730 (mod 9663676416), clock 30, endpoint 29472356 + 387420489 z. -/
def route726 : Chain :=
  ⟨⟨735147730, 9663676416⟩, 30, [], 30⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 735147730 9663676416 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 638334 (mod 8388608): B = 735360850 (mod 9663676416), clock 30, endpoint 9826967 + 129140163 z. -/
def route727 : Chain :=
  ⟨⟨735360850, 9663676416⟩, 30, [], 30⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 735360850 9663676416 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 638790 (mod 8388608): B = 735886162 (mod 9663676416), clock 30, endpoint 9833987 + 129140163 z. -/
def route728 : Chain :=
  ⟨⟨735886162, 9663676416⟩, 30, [], 30⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 735886162 9663676416 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 639358 (mod 8388608): B = 736540498 (mod 9663676416), clock 30, endpoint 29528192 + 387420489 z. -/
def route729 : Chain :=
  ⟨⟨736540498, 9663676416⟩, 30, [], 30⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 736540498 9663676416 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 639459 (mod 8388608): B = 736656850 (mod 9663676416), clock 30, endpoint 3281429 + 43046721 z. -/
def route730 : Chain :=
  ⟨⟨736656850, 9663676416⟩, 30, [], 30⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 736656850 9663676416 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 639601 (mod 8388608): B = 736820434 (mod 9663676416), clock 30, endpoint 88618241 + 1162261467 z. -/
def route731 : Chain :=
  ⟨⟨736820434, 9663676416⟩, 30, [], 30⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 736820434 9663676416 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 639806 (mod 8388608): B = 737056594 (mod 9663676416), clock 30, endpoint 88646645 + 1162261467 z. -/
def route732 : Chain :=
  ⟨⟨737056594, 9663676416⟩, 30, [], 30⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 737056594 9663676416 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 640092 (mod 8388608): B = 737386066 (mod 9663676416), clock 30, endpoint 88686272 + 1162261467 z. -/
def route733 : Chain :=
  ⟨⟨737386066, 9663676416⟩, 30, [], 30⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 737386066 9663676416 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 640470 (mod 8388608): B = 737821522 (mod 9663676416), clock 30, endpoint 88738643 + 1162261467 z. -/
def route734 : Chain :=
  ⟨⟨737821522, 9663676416⟩, 30, [], 30⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 737821522 9663676416 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 640531 (mod 8388608): B = 737891794 (mod 9663676416), clock 30, endpoint 9860789 + 129140163 z. -/
def route735 : Chain :=
  ⟨⟨737891794, 9663676416⟩, 30, [], 30⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 737891794 9663676416 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 640932 (mod 8388608): B = 738353746 (mod 9663676416), clock 30, endpoint 29600885 + 387420489 z. -/
def route736 : Chain :=
  ⟨⟨738353746, 9663676416⟩, 30, [], 30⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 738353746 9663676416 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 641042 (mod 8388608): B = 738480466 (mod 9663676416), clock 30, endpoint 88817897 + 1162261467 z. -/
def route737 : Chain :=
  ⟨⟨738480466, 9663676416⟩, 30, [], 30⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 738480466 9663676416 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 641046 (mod 8388608): B = 738485074 (mod 9663676416), clock 30, endpoint 29606150 + 387420489 z. -/
def route738 : Chain :=
  ⟨⟨738485074, 9663676416⟩, 30, [], 30⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 738485074 9663676416 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 641412 (mod 8388608): B = 738906706 (mod 9663676416), clock 30, endpoint 9874352 + 129140163 z. -/
def route739 : Chain :=
  ⟨⟨738906706, 9663676416⟩, 30, [], 30⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 738906706 9663676416 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 641448 (mod 8388608): B = 738948178 (mod 9663676416), clock 30, endpoint 29624717 + 387420489 z. -/
def route740 : Chain :=
  ⟨⟨738948178, 9663676416⟩, 30, [], 30⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 738948178 9663676416 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 641778 (mod 8388608): B = 739328338 (mod 9663676416), clock 30, endpoint 9879986 + 129140163 z. -/
def route741 : Chain :=
  ⟨⟨739328338, 9663676416⟩, 30, [], 30⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 739328338 9663676416 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 642523 (mod 8388608): B = 740186578 (mod 9663676416), clock 30, endpoint 3297152 + 43046721 z. -/
def route742 : Chain :=
  ⟨⟨740186578, 9663676416⟩, 30, [], 30⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 740186578 9663676416 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 643115 (mod 8388608): B = 740868562 (mod 9663676416), clock 30, endpoint 89105114 + 1162261467 z. -/
def route743 : Chain :=
  ⟨⟨740868562, 9663676416⟩, 30, [], 30⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 740868562 9663676416 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 643683 (mod 8388608): B = 741522898 (mod 9663676416), clock 30, endpoint 29727938 + 387420489 z. -/
def route744 : Chain :=
  ⟨⟨741522898, 9663676416⟩, 30, [], 30⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 741522898 9663676416 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 643797 (mod 8388608): B = 741654226 (mod 9663676416), clock 30, endpoint 29733203 + 387420489 z. -/
def route745 : Chain :=
  ⟨⟨741654226, 9663676416⟩, 30, [], 30⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 741654226 9663676416 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 643951 (mod 8388608): B = 741831634 (mod 9663676416), clock 30, endpoint 89220944 + 1162261467 z. -/
def route746 : Chain :=
  ⟨⟨741831634, 9663676416⟩, 30, [], 30⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 741831634 9663676416 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 644027 (mod 8388608): B = 741919186 (mod 9663676416), clock 30, endpoint 9914609 + 129140163 z. -/
def route747 : Chain :=
  ⟨⟨741919186, 9663676416⟩, 30, [], 30⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 741919186 9663676416 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 644103 (mod 8388608): B = 742006738 (mod 9663676416), clock 30, endpoint 89242004 + 1162261467 z. -/
def route748 : Chain :=
  ⟨⟨742006738, 9663676416⟩, 30, [], 30⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 742006738 9663676416 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 644299 (mod 8388608): B = 742232530 (mod 9663676416), clock 30, endpoint 29756387 + 387420489 z. -/
def route749 : Chain :=
  ⟨⟨742232530, 9663676416⟩, 30, [], 30⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 742232530 9663676416 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 644543 (mod 8388608): B = 742513618 (mod 9663676416), clock 30, endpoint 89302967 + 1162261467 z. -/
def route750 : Chain :=
  ⟨⟨742513618, 9663676416⟩, 30, [], 30⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 742513618 9663676416 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 644711 (mod 8388608): B = 742707154 (mod 9663676416), clock 30, endpoint 89326244 + 1162261467 z. -/
def route751 : Chain :=
  ⟨⟨742707154, 9663676416⟩, 30, [], 30⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 742707154 9663676416 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 645048 (mod 8388608): B = 743095378 (mod 9663676416), clock 30, endpoint 89372936 + 1162261467 z. -/
def route752 : Chain :=
  ⟨⟨743095378, 9663676416⟩, 30, [], 30⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 743095378 9663676416 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 645162 (mod 8388608): B = 743226706 (mod 9663676416), clock 30, endpoint 89388731 + 1162261467 z. -/
def route753 : Chain :=
  ⟨⟨743226706, 9663676416⟩, 30, [], 30⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 743226706 9663676416 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 645367 (mod 8388608): B = 743462866 (mod 9663676416), clock 30, endpoint 804754217 + 10460353203 z. -/
def route754 : Chain :=
  ⟨⟨743462866, 9663676416⟩, 30, [], 30⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 743462866 9663676416 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 645667 (mod 8388608): B = 743808466 (mod 9663676416), clock 30, endpoint 29819567 + 387420489 z. -/
def route755 : Chain :=
  ⟨⟨743808466, 9663676416⟩, 30, [], 30⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 743808466 9663676416 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 645747 (mod 8388608): B = 743900626 (mod 9663676416), clock 30, endpoint 89469785 + 1162261467 z. -/
def route756 : Chain :=
  ⟨⟨743900626, 9663676416⟩, 30, [], 30⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 743900626 9663676416 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 645901 (mod 8388608): B = 744078034 (mod 9663676416), clock 30, endpoint 29830376 + 387420489 z. -/
def route757 : Chain :=
  ⟨⟨744078034, 9663676416⟩, 30, [], 30⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 744078034 9663676416 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 646191 (mod 8388608): B = 744412114 (mod 9663676416), clock 30, endpoint 29843768 + 387420489 z. -/
def route758 : Chain :=
  ⟨⟨744412114, 9663676416⟩, 30, [], 30⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 744412114 9663676416 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 646285 (mod 8388608): B = 744520402 (mod 9663676416), clock 30, endpoint 3316457 + 43046721 z. -/
def route759 : Chain :=
  ⟨⟨744520402, 9663676416⟩, 30, [], 30⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 744520402 9663676416 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 646450 (mod 8388608): B = 744710482 (mod 9663676416), clock 30, endpoint 29855729 + 387420489 z. -/
def route760 : Chain :=
  ⟨⟨744710482, 9663676416⟩, 30, [], 30⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 744710482 9663676416 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 646503 (mod 8388608): B = 744771538 (mod 9663676416), clock 30, endpoint 29858177 + 387420489 z. -/
def route761 : Chain :=
  ⟨⟨744771538, 9663676416⟩, 30, [], 30⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 744771538 9663676416 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 646754 (mod 8388608): B = 745060690 (mod 9663676416), clock 30, endpoint 29869769 + 387420489 z. -/
def route762 : Chain :=
  ⟨⟨745060690, 9663676416⟩, 30, [], 30⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 745060690 9663676416 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 646997 (mod 8388608): B = 745340626 (mod 9663676416), clock 30, endpoint 29880992 + 387420489 z. -/
def route763 : Chain :=
  ⟨⟨745340626, 9663676416⟩, 30, [], 30⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 745340626 9663676416 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 647343 (mod 8388608): B = 745739218 (mod 9663676416), clock 30, endpoint 89690915 + 1162261467 z. -/
def route764 : Chain :=
  ⟨⟨745739218, 9663676416⟩, 30, [], 30⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 745739218 9663676416 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 647360 (mod 8388608): B = 745758802 (mod 9663676416), clock 30, endpoint 269079806 + 3486784401 z. -/
def route765 : Chain :=
  ⟨⟨745758802, 9663676416⟩, 30, [], 30⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 745758802 9663676416 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 647433 (mod 8388608): B = 745842898 (mod 9663676416), clock 30, endpoint 9967043 + 129140163 z. -/
def route766 : Chain :=
  ⟨⟨745842898, 9663676416⟩, 30, [], 30⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 745842898 9663676416 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 648103 (mod 8388608): B = 746614738 (mod 9663676416), clock 30, endpoint 89796215 + 1162261467 z. -/
def route767 : Chain :=
  ⟨⟨746614738, 9663676416⟩, 30, [], 30⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 746614738 9663676416 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 648383 (mod 8388608): B = 746937298 (mod 9663676416), clock 30, endpoint 9981668 + 129140163 z. -/
def route768 : Chain :=
  ⟨⟨746937298, 9663676416⟩, 30, [], 30⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 746937298 9663676416 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 648671 (mod 8388608): B = 747269074 (mod 9663676416), clock 30, endpoint 89874911 + 1162261467 z. -/
def route769 : Chain :=
  ⟨⟨747269074, 9663676416⟩, 30, [], 30⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 747269074 9663676416 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 649073 (mod 8388608): B = 747732178 (mod 9663676416), clock 30, endpoint 89930609 + 1162261467 z. -/
def route770 : Chain :=
  ⟨⟨747732178, 9663676416⟩, 30, [], 30⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 747732178 9663676416 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 649178 (mod 8388608): B = 747853138 (mod 9663676416), clock 30, endpoint 269835470 + 3486784401 z. -/
def route771 : Chain :=
  ⟨⟨747853138, 9663676416⟩, 30, [], 30⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 747853138 9663676416 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 649751 (mod 8388608): B = 748513234 (mod 9663676416), clock 30, endpoint 10002728 + 129140163 z. -/
def route772 : Chain :=
  ⟨⟨748513234, 9663676416⟩, 30, [], 30⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 748513234 9663676416 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 650891 (mod 8388608): B = 749826514 (mod 9663676416), clock 30, endpoint 10020278 + 129140163 z. -/
def route773 : Chain :=
  ⟨⟨749826514, 9663676416⟩, 30, [], 30⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 749826514 9663676416 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 650896 (mod 8388608): B = 749832274 (mod 9663676416), clock 30, endpoint 30061064 + 387420489 z. -/
def route774 : Chain :=
  ⟨⟨749832274, 9663676416⟩, 30, [], 30⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 749832274 9663676416 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 651124 (mod 8388608): B = 750094930 (mod 9663676416), clock 30, endpoint 30071594 + 387420489 z. -/
def route775 : Chain :=
  ⟨⟨750094930, 9663676416⟩, 30, [], 30⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 750094930 9663676416 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 651461 (mod 8388608): B = 750483154 (mod 9663676416), clock 30, endpoint 10029053 + 129140163 z. -/
def route776 : Chain :=
  ⟨⟨750483154, 9663676416⟩, 30, [], 30⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 750483154 9663676416 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 651816 (mod 8388608): B = 750892114 (mod 9663676416), clock 30, endpoint 30103553 + 387420489 z. -/
def route777 : Chain :=
  ⟨⟨750892114, 9663676416⟩, 30, [], 30⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 750892114 9663676416 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 651892 (mod 8388608): B = 750979666 (mod 9663676416), clock 30, endpoint 30107063 + 387420489 z. -/
def route778 : Chain :=
  ⟨⟨750979666, 9663676416⟩, 30, [], 30⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 750979666 9663676416 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 652352 (mod 8388608): B = 751509586 (mod 9663676416), clock 30, endpoint 90384923 + 1162261467 z. -/
def route779 : Chain :=
  ⟨⟨751509586, 9663676416⟩, 30, [], 30⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 751509586 9663676416 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 652677 (mod 8388608): B = 751883986 (mod 9663676416), clock 30, endpoint 10047773 + 129140163 z. -/
def route780 : Chain :=
  ⟨⟨751883986, 9663676416⟩, 30, [], 30⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 751883986 9663676416 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 653237 (mod 8388608): B = 752529106 (mod 9663676416), clock 30, endpoint 30169181 + 387420489 z. -/
def route781 : Chain :=
  ⟨⟨752529106, 9663676416⟩, 30, [], 30⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 752529106 9663676416 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 653272 (mod 8388608): B = 752569426 (mod 9663676416), clock 30, endpoint 814611512 + 10460353203 z. -/
def route782 : Chain :=
  ⟨⟨752569426, 9663676416⟩, 30, [], 30⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 752569426 9663676416 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 653450 (mod 8388608): B = 752774482 (mod 9663676416), clock 30, endpoint 30179018 + 387420489 z. -/
def route783 : Chain :=
  ⟨⟨752774482, 9663676416⟩, 30, [], 30⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 752774482 9663676416 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 653586 (mod 8388608): B = 752931154 (mod 9663676416), clock 30, endpoint 90555896 + 1162261467 z. -/
def route784 : Chain :=
  ⟨⟨752931154, 9663676416⟩, 30, [], 30⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 752931154 9663676416 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 653606 (mod 8388608): B = 752954194 (mod 9663676416), clock 30, endpoint 90558668 + 1162261467 z. -/
def route785 : Chain :=
  ⟨⟨752954194, 9663676416⟩, 30, [], 30⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 752954194 9663676416 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 653944 (mod 8388608): B = 753343570 (mod 9663676416), clock 30, endpoint 30201833 + 387420489 z. -/
def route786 : Chain :=
  ⟨⟨753343570, 9663676416⟩, 30, [], 30⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 753343570 9663676416 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 654134 (mod 8388608): B = 753562450 (mod 9663676416), clock 30, endpoint 30210608 + 387420489 z. -/
def route787 : Chain :=
  ⟨⟨753562450, 9663676416⟩, 30, [], 30⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 753562450 9663676416 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 654995 (mod 8388608): B = 754554322 (mod 9663676416), clock 30, endpoint 10083458 + 129140163 z. -/
def route788 : Chain :=
  ⟨⟨754554322, 9663676416⟩, 30, [], 30⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 754554322 9663676416 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 655198 (mod 8388608): B = 754788178 (mod 9663676416), clock 30, endpoint 30259748 + 387420489 z. -/
def route789 : Chain :=
  ⟨⟨754788178, 9663676416⟩, 30, [], 30⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 754788178 9663676416 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 656242 (mod 8388608): B = 755990866 (mod 9663676416), clock 30, endpoint 10102655 + 129140163 z. -/
def route790 : Chain :=
  ⟨⟨755990866, 9663676416⟩, 30, [], 30⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 755990866 9663676416 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 656551 (mod 8388608): B = 756346834 (mod 9663676416), clock 30, endpoint 30322235 + 387420489 z. -/
def route791 : Chain :=
  ⟨⟨756346834, 9663676416⟩, 30, [], 30⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 756346834 9663676416 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 656760 (mod 8388608): B = 756587602 (mod 9663676416), clock 30, endpoint 90995663 + 1162261467 z. -/
def route792 : Chain :=
  ⟨⟨756587602, 9663676416⟩, 30, [], 30⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 756587602 9663676416 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 657463 (mod 8388608): B = 757397458 (mod 9663676416), clock 30, endpoint 30364355 + 387420489 z. -/
def route793 : Chain :=
  ⟨⟨757397458, 9663676416⟩, 30, [], 30⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 757397458 9663676416 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 657465 (mod 8388608): B = 757399762 (mod 9663676416), clock 30, endpoint 10121483 + 129140163 z. -/
def route794 : Chain :=
  ⟨⟨757399762, 9663676416⟩, 30, [], 30⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 757399762 9663676416 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 657646 (mod 8388608): B = 757608274 (mod 9663676416), clock 30, endpoint 273355256 + 3486784401 z. -/
def route795 : Chain :=
  ⟨⟨757608274, 9663676416⟩, 30, [], 30⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 757608274 9663676416 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 657919 (mod 8388608): B = 757922770 (mod 9663676416), clock 30, endpoint 30385415 + 387420489 z. -/
def route796 : Chain :=
  ⟨⟨757922770, 9663676416⟩, 30, [], 30⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 757922770 9663676416 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 658127 (mod 8388608): B = 758162386 (mod 9663676416), clock 30, endpoint 3377225 + 43046721 z. -/
def route797 : Chain :=
  ⟨⟨758162386, 9663676416⟩, 30, [], 30⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 758162386 9663676416 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 658294 (mod 8388608): B = 758354770 (mod 9663676416), clock 30, endpoint 10134245 + 129140163 z. -/
def route798 : Chain :=
  ⟨⟨758354770, 9663676416⟩, 30, [], 30⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 758354770 9663676416 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 658484 (mod 8388608): B = 758573650 (mod 9663676416), clock 30, endpoint 10137170 + 129140163 z. -/
def route799 : Chain :=
  ⟨⟨758573650, 9663676416⟩, 30, [], 30⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 758573650 9663676416 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 658755 (mod 8388608): B = 758885842 (mod 9663676416), clock 30, endpoint 30424025 + 387420489 z. -/
def route800 : Chain :=
  ⟨⟨758885842, 9663676416⟩, 30, [], 30⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 758885842 9663676416 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 659441 (mod 8388608): B = 759676114 (mod 9663676416), clock 30, endpoint 91367120 + 1162261467 z. -/
def route801 : Chain :=
  ⟨⟨759676114, 9663676416⟩, 30, [], 30⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 759676114 9663676416 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 659667 (mod 8388608): B = 759936466 (mod 9663676416), clock 30, endpoint 30466145 + 387420489 z. -/
def route802 : Chain :=
  ⟨⟨759936466, 9663676416⟩, 30, [], 30⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 759936466 9663676416 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 659774 (mod 8388608): B = 760059730 (mod 9663676416), clock 30, endpoint 274239776 + 3486784401 z. -/
def route803 : Chain :=
  ⟨⟨760059730, 9663676416⟩, 30, [], 30⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 760059730 9663676416 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 660329 (mod 8388608): B = 760699090 (mod 9663676416), clock 30, endpoint 274470464 + 3486784401 z. -/
def route804 : Chain :=
  ⟨⟨760699090, 9663676416⟩, 30, [], 30⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 760699090 9663676416 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 661146 (mod 8388608): B = 761640274 (mod 9663676416), clock 30, endpoint 91603352 + 1162261467 z. -/
def route805 : Chain :=
  ⟨⟨761640274, 9663676416⟩, 30, [], 30⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 761640274 9663676416 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 661205 (mod 8388608): B = 761708242 (mod 9663676416), clock 30, endpoint 3393020 + 43046721 z. -/
def route806 : Chain :=
  ⟨⟨761708242, 9663676416⟩, 30, [], 30⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 761708242 9663676416 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 661225 (mod 8388608): B = 761731282 (mod 9663676416), clock 30, endpoint 30538100 + 387420489 z. -/
def route807 : Chain :=
  ⟨⟨761731282, 9663676416⟩, 30, [], 30⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 761731282 9663676416 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 661336 (mod 8388608): B = 761859154 (mod 9663676416), clock 30, endpoint 91629677 + 1162261467 z. -/
def route808 : Chain :=
  ⟨⟨761859154, 9663676416⟩, 30, [], 30⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 761859154 9663676416 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 661567 (mod 8388608): B = 762125266 (mod 9663676416), clock 30, endpoint 30553895 + 387420489 z. -/
def route809 : Chain :=
  ⟨⟨762125266, 9663676416⟩, 30, [], 30⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 762125266 9663676416 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 662159 (mod 8388608): B = 762807250 (mod 9663676416), clock 30, endpoint 3397916 + 43046721 z. -/
def route810 : Chain :=
  ⟨⟨762807250, 9663676416⟩, 30, [], 30⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 762807250 9663676416 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 662296 (mod 8388608): B = 762965074 (mod 9663676416), clock 30, endpoint 275288060 + 3486784401 z. -/
def route811 : Chain :=
  ⟨⟨762965074, 9663676416⟩, 30, [], 30⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 762965074 9663676416 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 662922 (mod 8388608): B = 763686226 (mod 9663676416), clock 30, endpoint 91849421 + 1162261467 z. -/
def route812 : Chain :=
  ⟨⟨763686226, 9663676416⟩, 30, [], 30⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 763686226 9663676416 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 662935 (mod 8388608): B = 763701202 (mod 9663676416), clock 30, endpoint 30617075 + 387420489 z. -/
def route813 : Chain :=
  ⟨⟨763701202, 9663676416⟩, 30, [], 30⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 763701202 9663676416 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 662981 (mod 8388608): B = 763754194 (mod 9663676416), clock 30, endpoint 30619199 + 387420489 z. -/
def route814 : Chain :=
  ⟨⟨763754194, 9663676416⟩, 30, [], 30⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 763754194 9663676416 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 663002 (mod 8388608): B = 763778386 (mod 9663676416), clock 30, endpoint 275581514 + 3486784401 z. -/
def route815 : Chain :=
  ⟨⟨763778386, 9663676416⟩, 30, [], 30⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 763778386 9663676416 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 663175 (mod 8388608): B = 763977682 (mod 9663676416), clock 30, endpoint 91884476 + 1162261467 z. -/
def route816 : Chain :=
  ⟨⟨763977682, 9663676416⟩, 30, [], 30⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 763977682 9663676416 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 663192 (mod 8388608): B = 763997266 (mod 9663676416), clock 30, endpoint 275660489 + 3486784401 z. -/
def route817 : Chain :=
  ⟨⟨763997266, 9663676416⟩, 30, [], 30⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 763997266 9663676416 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 663399 (mod 8388608): B = 764235730 (mod 9663676416), clock 30, endpoint 30638504 + 387420489 z. -/
def route818 : Chain :=
  ⟨⟨764235730, 9663676416⟩, 30, [], 30⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 764235730 9663676416 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 663877 (mod 8388608): B = 764786386 (mod 9663676416), clock 30, endpoint 10220195 + 129140163 z. -/
def route819 : Chain :=
  ⟨⟨764786386, 9663676416⟩, 30, [], 30⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 764786386 9663676416 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 663992 (mod 8388608): B = 764918866 (mod 9663676416), clock 30, endpoint 30665891 + 387420489 z. -/
def route820 : Chain :=
  ⟨⟨764918866, 9663676416⟩, 30, [], 30⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 764918866 9663676416 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 664083 (mod 8388608): B = 765023698 (mod 9663676416), clock 30, endpoint 30670094 + 387420489 z. -/
def route821 : Chain :=
  ⟨⟨765023698, 9663676416⟩, 30, [], 30⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 765023698 9663676416 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 664163 (mod 8388608): B = 765115858 (mod 9663676416), clock 30, endpoint 92021366 + 1162261467 z. -/
def route822 : Chain :=
  ⟨⟨765115858, 9663676416⟩, 30, [], 30⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 765115858 9663676416 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 664329 (mod 8388608): B = 765307090 (mod 9663676416), clock 30, endpoint 10227152 + 129140163 z. -/
def route823 : Chain :=
  ⟨⟨765307090, 9663676416⟩, 30, [], 30⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 765307090 9663676416 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 665011 (mod 8388608): B = 766092754 (mod 9663676416), clock 30, endpoint 2487749132 + 31381059609 z. -/
def route824 : Chain :=
  ⟨⟨766092754, 9663676416⟩, 30, [], 30⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 766092754 9663676416 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 665208 (mod 8388608): B = 766319698 (mod 9663676416), clock 30, endpoint 30722051 + 387420489 z. -/
def route825 : Chain :=
  ⟨⟨766319698, 9663676416⟩, 30, [], 30⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 766319698 9663676416 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 665241 (mod 8388608): B = 766357714 (mod 9663676416), clock 30, endpoint 10241192 + 129140163 z. -/
def route826 : Chain :=
  ⟨⟨766357714, 9663676416⟩, 30, [], 30⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 766357714 9663676416 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 666029 (mod 8388608): B = 767265490 (mod 9663676416), clock 30, endpoint 10253324 + 129140163 z. -/
def route827 : Chain :=
  ⟨⟨767265490, 9663676416⟩, 30, [], 30⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 767265490 9663676416 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 666215 (mod 8388608): B = 767479762 (mod 9663676416), clock 30, endpoint 92305676 + 1162261467 z. -/
def route828 : Chain :=
  ⟨⟨767479762, 9663676416⟩, 30, [], 30⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 767479762 9663676416 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 666227 (mod 8388608): B = 767493586 (mod 9663676416), clock 30, endpoint 276922010 + 3486784401 z. -/
def route829 : Chain :=
  ⟨⟨767493586, 9663676416⟩, 30, [], 30⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 767493586 9663676416 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 666343 (mod 8388608): B = 767627218 (mod 9663676416), clock 30, endpoint 10258157 + 129140163 z. -/
def route830 : Chain :=
  ⟨⟨767627218, 9663676416⟩, 30, [], 30⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 767627218 9663676416 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 666500 (mod 8388608): B = 767808082 (mod 9663676416), clock 30, endpoint 30781721 + 387420489 z. -/
def route831 : Chain :=
  ⟨⟨767808082, 9663676416⟩, 30, [], 30⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 767808082 9663676416 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 666545 (mod 8388608): B = 767859922 (mod 9663676416), clock 30, endpoint 92351396 + 1162261467 z. -/
def route832 : Chain :=
  ⟨⟨767859922, 9663676416⟩, 30, [], 30⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 767859922 9663676416 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 666904 (mod 8388608): B = 768273490 (mod 9663676416), clock 30, endpoint 92401136 + 1162261467 z. -/
def route833 : Chain :=
  ⟨⟨768273490, 9663676416⟩, 30, [], 30⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 768273490 9663676416 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 667010 (mod 8388608): B = 768395602 (mod 9663676416), clock 30, endpoint 277247468 + 3486784401 z. -/
def route834 : Chain :=
  ⟨⟨768395602, 9663676416⟩, 30, [], 30⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 768395602 9663676416 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 667397 (mod 8388608): B = 768841426 (mod 9663676416), clock 30, endpoint 10274384 + 129140163 z. -/
def route835 : Chain :=
  ⟨⟨768841426, 9663676416⟩, 30, [], 30⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 768841426 9663676416 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 667542 (mod 8388608): B = 769008466 (mod 9663676416), clock 30, endpoint 277468598 + 3486784401 z. -/
def route836 : Chain :=
  ⟨⟨769008466, 9663676416⟩, 30, [], 30⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 769008466 9663676416 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 667892 (mod 8388608): B = 769411666 (mod 9663676416), clock 30, endpoint 92538026 + 1162261467 z. -/
def route837 : Chain :=
  ⟨⟨769411666, 9663676416⟩, 30, [], 30⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 769411666 9663676416 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 668775 (mod 8388608): B = 770428882 (mod 9663676416), clock 30, endpoint 10295597 + 129140163 z. -/
def route838 : Chain :=
  ⟨⟨770428882, 9663676416⟩, 30, [], 30⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 770428882 9663676416 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 669043 (mod 8388608): B = 770737618 (mod 9663676416), clock 30, endpoint 92697500 + 1162261467 z. -/
def route839 : Chain :=
  ⟨⟨770737618, 9663676416⟩, 30, [], 30⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 770737618 9663676416 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 669426 (mod 8388608): B = 771178834 (mod 9663676416), clock 30, endpoint 30916856 + 387420489 z. -/
def route840 : Chain :=
  ⟨⟨771178834, 9663676416⟩, 30, [], 30⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 771178834 9663676416 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 669814 (mod 8388608): B = 771625810 (mod 9663676416), clock 30, endpoint 30934775 + 387420489 z. -/
def route841 : Chain :=
  ⟨⟨771625810, 9663676416⟩, 30, [], 30⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 771625810 9663676416 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 670125 (mod 8388608): B = 771984082 (mod 9663676416), clock 30, endpoint 3438794 + 43046721 z. -/
def route842 : Chain :=
  ⟨⟨771984082, 9663676416⟩, 30, [], 30⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 771984082 9663676416 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 670696 (mod 8388608): B = 772641874 (mod 9663676416), clock 30, endpoint 10325171 + 129140163 z. -/
def route843 : Chain :=
  ⟨⟨772641874, 9663676416⟩, 30, [], 30⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 772641874 9663676416 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 670803 (mod 8388608): B = 772765138 (mod 9663676416), clock 30, endpoint 10326818 + 129140163 z. -/
def route844 : Chain :=
  ⟨⟨772765138, 9663676416⟩, 30, [], 30⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 772765138 9663676416 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 671232 (mod 8388608): B = 773259346 (mod 9663676416), clock 30, endpoint 93000791 + 1162261467 z. -/
def route845 : Chain :=
  ⟨⟨773259346, 9663676416⟩, 30, [], 30⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 773259346 9663676416 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 671301 (mod 8388608): B = 773338834 (mod 9663676416), clock 30, endpoint 10334486 + 129140163 z. -/
def route846 : Chain :=
  ⟨⟨773338834, 9663676416⟩, 30, [], 30⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 773338834 9663676416 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 671686 (mod 8388608): B = 773782354 (mod 9663676416), clock 30, endpoint 3446804 + 43046721 z. -/
def route847 : Chain :=
  ⟨⟨773782354, 9663676416⟩, 30, [], 30⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 773782354 9663676416 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 671807 (mod 8388608): B = 773921746 (mod 9663676416), clock 30, endpoint 93080459 + 1162261467 z. -/
def route848 : Chain :=
  ⟨⟨773921746, 9663676416⟩, 30, [], 30⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 773921746 9663676416 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 672052 (mod 8388608): B = 774203986 (mod 9663676416), clock 30, endpoint 93114404 + 1162261467 z. -/
def route849 : Chain :=
  ⟨⟨774203986, 9663676416⟩, 30, [], 30⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 774203986 9663676416 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 672650 (mod 8388608): B = 774892882 (mod 9663676416), clock 30, endpoint 93197258 + 1162261467 z. -/
def route850 : Chain :=
  ⟨⟨774892882, 9663676416⟩, 30, [], 30⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 774892882 9663676416 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 672687 (mod 8388608): B = 774935506 (mod 9663676416), clock 30, endpoint 31067462 + 387420489 z. -/
def route851 : Chain :=
  ⟨⟨774935506, 9663676416⟩, 30, [], 30⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 774935506 9663676416 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 672856 (mod 8388608): B = 775130194 (mod 9663676416), clock 30, endpoint 93225800 + 1162261467 z. -/
def route852 : Chain :=
  ⟨⟨775130194, 9663676416⟩, 30, [], 30⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 775130194 9663676416 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 672946 (mod 8388608): B = 775233874 (mod 9663676416), clock 30, endpoint 279714809 + 3486784401 z. -/
def route853 : Chain :=
  ⟨⟨775233874, 9663676416⟩, 30, [], 30⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 775233874 9663676416 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 673066 (mod 8388608): B = 775372114 (mod 9663676416), clock 30, endpoint 279764687 + 3486784401 z. -/
def route854 : Chain :=
  ⟨⟨775372114, 9663676416⟩, 30, [], 30⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 775372114 9663676416 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 674245 (mod 8388608): B = 776730322 (mod 9663676416), clock 30, endpoint 280254755 + 3486784401 z. -/
def route855 : Chain :=
  ⟨⟨776730322, 9663676416⟩, 30, [], 30⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 776730322 9663676416 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 674387 (mod 8388608): B = 776893906 (mod 9663676416), clock 30, endpoint 31145978 + 387420489 z. -/
def route856 : Chain :=
  ⟨⟨776893906, 9663676416⟩, 30, [], 30⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 776893906 9663676416 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 674822 (mod 8388608): B = 777395026 (mod 9663676416), clock 30, endpoint 31166066 + 387420489 z. -/
def route857 : Chain :=
  ⟨⟨777395026, 9663676416⟩, 30, [], 30⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 777395026 9663676416 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 675038 (mod 8388608): B = 777643858 (mod 9663676416), clock 30, endpoint 10392014 + 129140163 z. -/
def route858 : Chain :=
  ⟨⟨777643858, 9663676416⟩, 30, [], 30⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 777643858 9663676416 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 675855 (mod 8388608): B = 778585042 (mod 9663676416), clock 30, endpoint 31213775 + 387420489 z. -/
def route859 : Chain :=
  ⟨⟨778585042, 9663676416⟩, 30, [], 30⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 778585042 9663676416 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 676239 (mod 8388608): B = 779027410 (mod 9663676416), clock 30, endpoint 3470168 + 43046721 z. -/
def route860 : Chain :=
  ⟨⟨779027410, 9663676416⟩, 30, [], 30⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 779027410 9663676416 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 676271 (mod 8388608): B = 779064274 (mod 9663676416), clock 30, endpoint 93698957 + 1162261467 z. -/
def route861 : Chain :=
  ⟨⟨779064274, 9663676416⟩, 30, [], 30⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 779064274 9663676416 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 676375 (mod 8388608): B = 779184082 (mod 9663676416), clock 30, endpoint 10412597 + 129140163 z. -/
def route862 : Chain :=
  ⟨⟨779184082, 9663676416⟩, 30, [], 30⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 779184082 9663676416 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 676457 (mod 8388608): B = 779278546 (mod 9663676416), clock 30, endpoint 31241576 + 387420489 z. -/
def route863 : Chain :=
  ⟨⟨779278546, 9663676416⟩, 30, [], 30⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 779278546 9663676416 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 676487 (mod 8388608): B = 779313106 (mod 9663676416), clock 30, endpoint 31242962 + 387420489 z. -/
def route864 : Chain :=
  ⟨⟨779313106, 9663676416⟩, 30, [], 30⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 779313106 9663676416 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 676520 (mod 8388608): B = 779351122 (mod 9663676416), clock 30, endpoint 10414829 + 129140163 z. -/
def route865 : Chain :=
  ⟨⟨779351122, 9663676416⟩, 30, [], 30⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 779351122 9663676416 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 676799 (mod 8388608): B = 779672530 (mod 9663676416), clock 30, endpoint 31257371 + 387420489 z. -/
def route866 : Chain :=
  ⟨⟨779672530, 9663676416⟩, 30, [], 30⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 779672530 9663676416 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 676913 (mod 8388608): B = 779803858 (mod 9663676416), clock 30, endpoint 31262636 + 387420489 z. -/
def route867 : Chain :=
  ⟨⟨779803858, 9663676416⟩, 30, [], 30⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 779803858 9663676416 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 677059 (mod 8388608): B = 779972050 (mod 9663676416), clock 30, endpoint 10423127 + 129140163 z. -/
def route868 : Chain :=
  ⟨⟨779972050, 9663676416⟩, 30, [], 30⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 779972050 9663676416 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 677407 (mod 8388608): B = 780372946 (mod 9663676416), clock 30, endpoint 31285451 + 387420489 z. -/
def route869 : Chain :=
  ⟨⟨780372946, 9663676416⟩, 30, [], 30⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 780372946 9663676416 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 677624 (mod 8388608): B = 780622930 (mod 9663676416), clock 30, endpoint 93886418 + 1162261467 z. -/
def route870 : Chain :=
  ⟨⟨780622930, 9663676416⟩, 30, [], 30⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 780622930 9663676416 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 677776 (mod 8388608): B = 780798034 (mod 9663676416), clock 30, endpoint 93907478 + 1162261467 z. -/
def route871 : Chain :=
  ⟨⟨780798034, 9663676416⟩, 30, [], 30⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 780798034 9663676416 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 677943 (mod 8388608): B = 780990418 (mod 9663676416), clock 30, endpoint 93930617 + 1162261467 z. -/
def route872 : Chain :=
  ⟨⟨780990418, 9663676416⟩, 30, [], 30⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 780990418 9663676416 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 678198 (mod 8388608): B = 781284178 (mod 9663676416), clock 30, endpoint 281897840 + 3486784401 z. -/
def route873 : Chain :=
  ⟨⟨781284178, 9663676416⟩, 30, [], 30⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 781284178 9663676416 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 678323 (mod 8388608): B = 781428178 (mod 9663676416), clock 30, endpoint 93983267 + 1162261467 z. -/
def route874 : Chain :=
  ⟨⟨781428178, 9663676416⟩, 30, [], 30⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 781428178 9663676416 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 678547 (mod 8388608): B = 781686226 (mod 9663676416), clock 30, endpoint 31338101 + 387420489 z. -/
def route875 : Chain :=
  ⟨⟨781686226, 9663676416⟩, 30, [], 30⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 781686226 9663676416 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 678722 (mod 8388608): B = 781887826 (mod 9663676416), clock 30, endpoint 31346183 + 387420489 z. -/
def route876 : Chain :=
  ⟨⟨781887826, 9663676416⟩, 30, [], 30⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 781887826 9663676416 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 679109 (mod 8388608): B = 782333650 (mod 9663676416), clock 30, endpoint 31364057 + 387420489 z. -/
def route877 : Chain :=
  ⟨⟨782333650, 9663676416⟩, 30, [], 30⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 782333650 9663676416 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 680307 (mod 8388608): B = 783713746 (mod 9663676416), clock 30, endpoint 94258154 + 1162261467 z. -/
def route878 : Chain :=
  ⟨⟨783713746, 9663676416⟩, 30, [], 30⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 783713746 9663676416 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 680479 (mod 8388608): B = 783911890 (mod 9663676416), clock 30, endpoint 10475777 + 129140163 z. -/
def route879 : Chain :=
  ⟨⟨783911890, 9663676416⟩, 30, [], 30⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 783911890 9663676416 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 681095 (mod 8388608): B = 784621522 (mod 9663676416), clock 30, endpoint 94367333 + 1162261467 z. -/
def route880 : Chain :=
  ⟨⟨784621522, 9663676416⟩, 30, [], 30⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 784621522 9663676416 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 681375 (mod 8388608): B = 784944082 (mod 9663676416), clock 30, endpoint 283218383 + 3486784401 z. -/
def route881 : Chain :=
  ⟨⟨784944082, 9663676416⟩, 30, [], 30⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 784944082 9663676416 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 681415 (mod 8388608): B = 784990162 (mod 9663676416), clock 30, endpoint 10490186 + 129140163 z. -/
def route882 : Chain :=
  ⟨⟨784990162, 9663676416⟩, 30, [], 30⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 784990162 9663676416 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 681907 (mod 8388608): B = 785556946 (mod 9663676416), clock 30, endpoint 283439513 + 3486784401 z. -/
def route883 : Chain :=
  ⟨⟨785556946, 9663676416⟩, 30, [], 30⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 785556946 9663676416 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 682046 (mod 8388608): B = 785717074 (mod 9663676416), clock 30, endpoint 3499967 + 43046721 z. -/
def route884 : Chain :=
  ⟨⟨785717074, 9663676416⟩, 30, [], 30⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 785717074 9663676416 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 683002 (mod 8388608): B = 786818386 (mod 9663676416), clock 30, endpoint 94631552 + 1162261467 z. -/
def route885 : Chain :=
  ⟨⟨786818386, 9663676416⟩, 30, [], 30⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 786818386 9663676416 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 683512 (mod 8388608): B = 787405906 (mod 9663676416), clock 30, endpoint 94702214 + 1162261467 z. -/
def route886 : Chain :=
  ⟨⟨787405906, 9663676416⟩, 30, [], 30⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 787405906 9663676416 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 683860 (mod 8388608): B = 787806802 (mod 9663676416), clock 30, endpoint 31583477 + 387420489 z. -/
def route887 : Chain :=
  ⟨⟨787806802, 9663676416⟩, 30, [], 30⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 787806802 9663676416 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 684066 (mod 8388608): B = 788044114 (mod 9663676416), clock 30, endpoint 94778972 + 1162261467 z. -/
def route888 : Chain :=
  ⟨⟨788044114, 9663676416⟩, 30, [], 30⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 788044114 9663676416 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 684164 (mod 8388608): B = 788157010 (mod 9663676416), clock 30, endpoint 31597517 + 387420489 z. -/
def route889 : Chain :=
  ⟨⟨788157010, 9663676416⟩, 30, [], 30⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 788157010 9663676416 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 684974 (mod 8388608): B = 789090130 (mod 9663676416), clock 30, endpoint 854142995 + 10460353203 z. -/
def route890 : Chain :=
  ⟨⟨789090130, 9663676416⟩, 30, [], 30⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 789090130 9663676416 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 685266 (mod 8388608): B = 789426514 (mod 9663676416), clock 30, endpoint 31648412 + 387420489 z. -/
def route891 : Chain :=
  ⟨⟨789426514, 9663676416⟩, 30, [], 30⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 789426514 9663676416 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 685303 (mod 8388608): B = 789469138 (mod 9663676416), clock 30, endpoint 31650122 + 387420489 z. -/
def route892 : Chain :=
  ⟨⟨789469138, 9663676416⟩, 30, [], 30⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 789469138 9663676416 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 685951 (mod 8388608): B = 790215634 (mod 9663676416), clock 30, endpoint 10560017 + 129140163 z. -/
def route893 : Chain :=
  ⟨⟨790215634, 9663676416⟩, 30, [], 30⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 790215634 9663676416 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 686064 (mod 8388608): B = 790345810 (mod 9663676416), clock 30, endpoint 31685267 + 387420489 z. -/
def route894 : Chain :=
  ⟨⟨790345810, 9663676416⟩, 30, [], 30⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 790345810 9663676416 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 686129 (mod 8388608): B = 790420690 (mod 9663676416), clock 30, endpoint 95064806 + 1162261467 z. -/
def route895 : Chain :=
  ⟨⟨790420690, 9663676416⟩, 30, [], 30⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 790420690 9663676416 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 686406 (mod 8388608): B = 790739794 (mod 9663676416), clock 30, endpoint 31701062 + 387420489 z. -/
def route896 : Chain :=
  ⟨⟨790739794, 9663676416⟩, 30, [], 30⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 790739794 9663676416 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 687170 (mod 8388608): B = 791619922 (mod 9663676416), clock 30, endpoint 95209040 + 1162261467 z. -/
def route897 : Chain :=
  ⟨⟨791619922, 9663676416⟩, 30, [], 30⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 791619922 9663676416 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 687710 (mod 8388608): B = 792242002 (mod 9663676416), clock 30, endpoint 95283857 + 1162261467 z. -/
def route898 : Chain :=
  ⟨⟨792242002, 9663676416⟩, 30, [], 30⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 792242002 9663676416 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 687982 (mod 8388608): B = 792555346 (mod 9663676416), clock 30, endpoint 10591283 + 129140163 z. -/
def route899 : Chain :=
  ⟨⟨792555346, 9663676416⟩, 30, [], 30⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 792555346 9663676416 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 688101 (mod 8388608): B = 792692434 (mod 9663676416), clock 30, endpoint 31779344 + 387420489 z. -/
def route900 : Chain :=
  ⟨⟨792692434, 9663676416⟩, 30, [], 30⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 792692434 9663676416 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 688248 (mod 8388608): B = 792861778 (mod 9663676416), clock 30, endpoint 10595378 + 129140163 z. -/
def route901 : Chain :=
  ⟨⟨792861778, 9663676416⟩, 30, [], 30⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 792861778 9663676416 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 689234 (mod 8388608): B = 793997650 (mod 9663676416), clock 30, endpoint 286485032 + 3486784401 z. -/
def route902 : Chain :=
  ⟨⟨793997650, 9663676416⟩, 30, [], 30⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 793997650 9663676416 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 689240 (mod 8388608): B = 794004562 (mod 9663676416), clock 30, endpoint 286487525 + 3486784401 z. -/
def route903 : Chain :=
  ⟨⟨794004562, 9663676416⟩, 30, [], 30⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 794004562 9663676416 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 689286 (mod 8388608): B = 794057554 (mod 9663676416), clock 30, endpoint 31834073 + 387420489 z. -/
def route904 : Chain :=
  ⟨⟨794057554, 9663676416⟩, 30, [], 30⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 794057554 9663676416 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 689742 (mod 8388608): B = 794582866 (mod 9663676416), clock 30, endpoint 95565395 + 1162261467 z. -/
def route905 : Chain :=
  ⟨⟨794582866, 9663676416⟩, 30, [], 30⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 794582866 9663676416 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 689799 (mod 8388608): B = 794648530 (mod 9663676416), clock 30, endpoint 286719878 + 3486784401 z. -/
def route906 : Chain :=
  ⟨⟨794648530, 9663676416⟩, 30, [], 30⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 794648530 9663676416 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 690319 (mod 8388608): B = 795247570 (mod 9663676416), clock 30, endpoint 31881782 + 387420489 z. -/
def route907 : Chain :=
  ⟨⟨795247570, 9663676416⟩, 30, [], 30⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 795247570 9663676416 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 690718 (mod 8388608): B = 795707218 (mod 9663676416), clock 30, endpoint 10633403 + 129140163 z. -/
def route908 : Chain :=
  ⟨⟨795707218, 9663676416⟩, 30, [], 30⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 795707218 9663676416 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 691326 (mod 8388608): B = 796407634 (mod 9663676416), clock 30, endpoint 10642763 + 129140163 z. -/
def route909 : Chain :=
  ⟨⟨796407634, 9663676416⟩, 30, [], 30⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 796407634 9663676416 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 691377 (mod 8388608): B = 796466386 (mod 9663676416), clock 30, endpoint 31930643 + 387420489 z. -/
def route910 : Chain :=
  ⟨⟨796466386, 9663676416⟩, 30, [], 30⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 796466386 9663676416 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 691635 (mod 8388608): B = 796763602 (mod 9663676416), clock 30, endpoint 31942559 + 387420489 z. -/
def route911 : Chain :=
  ⟨⟨796763602, 9663676416⟩, 30, [], 30⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 796763602 9663676416 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 691637 (mod 8388608): B = 796765906 (mod 9663676416), clock 30, endpoint 10647551 + 129140163 z. -/
def route912 : Chain :=
  ⟨⟨796765906, 9663676416⟩, 30, [], 30⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 796765906 9663676416 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 692281 (mod 8388608): B = 797507794 (mod 9663676416), clock 30, endpoint 31972394 + 387420489 z. -/
def route913 : Chain :=
  ⟨⟨797507794, 9663676416⟩, 30, [], 30⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 797507794 9663676416 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 692289 (mod 8388608): B = 797517010 (mod 9663676416), clock 30, endpoint 31972763 + 387420489 z. -/
def route914 : Chain :=
  ⟨⟨797517010, 9663676416⟩, 30, [], 30⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 797517010 9663676416 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 692421 (mod 8388608): B = 797669074 (mod 9663676416), clock 30, endpoint 95936582 + 1162261467 z. -/
def route915 : Chain :=
  ⟨⟨797669074, 9663676416⟩, 30, [], 30⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 797669074 9663676416 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 692658 (mod 8388608): B = 797942098 (mod 9663676416), clock 30, endpoint 95969414 + 1162261467 z. -/
def route916 : Chain :=
  ⟨⟨797942098, 9663676416⟩, 30, [], 30⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 797942098 9663676416 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 692745 (mod 8388608): B = 798042322 (mod 9663676416), clock 30, endpoint 31993823 + 387420489 z. -/
def route917 : Chain :=
  ⟨⟨798042322, 9663676416⟩, 30, [], 30⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 798042322 9663676416 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 692891 (mod 8388608): B = 798210514 (mod 9663676416), clock 30, endpoint 10666856 + 129140163 z. -/
def route918 : Chain :=
  ⟨⟨798210514, 9663676416⟩, 30, [], 30⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 798210514 9663676416 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 693000 (mod 8388608): B = 798336082 (mod 9663676416), clock 30, endpoint 96016799 + 1162261467 z. -/
def route919 : Chain :=
  ⟨⟨798336082, 9663676416⟩, 30, [], 30⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 798336082 9663676416 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 693608 (mod 8388608): B = 799036498 (mod 9663676416), clock 30, endpoint 96101039 + 1162261467 z. -/
def route920 : Chain :=
  ⟨⟨799036498, 9663676416⟩, 30, [], 30⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 799036498 9663676416 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 693695 (mod 8388608): B = 799136722 (mod 9663676416), clock 30, endpoint 32037698 + 387420489 z. -/
def route921 : Chain :=
  ⟨⟨799136722, 9663676416⟩, 30, [], 30⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 799136722 9663676416 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 693809 (mod 8388608): B = 799268050 (mod 9663676416), clock 30, endpoint 32042963 + 387420489 z. -/
def route922 : Chain :=
  ⟨⟨799268050, 9663676416⟩, 30, [], 30⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 799268050 9663676416 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 694250 (mod 8388608): B = 799776082 (mod 9663676416), clock 30, endpoint 32063330 + 387420489 z. -/
def route923 : Chain :=
  ⟨⟨799776082, 9663676416⟩, 30, [], 30⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 799776082 9663676416 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 694258 (mod 8388608): B = 799785298 (mod 9663676416), clock 30, endpoint 288573293 + 3486784401 z. -/
def route924 : Chain :=
  ⟨⟨799785298, 9663676416⟩, 30, [], 30⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 799785298 9663676416 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 694288 (mod 8388608): B = 799819858 (mod 9663676416), clock 30, endpoint 32065085 + 387420489 z. -/
def route925 : Chain :=
  ⟨⟨799819858, 9663676416⟩, 30, [], 30⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 799819858 9663676416 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 694482 (mod 8388608): B = 800043346 (mod 9663676416), clock 30, endpoint 96222134 + 1162261467 z. -/
def route926 : Chain :=
  ⟨⟨800043346, 9663676416⟩, 30, [], 30⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 800043346 9663676416 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 694782 (mod 8388608): B = 800388946 (mod 9663676416), clock 30, endpoint 32087900 + 387420489 z. -/
def route927 : Chain :=
  ⟨⟨800388946, 9663676416⟩, 30, [], 30⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 800388946 9663676416 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 694819 (mod 8388608): B = 800431570 (mod 9663676416), clock 30, endpoint 96268826 + 1162261467 z. -/
def route928 : Chain :=
  ⟨⟨800431570, 9663676416⟩, 30, [], 30⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 800431570 9663676416 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 695399 (mod 8388608): B = 801099730 (mod 9663676416), clock 30, endpoint 10705466 + 129140163 z. -/
def route929 : Chain :=
  ⟨⟨801099730, 9663676416⟩, 30, [], 30⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 801099730 9663676416 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 695791 (mod 8388608): B = 801551314 (mod 9663676416), clock 30, endpoint 32134502 + 387420489 z. -/
def route930 : Chain :=
  ⟨⟨801551314, 9663676416⟩, 30, [], 30⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 801551314 9663676416 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 696425 (mod 8388608): B = 802281682 (mod 9663676416), clock 30, endpoint 10721261 + 129140163 z. -/
def route931 : Chain :=
  ⟨⟨802281682, 9663676416⟩, 30, [], 30⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 802281682 9663676416 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 696901 (mod 8388608): B = 802830034 (mod 9663676416), clock 30, endpoint 3576197 + 43046721 z. -/
def route932 : Chain :=
  ⟨⟨802830034, 9663676416⟩, 30, [], 30⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 802830034 9663676416 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 697315 (mod 8388608): B = 803306962 (mod 9663676416), clock 30, endpoint 3578321 + 43046721 z. -/
def route933 : Chain :=
  ⟨⟨803306962, 9663676416⟩, 30, [], 30⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 803306962 9663676416 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 697703 (mod 8388608): B = 803753938 (mod 9663676416), clock 30, endpoint 10740935 + 129140163 z. -/
def route934 : Chain :=
  ⟨⟨803753938, 9663676416⟩, 30, [], 30⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 803753938 9663676416 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 697883 (mod 8388608): B = 803961298 (mod 9663676416), clock 30, endpoint 32231117 + 387420489 z. -/
def route935 : Chain :=
  ⟨⟨803961298, 9663676416⟩, 30, [], 30⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 803961298 9663676416 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 698499 (mod 8388608): B = 804670930 (mod 9663676416), clock 30, endpoint 290336096 + 3486784401 z. -/
def route936 : Chain :=
  ⟨⟨804670930, 9663676416⟩, 30, [], 30⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 804670930 9663676416 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 698615 (mod 8388608): B = 804804562 (mod 9663676416), clock 30, endpoint 10754975 + 129140163 z. -/
def route937 : Chain :=
  ⟨⟨804804562, 9663676416⟩, 30, [], 30⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 804804562 9663676416 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 699016 (mod 8388608): B = 805266514 (mod 9663676416), clock 30, endpoint 290550989 + 3486784401 z. -/
def route938 : Chain :=
  ⟨⟨805266514, 9663676416⟩, 30, [], 30⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 805266514 9663676416 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 699025 (mod 8388608): B = 805276882 (mod 9663676416), clock 30, endpoint 3587096 + 43046721 z. -/
def route939 : Chain :=
  ⟨⟨805276882, 9663676416⟩, 30, [], 30⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 805276882 9663676416 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 699540 (mod 8388608): B = 805870162 (mod 9663676416), clock 30, endpoint 32307644 + 387420489 z. -/
def route940 : Chain :=
  ⟨⟨805870162, 9663676416⟩, 30, [], 30⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 805870162 9663676416 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 699774 (mod 8388608): B = 806139730 (mod 9663676416), clock 30, endpoint 32318453 + 387420489 z. -/
def route941 : Chain :=
  ⟨⟨806139730, 9663676416⟩, 30, [], 30⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 806139730 9663676416 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 699848 (mod 8388608): B = 806224978 (mod 9663676416), clock 30, endpoint 96965606 + 1162261467 z. -/
def route942 : Chain :=
  ⟨⟨806224978, 9663676416⟩, 30, [], 30⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 806224978 9663676416 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 700376 (mod 8388608): B = 806833234 (mod 9663676416), clock 30, endpoint 32346254 + 387420489 z. -/
def route943 : Chain :=
  ⟨⟨806833234, 9663676416⟩, 30, [], 30⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 806833234 9663676416 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 700532 (mod 8388608): B = 807012946 (mod 9663676416), clock 30, endpoint 97060376 + 1162261467 z. -/
def route944 : Chain :=
  ⟨⟨807012946, 9663676416⟩, 30, [], 30⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 807012946 9663676416 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 700976 (mod 8388608): B = 807524434 (mod 9663676416), clock 30, endpoint 32373965 + 387420489 z. -/
def route945 : Chain :=
  ⟨⟨807524434, 9663676416⟩, 30, [], 30⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 807524434 9663676416 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 701077 (mod 8388608): B = 807640786 (mod 9663676416), clock 30, endpoint 3597626 + 43046721 z. -/
def route946 : Chain :=
  ⟨⟨807640786, 9663676416⟩, 30, [], 30⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 807640786 9663676416 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 701672 (mod 8388608): B = 808326226 (mod 9663676416), clock 30, endpoint 97218326 + 1162261467 z. -/
def route947 : Chain :=
  ⟨⟨808326226, 9663676416⟩, 30, [], 30⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 808326226 9663676416 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 701807 (mod 8388608): B = 808481746 (mod 9663676416), clock 30, endpoint 10804115 + 129140163 z. -/
def route948 : Chain :=
  ⟨⟨808481746, 9663676416⟩, 30, [], 30⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 808481746 9663676416 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 702005 (mod 8388608): B = 808709842 (mod 9663676416), clock 30, endpoint 10807163 + 129140163 z. -/
def route949 : Chain :=
  ⟨⟨808709842, 9663676416⟩, 30, [], 30⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 808709842 9663676416 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 702466 (mod 8388608): B = 809240914 (mod 9663676416), clock 30, endpoint 32442779 + 387420489 z. -/
def route950 : Chain :=
  ⟨⟨809240914, 9663676416⟩, 30, [], 30⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 809240914 9663676416 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 702947 (mod 8388608): B = 809795026 (mod 9663676416), clock 30, endpoint 10821665 + 129140163 z. -/
def route951 : Chain :=
  ⟨⟨809795026, 9663676416⟩, 30, [], 30⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 809795026 9663676416 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 703813 (mod 8388608): B = 810792658 (mod 9663676416), clock 30, endpoint 3611666 + 43046721 z. -/
def route952 : Chain :=
  ⟨⟨810792658, 9663676416⟩, 30, [], 30⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 810792658 9663676416 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 703814 (mod 8388608): B = 810793810 (mod 9663676416), clock 30, endpoint 10835012 + 129140163 z. -/
def route953 : Chain :=
  ⟨⟨810793810, 9663676416⟩, 30, [], 30⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 810793810 9663676416 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 704216 (mod 8388608): B = 811256914 (mod 9663676416), clock 30, endpoint 97570802 + 1162261467 z. -/
def route954 : Chain :=
  ⟨⟨811256914, 9663676416⟩, 30, [], 30⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 811256914 9663676416 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 704650 (mod 8388608): B = 811756882 (mod 9663676416), clock 30, endpoint 10847882 + 129140163 z. -/
def route955 : Chain :=
  ⟨⟨811756882, 9663676416⟩, 30, [], 30⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 811756882 9663676416 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 704884 (mod 8388608): B = 812026450 (mod 9663676416), clock 30, endpoint 97663355 + 1162261467 z. -/
def route956 : Chain :=
  ⟨⟨812026450, 9663676416⟩, 30, [], 30⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 812026450 9663676416 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 705066 (mod 8388608): B = 812236114 (mod 9663676416), clock 30, endpoint 293065715 + 3486784401 z. -/
def route957 : Chain :=
  ⟨⟨812236114, 9663676416⟩, 30, [], 30⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 812236114 9663676416 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 705415 (mod 8388608): B = 812638162 (mod 9663676416), clock 30, endpoint 32578976 + 387420489 z. -/
def route958 : Chain :=
  ⟨⟨812638162, 9663676416⟩, 30, [], 30⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 812638162 9663676416 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 705522 (mod 8388608): B = 812761426 (mod 9663676416), clock 30, endpoint 293255255 + 3486784401 z. -/
def route959 : Chain :=
  ⟨⟨812761426, 9663676416⟩, 30, [], 30⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 812761426 9663676416 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 705959 (mod 8388608): B = 813264850 (mod 9663676416), clock 30, endpoint 880310693 + 10460353203 z. -/
def route960 : Chain :=
  ⟨⟨813264850, 9663676416⟩, 30, [], 30⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 813264850 9663676416 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 706006 (mod 8388608): B = 813318994 (mod 9663676416), clock 30, endpoint 293456432 + 3486784401 z. -/
def route961 : Chain :=
  ⟨⟨813318994, 9663676416⟩, 30, [], 30⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 813318994 9663676416 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 706066 (mod 8388608): B = 813388114 (mod 9663676416), clock 30, endpoint 293481371 + 3486784401 z. -/
def route962 : Chain :=
  ⟨⟨813388114, 9663676416⟩, 30, [], 30⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 813388114 9663676416 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 706327 (mod 8388608): B = 813688786 (mod 9663676416), clock 30, endpoint 32621096 + 387420489 z. -/
def route963 : Chain :=
  ⟨⟨813688786, 9663676416⟩, 30, [], 30⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 813688786 9663676416 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 707255 (mod 8388608): B = 814757842 (mod 9663676416), clock 30, endpoint 293975588 + 3486784401 z. -/
def route964 : Chain :=
  ⟨⟨814757842, 9663676416⟩, 30, [], 30⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 814757842 9663676416 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 707269 (mod 8388608): B = 814773970 (mod 9663676416), clock 30, endpoint 10888202 + 129140163 z. -/
def route965 : Chain :=
  ⟨⟨814773970, 9663676416⟩, 30, [], 30⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 814773970 9663676416 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 707630 (mod 8388608): B = 815189842 (mod 9663676416), clock 30, endpoint 294131459 + 3486784401 z. -/
def route966 : Chain :=
  ⟨⟨815189842, 9663676416⟩, 30, [], 30⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 815189842 9663676416 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 707825 (mod 8388608): B = 815414482 (mod 9663676416), clock 30, endpoint 294212513 + 3486784401 z. -/
def route967 : Chain :=
  ⟨⟨815414482, 9663676416⟩, 30, [], 30⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 815414482 9663676416 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 707935 (mod 8388608): B = 815541202 (mod 9663676416), clock 30, endpoint 98086079 + 1162261467 z. -/
def route968 : Chain :=
  ⟨⟨815541202, 9663676416⟩, 30, [], 30⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 815541202 9663676416 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 708037 (mod 8388608): B = 815658706 (mod 9663676416), clock 30, endpoint 32700071 + 387420489 z. -/
def route969 : Chain :=
  ⟨⟨815658706, 9663676416⟩, 30, [], 30⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 815658706 9663676416 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 708203 (mod 8388608): B = 815849938 (mod 9663676416), clock 30, endpoint 32707739 + 387420489 z. -/
def route970 : Chain :=
  ⟨⟨815849938, 9663676416⟩, 30, [], 30⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 815849938 9663676416 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 708289 (mod 8388608): B = 815949010 (mod 9663676416), clock 30, endpoint 98135126 + 1162261467 z. -/
def route971 : Chain :=
  ⟨⟨815949010, 9663676416⟩, 30, [], 30⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 815949010 9663676416 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 708463 (mod 8388608): B = 816149458 (mod 9663676416), clock 30, endpoint 32719745 + 387420489 z. -/
def route972 : Chain :=
  ⟨⟨816149458, 9663676416⟩, 30, [], 30⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 816149458 9663676416 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 708718 (mod 8388608): B = 816443218 (mod 9663676416), clock 30, endpoint 98194565 + 1162261467 z. -/
def route973 : Chain :=
  ⟨⟨816443218, 9663676416⟩, 30, [], 30⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 816443218 9663676416 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 708759 (mod 8388608): B = 816490450 (mod 9663676416), clock 30, endpoint 32733416 + 387420489 z. -/
def route974 : Chain :=
  ⟨⟨816490450, 9663676416⟩, 30, [], 30⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 816490450 9663676416 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 709174 (mod 8388608): B = 816968530 (mod 9663676416), clock 30, endpoint 98257745 + 1162261467 z. -/
def route975 : Chain :=
  ⟨⟨816968530, 9663676416⟩, 30, [], 30⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 816968530 9663676416 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 709440 (mod 8388608): B = 817274962 (mod 9663676416), clock 30, endpoint 98294600 + 1162261467 z. -/
def route976 : Chain :=
  ⟨⟨817274962, 9663676416⟩, 30, [], 30⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 817274962 9663676416 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 709487 (mod 8388608): B = 817329106 (mod 9663676416), clock 30, endpoint 294903335 + 3486784401 z. -/
def route977 : Chain :=
  ⟨⟨817329106, 9663676416⟩, 30, [], 30⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 817329106 9663676416 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 709521 (mod 8388608): B = 817368274 (mod 9663676416), clock 30, endpoint 10922870 + 129140163 z. -/
def route978 : Chain :=
  ⟨⟨817368274, 9663676416⟩, 30, [], 30⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 817368274 9663676416 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 709527 (mod 8388608): B = 817375186 (mod 9663676416), clock 30, endpoint 32768885 + 387420489 z. -/
def route979 : Chain :=
  ⟨⟨817375186, 9663676416⟩, 30, [], 30⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 817375186 9663676416 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 709571 (mod 8388608): B = 817425874 (mod 9663676416), clock 30, endpoint 32770919 + 387420489 z. -/
def route980 : Chain :=
  ⟨⟨817425874, 9663676416⟩, 30, [], 30⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 817425874 9663676416 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 709861 (mod 8388608): B = 817759954 (mod 9663676416), clock 30, endpoint 32784311 + 387420489 z. -/
def route981 : Chain :=
  ⟨⟨817759954, 9663676416⟩, 30, [], 30⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 817759954 9663676416 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 709929 (mod 8388608): B = 817838290 (mod 9663676416), clock 30, endpoint 98362352 + 1162261467 z. -/
def route982 : Chain :=
  ⟨⟨817838290, 9663676416⟩, 30, [], 30⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 817838290 9663676416 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 710090 (mod 8388608): B = 818023762 (mod 9663676416), clock 30, endpoint 295153976 + 3486784401 z. -/
def route983 : Chain :=
  ⟨⟨818023762, 9663676416⟩, 30, [], 30⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 818023762 9663676416 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 710211 (mod 8388608): B = 818163154 (mod 9663676416), clock 30, endpoint 32800475 + 387420489 z. -/
def route984 : Chain :=
  ⟨⟨818163154, 9663676416⟩, 30, [], 30⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 818163154 9663676416 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 710291 (mod 8388608): B = 818255314 (mod 9663676416), clock 30, endpoint 98412509 + 1162261467 z. -/
def route985 : Chain :=
  ⟨⟨818255314, 9663676416⟩, 30, [], 30⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 818255314 9663676416 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 710317 (mod 8388608): B = 818285266 (mod 9663676416), clock 30, endpoint 32805371 + 387420489 z. -/
def route986 : Chain :=
  ⟨⟨818285266, 9663676416⟩, 30, [], 30⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 818285266 9663676416 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 710526 (mod 8388608): B = 818526034 (mod 9663676416), clock 30, endpoint 98445071 + 1162261467 z. -/
def route987 : Chain :=
  ⟨⟨818526034, 9663676416⟩, 30, [], 30⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 818526034 9663676416 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 710538 (mod 8388608): B = 818539858 (mod 9663676416), clock 30, endpoint 32815577 + 387420489 z. -/
def route988 : Chain :=
  ⟨⟨818539858, 9663676416⟩, 30, [], 30⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 818539858 9663676416 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 710614 (mod 8388608): B = 818627410 (mod 9663676416), clock 30, endpoint 32819087 + 387420489 z. -/
def route989 : Chain :=
  ⟨⟨818627410, 9663676416⟩, 30, [], 30⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 818627410 9663676416 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 710639 (mod 8388608): B = 818656210 (mod 9663676416), clock 30, endpoint 3646694 + 43046721 z. -/
def route990 : Chain :=
  ⟨⟨818656210, 9663676416⟩, 30, [], 30⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 818656210 9663676416 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 711070 (mod 8388608): B = 819152722 (mod 9663676416), clock 30, endpoint 32840147 + 387420489 z. -/
def route991 : Chain :=
  ⟨⟨819152722, 9663676416⟩, 30, [], 30⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 819152722 9663676416 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 711386 (mod 8388608): B = 819516754 (mod 9663676416), clock 30, endpoint 887078000 + 10460353203 z. -/
def route992 : Chain :=
  ⟨⟨819516754, 9663676416⟩, 30, [], 30⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 819516754 9663676416 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 711437 (mod 8388608): B = 819575506 (mod 9663676416), clock 30, endpoint 3650789 + 43046721 z. -/
def route993 : Chain :=
  ⟨⟨819575506, 9663676416⟩, 30, [], 30⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 819575506 9663676416 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 711711 (mod 8388608): B = 819891154 (mod 9663676416), clock 30, endpoint 10956584 + 129140163 z. -/
def route994 : Chain :=
  ⟨⟨819891154, 9663676416⟩, 30, [], 30⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 819891154 9663676416 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 712184 (mod 8388608): B = 820436050 (mod 9663676416), clock 30, endpoint 888073085 + 10460353203 z. -/
def route995 : Chain :=
  ⟨⟨820436050, 9663676416⟩, 30, [], 30⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 820436050 9663676416 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 712243 (mod 8388608): B = 820504018 (mod 9663676416), clock 30, endpoint 10964774 + 129140163 z. -/
def route996 : Chain :=
  ⟨⟨820504018, 9663676416⟩, 30, [], 30⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 820504018 9663676416 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 712737 (mod 8388608): B = 821073106 (mod 9663676416), clock 30, endpoint 10972379 + 129140163 z. -/
def route997 : Chain :=
  ⟨⟨821073106, 9663676416⟩, 30, [], 30⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 821073106 9663676416 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 712851 (mod 8388608): B = 821204434 (mod 9663676416), clock 30, endpoint 10974134 + 129140163 z. -/
def route998 : Chain :=
  ⟨⟨821204434, 9663676416⟩, 30, [], 30⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 821204434 9663676416 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 713307 (mod 8388608): B = 821729746 (mod 9663676416), clock 30, endpoint 10981154 + 129140163 z. -/
def route999 : Chain :=
  ⟨⟨821729746, 9663676416⟩, 30, [], 30⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 821729746 9663676416 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 713763 (mod 8388608): B = 822255058 (mod 9663676416), clock 30, endpoint 10988174 + 129140163 z. -/
def route1000 : Chain :=
  ⟨⟨822255058, 9663676416⟩, 30, [], 30⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 822255058 9663676416 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 714561 (mod 8388608): B = 823174354 (mod 9663676416), clock 30, endpoint 11000459 + 129140163 z. -/
def route1001 : Chain :=
  ⟨⟨823174354, 9663676416⟩, 30, [], 30⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 823174354 9663676416 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 714870 (mod 8388608): B = 823530322 (mod 9663676416), clock 30, endpoint 33015647 + 387420489 z. -/
def route1002 : Chain :=
  ⟨⟨823530322, 9663676416⟩, 30, [], 30⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 823530322 9663676416 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 714893 (mod 8388608): B = 823556818 (mod 9663676416), clock 30, endpoint 11005571 + 129140163 z. -/
def route1003 : Chain :=
  ⟨⟨823556818, 9663676416⟩, 30, [], 30⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 823556818 9663676416 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 714914 (mod 8388608): B = 823581010 (mod 9663676416), clock 30, endpoint 11005895 + 129140163 z. -/
def route1004 : Chain :=
  ⟨⟨823581010, 9663676416⟩, 30, [], 30⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 823581010 9663676416 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 715015 (mod 8388608): B = 823697362 (mod 9663676416), clock 30, endpoint 297201089 + 3486784401 z. -/
def route1005 : Chain :=
  ⟨⟨823697362, 9663676416⟩, 30, [], 30⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 823697362 9663676416 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 715380 (mod 8388608): B = 824117842 (mod 9663676416), clock 30, endpoint 297352802 + 3486784401 z. -/
def route1006 : Chain :=
  ⟨⟨824117842, 9663676416⟩, 30, [], 30⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 824117842 9663676416 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 715616 (mod 8388608): B = 824389714 (mod 9663676416), clock 30, endpoint 99150299 + 1162261467 z. -/
def route1007 : Chain :=
  ⟨⟨824389714, 9663676416⟩, 30, [], 30⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 824389714 9663676416 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 715896 (mod 8388608): B = 824712274 (mod 9663676416), clock 30, endpoint 33063032 + 387420489 z. -/
def route1008 : Chain :=
  ⟨⟨824712274, 9663676416⟩, 30, [], 30⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 824712274 9663676416 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 716005 (mod 8388608): B = 824837842 (mod 9663676416), clock 30, endpoint 11022689 + 129140163 z. -/
def route1009 : Chain :=
  ⟨⟨824837842, 9663676416⟩, 30, [], 30⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 824837842 9663676416 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 716135 (mod 8388608): B = 824987602 (mod 9663676416), clock 30, endpoint 297666623 + 3486784401 z. -/
def route1010 : Chain :=
  ⟨⟨824987602, 9663676416⟩, 30, [], 30⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 824987602 9663676416 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 716686 (mod 8388608): B = 825622354 (mod 9663676416), clock 30, endpoint 99298550 + 1162261467 z. -/
def route1011 : Chain :=
  ⟨⟨825622354, 9663676416⟩, 30, [], 30⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 825622354 9663676416 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 716706 (mod 8388608): B = 825645394 (mod 9663676416), clock 30, endpoint 99301322 + 1162261467 z. -/
def route1012 : Chain :=
  ⟨⟨825645394, 9663676416⟩, 30, [], 30⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 825645394 9663676416 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 716909 (mod 8388608): B = 825879250 (mod 9663676416), clock 30, endpoint 3678869 + 43046721 z. -/
def route1013 : Chain :=
  ⟨⟨825879250, 9663676416⟩, 30, [], 30⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 825879250 9663676416 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 716967 (mod 8388608): B = 825946066 (mod 9663676416), clock 30, endpoint 33112496 + 387420489 z. -/
def route1014 : Chain :=
  ⟨⟨825946066, 9663676416⟩, 30, [], 30⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 825946066 9663676416 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 717044 (mod 8388608): B = 826034770 (mod 9663676416), clock 30, endpoint 33116051 + 387420489 z. -/
def route1015 : Chain :=
  ⟨⟨826034770, 9663676416⟩, 30, [], 30⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 826034770 9663676416 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 717223 (mod 8388608): B = 826240978 (mod 9663676416), clock 30, endpoint 99372953 + 1162261467 z. -/
def route1016 : Chain :=
  ⟨⟨826240978, 9663676416⟩, 30, [], 30⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 826240978 9663676416 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 717918 (mod 8388608): B = 827041618 (mod 9663676416), clock 30, endpoint 33156416 + 387420489 z. -/
def route1017 : Chain :=
  ⟨⟨827041618, 9663676416⟩, 30, [], 30⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 827041618 9663676416 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 718294 (mod 8388608): B = 827474770 (mod 9663676416), clock 30, endpoint 99521342 + 1162261467 z. -/
def route1018 : Chain :=
  ⟨⟨827474770, 9663676416⟩, 30, [], 30⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 827474770 9663676416 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 718515 (mod 8388608): B = 827729362 (mod 9663676416), clock 30, endpoint 99551963 + 1162261467 z. -/
def route1019 : Chain :=
  ⟨⟨827729362, 9663676416⟩, 30, [], 30⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 827729362 9663676416 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 718966 (mod 8388608): B = 828248914 (mod 9663676416), clock 30, endpoint 99614450 + 1162261467 z. -/
def route1020 : Chain :=
  ⟨⟨828248914, 9663676416⟩, 30, [], 30⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 828248914 9663676416 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 718997 (mod 8388608): B = 828284626 (mod 9663676416), clock 30, endpoint 11068751 + 129140163 z. -/
def route1021 : Chain :=
  ⟨⟨828284626, 9663676416⟩, 30, [], 30⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 828284626 9663676416 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 719038 (mod 8388608): B = 828331858 (mod 9663676416), clock 30, endpoint 11069381 + 129140163 z. -/
def route1022 : Chain :=
  ⟨⟨828331858, 9663676416⟩, 30, [], 30⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 828331858 9663676416 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 719322 (mod 8388608): B = 828659026 (mod 9663676416), clock 30, endpoint 298991321 + 3486784401 z. -/
def route1023 : Chain :=
  ⟨⟨828659026, 9663676416⟩, 30, [], 30⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 828659026 9663676416 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 719858 (mod 8388608): B = 829276498 (mod 9663676416), clock 30, endpoint 99738038 + 1162261467 z. -/
def route1024 : Chain :=
  ⟨⟨829276498, 9663676416⟩, 30, [], 30⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 829276498 9663676416 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 720238 (mod 8388608): B = 829714258 (mod 9663676416), clock 30, endpoint 99790688 + 1162261467 z. -/
def route1025 : Chain :=
  ⟨⟨829714258, 9663676416⟩, 30, [], 30⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 829714258 9663676416 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 720466 (mod 8388608): B = 829976914 (mod 9663676416), clock 30, endpoint 99822278 + 1162261467 z. -/
def route1026 : Chain :=
  ⟨⟨829976914, 9663676416⟩, 30, [], 30⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 829976914 9663676416 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 720542 (mod 8388608): B = 830064466 (mod 9663676416), clock 30, endpoint 99832808 + 1162261467 z. -/
def route1027 : Chain :=
  ⟨⟨830064466, 9663676416⟩, 30, [], 30⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 830064466 9663676416 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 720548 (mod 8388608): B = 830071378 (mod 9663676416), clock 30, endpoint 33277880 + 387420489 z. -/
def route1028 : Chain :=
  ⟨⟨830071378, 9663676416⟩, 30, [], 30⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 830071378 9663676416 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 720618 (mod 8388608): B = 830152018 (mod 9663676416), clock 30, endpoint 99843338 + 1162261467 z. -/
def route1029 : Chain :=
  ⟨⟨830152018, 9663676416⟩, 30, [], 30⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 830152018 9663676416 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 721354 (mod 8388608): B = 830999890 (mod 9663676416), clock 30, endpoint 299835938 + 3486784401 z. -/
def route1030 : Chain :=
  ⟨⟨830999890, 9663676416⟩, 30, [], 30⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 830999890 9663676416 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 721862 (mod 8388608): B = 831585106 (mod 9663676416), clock 30, endpoint 33338567 + 387420489 z. -/
def route1031 : Chain :=
  ⟨⟨831585106, 9663676416⟩, 30, [], 30⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 831585106 9663676416 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 722086 (mod 8388608): B = 831843154 (mod 9663676416), clock 30, endpoint 300140198 + 3486784401 z. -/
def route1032 : Chain :=
  ⟨⟨831843154, 9663676416⟩, 30, [], 30⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 831843154 9663676416 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 722534 (mod 8388608): B = 832359250 (mod 9663676416), clock 30, endpoint 11123201 + 129140163 z. -/
def route1033 : Chain :=
  ⟨⟨832359250, 9663676416⟩, 30, [], 30⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 832359250 9663676416 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 723223 (mod 8388608): B = 833152978 (mod 9663676416), clock 30, endpoint 33401423 + 387420489 z. -/
def route1034 : Chain :=
  ⟨⟨833152978, 9663676416⟩, 30, [], 30⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 833152978 9663676416 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 723413 (mod 8388608): B = 833371858 (mod 9663676416), clock 30, endpoint 33410198 + 387420489 z. -/
def route1035 : Chain :=
  ⟨⟨833371858, 9663676416⟩, 30, [], 30⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 833371858 9663676416 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 723735 (mod 8388608): B = 833742802 (mod 9663676416), clock 30, endpoint 3713897 + 43046721 z. -/
def route1036 : Chain :=
  ⟨⟨833742802, 9663676416⟩, 30, [], 30⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 833742802 9663676416 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 723907 (mod 8388608): B = 833940946 (mod 9663676416), clock 30, endpoint 33433013 + 387420489 z. -/
def route1037 : Chain :=
  ⟨⟨833940946, 9663676416⟩, 30, [], 30⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 833940946 9663676416 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 723953 (mod 8388608): B = 833993938 (mod 9663676416), clock 30, endpoint 33435137 + 387420489 z. -/
def route1038 : Chain :=
  ⟨⟨833993938, 9663676416⟩, 30, [], 30⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 833993938 9663676416 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 724337 (mod 8388608): B = 834436306 (mod 9663676416), clock 30, endpoint 100358615 + 1162261467 z. -/
def route1039 : Chain :=
  ⟨⟨834436306, 9663676416⟩, 30, [], 30⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 834436306 9663676416 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 724626 (mod 8388608): B = 834769234 (mod 9663676416), clock 30, endpoint 100398656 + 1162261467 z. -/
def route1040 : Chain :=
  ⟨⟨834769234, 9663676416⟩, 30, [], 30⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 834769234 9663676416 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 724804 (mod 8388608): B = 834974290 (mod 9663676416), clock 30, endpoint 33474440 + 387420489 z. -/
def route1041 : Chain :=
  ⟨⟨834974290, 9663676416⟩, 30, [], 30⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 834974290 9663676416 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 724977 (mod 8388608): B = 835173586 (mod 9663676416), clock 30, endpoint 301341863 + 3486784401 z. -/
def route1042 : Chain :=
  ⟨⟨835173586, 9663676416⟩, 30, [], 30⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 835173586 9663676416 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 725006 (mod 8388608): B = 835206994 (mod 9663676416), clock 30, endpoint 100451306 + 1162261467 z. -/
def route1043 : Chain :=
  ⟨⟨835206994, 9663676416⟩, 30, [], 30⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 835206994 9663676416 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 726037 (mod 8388608): B = 836394706 (mod 9663676416), clock 30, endpoint 11177129 + 129140163 z. -/
def route1044 : Chain :=
  ⟨⟨836394706, 9663676416⟩, 30, [], 30⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 836394706 9663676416 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 726119 (mod 8388608): B = 836489170 (mod 9663676416), clock 30, endpoint 33535172 + 387420489 z. -/
def route1045 : Chain :=
  ⟨⟨836489170, 9663676416⟩, 30, [], 30⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 836489170 9663676416 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 726218 (mod 8388608): B = 836603218 (mod 9663676416), clock 30, endpoint 33539744 + 387420489 z. -/
def route1046 : Chain :=
  ⟨⟨836603218, 9663676416⟩, 30, [], 30⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 836603218 9663676416 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 726263 (mod 8388608): B = 836655058 (mod 9663676416), clock 30, endpoint 33541823 + 387420489 z. -/
def route1047 : Chain :=
  ⟨⟨836655058, 9663676416⟩, 30, [], 30⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 836655058 9663676416 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 726495 (mod 8388608): B = 836922322 (mod 9663676416), clock 30, endpoint 100657610 + 1162261467 z. -/
def route1048 : Chain :=
  ⟨⟨836922322, 9663676416⟩, 30, [], 30⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 836922322 9663676416 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 726750 (mod 8388608): B = 837216082 (mod 9663676416), clock 30, endpoint 302078828 + 3486784401 z. -/
def route1049 : Chain :=
  ⟨⟨837216082, 9663676416⟩, 30, [], 30⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 837216082 9663676416 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 726803 (mod 8388608): B = 837277138 (mod 9663676416), clock 30, endpoint 33566762 + 387420489 z. -/
def route1050 : Chain :=
  ⟨⟨837277138, 9663676416⟩, 30, [], 30⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 837277138 9663676416 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 726982 (mod 8388608): B = 837483346 (mod 9663676416), clock 30, endpoint 100725086 + 1162261467 z. -/
def route1051 : Chain :=
  ⟨⟨837483346, 9663676416⟩, 30, [], 30⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 837483346 9663676416 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 727509 (mod 8388608): B = 838090450 (mod 9663676416), clock 30, endpoint 100798103 + 1162261467 z. -/
def route1052 : Chain :=
  ⟨⟨838090450, 9663676416⟩, 30, [], 30⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 838090450 9663676416 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 727819 (mod 8388608): B = 838447570 (mod 9663676416), clock 30, endpoint 33613685 + 387420489 z. -/
def route1053 : Chain :=
  ⟨⟨838447570, 9663676416⟩, 30, [], 30⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 838447570 9663676416 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 727981 (mod 8388608): B = 838634194 (mod 9663676416), clock 30, endpoint 3735686 + 43046721 z. -/
def route1054 : Chain :=
  ⟨⟨838634194, 9663676416⟩, 30, [], 30⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 838634194 9663676416 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 727999 (mod 8388608): B = 838654930 (mod 9663676416), clock 30, endpoint 11207333 + 129140163 z. -/
def route1055 : Chain :=
  ⟨⟨838654930, 9663676416⟩, 30, [], 30⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 838654930 9663676416 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 728517 (mod 8388608): B = 839251666 (mod 9663676416), clock 30, endpoint 100937765 + 1162261467 z. -/
def route1056 : Chain :=
  ⟨⟨839251666, 9663676416⟩, 30, [], 30⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 839251666 9663676416 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 728743 (mod 8388608): B = 839512018 (mod 9663676416), clock 30, endpoint 100969076 + 1162261467 z. -/
def route1057 : Chain :=
  ⟨⟨839512018, 9663676416⟩, 30, [], 30⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 839512018 9663676416 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 728895 (mod 8388608): B = 839687122 (mod 9663676416), clock 30, endpoint 100990136 + 1162261467 z. -/
def route1058 : Chain :=
  ⟨⟨839687122, 9663676416⟩, 30, [], 30⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 839687122 9663676416 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 728923 (mod 8388608): B = 839719378 (mod 9663676416), clock 30, endpoint 33664673 + 387420489 z. -/
def route1059 : Chain :=
  ⟨⟨839719378, 9663676416⟩, 30, [], 30⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 839719378 9663676416 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 729443 (mod 8388608): B = 840318418 (mod 9663676416), clock 30, endpoint 11229563 + 129140163 z. -/
def route1060 : Chain :=
  ⟨⟨840318418, 9663676416⟩, 30, [], 30⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 840318418 9663676416 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 729899 (mod 8388608): B = 840843730 (mod 9663676416), clock 30, endpoint 11236583 + 129140163 z. -/
def route1061 : Chain :=
  ⟨⟨840843730, 9663676416⟩, 30, [], 30⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 840843730 9663676416 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 730362 (mod 8388608): B = 841377106 (mod 9663676416), clock 30, endpoint 101193392 + 1162261467 z. -/
def route1062 : Chain :=
  ⟨⟨841377106, 9663676416⟩, 30, [], 30⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 841377106 9663676416 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 730626 (mod 8388608): B = 841681234 (mod 9663676416), clock 30, endpoint 33743324 + 387420489 z. -/
def route1063 : Chain :=
  ⟨⟨841681234, 9663676416⟩, 30, [], 30⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 841681234 9663676416 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 730847 (mod 8388608): B = 841935826 (mod 9663676416), clock 30, endpoint 303781772 + 3486784401 z. -/
def route1064 : Chain :=
  ⟨⟨841935826, 9663676416⟩, 30, [], 30⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 841935826 9663676416 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 730963 (mod 8388608): B = 842069458 (mod 9663676416), clock 30, endpoint 11252963 + 129140163 z. -/
def route1065 : Chain :=
  ⟨⟨842069458, 9663676416⟩, 30, [], 30⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 842069458 9663676416 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 731241 (mod 8388608): B = 842389714 (mod 9663676416), clock 30, endpoint 101315180 + 1162261467 z. -/
def route1066 : Chain :=
  ⟨⟨842389714, 9663676416⟩, 30, [], 30⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 842389714 9663676416 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 731259 (mod 8388608): B = 842410450 (mod 9663676416), clock 30, endpoint 3752507 + 43046721 z. -/
def route1067 : Chain :=
  ⟨⟨842410450, 9663676416⟩, 30, [], 30⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 842410450 9663676416 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 731790 (mod 8388608): B = 843022162 (mod 9663676416), clock 30, endpoint 101391245 + 1162261467 z. -/
def route1068 : Chain :=
  ⟨⟨843022162, 9663676416⟩, 30, [], 30⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 843022162 9663676416 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 732078 (mod 8388608): B = 843353938 (mod 9663676416), clock 30, endpoint 33810383 + 387420489 z. -/
def route1069 : Chain :=
  ⟨⟨843353938, 9663676416⟩, 30, [], 30⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 843353938 9663676416 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 732115 (mod 8388608): B = 843396562 (mod 9663676416), clock 30, endpoint 33812093 + 387420489 z. -/
def route1070 : Chain :=
  ⟨⟨843396562, 9663676416⟩, 30, [], 30⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 843396562 9663676416 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 732116 (mod 8388608): B = 843397714 (mod 9663676416), clock 30, endpoint 33812138 + 387420489 z. -/
def route1071 : Chain :=
  ⟨⟨843397714, 9663676416⟩, 30, [], 30⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 843397714 9663676416 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 732290 (mod 8388608): B = 843598162 (mod 9663676416), clock 30, endpoint 101460521 + 1162261467 z. -/
def route1072 : Chain :=
  ⟨⟨843598162, 9663676416⟩, 30, [], 30⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 843598162 9663676416 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 732298 (mod 8388608): B = 843607378 (mod 9663676416), clock 30, endpoint 33820544 + 387420489 z. -/
def route1073 : Chain :=
  ⟨⟨843607378, 9663676416⟩, 30, [], 30⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 843607378 9663676416 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 732399 (mod 8388608): B = 843723730 (mod 9663676416), clock 30, endpoint 3758357 + 43046721 z. -/
def route1074 : Chain :=
  ⟨⟨843723730, 9663676416⟩, 30, [], 30⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 843723730 9663676416 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 732414 (mod 8388608): B = 843741010 (mod 9663676416), clock 30, endpoint 11275301 + 129140163 z. -/
def route1075 : Chain :=
  ⟨⟨843741010, 9663676416⟩, 30, [], 30⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 843741010 9663676416 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 732496 (mod 8388608): B = 843835474 (mod 9663676416), clock 30, endpoint 33829688 + 387420489 z. -/
def route1076 : Chain :=
  ⟨⟨843835474, 9663676416⟩, 30, [], 30⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 843835474 9663676416 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 732979 (mod 8388608): B = 844391890 (mod 9663676416), clock 30, endpoint 101555984 + 1162261467 z. -/
def route1077 : Chain :=
  ⟨⟨844391890, 9663676416⟩, 30, [], 30⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 844391890 9663676416 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 733013 (mod 8388608): B = 844431058 (mod 9663676416), clock 30, endpoint 304682087 + 3486784401 z. -/
def route1078 : Chain :=
  ⟨⟨844431058, 9663676416⟩, 30, [], 30⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 844431058 9663676416 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 733108 (mod 8388608): B = 844540498 (mod 9663676416), clock 30, endpoint 101573858 + 1162261467 z. -/
def route1079 : Chain :=
  ⟨⟨844540498, 9663676416⟩, 30, [], 30⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 844540498 9663676416 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 733294 (mod 8388608): B = 844754770 (mod 9663676416), clock 30, endpoint 33866543 + 387420489 z. -/
def route1080 : Chain :=
  ⟨⟨844754770, 9663676416⟩, 30, [], 30⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 844754770 9663676416 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 733430 (mod 8388608): B = 844911442 (mod 9663676416), clock 30, endpoint 101618471 + 1162261467 z. -/
def route1081 : Chain :=
  ⟨⟨844911442, 9663676416⟩, 30, [], 30⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 844911442 9663676416 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 733827 (mod 8388608): B = 845368786 (mod 9663676416), clock 30, endpoint 101673476 + 1162261467 z. -/
def route1082 : Chain :=
  ⟨⟨845368786, 9663676416⟩, 30, [], 30⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 845368786 9663676416 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 734383 (mod 8388608): B = 846009298 (mod 9663676416), clock 30, endpoint 11305613 + 129140163 z. -/
def route1083 : Chain :=
  ⟨⟨846009298, 9663676416⟩, 30, [], 30⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 846009298 9663676416 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 734679 (mod 8388608): B = 846350290 (mod 9663676416), clock 30, endpoint 101791523 + 1162261467 z. -/
def route1084 : Chain :=
  ⟨⟨846350290, 9663676416⟩, 30, [], 30⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 846350290 9663676416 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 734814 (mod 8388608): B = 846505810 (mod 9663676416), clock 30, endpoint 33936743 + 387420489 z. -/
def route1085 : Chain :=
  ⟨⟨846505810, 9663676416⟩, 30, [], 30⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 846505810 9663676416 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 734829 (mod 8388608): B = 846523090 (mod 9663676416), clock 30, endpoint 11312480 + 129140163 z. -/
def route1086 : Chain :=
  ⟨⟨846523090, 9663676416⟩, 30, [], 30⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 846523090 9663676416 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 735690 (mod 8388608): B = 847514962 (mod 9663676416), clock 30, endpoint 101931599 + 1162261467 z. -/
def route1087 : Chain :=
  ⟨⟨847514962, 9663676416⟩, 30, [], 30⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 847514962 9663676416 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 736146 (mod 8388608): B = 848040274 (mod 9663676416), clock 30, endpoint 101994779 + 1162261467 z. -/
def route1088 : Chain :=
  ⟨⟨848040274, 9663676416⟩, 30, [], 30⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 848040274 9663676416 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 736174 (mod 8388608): B = 848072530 (mod 9663676416), clock 30, endpoint 917987924 + 10460353203 z. -/
def route1089 : Chain :=
  ⟨⟨848072530, 9663676416⟩, 30, [], 30⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 848072530 9663676416 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 736298 (mod 8388608): B = 848215378 (mod 9663676416), clock 30, endpoint 102015839 + 1162261467 z. -/
def route1090 : Chain :=
  ⟨⟨848215378, 9663676416⟩, 30, [], 30⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 848215378 9663676416 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 736320 (mod 8388608): B = 848240722 (mod 9663676416), clock 30, endpoint 102018887 + 1162261467 z. -/
def route1091 : Chain :=
  ⟨⟨848240722, 9663676416⟩, 30, [], 30⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 848240722 9663676416 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 736504 (mod 8388608): B = 848452690 (mod 9663676416), clock 30, endpoint 11338265 + 129140163 z. -/
def route1092 : Chain :=
  ⟨⟨848452690, 9663676416⟩, 30, [], 30⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 848452690 9663676416 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 736850 (mod 8388608): B = 848851282 (mod 9663676416), clock 30, endpoint 306276959 + 3486784401 z. -/
def route1093 : Chain :=
  ⟨⟨848851282, 9663676416⟩, 30, [], 30⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 848851282 9663676416 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 737528 (mod 8388608): B = 849632338 (mod 9663676416), clock 30, endpoint 306558776 + 3486784401 z. -/
def route1094 : Chain :=
  ⟨⟨849632338, 9663676416⟩, 30, [], 30⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 849632338 9663676416 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 737748 (mod 8388608): B = 849885778 (mod 9663676416), clock 30, endpoint 34072247 + 387420489 z. -/
def route1095 : Chain :=
  ⟨⟨849885778, 9663676416⟩, 30, [], 30⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 849885778 9663676416 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 738024 (mod 8388608): B = 850203730 (mod 9663676416), clock 30, endpoint 11361665 + 129140163 z. -/
def route1096 : Chain :=
  ⟨⟨850203730, 9663676416⟩, 30, [], 30⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 850203730 9663676416 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 738553 (mod 8388608): B = 850813138 (mod 9663676416), clock 30, endpoint 34109426 + 387420489 z. -/
def route1097 : Chain :=
  ⟨⟨850813138, 9663676416⟩, 30, [], 30⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 850813138 9663676416 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 739361 (mod 8388608): B = 851743954 (mod 9663676416), clock 30, endpoint 11382248 + 129140163 z. -/
def route1098 : Chain :=
  ⟨⟨851743954, 9663676416⟩, 30, [], 30⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 851743954 9663676416 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 739567 (mod 8388608): B = 851981266 (mod 9663676416), clock 30, endpoint 3795140 + 43046721 z. -/
def route1099 : Chain :=
  ⟨⟨851981266, 9663676416⟩, 30, [], 30⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 851981266 9663676416 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 739923 (mod 8388608): B = 852391378 (mod 9663676416), clock 30, endpoint 3796967 + 43046721 z. -/
def route1100 : Chain :=
  ⟨⟨852391378, 9663676416⟩, 30, [], 30⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 852391378 9663676416 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 739929 (mod 8388608): B = 852398290 (mod 9663676416), clock 30, endpoint 34172975 + 387420489 z. -/
def route1101 : Chain :=
  ⟨⟨852398290, 9663676416⟩, 30, [], 30⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 852398290 9663676416 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 740499 (mod 8388608): B = 853054930 (mod 9663676416), clock 30, endpoint 34199300 + 387420489 z. -/
def route1102 : Chain :=
  ⟨⟨853054930, 9663676416⟩, 30, [], 30⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 853054930 9663676416 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 740952 (mod 8388608): B = 853576786 (mod 9663676416), clock 30, endpoint 102660662 + 1162261467 z. -/
def route1103 : Chain :=
  ⟨⟨853576786, 9663676416⟩, 30, [], 30⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 853576786 9663676416 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 740955 (mod 8388608): B = 853580242 (mod 9663676416), clock 30, endpoint 34220360 + 387420489 z. -/
def route1104 : Chain :=
  ⟨⟨853580242, 9663676416⟩, 30, [], 30⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 853580242 9663676416 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 741332 (mod 8388608): B = 854014546 (mod 9663676416), clock 30, endpoint 102713312 + 1162261467 z. -/
def route1105 : Chain :=
  ⟨⟨854014546, 9663676416⟩, 30, [], 30⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 854014546 9663676416 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 741391 (mod 8388608): B = 854082514 (mod 9663676416), clock 30, endpoint 3804500 + 43046721 z. -/
def route1106 : Chain :=
  ⟨⟨854082514, 9663676416⟩, 30, [], 30⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 854082514 9663676416 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 741854 (mod 8388608): B = 854615890 (mod 9663676416), clock 30, endpoint 3806876 + 43046721 z. -/
def route1107 : Chain :=
  ⟨⟨854615890, 9663676416⟩, 30, [], 30⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 854615890 9663676416 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 741897 (mod 8388608): B = 854665426 (mod 9663676416), clock 30, endpoint 102791594 + 1162261467 z. -/
def route1108 : Chain :=
  ⟨⟨854665426, 9663676416⟩, 30, [], 30⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 854665426 9663676416 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 741912 (mod 8388608): B = 854682706 (mod 9663676416), clock 30, endpoint 308381015 + 3486784401 z. -/
def route1109 : Chain :=
  ⟨⟨854682706, 9663676416⟩, 30, [], 30⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 854682706 9663676416 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 741989 (mod 8388608): B = 854771410 (mod 9663676416), clock 30, endpoint 34268114 + 387420489 z. -/
def route1110 : Chain :=
  ⟨⟨854771410, 9663676416⟩, 30, [], 30⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 854771410 9663676416 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 742453 (mod 8388608): B = 855305938 (mod 9663676416), clock 30, endpoint 11429849 + 129140163 z. -/
def route1111 : Chain :=
  ⟨⟨855305938, 9663676416⟩, 30, [], 30⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 855305938 9663676416 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 742538 (mod 8388608): B = 855403858 (mod 9663676416), clock 30, endpoint 102880406 + 1162261467 z. -/
def route1112 : Chain :=
  ⟨⟨855403858, 9663676416⟩, 30, [], 30⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 855403858 9663676416 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 743471 (mod 8388608): B = 856478674 (mod 9663676416), clock 30, endpoint 34336559 + 387420489 z. -/
def route1113 : Chain :=
  ⟨⟨856478674, 9663676416⟩, 30, [], 30⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 856478674 9663676416 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 743570 (mod 8388608): B = 856592722 (mod 9663676416), clock 30, endpoint 34341131 + 387420489 z. -/
def route1114 : Chain :=
  ⟨⟨856592722, 9663676416⟩, 30, [], 30⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 856592722 9663676416 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 744357 (mod 8388608): B = 857499346 (mod 9663676416), clock 30, endpoint 103132433 + 1162261467 z. -/
def route1115 : Chain :=
  ⟨⟨857499346, 9663676416⟩, 30, [], 30⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 857499346 9663676416 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 744499 (mod 8388608): B = 857662930 (mod 9663676416), clock 30, endpoint 103152107 + 1162261467 z. -/
def route1116 : Chain :=
  ⟨⟨857662930, 9663676416⟩, 30, [], 30⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 857662930 9663676416 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 745127 (mod 8388608): B = 858386386 (mod 9663676416), clock 30, endpoint 309717353 + 3486784401 z. -/
def route1117 : Chain :=
  ⟨⟨858386386, 9663676416⟩, 30, [], 30⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 858386386 9663676416 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 745427 (mod 8388608): B = 858731986 (mod 9663676416), clock 30, endpoint 11475632 + 129140163 z. -/
def route1118 : Chain :=
  ⟨⟨858731986, 9663676416⟩, 30, [], 30⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 858731986 9663676416 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 745883 (mod 8388608): B = 859257298 (mod 9663676416), clock 30, endpoint 11482652 + 129140163 z. -/
def route1119 : Chain :=
  ⟨⟨859257298, 9663676416⟩, 30, [], 30⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 859257298 9663676416 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 745959 (mod 8388608): B = 859344850 (mod 9663676416), clock 30, endpoint 11483822 + 129140163 z. -/
def route1120 : Chain :=
  ⟨⟨859344850, 9663676416⟩, 30, [], 30⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 859344850 9663676416 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 746111 (mod 8388608): B = 859519954 (mod 9663676416), clock 30, endpoint 11486162 + 129140163 z. -/
def route1121 : Chain :=
  ⟨⟨859519954, 9663676416⟩, 30, [], 30⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 859519954 9663676416 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 746520 (mod 8388608): B = 859991122 (mod 9663676416), clock 30, endpoint 103432121 + 1162261467 z. -/
def route1122 : Chain :=
  ⟨⟨859991122, 9663676416⟩, 30, [], 30⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 859991122 9663676416 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 746631 (mod 8388608): B = 860118994 (mod 9663676416), clock 30, endpoint 310342502 + 3486784401 z. -/
def route1123 : Chain :=
  ⟨⟨860118994, 9663676416⟩, 30, [], 30⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 860118994 9663676416 :=
  path (face J) hinv route1123 (by decide +kernel)

/-- n = 746643 (mod 8388608): B = 860132818 (mod 9663676416), clock 30, endpoint 11494352 + 129140163 z. -/
def route1124 : Chain :=
  ⟨⟨860132818, 9663676416⟩, 30, [], 30⟩

theorem line1124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 860132818 9663676416 :=
  path (face J) hinv route1124 (by decide +kernel)

/-- n = 747205 (mod 8388608): B = 860780242 (mod 9663676416), clock 30, endpoint 3834335 + 43046721 z. -/
def route1125 : Chain :=
  ⟨⟨860780242, 9663676416⟩, 30, [], 30⟩

theorem line1125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 860780242 9663676416 :=
  path (face J) hinv route1125 (by decide +kernel)

/-- n = 747348 (mod 8388608): B = 860944978 (mod 9663676416), clock 30, endpoint 310640528 + 3486784401 z. -/
def route1126 : Chain :=
  ⟨⟨860944978, 9663676416⟩, 30, [], 30⟩

theorem line1126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 860944978 9663676416 :=
  path (face J) hinv route1126 (by decide +kernel)

/-- n = 748122 (mod 8388608): B = 861836626 (mod 9663676416), clock 30, endpoint 103654082 + 1162261467 z. -/
def route1127 : Chain :=
  ⟨⟨861836626, 9663676416⟩, 30, [], 30⟩

theorem line1127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 861836626 9663676416 :=
  path (face J) hinv route1127 (by decide +kernel)

/-- n = 748214 (mod 8388608): B = 861942610 (mod 9663676416), clock 30, endpoint 34555610 + 387420489 z. -/
def route1128 : Chain :=
  ⟨⟨861942610, 9663676416⟩, 30, [], 30⟩

theorem line1128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 861942610 9663676416 :=
  path (face J) hinv route1128 (by decide +kernel)

/-- n = 748328 (mod 8388608): B = 862073938 (mod 9663676416), clock 30, endpoint 34560875 + 387420489 z. -/
def route1129 : Chain :=
  ⟨⟨862073938, 9663676416⟩, 30, [], 30⟩

theorem line1129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 862073938 9663676416 :=
  path (face J) hinv route1129 (by decide +kernel)

/-- n = 748366 (mod 8388608): B = 862117714 (mod 9663676416), clock 30, endpoint 34562630 + 387420489 z. -/
def route1130 : Chain :=
  ⟨⟨862117714, 9663676416⟩, 30, [], 30⟩

theorem line1130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 862117714 9663676416 :=
  path (face J) hinv route1130 (by decide +kernel)

/-- n = 748370 (mod 8388608): B = 862122322 (mod 9663676416), clock 30, endpoint 103688444 + 1162261467 z. -/
def route1131 : Chain :=
  ⟨⟨862122322, 9663676416⟩, 30, [], 30⟩

theorem line1131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 862122322 9663676416 :=
  path (face J) hinv route1131 (by decide +kernel)

/-- n = 748598 (mod 8388608): B = 862384978 (mod 9663676416), clock 30, endpoint 103720034 + 1162261467 z. -/
def route1132 : Chain :=
  ⟨⟨862384978, 9663676416⟩, 30, [], 30⟩

theorem line1132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 862384978 9663676416 :=
  path (face J) hinv route1132 (by decide +kernel)

/-- n = 748670 (mod 8388608): B = 862467922 (mod 9663676416), clock 30, endpoint 34576670 + 387420489 z. -/
def route1133 : Chain :=
  ⟨⟨862467922, 9663676416⟩, 30, [], 30⟩

theorem line1133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 862467922 9663676416 :=
  path (face J) hinv route1133 (by decide +kernel)

/-- n = 749022 (mod 8388608): B = 862873426 (mod 9663676416), clock 30, endpoint 3843659 + 43046721 z. -/
def route1134 : Chain :=
  ⟨⟨862873426, 9663676416⟩, 30, [], 30⟩

theorem line1134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 862873426 9663676416 :=
  path (face J) hinv route1134 (by decide +kernel)

/-- n = 749189 (mod 8388608): B = 863065810 (mod 9663676416), clock 30, endpoint 11533547 + 129140163 z. -/
def route1135 : Chain :=
  ⟨⟨863065810, 9663676416⟩, 30, [], 30⟩

theorem line1135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 863065810 9663676416 :=
  path (face J) hinv route1135 (by decide +kernel)

/-- n = 749322 (mod 8388608): B = 863219026 (mod 9663676416), clock 30, endpoint 34606784 + 387420489 z. -/
def route1136 : Chain :=
  ⟨⟨863219026, 9663676416⟩, 30, [], 30⟩

theorem line1136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 863219026 9663676416 :=
  path (face J) hinv route1136 (by decide +kernel)

/-- n = 749510 (mod 8388608): B = 863435602 (mod 9663676416), clock 30, endpoint 103846394 + 1162261467 z. -/
def route1137 : Chain :=
  ⟨⟨863435602, 9663676416⟩, 30, [], 30⟩

theorem line1137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 863435602 9663676416 :=
  path (face J) hinv route1137 (by decide +kernel)

/-- n = 749620 (mod 8388608): B = 863562322 (mod 9663676416), clock 30, endpoint 34620545 + 387420489 z. -/
def route1138 : Chain :=
  ⟨⟨863562322, 9663676416⟩, 30, [], 30⟩

theorem line1138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 863562322 9663676416 :=
  path (face J) hinv route1138 (by decide +kernel)

/-- n = 750509 (mod 8388608): B = 864586450 (mod 9663676416), clock 30, endpoint 34661603 + 387420489 z. -/
def route1139 : Chain :=
  ⟨⟨864586450, 9663676416⟩, 30, [], 30⟩

theorem line1139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 864586450 9663676416 :=
  path (face J) hinv route1139 (by decide +kernel)

/-- n = 750639 (mod 8388608): B = 864736210 (mod 9663676416), clock 30, endpoint 312008456 + 3486784401 z. -/
def route1140 : Chain :=
  ⟨⟨864736210, 9663676416⟩, 30, [], 30⟩

theorem line1140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 864736210 9663676416 :=
  path (face J) hinv route1140 (by decide +kernel)

/-- n = 750707 (mod 8388608): B = 864814546 (mod 9663676416), clock 30, endpoint 34670747 + 387420489 z. -/
def route1141 : Chain :=
  ⟨⟨864814546, 9663676416⟩, 30, [], 30⟩

theorem line1141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 864814546 9663676416 :=
  path (face J) hinv route1141 (by decide +kernel)

/-- n = 752197 (mod 8388608): B = 866531026 (mod 9663676416), clock 30, endpoint 1286651 + 14348907 z. -/
def route1142 : Chain :=
  ⟨⟨866531026, 9663676416⟩, 30, [], 30⟩

theorem line1142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 866531026 9663676416 :=
  path (face J) hinv route1142 (by decide +kernel)

/-- n = 752410 (mod 8388608): B = 866776402 (mod 9663676416), clock 30, endpoint 312744584 + 3486784401 z. -/
def route1143 : Chain :=
  ⟨⟨866776402, 9663676416⟩, 30, [], 30⟩

theorem line1143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 866776402 9663676416 :=
  path (face J) hinv route1143 (by decide +kernel)

/-- n = 752436 (mod 8388608): B = 866806354 (mod 9663676416), clock 30, endpoint 104251799 + 1162261467 z. -/
def route1144 : Chain :=
  ⟨⟨866806354, 9663676416⟩, 30, [], 30⟩

theorem line1144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 866806354 9663676416 :=
  path (face J) hinv route1144 (by decide +kernel)

/-- n = 752530 (mod 8388608): B = 866914642 (mod 9663676416), clock 30, endpoint 312794462 + 3486784401 z. -/
def route1145 : Chain :=
  ⟨⟨866914642, 9663676416⟩, 30, [], 30⟩

theorem line1145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 866914642 9663676416 :=
  path (face J) hinv route1145 (by decide +kernel)

/-- n = 752682 (mod 8388608): B = 867089746 (mod 9663676416), clock 30, endpoint 312857642 + 3486784401 z. -/
def route1146 : Chain :=
  ⟨⟨867089746, 9663676416⟩, 30, [], 30⟩

theorem line1146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 867089746 9663676416 :=
  path (face J) hinv route1146 (by decide +kernel)

/-- n = 752778 (mod 8388608): B = 867200338 (mod 9663676416), clock 30, endpoint 104299184 + 1162261467 z. -/
def route1147 : Chain :=
  ⟨⟨867200338, 9663676416⟩, 30, [], 30⟩

theorem line1147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 867200338 9663676416 :=
  path (face J) hinv route1147 (by decide +kernel)

/-- n = 752999 (mod 8388608): B = 867454930 (mod 9663676416), clock 30, endpoint 938968220 + 10460353203 z. -/
def route1148 : Chain :=
  ⟨⟨867454930, 9663676416⟩, 30, [], 30⟩

theorem line1148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 867454930 9663676416 :=
  path (face J) hinv route1148 (by decide +kernel)

/-- n = 753246 (mod 8388608): B = 867739474 (mod 9663676416), clock 30, endpoint 313092074 + 3486784401 z. -/
def route1149 : Chain :=
  ⟨⟨867739474, 9663676416⟩, 30, [], 30⟩

theorem line1149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 867739474 9663676416 :=
  path (face J) hinv route1149 (by decide +kernel)

/-- n = 753461 (mod 8388608): B = 867987154 (mod 9663676416), clock 30, endpoint 3866438 + 43046721 z. -/
def route1150 : Chain :=
  ⟨⟨867987154, 9663676416⟩, 30, [], 30⟩

theorem line1150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 867987154 9663676416 :=
  path (face J) hinv route1150 (by decide +kernel)

/-- n = 753702 (mod 8388608): B = 868264786 (mod 9663676416), clock 30, endpoint 313281614 + 3486784401 z. -/
def route1151 : Chain :=
  ⟨⟨868264786, 9663676416⟩, 30, [], 30⟩

theorem line1151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 868264786 9663676416 :=
  path (face J) hinv route1151 (by decide +kernel)

/-- n = 753937 (mod 8388608): B = 868535506 (mod 9663676416), clock 30, endpoint 34819922 + 387420489 z. -/
def route1152 : Chain :=
  ⟨⟨868535506, 9663676416⟩, 30, [], 30⟩

theorem line1152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 868535506 9663676416 :=
  path (face J) hinv route1152 (by decide +kernel)

/-- n = 753982 (mod 8388608): B = 868587346 (mod 9663676416), clock 30, endpoint 34822001 + 387420489 z. -/
def route1153 : Chain :=
  ⟨⟨868587346, 9663676416⟩, 30, [], 30⟩

theorem line1153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 868587346 9663676416 :=
  path (face J) hinv route1153 (by decide +kernel)

/-- n = 754046 (mod 8388608): B = 868661074 (mod 9663676416), clock 30, endpoint 11608319 + 129140163 z. -/
def route1154 : Chain :=
  ⟨⟨868661074, 9663676416⟩, 30, [], 30⟩

theorem line1154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 868661074 9663676416 :=
  path (face J) hinv route1154 (by decide +kernel)

/-- n = 754393 (mod 8388608): B = 869060818 (mod 9663676416), clock 30, endpoint 34840982 + 387420489 z. -/
def route1155 : Chain :=
  ⟨⟨869060818, 9663676416⟩, 30, [], 30⟩

theorem line1155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 869060818 9663676416 :=
  path (face J) hinv route1155 (by decide +kernel)

/-- n = 754424 (mod 8388608): B = 869096530 (mod 9663676416), clock 30, endpoint 313581719 + 3486784401 z. -/
def route1156 : Chain :=
  ⟨⟨869096530, 9663676416⟩, 30, [], 30⟩

theorem line1156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 869096530 9663676416 :=
  path (face J) hinv route1156 (by decide +kernel)

/-- n = 754686 (mod 8388608): B = 869398354 (mod 9663676416), clock 30, endpoint 313690619 + 3486784401 z. -/
def route1157 : Chain :=
  ⟨⟨869398354, 9663676416⟩, 30, [], 30⟩

theorem line1157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 869398354 9663676416 :=
  path (face J) hinv route1157 (by decide +kernel)

/-- n = 754950 (mod 8388608): B = 869702482 (mod 9663676416), clock 30, endpoint 3874079 + 43046721 z. -/
def route1158 : Chain :=
  ⟨⟨869702482, 9663676416⟩, 30, [], 30⟩

theorem line1158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 869702482 9663676416 :=
  path (face J) hinv route1158 (by decide +kernel)

/-- n = 755338 (mod 8388608): B = 870149458 (mod 9663676416), clock 30, endpoint 11628209 + 129140163 z. -/
def route1159 : Chain :=
  ⟨⟨870149458, 9663676416⟩, 30, [], 30⟩

theorem line1159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 870149458 9663676416 :=
  path (face J) hinv route1159 (by decide +kernel)

/-- n = 755685 (mod 8388608): B = 870549202 (mod 9663676416), clock 30, endpoint 34900652 + 387420489 z. -/
def route1160 : Chain :=
  ⟨⟨870549202, 9663676416⟩, 30, [], 30⟩

theorem line1160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 870549202 9663676416 :=
  path (face J) hinv route1160 (by decide +kernel)

/-- n = 755855 (mod 8388608): B = 870745042 (mod 9663676416), clock 30, endpoint 3878723 + 43046721 z. -/
def route1161 : Chain :=
  ⟨⟨870745042, 9663676416⟩, 30, [], 30⟩

theorem line1161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 870745042 9663676416 :=
  path (face J) hinv route1161 (by decide +kernel)

/-- n = 755989 (mod 8388608): B = 870899410 (mod 9663676416), clock 30, endpoint 34914692 + 387420489 z. -/
def route1162 : Chain :=
  ⟨⟨870899410, 9663676416⟩, 30, [], 30⟩

theorem line1162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 870899410 9663676416 :=
  path (face J) hinv route1162 (by decide +kernel)

/-- n = 756073 (mod 8388608): B = 870996178 (mod 9663676416), clock 30, endpoint 34918571 + 387420489 z. -/
def route1163 : Chain :=
  ⟨⟨870996178, 9663676416⟩, 30, [], 30⟩

theorem line1163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 870996178 9663676416 :=
  path (face J) hinv route1163 (by decide +kernel)

/-- n = 756143 (mod 8388608): B = 871076818 (mod 9663676416), clock 30, endpoint 104765411 + 1162261467 z. -/
def route1164 : Chain :=
  ⟨⟨871076818, 9663676416⟩, 30, [], 30⟩

theorem line1164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 871076818 9663676416 :=
  path (face J) hinv route1164 (by decide +kernel)

/-- n = 756442 (mod 8388608): B = 871421266 (mod 9663676416), clock 30, endpoint 104806838 + 1162261467 z. -/
def route1165 : Chain :=
  ⟨⟨871421266, 9663676416⟩, 30, [], 30⟩

theorem line1165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 871421266 9663676416 :=
  path (face J) hinv route1165 (by decide +kernel)

/-- n = 756478 (mod 8388608): B = 871462738 (mod 9663676416), clock 30, endpoint 314435477 + 3486784401 z. -/
def route1166 : Chain :=
  ⟨⟨871462738, 9663676416⟩, 30, [], 30⟩

theorem line1166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 871462738 9663676416 :=
  path (face J) hinv route1166 (by decide +kernel)

/-- n = 756480 (mod 8388608): B = 871465042 (mod 9663676416), clock 30, endpoint 104812103 + 1162261467 z. -/
def route1167 : Chain :=
  ⟨⟨871465042, 9663676416⟩, 30, [], 30⟩

theorem line1167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 871465042 9663676416 :=
  path (face J) hinv route1167 (by decide +kernel)

/-- n = 756799 (mod 8388608): B = 871832530 (mod 9663676416), clock 30, endpoint 104856302 + 1162261467 z. -/
def route1168 : Chain :=
  ⟨⟨871832530, 9663676416⟩, 30, [], 30⟩

theorem line1168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 871832530 9663676416 :=
  path (face J) hinv route1168 (by decide +kernel)

/-- n = 756901 (mod 8388608): B = 871950034 (mod 9663676416), clock 30, endpoint 34956812 + 387420489 z. -/
def route1169 : Chain :=
  ⟨⟨871950034, 9663676416⟩, 30, [], 30⟩

theorem line1169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 871950034 9663676416 :=
  path (face J) hinv route1169 (by decide +kernel)

/-- n = 756991 (mod 8388608): B = 872053714 (mod 9663676416), clock 30, endpoint 104882903 + 1162261467 z. -/
def route1170 : Chain :=
  ⟨⟨872053714, 9663676416⟩, 30, [], 30⟩

theorem line1170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 872053714 9663676416 :=
  path (face J) hinv route1170 (by decide +kernel)

/-- n = 757202 (mod 8388608): B = 872296786 (mod 9663676416), clock 30, endpoint 104912138 + 1162261467 z. -/
def route1171 : Chain :=
  ⟨⟨872296786, 9663676416⟩, 30, [], 30⟩

theorem line1171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 872296786 9663676416 :=
  path (face J) hinv route1171 (by decide +kernel)

/-- n = 757509 (mod 8388608): B = 872650450 (mod 9663676416), clock 30, endpoint 314864030 + 3486784401 z. -/
def route1172 : Chain :=
  ⟨⟨872650450, 9663676416⟩, 30, [], 30⟩

theorem line1172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 872650450 9663676416 :=
  path (face J) hinv route1172 (by decide +kernel)

/-- n = 757555 (mod 8388608): B = 872703442 (mod 9663676416), clock 30, endpoint 34987016 + 387420489 z. -/
def route1173 : Chain :=
  ⟨⟨872703442, 9663676416⟩, 30, [], 30⟩

theorem line1173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 872703442 9663676416 :=
  path (face J) hinv route1173 (by decide +kernel)

/-- n = 757587 (mod 8388608): B = 872740306 (mod 9663676416), clock 30, endpoint 11662832 + 129140163 z. -/
def route1174 : Chain :=
  ⟨⟨872740306, 9663676416⟩, 30, [], 30⟩

theorem line1174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 872740306 9663676416 :=
  path (face J) hinv route1174 (by decide +kernel)

/-- n = 757620 (mod 8388608): B = 872778322 (mod 9663676416), clock 30, endpoint 104970053 + 1162261467 z. -/
def route1175 : Chain :=
  ⟨⟨872778322, 9663676416⟩, 30, [], 30⟩

theorem line1175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 872778322 9663676416 :=
  path (face J) hinv route1175 (by decide +kernel)

/-- n = 757711 (mod 8388608): B = 872883154 (mod 9663676416), clock 30, endpoint 104982662 + 1162261467 z. -/
def route1176 : Chain :=
  ⟨⟨872883154, 9663676416⟩, 30, [], 30⟩

theorem line1176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 872883154 9663676416 :=
  path (face J) hinv route1176 (by decide +kernel)

/-- n = 757886 (mod 8388608): B = 873084754 (mod 9663676416), clock 30, endpoint 105006908 + 1162261467 z. -/
def route1177 : Chain :=
  ⟨⟨873084754, 9663676416⟩, 30, [], 30⟩

theorem line1177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 873084754 9663676416 :=
  path (face J) hinv route1177 (by decide +kernel)

/-- n = 757927 (mod 8388608): B = 873131986 (mod 9663676416), clock 30, endpoint 35004197 + 387420489 z. -/
def route1178 : Chain :=
  ⟨⟨873131986, 9663676416⟩, 30, [], 30⟩

theorem line1178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 873131986 9663676416 :=
  path (face J) hinv route1178 (by decide +kernel)

/-- n = 757973 (mod 8388608): B = 873184978 (mod 9663676416), clock 30, endpoint 35006321 + 387420489 z. -/
def route1179 : Chain :=
  ⟨⟨873184978, 9663676416⟩, 30, [], 30⟩

theorem line1179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 873184978 9663676416 :=
  path (face J) hinv route1179 (by decide +kernel)

/-- n = 758129 (mod 8388608): B = 873364690 (mod 9663676416), clock 30, endpoint 105040577 + 1162261467 z. -/
def route1180 : Chain :=
  ⟨⟨873364690, 9663676416⟩, 30, [], 30⟩

theorem line1180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 873364690 9663676416 :=
  path (face J) hinv route1180 (by decide +kernel)

/-- n = 758167 (mod 8388608): B = 873408466 (mod 9663676416), clock 30, endpoint 105045842 + 1162261467 z. -/
def route1181 : Chain :=
  ⟨⟨873408466, 9663676416⟩, 30, [], 30⟩

theorem line1181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 873408466 9663676416 :=
  path (face J) hinv route1181 (by decide +kernel)

/-- n = 758836 (mod 8388608): B = 874179154 (mod 9663676416), clock 30, endpoint 105138533 + 1162261467 z. -/
def route1182 : Chain :=
  ⟨⟨874179154, 9663676416⟩, 30, [], 30⟩

theorem line1182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 874179154 9663676416 :=
  path (face J) hinv route1182 (by decide +kernel)

/-- n = 758897 (mod 8388608): B = 874249426 (mod 9663676416), clock 30, endpoint 105146984 + 1162261467 z. -/
def route1183 : Chain :=
  ⟨⟨874249426, 9663676416⟩, 30, [], 30⟩

theorem line1183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 874249426 9663676416 :=
  path (face J) hinv route1183 (by decide +kernel)

/-- n = 759215 (mod 8388608): B = 874615762 (mod 9663676416), clock 30, endpoint 315573131 + 3486784401 z. -/
def route1184 : Chain :=
  ⟨⟨874615762, 9663676416⟩, 30, [], 30⟩

theorem line1184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 874615762 9663676416 :=
  path (face J) hinv route1184 (by decide +kernel)

/-- n = 759435 (mod 8388608): B = 874869202 (mod 9663676416), clock 30, endpoint 11691281 + 129140163 z. -/
def route1185 : Chain :=
  ⟨⟨874869202, 9663676416⟩, 30, [], 30⟩

theorem line1185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 874869202 9663676416 :=
  path (face J) hinv route1185 (by decide +kernel)

/-- n = 759443 (mod 8388608): B = 874878418 (mod 9663676416), clock 30, endpoint 315667901 + 3486784401 z. -/
def route1186 : Chain :=
  ⟨⟨874878418, 9663676416⟩, 30, [], 30⟩

theorem line1186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 874878418 9663676416 :=
  path (face J) hinv route1186 (by decide +kernel)

/-- n = 759794 (mod 8388608): B = 875282770 (mod 9663676416), clock 30, endpoint 947441387 + 10460353203 z. -/
def route1187 : Chain :=
  ⟨⟨875282770, 9663676416⟩, 30, [], 30⟩

theorem line1187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 875282770 9663676416 :=
  path (face J) hinv route1187 (by decide +kernel)

/-- n = 759981 (mod 8388608): B = 875498194 (mod 9663676416), clock 30, endpoint 11699687 + 129140163 z. -/
def route1188 : Chain :=
  ⟨⟨875498194, 9663676416⟩, 30, [], 30⟩

theorem line1188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 875498194 9663676416 :=
  path (face J) hinv route1188 (by decide +kernel)

/-- n = 761145 (mod 8388608): B = 876839122 (mod 9663676416), clock 30, endpoint 11717606 + 129140163 z. -/
def route1189 : Chain :=
  ⟨⟨876839122, 9663676416⟩, 30, [], 30⟩

theorem line1189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 876839122 9663676416 :=
  path (face J) hinv route1189 (by decide +kernel)

/-- n = 761327 (mod 8388608): B = 877048786 (mod 9663676416), clock 30, endpoint 3906803 + 43046721 z. -/
def route1190 : Chain :=
  ⟨⟨877048786, 9663676416⟩, 30, [], 30⟩

theorem line1190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 877048786 9663676416 :=
  path (face J) hinv route1190 (by decide +kernel)

/-- n = 761335 (mod 8388608): B = 877058002 (mod 9663676416), clock 30, endpoint 11720531 + 129140163 z. -/
def route1191 : Chain :=
  ⟨⟨877058002, 9663676416⟩, 30, [], 30⟩

theorem line1191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 877058002 9663676416 :=
  path (face J) hinv route1191 (by decide +kernel)

/-- n = 761669 (mod 8388608): B = 877442770 (mod 9663676416), clock 30, endpoint 3908558 + 43046721 z. -/
def route1192 : Chain :=
  ⟨⟨877442770, 9663676416⟩, 30, [], 30⟩

theorem line1192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 877442770 9663676416 :=
  path (face J) hinv route1192 (by decide +kernel)

/-- n = 761903 (mod 8388608): B = 877712338 (mod 9663676416), clock 30, endpoint 316690418 + 3486784401 z. -/
def route1193 : Chain :=
  ⟨⟨877712338, 9663676416⟩, 30, [], 30⟩

theorem line1193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 877712338 9663676416 :=
  path (face J) hinv route1193 (by decide +kernel)

/-- n = 761905 (mod 8388608): B = 877714642 (mod 9663676416), clock 30, endpoint 11729306 + 129140163 z. -/
def route1194 : Chain :=
  ⟨⟨877714642, 9663676416⟩, 30, [], 30⟩

theorem line1194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 877714642 9663676416 :=
  path (face J) hinv route1194 (by decide +kernel)

/-- n = 762285 (mod 8388608): B = 878152402 (mod 9663676416), clock 30, endpoint 11735156 + 129140163 z. -/
def route1195 : Chain :=
  ⟨⟨878152402, 9663676416⟩, 30, [], 30⟩

theorem line1195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 878152402 9663676416 :=
  path (face J) hinv route1195 (by decide +kernel)

/-- n = 762359 (mod 8388608): B = 878237650 (mod 9663676416), clock 30, endpoint 316879958 + 3486784401 z. -/
def route1196 : Chain :=
  ⟨⟨878237650, 9663676416⟩, 30, [], 30⟩

theorem line1196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 878237650 9663676416 :=
  path (face J) hinv route1196 (by decide +kernel)

/-- n = 762458 (mod 8388608): B = 878351698 (mod 9663676416), clock 30, endpoint 316921106 + 3486784401 z. -/
def route1197 : Chain :=
  ⟨⟨878351698, 9663676416⟩, 30, [], 30⟩

theorem line1197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 878351698 9663676416 :=
  path (face J) hinv route1197 (by decide +kernel)

/-- n = 762862 (mod 8388608): B = 878817106 (mod 9663676416), clock 30, endpoint 105696344 + 1162261467 z. -/
def route1198 : Chain :=
  ⟨⟨878817106, 9663676416⟩, 30, [], 30⟩

theorem line1198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 878817106 9663676416 :=
  path (face J) hinv route1198 (by decide +kernel)

/-- n = 763544 (mod 8388608): B = 879602770 (mod 9663676416), clock 30, endpoint 35263613 + 387420489 z. -/
def route1199 : Chain :=
  ⟨⟨879602770, 9663676416⟩, 30, [], 30⟩

theorem line1199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 879602770 9663676416 :=
  path (face J) hinv route1199 (by decide +kernel)

/-- n = 763750 (mod 8388608): B = 879840082 (mod 9663676416), clock 30, endpoint 317458136 + 3486784401 z. -/
def route1200 : Chain :=
  ⟨⟨879840082, 9663676416⟩, 30, [], 30⟩

theorem line1200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 879840082 9663676416 :=
  path (face J) hinv route1200 (by decide +kernel)

/-- n = 764106 (mod 8388608): B = 880250194 (mod 9663676416), clock 30, endpoint 105868703 + 1162261467 z. -/
def route1201 : Chain :=
  ⟨⟨880250194, 9663676416⟩, 30, [], 30⟩

theorem line1201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 880250194 9663676416 :=
  path (face J) hinv route1201 (by decide +kernel)

/-- n = 764342 (mod 8388608): B = 880522066 (mod 9663676416), clock 30, endpoint 35300468 + 387420489 z. -/
def route1202 : Chain :=
  ⟨⟨880522066, 9663676416⟩, 30, [], 30⟩

theorem line1202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 880522066 9663676416 :=
  path (face J) hinv route1202 (by decide +kernel)

/-- n = 764430 (mod 8388608): B = 880623442 (mod 9663676416), clock 30, endpoint 105913595 + 1162261467 z. -/
def route1203 : Chain :=
  ⟨⟨880623442, 9663676416⟩, 30, [], 30⟩

theorem line1203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 880623442 9663676416 :=
  path (face J) hinv route1203 (by decide +kernel)

/-- n = 764646 (mod 8388608): B = 880872274 (mod 9663676416), clock 30, endpoint 35314508 + 387420489 z. -/
def route1204 : Chain :=
  ⟨⟨880872274, 9663676416⟩, 30, [], 30⟩

theorem line1204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 880872274 9663676416 :=
  path (face J) hinv route1204 (by decide +kernel)

/-- n = 764679 (mod 8388608): B = 880910290 (mod 9663676416), clock 30, endpoint 11772011 + 129140163 z. -/
def route1205 : Chain :=
  ⟨⟨880910290, 9663676416⟩, 30, [], 30⟩

theorem line1205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 880910290 9663676416 :=
  path (face J) hinv route1205 (by decide +kernel)

/-- n = 764834 (mod 8388608): B = 881088850 (mod 9663676416), clock 30, endpoint 35323190 + 387420489 z. -/
def route1206 : Chain :=
  ⟨⟨881088850, 9663676416⟩, 30, [], 30⟩

theorem line1206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 881088850 9663676416 :=
  path (face J) hinv route1206 (by decide +kernel)

/-- n = 764958 (mod 8388608): B = 881231698 (mod 9663676416), clock 30, endpoint 35328917 + 387420489 z. -/
def route1207 : Chain :=
  ⟨⟨881231698, 9663676416⟩, 30, [], 30⟩

theorem line1207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 881231698 9663676416 :=
  path (face J) hinv route1207 (by decide +kernel)

/-- n = 764990 (mod 8388608): B = 881268562 (mod 9663676416), clock 30, endpoint 11776799 + 129140163 z. -/
def route1208 : Chain :=
  ⟨⟨881268562, 9663676416⟩, 30, [], 30⟩

theorem line1208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 881268562 9663676416 :=
  path (face J) hinv route1208 (by decide +kernel)

/-- n = 765310 (mod 8388608): B = 881637202 (mod 9663676416), clock 30, endpoint 3927242 + 43046721 z. -/
def route1209 : Chain :=
  ⟨⟨881637202, 9663676416⟩, 30, [], 30⟩

theorem line1209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 881637202 9663676416 :=
  path (face J) hinv route1209 (by decide +kernel)

/-- n = 765767 (mod 8388608): B = 882163666 (mod 9663676416), clock 30, endpoint 106098842 + 1162261467 z. -/
def route1210 : Chain :=
  ⟨⟨882163666, 9663676416⟩, 30, [], 30⟩

theorem line1210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 882163666 9663676416 :=
  path (face J) hinv route1210 (by decide +kernel)

/-- n = 765831 (mod 8388608): B = 882237394 (mod 9663676416), clock 30, endpoint 35369237 + 387420489 z. -/
def route1211 : Chain :=
  ⟨⟨882237394, 9663676416⟩, 30, [], 30⟩

theorem line1211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 882237394 9663676416 :=
  path (face J) hinv route1211 (by decide +kernel)

/-- n = 766083 (mod 8388608): B = 882527698 (mod 9663676416), clock 30, endpoint 35380874 + 387420489 z. -/
def route1212 : Chain :=
  ⟨⟨882527698, 9663676416⟩, 30, [], 30⟩

theorem line1212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 882527698 9663676416 :=
  path (face J) hinv route1212 (by decide +kernel)

/-- n = 766706 (mod 8388608): B = 883245394 (mod 9663676416), clock 30, endpoint 35409647 + 387420489 z. -/
def route1213 : Chain :=
  ⟨⟨883245394, 9663676416⟩, 30, [], 30⟩

theorem line1213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 883245394 9663676416 :=
  path (face J) hinv route1213 (by decide +kernel)

/-- n = 767301 (mod 8388608): B = 883930834 (mod 9663676416), clock 30, endpoint 11812376 + 129140163 z. -/
def route1214 : Chain :=
  ⟨⟨883930834, 9663676416⟩, 30, [], 30⟩

theorem line1214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 883930834 9663676416 :=
  path (face J) hinv route1214 (by decide +kernel)

/-- n = 767871 (mod 8388608): B = 884587474 (mod 9663676416), clock 30, endpoint 11821151 + 129140163 z. -/
def route1215 : Chain :=
  ⟨⟨884587474, 9663676416⟩, 30, [], 30⟩

theorem line1215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 884587474 9663676416 :=
  path (face J) hinv route1215 (by decide +kernel)

/-- n = 768211 (mod 8388608): B = 884979154 (mod 9663676416), clock 30, endpoint 319312388 + 3486784401 z. -/
def route1216 : Chain :=
  ⟨⟨884979154, 9663676416⟩, 30, [], 30⟩

theorem line1216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 884979154 9663676416 :=
  path (face J) hinv route1216 (by decide +kernel)

/-- n = 769237 (mod 8388608): B = 886161106 (mod 9663676416), clock 30, endpoint 319738853 + 3486784401 z. -/
def route1217 : Chain :=
  ⟨⟨886161106, 9663676416⟩, 30, [], 30⟩

theorem line1217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 886161106 9663676416 :=
  path (face J) hinv route1217 (by decide +kernel)

/-- n = 769287 (mod 8388608): B = 886218706 (mod 9663676416), clock 30, endpoint 959278889 + 10460353203 z. -/
def route1218 : Chain :=
  ⟨⟨886218706, 9663676416⟩, 30, [], 30⟩

theorem line1218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 886218706 9663676416 :=
  path (face J) hinv route1218 (by decide +kernel)

/-- n = 769379 (mod 8388608): B = 886324690 (mod 9663676416), clock 30, endpoint 35533100 + 387420489 z. -/
def route1219 : Chain :=
  ⟨⟨886324690, 9663676416⟩, 30, [], 30⟩

theorem line1219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 886324690 9663676416 :=
  path (face J) hinv route1219 (by decide +kernel)

/-- n = 769635 (mod 8388608): B = 886619602 (mod 9663676416), clock 30, endpoint 3949436 + 43046721 z. -/
def route1220 : Chain :=
  ⟨⟨886619602, 9663676416⟩, 30, [], 30⟩

theorem line1220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 886619602 9663676416 :=
  path (face J) hinv route1220 (by decide +kernel)

/-- n = 769913 (mod 8388608): B = 886939858 (mod 9663676416), clock 30, endpoint 11852588 + 129140163 z. -/
def route1221 : Chain :=
  ⟨⟨886939858, 9663676416⟩, 30, [], 30⟩

theorem line1221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 886939858 9663676416 :=
  path (face J) hinv route1221 (by decide +kernel)

/-- n = 770486 (mod 8388608): B = 887599954 (mod 9663676416), clock 30, endpoint 11861408 + 129140163 z. -/
def route1222 : Chain :=
  ⟨⟨887599954, 9663676416⟩, 30, [], 30⟩

theorem line1222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 887599954 9663676416 :=
  path (face J) hinv route1222 (by decide +kernel)

/-- n = 770598 (mod 8388608): B = 887728978 (mod 9663676416), clock 30, endpoint 320304557 + 3486784401 z. -/
def route1223 : Chain :=
  ⟨⟨887728978, 9663676416⟩, 30, [], 30⟩

theorem line1223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 887728978 9663676416 :=
  path (face J) hinv route1223 (by decide +kernel)

/-- n = 770719 (mod 8388608): B = 887868370 (mod 9663676416), clock 30, endpoint 35594984 + 387420489 z. -/
def route1224 : Chain :=
  ⟨⟨887868370, 9663676416⟩, 30, [], 30⟩

theorem line1224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 887868370 9663676416 :=
  path (face J) hinv route1224 (by decide +kernel)

/-- n = 771669 (mod 8388608): B = 888962770 (mod 9663676416), clock 30, endpoint 35638859 + 387420489 z. -/
def route1225 : Chain :=
  ⟨⟨888962770, 9663676416⟩, 30, [], 30⟩

theorem line1225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 888962770 9663676416 :=
  path (face J) hinv route1225 (by decide +kernel)

/-- n = 771719 (mod 8388608): B = 889020370 (mod 9663676416), clock 30, endpoint 106923503 + 1162261467 z. -/
def route1226 : Chain :=
  ⟨⟨889020370, 9663676416⟩, 30, [], 30⟩

theorem line1226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 889020370 9663676416 :=
  path (face J) hinv route1226 (by decide +kernel)

/-- n = 772426 (mod 8388608): B = 889834834 (mod 9663676416), clock 30, endpoint 107021459 + 1162261467 z. -/
def route1227 : Chain :=
  ⟨⟨889834834, 9663676416⟩, 30, [], 30⟩

theorem line1227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 889834834 9663676416 :=
  path (face J) hinv route1227 (by decide +kernel)

/-- n = 772502 (mod 8388608): B = 889922386 (mod 9663676416), clock 30, endpoint 107031989 + 1162261467 z. -/
def route1228 : Chain :=
  ⟨⟨889922386, 9663676416⟩, 30, [], 30⟩

theorem line1228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 889922386 9663676416 :=
  path (face J) hinv route1228 (by decide +kernel)

/-- n = 772631 (mod 8388608): B = 890070994 (mod 9663676416), clock 30, endpoint 107049863 + 1162261467 z. -/
def route1229 : Chain :=
  ⟨⟨890070994, 9663676416⟩, 30, [], 30⟩

theorem line1229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 890070994 9663676416 :=
  path (face J) hinv route1229 (by decide +kernel)

/-- n = 772920 (mod 8388608): B = 890403922 (mod 9663676416), clock 30, endpoint 107089904 + 1162261467 z. -/
def route1230 : Chain :=
  ⟨⟨890403922, 9663676416⟩, 30, [], 30⟩

theorem line1230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 890403922 9663676416 :=
  path (face J) hinv route1230 (by decide +kernel)

/-- n = 773087 (mod 8388608): B = 890596306 (mod 9663676416), clock 30, endpoint 107113043 + 1162261467 z. -/
def route1231 : Chain :=
  ⟨⟨890596306, 9663676416⟩, 30, [], 30⟩

theorem line1231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 890596306 9663676416 :=
  path (face J) hinv route1231 (by decide +kernel)

/-- n = 773125 (mod 8388608): B = 890640082 (mod 9663676416), clock 30, endpoint 107118308 + 1162261467 z. -/
def route1232 : Chain :=
  ⟨⟨890640082, 9663676416⟩, 30, [], 30⟩

theorem line1232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 890640082 9663676416 :=
  path (face J) hinv route1232 (by decide +kernel)

/-- n = 773224 (mod 8388608): B = 890754130 (mod 9663676416), clock 30, endpoint 107132024 + 1162261467 z. -/
def route1233 : Chain :=
  ⟨⟨890754130, 9663676416⟩, 30, [], 30⟩

theorem line1233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 890754130 9663676416 :=
  path (face J) hinv route1233 (by decide +kernel)

/-- n = 773418 (mod 8388608): B = 890977618 (mod 9663676416), clock 30, endpoint 321476708 + 3486784401 z. -/
def route1234 : Chain :=
  ⟨⟨890977618, 9663676416⟩, 30, [], 30⟩

theorem line1234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 890977618 9663676416 :=
  path (face J) hinv route1234 (by decide +kernel)

/-- n = 773873 (mod 8388608): B = 891501778 (mod 9663676416), clock 30, endpoint 35740649 + 387420489 z. -/
def route1235 : Chain :=
  ⟨⟨891501778, 9663676416⟩, 30, [], 30⟩

theorem line1235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 891501778 9663676416 :=
  path (face J) hinv route1235 (by decide +kernel)

/-- n = 773874 (mod 8388608): B = 891502930 (mod 9663676416), clock 30, endpoint 321666248 + 3486784401 z. -/
def route1236 : Chain :=
  ⟨⟨891502930, 9663676416⟩, 30, [], 30⟩

theorem line1236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 891502930 9663676416 :=
  path (face J) hinv route1236 (by decide +kernel)

/-- n = 774033 (mod 8388608): B = 891686098 (mod 9663676416), clock 30, endpoint 35748038 + 387420489 z. -/
def route1237 : Chain :=
  ⟨⟨891686098, 9663676416⟩, 30, [], 30⟩

theorem line1237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 891686098 9663676416 :=
  path (face J) hinv route1237 (by decide +kernel)

/-- n = 774223 (mod 8388608): B = 891904978 (mod 9663676416), clock 30, endpoint 35756813 + 387420489 z. -/
def route1238 : Chain :=
  ⟨⟨891904978, 9663676416⟩, 30, [], 30⟩

theorem line1238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 891904978 9663676416 :=
  path (face J) hinv route1238 (by decide +kernel)

/-- n = 774398 (mod 8388608): B = 892106578 (mod 9663676416), clock 30, endpoint 35764895 + 387420489 z. -/
def route1239 : Chain :=
  ⟨⟨892106578, 9663676416⟩, 30, [], 30⟩

theorem line1239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 892106578 9663676416 :=
  path (face J) hinv route1239 (by decide +kernel)

/-- n = 774459 (mod 8388608): B = 892176850 (mod 9663676416), clock 30, endpoint 11922572 + 129140163 z. -/
def route1240 : Chain :=
  ⟨⟨892176850, 9663676416⟩, 30, [], 30⟩

theorem line1240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 892176850 9663676416 :=
  path (face J) hinv route1240 (by decide +kernel)

/-- n = 774565 (mod 8388608): B = 892298962 (mod 9663676416), clock 30, endpoint 35772608 + 387420489 z. -/
def route1241 : Chain :=
  ⟨⟨892298962, 9663676416⟩, 30, [], 30⟩

theorem line1241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 892298962 9663676416 :=
  path (face J) hinv route1241 (by decide +kernel)

/-- n = 774782 (mod 8388608): B = 892548946 (mod 9663676416), clock 30, endpoint 107347889 + 1162261467 z. -/
def route1242 : Chain :=
  ⟨⟨892548946, 9663676416⟩, 30, [], 30⟩

theorem line1242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 892548946 9663676416 :=
  path (face J) hinv route1242 (by decide +kernel)

/-- n = 774891 (mod 8388608): B = 892674514 (mod 9663676416), clock 30, endpoint 107362991 + 1162261467 z. -/
def route1243 : Chain :=
  ⟨⟨892674514, 9663676416⟩, 30, [], 30⟩

theorem line1243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 892674514 9663676416 :=
  path (face J) hinv route1243 (by decide +kernel)

/-- n = 775107 (mod 8388608): B = 892923346 (mod 9663676416), clock 30, endpoint 3977516 + 43046721 z. -/
def route1244 : Chain :=
  ⟨⟨892923346, 9663676416⟩, 30, [], 30⟩

theorem line1244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 892923346 9663676416 :=
  path (face J) hinv route1244 (by decide +kernel)

/-- n = 775338 (mod 8388608): B = 893189458 (mod 9663676416), clock 30, endpoint 966824306 + 10460353203 z. -/
def route1245 : Chain :=
  ⟨⟨893189458, 9663676416⟩, 30, [], 30⟩

theorem line1245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 893189458 9663676416 :=
  path (face J) hinv route1245 (by decide +kernel)

/-- n = 775471 (mod 8388608): B = 893342674 (mod 9663676416), clock 30, endpoint 11938151 + 129140163 z. -/
def route1246 : Chain :=
  ⟨⟨893342674, 9663676416⟩, 30, [], 30⟩

theorem line1246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 893342674 9663676416 :=
  path (face J) hinv route1246 (by decide +kernel)

/-- n = 775626 (mod 8388608): B = 893521234 (mod 9663676416), clock 30, endpoint 967183436 + 10460353203 z. -/
def route1247 : Chain :=
  ⟨⟨893521234, 9663676416⟩, 30, [], 30⟩

theorem line1247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 893521234 9663676416 :=
  path (face J) hinv route1247 (by decide +kernel)

/-- n = 776255 (mod 8388608): B = 894245842 (mod 9663676416), clock 30, endpoint 11950220 + 129140163 z. -/
def route1248 : Chain :=
  ⟨⟨894245842, 9663676416⟩, 30, [], 30⟩

theorem line1248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 894245842 9663676416 :=
  path (face J) hinv route1248 (by decide +kernel)

/-- n = 776543 (mod 8388608): B = 894577618 (mod 9663676416), clock 30, endpoint 107591879 + 1162261467 z. -/
def route1249 : Chain :=
  ⟨⟨894577618, 9663676416⟩, 30, [], 30⟩

theorem line1249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 894577618 9663676416 :=
  path (face J) hinv route1249 (by decide +kernel)

/-- n = 776635 (mod 8388608): B = 894683602 (mod 9663676416), clock 30, endpoint 11956070 + 129140163 z. -/
def route1250 : Chain :=
  ⟨⟨894683602, 9663676416⟩, 30, [], 30⟩

theorem line1250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 894683602 9663676416 :=
  path (face J) hinv route1250 (by decide +kernel)

/-- n = 777623 (mod 8388608): B = 895821778 (mod 9663676416), clock 30, endpoint 11971280 + 129140163 z. -/
def route1251 : Chain :=
  ⟨⟨895821778, 9663676416⟩, 30, [], 30⟩

theorem line1251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 895821778 9663676416 :=
  path (face J) hinv route1251 (by decide +kernel)

/-- n = 778295 (mod 8388608): B = 896595922 (mod 9663676416), clock 30, endpoint 323503868 + 3486784401 z. -/
def route1252 : Chain :=
  ⟨⟨896595922, 9663676416⟩, 30, [], 30⟩

theorem line1252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 896595922 9663676416 :=
  path (face J) hinv route1252 (by decide +kernel)

/-- n = 778343 (mod 8388608): B = 896651218 (mod 9663676416), clock 30, endpoint 323523821 + 3486784401 z. -/
def route1253 : Chain :=
  ⟨⟨896651218, 9663676416⟩, 30, [], 30⟩

theorem line1253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 896651218 9663676416 :=
  path (face J) hinv route1253 (by decide +kernel)

/-- n = 778770 (mod 8388608): B = 897143122 (mod 9663676416), clock 30, endpoint 107900435 + 1162261467 z. -/
def route1254 : Chain :=
  ⟨⟨897143122, 9663676416⟩, 30, [], 30⟩

theorem line1254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 897143122 9663676416 :=
  path (face J) hinv route1254 (by decide +kernel)

/-- n = 779247 (mod 8388608): B = 897692626 (mod 9663676416), clock 30, endpoint 11996282 + 129140163 z. -/
def route1255 : Chain :=
  ⟨⟨897692626, 9663676416⟩, 30, [], 30⟩

theorem line1255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 897692626 9663676416 :=
  path (face J) hinv route1255 (by decide +kernel)

/-- n = 779269 (mod 8388608): B = 897717970 (mod 9663676416), clock 30, endpoint 35989859 + 387420489 z. -/
def route1256 : Chain :=
  ⟨⟨897717970, 9663676416⟩, 30, [], 30⟩

theorem line1256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 897717970 9663676416 :=
  path (face J) hinv route1256 (by decide +kernel)

/-- n = 779346 (mod 8388608): B = 897806674 (mod 9663676416), clock 30, endpoint 35993414 + 387420489 z. -/
def route1257 : Chain :=
  ⟨⟨897806674, 9663676416⟩, 30, [], 30⟩

theorem line1257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 897806674 9663676416 :=
  path (face J) hinv route1257 (by decide +kernel)

/-- n = 779599 (mod 8388608): B = 898098130 (mod 9663676416), clock 30, endpoint 12001700 + 129140163 z. -/
def route1258 : Chain :=
  ⟨⟨898098130, 9663676416⟩, 30, [], 30⟩

theorem line1258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 898098130 9663676416 :=
  path (face J) hinv route1258 (by decide +kernel)

/-- n = 779611 (mod 8388608): B = 898111954 (mod 9663676416), clock 30, endpoint 36005654 + 387420489 z. -/
def route1259 : Chain :=
  ⟨⟨898111954, 9663676416⟩, 30, [], 30⟩

theorem line1259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 898111954 9663676416 :=
  path (face J) hinv route1259 (by decide +kernel)

/-- n = 779768 (mod 8388608): B = 898292818 (mod 9663676416), clock 30, endpoint 108038711 + 1162261467 z. -/
def route1260 : Chain :=
  ⟨⟨898292818, 9663676416⟩, 30, [], 30⟩

theorem line1260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 898292818 9663676416 :=
  path (face J) hinv route1260 (by decide +kernel)

/-- n = 779920 (mod 8388608): B = 898467922 (mod 9663676416), clock 30, endpoint 108059771 + 1162261467 z. -/
def route1261 : Chain :=
  ⟨⟨898467922, 9663676416⟩, 30, [], 30⟩

theorem line1261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 898467922 9663676416 :=
  path (face J) hinv route1261 (by decide +kernel)

/-- n = 780017 (mod 8388608): B = 898579666 (mod 9663676416), clock 30, endpoint 12008135 + 129140163 z. -/
def route1262 : Chain :=
  ⟨⟨898579666, 9663676416⟩, 30, [], 30⟩

theorem line1262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 898579666 9663676416 :=
  path (face J) hinv route1262 (by decide +kernel)

/-- n = 780283 (mod 8388608): B = 898886098 (mod 9663676416), clock 30, endpoint 12012230 + 129140163 z. -/
def route1263 : Chain :=
  ⟨⟨898886098, 9663676416⟩, 30, [], 30⟩

theorem line1263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 898886098 9663676416 :=
  path (face J) hinv route1263 (by decide +kernel)

/-- n = 780397 (mod 8388608): B = 899017426 (mod 9663676416), clock 30, endpoint 12013985 + 129140163 z. -/
def route1264 : Chain :=
  ⟨⟨899017426, 9663676416⟩, 30, [], 30⟩

theorem line1264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 899017426 9663676416 :=
  path (face J) hinv route1264 (by decide +kernel)

/-- n = 781619 (mod 8388608): B = 900425170 (mod 9663676416), clock 30, endpoint 324885512 + 3486784401 z. -/
def route1265 : Chain :=
  ⟨⟨900425170, 9663676416⟩, 30, [], 30⟩

theorem line1265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 900425170 9663676416 :=
  path (face J) hinv route1265 (by decide +kernel)

/-- n = 781854 (mod 8388608): B = 900695890 (mod 9663676416), clock 30, endpoint 36109244 + 387420489 z. -/
def route1266 : Chain :=
  ⟨⟨900695890, 9663676416⟩, 30, [], 30⟩

theorem line1266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 900695890 9663676416 :=
  path (face J) hinv route1266 (by decide +kernel)

/-- n = 781947 (mod 8388608): B = 900803026 (mod 9663676416), clock 30, endpoint 4012616 + 43046721 z. -/
def route1267 : Chain :=
  ⟨⟨900803026, 9663676416⟩, 30, [], 30⟩

theorem line1267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 900803026 9663676416 :=
  path (face J) hinv route1267 (by decide +kernel)

/-- n = 782375 (mod 8388608): B = 901296082 (mod 9663676416), clock 30, endpoint 108399917 + 1162261467 z. -/
def route1268 : Chain :=
  ⟨⟨901296082, 9663676416⟩, 30, [], 30⟩

theorem line1268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 901296082 9663676416 :=
  path (face J) hinv route1268 (by decide +kernel)

/-- n = 783202 (mod 8388608): B = 902248786 (mod 9663676416), clock 30, endpoint 12057167 + 129140163 z. -/
def route1269 : Chain :=
  ⟨⟨902248786, 9663676416⟩, 30, [], 30⟩

theorem line1269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 902248786 9663676416 :=
  path (face J) hinv route1269 (by decide +kernel)

/-- n = 783439 (mod 8388608): B = 902521810 (mod 9663676416), clock 30, endpoint 108547337 + 1162261467 z. -/
def route1270 : Chain :=
  ⟨⟨902521810, 9663676416⟩, 30, [], 30⟩

theorem line1270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 902521810 9663676416 :=
  path (face J) hinv route1270 (by decide +kernel)

/-- n = 783832 (mod 8388608): B = 902974546 (mod 9663676416), clock 30, endpoint 108601787 + 1162261467 z. -/
def route1271 : Chain :=
  ⟨⟨902974546, 9663676416⟩, 30, [], 30⟩

theorem line1271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 902974546 9663676416 :=
  path (face J) hinv route1271 (by decide +kernel)

/-- n = 783870 (mod 8388608): B = 903018322 (mod 9663676416), clock 30, endpoint 108607052 + 1162261467 z. -/
def route1272 : Chain :=
  ⟨⟨903018322, 9663676416⟩, 30, [], 30⟩

theorem line1272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 903018322 9663676416 :=
  path (face J) hinv route1272 (by decide +kernel)

/-- n = 784014 (mod 8388608): B = 903184210 (mod 9663676416), clock 30, endpoint 12069668 + 129140163 z. -/
def route1273 : Chain :=
  ⟨⟨903184210, 9663676416⟩, 30, [], 30⟩

theorem line1273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 903184210 9663676416 :=
  path (face J) hinv route1273 (by decide +kernel)

/-- n = 784045 (mod 8388608): B = 903219922 (mod 9663676416), clock 30, endpoint 12070145 + 129140163 z. -/
def route1274 : Chain :=
  ⟨⟨903219922, 9663676416⟩, 30, [], 30⟩

theorem line1274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 903219922 9663676416 :=
  path (face J) hinv route1274 (by decide +kernel)

/-- n = 784136 (mod 8388608): B = 903324754 (mod 9663676416), clock 30, endpoint 108643907 + 1162261467 z. -/
def route1275 : Chain :=
  ⟨⟨903324754, 9663676416⟩, 30, [], 30⟩

theorem line1275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 903324754 9663676416 :=
  path (face J) hinv route1275 (by decide +kernel)

/-- n = 784332 (mod 8388608): B = 903550546 (mod 9663676416), clock 30, endpoint 36223688 + 387420489 z. -/
def route1276 : Chain :=
  ⟨⟨903550546, 9663676416⟩, 30, [], 30⟩

theorem line1276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 903550546 9663676416 :=
  path (face J) hinv route1276 (by decide +kernel)

/-- n = 784791 (mod 8388608): B = 904079314 (mod 9663676416), clock 30, endpoint 326203976 + 3486784401 z. -/
def route1277 : Chain :=
  ⟨⟨904079314, 9663676416⟩, 30, [], 30⟩

theorem line1277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 904079314 9663676416 :=
  path (face J) hinv route1277 (by decide +kernel)

/-- n = 785138 (mod 8388608): B = 904479058 (mod 9663676416), clock 30, endpoint 326348210 + 3486784401 z. -/
def route1278 : Chain :=
  ⟨⟨904479058, 9663676416⟩, 30, [], 30⟩

theorem line1278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 904479058 9663676416 :=
  path (face J) hinv route1278 (by decide +kernel)

/-- n = 785190 (mod 8388608): B = 904538962 (mod 9663676416), clock 30, endpoint 36263315 + 387420489 z. -/
def route1279 : Chain :=
  ⟨⟨904538962, 9663676416⟩, 30, [], 30⟩

theorem line1279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 904538962 9663676416 :=
  path (face J) hinv route1279 (by decide +kernel)

/-- n = 785366 (mod 8388608): B = 904741714 (mod 9663676416), clock 30, endpoint 326442980 + 3486784401 z. -/
def route1280 : Chain :=
  ⟨⟨904741714, 9663676416⟩, 30, [], 30⟩

theorem line1280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 904741714 9663676416 :=
  path (face J) hinv route1280 (by decide +kernel)

/-- n = 785394 (mod 8388608): B = 904773970 (mod 9663676416), clock 30, endpoint 326454617 + 3486784401 z. -/
def route1281 : Chain :=
  ⟨⟨904773970, 9663676416⟩, 30, [], 30⟩

theorem line1281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 904773970 9663676416 :=
  path (face J) hinv route1281 (by decide +kernel)

/-- n = 785646 (mod 8388608): B = 905064274 (mod 9663676416), clock 30, endpoint 36284375 + 387420489 z. -/
def route1282 : Chain :=
  ⟨⟨905064274, 9663676416⟩, 30, [], 30⟩

theorem line1282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 905064274 9663676416 :=
  path (face J) hinv route1282 (by decide +kernel)

/-- n = 786095 (mod 8388608): B = 905581522 (mod 9663676416), clock 30, endpoint 326746001 + 3486784401 z. -/
def route1283 : Chain :=
  ⟨⟨905581522, 9663676416⟩, 30, [], 30⟩

theorem line1283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 905581522 9663676416 :=
  path (face J) hinv route1283 (by decide +kernel)

/-- n = 786430 (mod 8388608): B = 905967442 (mod 9663676416), clock 30, endpoint 326885240 + 3486784401 z. -/
def route1284 : Chain :=
  ⟨⟨905967442, 9663676416⟩, 30, [], 30⟩

theorem line1284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 905967442 9663676416 :=
  path (face J) hinv route1284 (by decide +kernel)

/-- n = 786614 (mod 8388608): B = 906179410 (mod 9663676416), clock 30, endpoint 4036565 + 43046721 z. -/
def route1285 : Chain :=
  ⟨⟨906179410, 9663676416⟩, 30, [], 30⟩

theorem line1285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 906179410 9663676416 :=
  path (face J) hinv route1285 (by decide +kernel)

/-- n = 786855 (mod 8388608): B = 906457042 (mod 9663676416), clock 30, endpoint 36340211 + 387420489 z. -/
def route1286 : Chain :=
  ⟨⟨906457042, 9663676416⟩, 30, [], 30⟩

theorem line1286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 906457042 9663676416 :=
  path (face J) hinv route1286 (by decide +kernel)

/-- n = 787246 (mod 8388608): B = 906907474 (mod 9663676416), clock 30, endpoint 327224414 + 3486784401 z. -/
def route1287 : Chain :=
  ⟨⟨906907474, 9663676416⟩, 30, [], 30⟩

theorem line1287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 906907474 9663676416 :=
  path (face J) hinv route1287 (by decide +kernel)

/-- n = 787539 (mod 8388608): B = 907245010 (mod 9663676416), clock 30, endpoint 36371801 + 387420489 z. -/
def route1288 : Chain :=
  ⟨⟨907245010, 9663676416⟩, 30, [], 30⟩

theorem line1288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 907245010 9663676416 :=
  path (face J) hinv route1288 (by decide +kernel)

/-- n = 787655 (mod 8388608): B = 907378642 (mod 9663676416), clock 30, endpoint 12125720 + 129140163 z. -/
def route1289 : Chain :=
  ⟨⟨907378642, 9663676416⟩, 30, [], 30⟩

theorem line1289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 907378642 9663676416 :=
  path (face J) hinv route1289 (by decide +kernel)

/-- n = 787715 (mod 8388608): B = 907447762 (mod 9663676416), clock 30, endpoint 109139786 + 1162261467 z. -/
def route1290 : Chain :=
  ⟨⟨907447762, 9663676416⟩, 30, [], 30⟩

theorem line1290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 907447762 9663676416 :=
  path (face J) hinv route1290 (by decide +kernel)

/-- n = 788225 (mod 8388608): B = 908035282 (mod 9663676416), clock 30, endpoint 12134495 + 129140163 z. -/
def route1291 : Chain :=
  ⟨⟨908035282, 9663676416⟩, 30, [], 30⟩

theorem line1291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 908035282 9663676416 :=
  path (face J) hinv route1291 (by decide +kernel)

/-- n = 788375 (mod 8388608): B = 908208082 (mod 9663676416), clock 30, endpoint 36410411 + 387420489 z. -/
def route1292 : Chain :=
  ⟨⟨908208082, 9663676416⟩, 30, [], 30⟩

theorem line1292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 908208082 9663676416 :=
  path (face J) hinv route1292 (by decide +kernel)

/-- n = 788459 (mod 8388608): B = 908304850 (mod 9663676416), clock 30, endpoint 36414290 + 387420489 z. -/
def route1293 : Chain :=
  ⟨⟨908304850, 9663676416⟩, 30, [], 30⟩

theorem line1293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 908304850 9663676416 :=
  path (face J) hinv route1293 (by decide +kernel)

/-- n = 788638 (mod 8388608): B = 908511058 (mod 9663676416), clock 30, endpoint 109267670 + 1162261467 z. -/
def route1294 : Chain :=
  ⟨⟨908511058, 9663676416⟩, 30, [], 30⟩

theorem line1294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 908511058 9663676416 :=
  path (face J) hinv route1294 (by decide +kernel)

/-- n = 788793 (mod 8388608): B = 908689618 (mod 9663676416), clock 30, endpoint 36429716 + 387420489 z. -/
def route1295 : Chain :=
  ⟨⟨908689618, 9663676416⟩, 30, [], 30⟩

theorem line1295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 908689618 9663676416 :=
  path (face J) hinv route1295 (by decide +kernel)

/-- n = 789127 (mod 8388608): B = 909074386 (mod 9663676416), clock 30, endpoint 109335422 + 1162261467 z. -/
def route1296 : Chain :=
  ⟨⟨909074386, 9663676416⟩, 30, [], 30⟩

theorem line1296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 909074386 9663676416 :=
  path (face J) hinv route1296 (by decide +kernel)

/-- n = 790002 (mod 8388608): B = 910082386 (mod 9663676416), clock 30, endpoint 36485552 + 387420489 z. -/
def route1297 : Chain :=
  ⟨⟨910082386, 9663676416⟩, 30, [], 30⟩

theorem line1297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 910082386 9663676416 :=
  path (face J) hinv route1297 (by decide +kernel)

/-- n = 790055 (mod 8388608): B = 910143442 (mod 9663676416), clock 30, endpoint 36488000 + 387420489 z. -/
def route1298 : Chain :=
  ⟨⟨910143442, 9663676416⟩, 30, [], 30⟩

theorem line1298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 910143442 9663676416 :=
  path (face J) hinv route1298 (by decide +kernel)

/-- n = 790359 (mod 8388608): B = 910493650 (mod 9663676416), clock 30, endpoint 36502040 + 387420489 z. -/
def route1299 : Chain :=
  ⟨⟨910493650, 9663676416⟩, 30, [], 30⟩

theorem line1299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 910493650 9663676416 :=
  path (face J) hinv route1299 (by decide +kernel)

/-- n = 790997 (mod 8388608): B = 911228626 (mod 9663676416), clock 30, endpoint 36531506 + 387420489 z. -/
def route1300 : Chain :=
  ⟨⟨911228626, 9663676416⟩, 30, [], 30⟩

theorem line1300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 911228626 9663676416 :=
  path (face J) hinv route1300 (by decide +kernel)

/-- n = 791473 (mod 8388608): B = 911776978 (mod 9663676416), clock 30, endpoint 109660466 + 1162261467 z. -/
def route1301 : Chain :=
  ⟨⟨911776978, 9663676416⟩, 30, [], 30⟩

theorem line1301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 911776978 9663676416 :=
  path (face J) hinv route1301 (by decide +kernel)

/-- n = 791503 (mod 8388608): B = 911811538 (mod 9663676416), clock 30, endpoint 109664624 + 1162261467 z. -/
def route1302 : Chain :=
  ⟨⟨911811538, 9663676416⟩, 30, [], 30⟩

theorem line1302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 911811538 9663676416 :=
  path (face J) hinv route1302 (by decide +kernel)

/-- n = 791815 (mod 8388608): B = 912170962 (mod 9663676416), clock 30, endpoint 109707851 + 1162261467 z. -/
def route1303 : Chain :=
  ⟨⟨912170962, 9663676416⟩, 30, [], 30⟩

theorem line1303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 912170962 9663676416 :=
  path (face J) hinv route1303 (by decide +kernel)

/-- n = 791973 (mod 8388608): B = 912352978 (mod 9663676416), clock 30, endpoint 12192194 + 129140163 z. -/
def route1304 : Chain :=
  ⟨⟨912352978, 9663676416⟩, 30, [], 30⟩

theorem line1304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 912352978 9663676416 :=
  path (face J) hinv route1304 (by decide +kernel)

/-- n = 792411 (mod 8388608): B = 912857554 (mod 9663676416), clock 30, endpoint 36596810 + 387420489 z. -/
def route1305 : Chain :=
  ⟨⟨912857554, 9663676416⟩, 30, [], 30⟩

theorem line1305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 912857554 9663676416 :=
  path (face J) hinv route1305 (by decide +kernel)

/-- n = 792923 (mod 8388608): B = 913447378 (mod 9663676416), clock 30, endpoint 12206819 + 129140163 z. -/
def route1306 : Chain :=
  ⟨⟨913447378, 9663676416⟩, 30, [], 30⟩

theorem line1306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 913447378 9663676416 :=
  path (face J) hinv route1306 (by decide +kernel)

/-- n = 793555 (mod 8388608): B = 914175442 (mod 9663676416), clock 30, endpoint 109948934 + 1162261467 z. -/
def route1307 : Chain :=
  ⟨⟨914175442, 9663676416⟩, 30, [], 30⟩

theorem line1307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 914175442 9663676416 :=
  path (face J) hinv route1307 (by decide +kernel)

/-- n = 793797 (mod 8388608): B = 914454226 (mod 9663676416), clock 30, endpoint 12220274 + 129140163 z. -/
def route1308 : Chain :=
  ⟨⟨914454226, 9663676416⟩, 30, [], 30⟩

theorem line1308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 914454226 9663676416 :=
  path (face J) hinv route1308 (by decide +kernel)

/-- n = 793843 (mod 8388608): B = 914507218 (mod 9663676416), clock 30, endpoint 329966504 + 3486784401 z. -/
def route1309 : Chain :=
  ⟨⟨914507218, 9663676416⟩, 30, [], 30⟩

theorem line1309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 914507218 9663676416 :=
  path (face J) hinv route1309 (by decide +kernel)

/-- n = 794175 (mod 8388608): B = 914889682 (mod 9663676416), clock 30, endpoint 330104504 + 3486784401 z. -/
def route1310 : Chain :=
  ⟨⟨914889682, 9663676416⟩, 30, [], 30⟩

theorem line1310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 914889682 9663676416 :=
  path (face J) hinv route1310 (by decide +kernel)

/-- n = 794270 (mod 8388608): B = 914999122 (mod 9663676416), clock 30, endpoint 110047997 + 1162261467 z. -/
def route1311 : Chain :=
  ⟨⟨914999122, 9663676416⟩, 30, [], 30⟩

theorem line1311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 914999122 9663676416 :=
  path (face J) hinv route1311 (by decide +kernel)

/-- n = 794291 (mod 8388608): B = 915023314 (mod 9663676416), clock 30, endpoint 12227879 + 129140163 z. -/
def route1312 : Chain :=
  ⟨⟨915023314, 9663676416⟩, 30, [], 30⟩

theorem line1312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 915023314 9663676416 :=
  path (face J) hinv route1312 (by decide +kernel)

/-- n = 794417 (mod 8388608): B = 915168466 (mod 9663676416), clock 30, endpoint 36689456 + 387420489 z. -/
def route1313 : Chain :=
  ⟨⟨915168466, 9663676416⟩, 30, [], 30⟩

theorem line1313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 915168466 9663676416 :=
  path (face J) hinv route1313 (by decide +kernel)

/-- n = 794495 (mod 8388608): B = 915258322 (mod 9663676416), clock 30, endpoint 12231020 + 129140163 z. -/
def route1314 : Chain :=
  ⟨⟨915258322, 9663676416⟩, 30, [], 30⟩

theorem line1314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 915258322 9663676416 :=
  path (face J) hinv route1314 (by decide +kernel)

/-- n = 794873 (mod 8388608): B = 915693778 (mod 9663676416), clock 30, endpoint 36710516 + 387420489 z. -/
def route1315 : Chain :=
  ⟨⟨915693778, 9663676416⟩, 30, [], 30⟩

theorem line1315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 915693778 9663676416 :=
  path (face J) hinv route1315 (by decide +kernel)

/-- n = 794954 (mod 8388608): B = 915787090 (mod 9663676416), clock 30, endpoint 110142767 + 1162261467 z. -/
def route1316 : Chain :=
  ⟨⟨915787090, 9663676416⟩, 30, [], 30⟩

theorem line1316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 915787090 9663676416 :=
  path (face J) hinv route1316 (by decide +kernel)

/-- n = 795032 (mod 8388608): B = 915876946 (mod 9663676416), clock 30, endpoint 991382159 + 10460353203 z. -/
def route1317 : Chain :=
  ⟨⟨915876946, 9663676416⟩, 30, [], 30⟩

theorem line1317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 915876946 9663676416 :=
  path (face J) hinv route1317 (by decide +kernel)

/-- n = 795178 (mod 8388608): B = 916045138 (mod 9663676416), clock 30, endpoint 36724601 + 387420489 z. -/
def route1318 : Chain :=
  ⟨⟨916045138, 9663676416⟩, 30, [], 30⟩

theorem line1318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 916045138 9663676416 :=
  path (face J) hinv route1318 (by decide +kernel)

/-- n = 795558 (mod 8388608): B = 916482898 (mod 9663676416), clock 30, endpoint 36742151 + 387420489 z. -/
def route1319 : Chain :=
  ⟨⟨916482898, 9663676416⟩, 30, [], 30⟩

theorem line1319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 916482898 9663676416 :=
  path (face J) hinv route1319 (by decide +kernel)

/-- n = 795574 (mod 8388608): B = 916501330 (mod 9663676416), clock 30, endpoint 110228669 + 1162261467 z. -/
def route1320 : Chain :=
  ⟨⟨916501330, 9663676416⟩, 30, [], 30⟩

theorem line1320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 916501330 9663676416 :=
  path (face J) hinv route1320 (by decide +kernel)

/-- n = 795740 (mod 8388608): B = 916692562 (mod 9663676416), clock 30, endpoint 36750557 + 387420489 z. -/
def route1321 : Chain :=
  ⟨⟨916692562, 9663676416⟩, 30, [], 30⟩

theorem line1321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 916692562 9663676416 :=
  path (face J) hinv route1321 (by decide +kernel)

/-- n = 796094 (mod 8388608): B = 917100370 (mod 9663676416), clock 30, endpoint 110300717 + 1162261467 z. -/
def route1322 : Chain :=
  ⟨⟨917100370, 9663676416⟩, 30, [], 30⟩

theorem line1322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 917100370 9663676416 :=
  path (face J) hinv route1322 (by decide +kernel)

/-- n = 796330 (mod 8388608): B = 917372242 (mod 9663676416), clock 30, endpoint 993000728 + 10460353203 z. -/
def route1323 : Chain :=
  ⟨⟨917372242, 9663676416⟩, 30, [], 30⟩

theorem line1323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 917372242 9663676416 :=
  path (face J) hinv route1323 (by decide +kernel)

/-- n = 796424 (mod 8388608): B = 917480530 (mod 9663676416), clock 30, endpoint 36782147 + 387420489 z. -/
def route1324 : Chain :=
  ⟨⟨917480530, 9663676416⟩, 30, [], 30⟩

theorem line1324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 917480530 9663676416 :=
  path (face J) hinv route1324 (by decide +kernel)

/-- n = 796664 (mod 8388608): B = 917757010 (mod 9663676416), clock 30, endpoint 110379692 + 1162261467 z. -/
def route1325 : Chain :=
  ⟨⟨917757010, 9663676416⟩, 30, [], 30⟩

theorem line1325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 917757010 9663676416 :=
  path (face J) hinv route1325 (by decide +kernel)

/-- n = 796839 (mod 8388608): B = 917958610 (mod 9663676416), clock 30, endpoint 110403938 + 1162261467 z. -/
def route1326 : Chain :=
  ⟨⟨917958610, 9663676416⟩, 30, [], 30⟩

theorem line1326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 917958610 9663676416 :=
  path (face J) hinv route1326 (by decide +kernel)

/-- n = 797242 (mod 8388608): B = 918422866 (mod 9663676416), clock 30, endpoint 110459774 + 1162261467 z. -/
def route1327 : Chain :=
  ⟨⟨918422866, 9663676416⟩, 30, [], 30⟩

theorem line1327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 918422866 9663676416 :=
  path (face J) hinv route1327 (by decide +kernel)

/-- n = 797937 (mod 8388608): B = 919223506 (mod 9663676416), clock 30, endpoint 36852023 + 387420489 z. -/
def route1328 : Chain :=
  ⟨⟨919223506, 9663676416⟩, 30, [], 30⟩

theorem line1328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 919223506 9663676416 :=
  path (face J) hinv route1328 (by decide +kernel)

/-- n = 798066 (mod 8388608): B = 919372114 (mod 9663676416), clock 30, endpoint 36857981 + 387420489 z. -/
def route1329 : Chain :=
  ⟨⟨919372114, 9663676416⟩, 30, [], 30⟩

theorem line1329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 919372114 9663676416 :=
  path (face J) hinv route1329 (by decide +kernel)

/-- n = 798311 (mod 8388608): B = 919654354 (mod 9663676416), clock 30, endpoint 110607887 + 1162261467 z. -/
def route1330 : Chain :=
  ⟨⟨919654354, 9663676416⟩, 30, [], 30⟩

theorem line1330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 919654354 9663676416 :=
  path (face J) hinv route1330 (by decide +kernel)

/-- n = 798388 (mod 8388608): B = 919743058 (mod 9663676416), clock 30, endpoint 12290951 + 129140163 z. -/
def route1331 : Chain :=
  ⟨⟨919743058, 9663676416⟩, 30, [], 30⟩

theorem line1331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 919743058 9663676416 :=
  path (face J) hinv route1331 (by decide +kernel)

/-- n = 798485 (mod 8388608): B = 919854802 (mod 9663676416), clock 30, endpoint 12292445 + 129140163 z. -/
def route1332 : Chain :=
  ⟨⟨919854802, 9663676416⟩, 30, [], 30⟩

theorem line1332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 919854802 9663676416 :=
  path (face J) hinv route1332 (by decide +kernel)

/-- n = 798494 (mod 8388608): B = 919865170 (mod 9663676416), clock 30, endpoint 331899725 + 3486784401 z. -/
def route1333 : Chain :=
  ⟨⟨919865170, 9663676416⟩, 30, [], 30⟩

theorem line1333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 919865170 9663676416 :=
  path (face J) hinv route1333 (by decide +kernel)

/-- n = 798678 (mod 8388608): B = 920077138 (mod 9663676416), clock 30, endpoint 110658737 + 1162261467 z. -/
def route1334 : Chain :=
  ⟨⟨920077138, 9663676416⟩, 30, [], 30⟩

theorem line1334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 920077138 9663676416 :=
  path (face J) hinv route1334 (by decide +kernel)

/-- n = 798853 (mod 8388608): B = 920278738 (mod 9663676416), clock 30, endpoint 110682983 + 1162261467 z. -/
def route1335 : Chain :=
  ⟨⟨920278738, 9663676416⟩, 30, [], 30⟩

theorem line1335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 920278738 9663676416 :=
  path (face J) hinv route1335 (by decide +kernel)

/-- n = 799702 (mod 8388608): B = 921256786 (mod 9663676416), clock 30, endpoint 110800613 + 1162261467 z. -/
def route1336 : Chain :=
  ⟨⟨921256786, 9663676416⟩, 30, [], 30⟩

theorem line1336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 921256786 9663676416 :=
  path (face J) hinv route1336 (by decide +kernel)

/-- n = 799717 (mod 8388608): B = 921274066 (mod 9663676416), clock 30, endpoint 110802692 + 1162261467 z. -/
def route1337 : Chain :=
  ⟨⟨921274066, 9663676416⟩, 30, [], 30⟩

theorem line1337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 921274066 9663676416 :=
  path (face J) hinv route1337 (by decide +kernel)

/-- n = 800082 (mod 8388608): B = 921694546 (mod 9663676416), clock 30, endpoint 110853263 + 1162261467 z. -/
def route1338 : Chain :=
  ⟨⟨921694546, 9663676416⟩, 30, [], 30⟩

theorem line1338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 921694546 9663676416 :=
  path (face J) hinv route1338 (by decide +kernel)

/-- n = 800158 (mod 8388608): B = 921782098 (mod 9663676416), clock 30, endpoint 110863793 + 1162261467 z. -/
def route1339 : Chain :=
  ⟨⟨921782098, 9663676416⟩, 30, [], 30⟩

theorem line1339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 921782098 9663676416 :=
  path (face J) hinv route1339 (by decide +kernel)

/-- n = 800407 (mod 8388608): B = 922068946 (mod 9663676416), clock 30, endpoint 36966098 + 387420489 z. -/
def route1340 : Chain :=
  ⟨⟨922068946, 9663676416⟩, 30, [], 30⟩

theorem line1340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 922068946 9663676416 :=
  path (face J) hinv route1340 (by decide +kernel)

/-- n = 800514 (mod 8388608): B = 922192210 (mod 9663676416), clock 30, endpoint 332739353 + 3486784401 z. -/
def route1341 : Chain :=
  ⟨⟨922192210, 9663676416⟩, 30, [], 30⟩

theorem line1341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 922192210 9663676416 :=
  path (face J) hinv route1341 (by decide +kernel)

/-- n = 801018 (mod 8388608): B = 922772818 (mod 9663676416), clock 30, endpoint 332948843 + 3486784401 z. -/
def route1342 : Chain :=
  ⟨⟨922772818, 9663676416⟩, 30, [], 30⟩

theorem line1342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 922772818 9663676416 :=
  path (face J) hinv route1342 (by decide +kernel)

/-- n = 801226 (mod 8388608): B = 923012434 (mod 9663676416), clock 30, endpoint 333035300 + 3486784401 z. -/
def route1343 : Chain :=
  ⟨⟨923012434, 9663676416⟩, 30, [], 30⟩

theorem line1343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 923012434 9663676416 :=
  path (face J) hinv route1343 (by decide +kernel)

/-- n = 802926 (mod 8388608): B = 924970834 (mod 9663676416), clock 30, endpoint 333741917 + 3486784401 z. -/
def route1344 : Chain :=
  ⟨⟨924970834, 9663676416⟩, 30, [], 30⟩

theorem line1344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 924970834 9663676416 :=
  path (face J) hinv route1344 (by decide +kernel)

/-- n = 803029 (mod 8388608): B = 925089490 (mod 9663676416), clock 30, endpoint 37087193 + 387420489 z. -/
def route1345 : Chain :=
  ⟨⟨925089490, 9663676416⟩, 30, [], 30⟩

theorem line1345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 925089490 9663676416 :=
  path (face J) hinv route1345 (by decide +kernel)

/-- n = 803143 (mod 8388608): B = 925220818 (mod 9663676416), clock 30, endpoint 37092458 + 387420489 z. -/
def route1346 : Chain :=
  ⟨⟨925220818, 9663676416⟩, 30, [], 30⟩

theorem line1346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 925220818 9663676416 :=
  path (face J) hinv route1346 (by decide +kernel)

/-- n = 803245 (mod 8388608): B = 925338322 (mod 9663676416), clock 30, endpoint 111291509 + 1162261467 z. -/
def route1347 : Chain :=
  ⟨⟨925338322, 9663676416⟩, 30, [], 30⟩

theorem line1347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 925338322 9663676416 :=
  path (face J) hinv route1347 (by decide +kernel)

/-- n = 803252 (mod 8388608): B = 925346386 (mod 9663676416), clock 30, endpoint 12365831 + 129140163 z. -/
def route1348 : Chain :=
  ⟨⟨925346386, 9663676416⟩, 30, [], 30⟩

theorem line1348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 925346386 9663676416 :=
  path (face J) hinv route1348 (by decide +kernel)

/-- n = 803259 (mod 8388608): B = 925354450 (mod 9663676416), clock 30, endpoint 12365939 + 129140163 z. -/
def route1349 : Chain :=
  ⟨⟨925354450, 9663676416⟩, 30, [], 30⟩

theorem line1349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 925354450 9663676416 :=
  path (face J) hinv route1349 (by decide +kernel)

/-- n = 804055 (mod 8388608): B = 926271442 (mod 9663676416), clock 30, endpoint 37134578 + 387420489 z. -/
def route1350 : Chain :=
  ⟨⟨926271442, 9663676416⟩, 30, [], 30⟩

theorem line1350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 926271442 9663676416 :=
  path (face J) hinv route1350 (by decide +kernel)

/-- n = 804088 (mod 8388608): B = 926309458 (mod 9663676416), clock 30, endpoint 12378701 + 129140163 z. -/
def route1351 : Chain :=
  ⟨⟨926309458, 9663676416⟩, 30, [], 30⟩

theorem line1351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 926309458 9663676416 :=
  path (face J) hinv route1351 (by decide +kernel)

/-- n = 804200 (mod 8388608): B = 926438482 (mod 9663676416), clock 30, endpoint 334271468 + 3486784401 z. -/
def route1352 : Chain :=
  ⟨⟨926438482, 9663676416⟩, 30, [], 30⟩

theorem line1352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 926438482 9663676416 :=
  path (face J) hinv route1352 (by decide +kernel)

/-- n = 804295 (mod 8388608): B = 926547922 (mod 9663676416), clock 30, endpoint 111436985 + 1162261467 z. -/
def route1353 : Chain :=
  ⟨⟨926547922, 9663676416⟩, 30, [], 30⟩

theorem line1353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 926547922 9663676416 :=
  path (face J) hinv route1353 (by decide +kernel)

/-- n = 804511 (mod 8388608): B = 926796754 (mod 9663676416), clock 30, endpoint 37155638 + 387420489 z. -/
def route1354 : Chain :=
  ⟨⟨926796754, 9663676416⟩, 30, [], 30⟩

theorem line1354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 926796754 9663676416 :=
  path (face J) hinv route1354 (by decide +kernel)

/-- n = 804947 (mod 8388608): B = 927299026 (mod 9663676416), clock 30, endpoint 4130642 + 43046721 z. -/
def route1355 : Chain :=
  ⟨⟨927299026, 9663676416⟩, 30, [], 30⟩

theorem line1355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 927299026 9663676416 :=
  path (face J) hinv route1355 (by decide +kernel)

/-- n = 805002 (mod 8388608): B = 927362386 (mod 9663676416), clock 30, endpoint 111534941 + 1162261467 z. -/
def route1356 : Chain :=
  ⟨⟨927362386, 9663676416⟩, 30, [], 30⟩

theorem line1356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 927362386 9663676416 :=
  path (face J) hinv route1356 (by decide +kernel)

/-- n = 805005 (mod 8388608): B = 927365842 (mod 9663676416), clock 30, endpoint 334606079 + 3486784401 z. -/
def route1357 : Chain :=
  ⟨⟨927365842, 9663676416⟩, 30, [], 30⟩

theorem line1357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 927365842 9663676416 :=
  path (face J) hinv route1357 (by decide +kernel)

/-- n = 805093 (mod 8388608): B = 927467218 (mod 9663676416), clock 30, endpoint 111547550 + 1162261467 z. -/
def route1358 : Chain :=
  ⟨⟨927467218, 9663676416⟩, 30, [], 30⟩

theorem line1358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 927467218 9663676416 :=
  path (face J) hinv route1358 (by decide +kernel)

/-- n = 805423 (mod 8388608): B = 927847378 (mod 9663676416), clock 30, endpoint 37197758 + 387420489 z. -/
def route1359 : Chain :=
  ⟨⟨927847378, 9663676416⟩, 30, [], 30⟩

theorem line1359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 927847378 9663676416 :=
  path (face J) hinv route1359 (by decide +kernel)

/-- n = 805834 (mod 8388608): B = 928320850 (mod 9663676416), clock 30, endpoint 37216739 + 387420489 z. -/
def route1360 : Chain :=
  ⟨⟨928320850, 9663676416⟩, 30, [], 30⟩

theorem line1360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 928320850 9663676416 :=
  path (face J) hinv route1360 (by decide +kernel)

/-- n = 807130 (mod 8388608): B = 929813842 (mod 9663676416), clock 30, endpoint 335489339 + 3486784401 z. -/
def route1361 : Chain :=
  ⟨⟨929813842, 9663676416⟩, 30, [], 30⟩

theorem line1361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 929813842 9663676416 :=
  path (face J) hinv route1361 (by decide +kernel)

/-- n = 807235 (mod 8388608): B = 929934802 (mod 9663676416), clock 30, endpoint 12427148 + 129140163 z. -/
def route1362 : Chain :=
  ⟨⟨929934802, 9663676416⟩, 30, [], 30⟩

theorem line1362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 929934802 9663676416 :=
  path (face J) hinv route1362 (by decide +kernel)

/-- n = 807582 (mod 8388608): B = 930334546 (mod 9663676416), clock 30, endpoint 37297469 + 387420489 z. -/
def route1363 : Chain :=
  ⟨⟨930334546, 9663676416⟩, 30, [], 30⟩

theorem line1363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 930334546 9663676416 :=
  path (face J) hinv route1363 (by decide +kernel)

/-- n = 808275 (mod 8388608): B = 931132882 (mod 9663676416), clock 30, endpoint 12443159 + 129140163 z. -/
def route1364 : Chain :=
  ⟨⟨931132882, 9663676416⟩, 30, [], 30⟩

theorem line1364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 931132882 9663676416 :=
  path (face J) hinv route1364 (by decide +kernel)

/-- n = 808305 (mod 8388608): B = 931167442 (mod 9663676416), clock 30, endpoint 111992579 + 1162261467 z. -/
def route1365 : Chain :=
  ⟨⟨931167442, 9663676416⟩, 30, [], 30⟩

theorem line1365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 931167442 9663676416 :=
  path (face J) hinv route1365 (by decide +kernel)

/-- n = 808410 (mod 8388608): B = 931288402 (mod 9663676416), clock 30, endpoint 336021380 + 3486784401 z. -/
def route1366 : Chain :=
  ⟨⟨931288402, 9663676416⟩, 30, [], 30⟩

theorem line1366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 931288402 9663676416 :=
  path (face J) hinv route1366 (by decide +kernel)

/-- n = 808527 (mod 8388608): B = 931423186 (mod 9663676416), clock 30, endpoint 12447038 + 129140163 z. -/
def route1367 : Chain :=
  ⟨⟨931423186, 9663676416⟩, 30, [], 30⟩

theorem line1367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 931423186 9663676416 :=
  path (face J) hinv route1367 (by decide +kernel)

/-- n = 808836 (mod 8388608): B = 931779154 (mod 9663676416), clock 30, endpoint 37355384 + 387420489 z. -/
def route1368 : Chain :=
  ⟨⟨931779154, 9663676416⟩, 30, [], 30⟩

theorem line1368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 931779154 9663676416 :=
  path (face J) hinv route1368 (by decide +kernel)

/-- n = 809187 (mod 8388608): B = 932183506 (mod 9663676416), clock 30, endpoint 12457199 + 129140163 z. -/
def route1369 : Chain :=
  ⟨⟨932183506, 9663676416⟩, 30, [], 30⟩

theorem line1369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 932183506 9663676416 :=
  path (face J) hinv route1369 (by decide +kernel)

/-- n = 809223 (mod 8388608): B = 932224978 (mod 9663676416), clock 30, endpoint 37373258 + 387420489 z. -/
def route1370 : Chain :=
  ⟨⟨932224978, 9663676416⟩, 30, [], 30⟩

theorem line1370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 932224978 9663676416 :=
  path (face J) hinv route1370 (by decide +kernel)

/-- n = 809551 (mod 8388608): B = 932602834 (mod 9663676416), clock 30, endpoint 3028460825 + 31381059609 z. -/
def route1371 : Chain :=
  ⟨⟨932602834, 9663676416⟩, 30, [], 30⟩

theorem line1371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 932602834 9663676416 :=
  path (face J) hinv route1371 (by decide +kernel)

/-- n = 809907 (mod 8388608): B = 933012946 (mod 9663676416), clock 30, endpoint 37404848 + 387420489 z. -/
def route1372 : Chain :=
  ⟨⟨933012946, 9663676416⟩, 30, [], 30⟩

theorem line1372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 933012946 9663676416 :=
  path (face J) hinv route1372 (by decide +kernel)

/-- n = 810921 (mod 8388608): B = 934181074 (mod 9663676416), clock 30, endpoint 12483893 + 129140163 z. -/
def route1373 : Chain :=
  ⟨⟨934181074, 9663676416⟩, 30, [], 30⟩

theorem line1373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 934181074 9663676416 :=
  path (face J) hinv route1373 (by decide +kernel)

/-- n = 811018 (mod 8388608): B = 934292818 (mod 9663676416), clock 30, endpoint 337105415 + 3486784401 z. -/
def route1374 : Chain :=
  ⟨⟨934292818, 9663676416⟩, 30, [], 30⟩

theorem line1374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 934292818 9663676416 :=
  path (face J) hinv route1374 (by decide +kernel)

/-- n = 811211 (mod 8388608): B = 934515154 (mod 9663676416), clock 30, endpoint 112395215 + 1162261467 z. -/
def route1375 : Chain :=
  ⟨⟨934515154, 9663676416⟩, 30, [], 30⟩

theorem line1375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 934515154 9663676416 :=
  path (face J) hinv route1375 (by decide +kernel)

/-- n = 811280 (mod 8388608): B = 934594642 (mod 9663676416), clock 30, endpoint 112404773 + 1162261467 z. -/
def route1376 : Chain :=
  ⟨⟨934594642, 9663676416⟩, 30, [], 30⟩

theorem line1376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 934594642 9663676416 :=
  path (face J) hinv route1376 (by decide +kernel)

/-- n = 811375 (mod 8388608): B = 934704082 (mod 9663676416), clock 30, endpoint 337253807 + 3486784401 z. -/
def route1377 : Chain :=
  ⟨⟨934704082, 9663676416⟩, 30, [], 30⟩

theorem line1377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 934704082 9663676416 :=
  path (face J) hinv route1377 (by decide +kernel)

/-- n = 811572 (mod 8388608): B = 934931026 (mod 9663676416), clock 30, endpoint 37481744 + 387420489 z. -/
def route1378 : Chain :=
  ⟨⟨934931026, 9663676416⟩, 30, [], 30⟩

theorem line1378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 934931026 9663676416 :=
  path (face J) hinv route1378 (by decide +kernel)

/-- n = 812486 (mod 8388608): B = 935983954 (mod 9663676416), clock 30, endpoint 12507986 + 129140163 z. -/
def route1379 : Chain :=
  ⟨⟨935983954, 9663676416⟩, 30, [], 30⟩

theorem line1379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 935983954 9663676416 :=
  path (face J) hinv route1379 (by decide +kernel)

/-- n = 812613 (mod 8388608): B = 936130258 (mod 9663676416), clock 30, endpoint 4169981 + 43046721 z. -/
def route1380 : Chain :=
  ⟨⟨936130258, 9663676416⟩, 30, [], 30⟩

theorem line1380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 936130258 9663676416 :=
  path (face J) hinv route1380 (by decide +kernel)

/-- n = 812910 (mod 8388608): B = 936472402 (mod 9663676416), clock 30, endpoint 37543538 + 387420489 z. -/
def route1381 : Chain :=
  ⟨⟨936472402, 9663676416⟩, 30, [], 30⟩

theorem line1381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 936472402 9663676416 :=
  path (face J) hinv route1381 (by decide +kernel)

/-- n = 813263 (mod 8388608): B = 936879058 (mod 9663676416), clock 30, endpoint 112679525 + 1162261467 z. -/
def route1382 : Chain :=
  ⟨⟨936879058, 9663676416⟩, 30, [], 30⟩

theorem line1382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 936879058 9663676416 :=
  path (face J) hinv route1382 (by decide +kernel)

/-- n = 813350 (mod 8388608): B = 936979282 (mod 9663676416), clock 30, endpoint 112691576 + 1162261467 z. -/
def route1383 : Chain :=
  ⟨⟨936979282, 9663676416⟩, 30, [], 30⟩

theorem line1383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 936979282 9663676416 :=
  path (face J) hinv route1383 (by decide +kernel)

/-- n = 813510 (mod 8388608): B = 937163602 (mod 9663676416), clock 30, endpoint 37571249 + 387420489 z. -/
def route1384 : Chain :=
  ⟨⟨937163602, 9663676416⟩, 30, [], 30⟩

theorem line1384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 937163602 9663676416 :=
  path (face J) hinv route1384 (by decide +kernel)

/-- n = 813822 (mod 8388608): B = 937523026 (mod 9663676416), clock 30, endpoint 37585658 + 387420489 z. -/
def route1385 : Chain :=
  ⟨⟨937523026, 9663676416⟩, 30, [], 30⟩

theorem line1385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 937523026 9663676416 :=
  path (face J) hinv route1385 (by decide +kernel)

/-- n = 814858 (mod 8388608): B = 938716498 (mod 9663676416), clock 30, endpoint 4181501 + 43046721 z. -/
def route1386 : Chain :=
  ⟨⟨938716498, 9663676416⟩, 30, [], 30⟩

theorem line1386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 938716498 9663676416 :=
  path (face J) hinv route1386 (by decide +kernel)

/-- n = 815422 (mod 8388608): B = 939366226 (mod 9663676416), clock 30, endpoint 112978658 + 1162261467 z. -/
def route1387 : Chain :=
  ⟨⟨939366226, 9663676416⟩, 30, [], 30⟩

theorem line1387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 939366226 9663676416 :=
  path (face J) hinv route1387 (by decide +kernel)

/-- n = 815664 (mod 8388608): B = 939645010 (mod 9663676416), clock 30, endpoint 12556910 + 129140163 z. -/
def route1388 : Chain :=
  ⟨⟨939645010, 9663676416⟩, 30, [], 30⟩

theorem line1388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 939645010 9663676416 :=
  path (face J) hinv route1388 (by decide +kernel)

/-- n = 815762 (mod 8388608): B = 939757906 (mod 9663676416), clock 30, endpoint 113025764 + 1162261467 z. -/
def route1389 : Chain :=
  ⟨⟨939757906, 9663676416⟩, 30, [], 30⟩

theorem line1389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 939757906 9663676416 :=
  path (face J) hinv route1389 (by decide +kernel)

/-- n = 815928 (mod 8388608): B = 939949138 (mod 9663676416), clock 30, endpoint 3052316621 + 31381059609 z. -/
def route1390 : Chain :=
  ⟨⟨939949138, 9663676416⟩, 30, [], 30⟩

theorem line1390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 939949138 9663676416 :=
  path (face J) hinv route1390 (by decide +kernel)

/-- n = 816294 (mod 8388608): B = 940370770 (mod 9663676416), clock 30, endpoint 113099474 + 1162261467 z. -/
def route1391 : Chain :=
  ⟨⟨940370770, 9663676416⟩, 30, [], 30⟩

theorem line1391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 940370770 9663676416 :=
  path (face J) hinv route1391 (by decide +kernel)

/-- n = 816443 (mod 8388608): B = 940542418 (mod 9663676416), clock 30, endpoint 37706708 + 387420489 z. -/
def route1392 : Chain :=
  ⟨⟨940542418, 9663676416⟩, 30, [], 30⟩

theorem line1392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 940542418 9663676416 :=
  path (face J) hinv route1392 (by decide +kernel)

/-- n = 816507 (mod 8388608): B = 940616146 (mod 9663676416), clock 30, endpoint 12569888 + 129140163 z. -/
def route1393 : Chain :=
  ⟨⟨940616146, 9663676416⟩, 30, [], 30⟩

theorem line1393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 940616146 9663676416 :=
  path (face J) hinv route1393 (by decide +kernel)

/-- n = 816542 (mod 8388608): B = 940656466 (mod 9663676416), clock 30, endpoint 339401504 + 3486784401 z. -/
def route1394 : Chain :=
  ⟨⟨940656466, 9663676416⟩, 30, [], 30⟩

theorem line1394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 940656466 9663676416 :=
  path (face J) hinv route1394 (by decide +kernel)

/-- n = 816968 (mod 8388608): B = 941147218 (mod 9663676416), clock 30, endpoint 113192858 + 1162261467 z. -/
def route1395 : Chain :=
  ⟨⟨941147218, 9663676416⟩, 30, [], 30⟩

theorem line1395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 941147218 9663676416 :=
  path (face J) hinv route1395 (by decide +kernel)

/-- n = 817134 (mod 8388608): B = 941338450 (mod 9663676416), clock 30, endpoint 339647573 + 3486784401 z. -/
def route1396 : Chain :=
  ⟨⟨941338450, 9663676416⟩, 30, [], 30⟩

theorem line1396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 941338450 9663676416 :=
  path (face J) hinv route1396 (by decide +kernel)

/-- n = 817144 (mod 8388608): B = 941349970 (mod 9663676416), clock 30, endpoint 339651731 + 3486784401 z. -/
def route1397 : Chain :=
  ⟨⟨941349970, 9663676416⟩, 30, [], 30⟩

theorem line1397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 941349970 9663676416 :=
  path (face J) hinv route1397 (by decide +kernel)

/-- n = 817837 (mod 8388608): B = 942148306 (mod 9663676416), clock 30, endpoint 12590363 + 129140163 z. -/
def route1398 : Chain :=
  ⟨⟨942148306, 9663676416⟩, 30, [], 30⟩

theorem line1398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 942148306 9663676416 :=
  path (face J) hinv route1398 (by decide +kernel)

/-- n = 817934 (mod 8388608): B = 942260050 (mod 9663676416), clock 30, endpoint 37775567 + 387420489 z. -/
def route1399 : Chain :=
  ⟨⟨942260050, 9663676416⟩, 30, [], 30⟩

theorem line1399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 942260050 9663676416 :=
  path (face J) hinv route1399 (by decide +kernel)

/-- n = 818289 (mod 8388608): B = 942669010 (mod 9663676416), clock 30, endpoint 340127657 + 3486784401 z. -/
def route1400 : Chain :=
  ⟨⟨942669010, 9663676416⟩, 30, [], 30⟩

theorem line1400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 942669010 9663676416 :=
  path (face J) hinv route1400 (by decide +kernel)

/-- n = 819027 (mod 8388608): B = 943519186 (mod 9663676416), clock 30, endpoint 37826048 + 387420489 z. -/
def route1401 : Chain :=
  ⟨⟨943519186, 9663676416⟩, 30, [], 30⟩

theorem line1401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 943519186 9663676416 :=
  path (face J) hinv route1401 (by decide +kernel)

/-- n = 819167 (mod 8388608): B = 943680466 (mod 9663676416), clock 30, endpoint 113497535 + 1162261467 z. -/
def route1402 : Chain :=
  ⟨⟨943680466, 9663676416⟩, 30, [], 30⟩

theorem line1402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 943680466 9663676416 :=
  path (face J) hinv route1402 (by decide +kernel)

/-- n = 819265 (mod 8388608): B = 943793362 (mod 9663676416), clock 30, endpoint 113511113 + 1162261467 z. -/
def route1403 : Chain :=
  ⟨⟨943793362, 9663676416⟩, 30, [], 30⟩

theorem line1403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 943793362 9663676416 :=
  path (face J) hinv route1403 (by decide +kernel)

/-- n = 819667 (mod 8388608): B = 944256466 (mod 9663676416), clock 30, endpoint 37855604 + 387420489 z. -/
def route1404 : Chain :=
  ⟨⟨944256466, 9663676416⟩, 30, [], 30⟩

theorem line1404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 944256466 9663676416 :=
  path (face J) hinv route1404 (by decide +kernel)

/-- n = 819770 (mod 8388608): B = 944375122 (mod 9663676416), clock 30, endpoint 113581082 + 1162261467 z. -/
def route1405 : Chain :=
  ⟨⟨944375122, 9663676416⟩, 30, [], 30⟩

theorem line1405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 944375122 9663676416 :=
  path (face J) hinv route1405 (by decide +kernel)

/-- n = 819806 (mod 8388608): B = 944416594 (mod 9663676416), clock 30, endpoint 340758209 + 3486784401 z. -/
def route1406 : Chain :=
  ⟨⟨944416594, 9663676416⟩, 30, [], 30⟩

theorem line1406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 944416594 9663676416 :=
  path (face J) hinv route1406 (by decide +kernel)

/-- n = 819971 (mod 8388608): B = 944606674 (mod 9663676416), clock 30, endpoint 37869644 + 387420489 z. -/
def route1407 : Chain :=
  ⟨⟨944606674, 9663676416⟩, 30, [], 30⟩

theorem line1407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 944606674 9663676416 :=
  path (face J) hinv route1407 (by decide +kernel)

/-- n = 820032 (mod 8388608): B = 944676946 (mod 9663676416), clock 30, endpoint 340852151 + 3486784401 z. -/
def route1408 : Chain :=
  ⟨⟨944676946, 9663676416⟩, 30, [], 30⟩

theorem line1408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 944676946 9663676416 :=
  path (face J) hinv route1408 (by decide +kernel)

/-- n = 820139 (mod 8388608): B = 944800210 (mod 9663676416), clock 30, endpoint 113632208 + 1162261467 z. -/
def route1409 : Chain :=
  ⟨⟨944800210, 9663676416⟩, 30, [], 30⟩

theorem line1409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 944800210 9663676416 :=
  path (face J) hinv route1409 (by decide +kernel)

/-- n = 820229 (mod 8388608): B = 944903890 (mod 9663676416), clock 30, endpoint 37881560 + 387420489 z. -/
def route1410 : Chain :=
  ⟨⟨944903890, 9663676416⟩, 30, [], 30⟩

theorem line1410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 944903890 9663676416 :=
  path (face J) hinv route1410 (by decide +kernel)

/-- n = 820378 (mod 8388608): B = 945075538 (mod 9663676416), clock 30, endpoint 113665322 + 1162261467 z. -/
def route1411 : Chain :=
  ⟨⟨945075538, 9663676416⟩, 30, [], 30⟩

theorem line1411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 945075538 9663676416 :=
  path (face J) hinv route1411 (by decide +kernel)

/-- n = 820465 (mod 8388608): B = 945175762 (mod 9663676416), clock 30, endpoint 37892459 + 387420489 z. -/
def route1412 : Chain :=
  ⟨⟨945175762, 9663676416⟩, 30, [], 30⟩

theorem line1412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 945175762 9663676416 :=
  path (face J) hinv route1412 (by decide +kernel)

/-- n = 820834 (mod 8388608): B = 945600850 (mod 9663676416), clock 30, endpoint 113728502 + 1162261467 z. -/
def route1413 : Chain :=
  ⟨⟨945600850, 9663676416⟩, 30, [], 30⟩

theorem line1413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 945600850 9663676416 :=
  path (face J) hinv route1413 (by decide +kernel)

/-- n = 821294 (mod 8388608): B = 946130770 (mod 9663676416), clock 30, endpoint 341376707 + 3486784401 z. -/
def route1414 : Chain :=
  ⟨⟨946130770, 9663676416⟩, 30, [], 30⟩

theorem line1414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 946130770 9663676416 :=
  path (face J) hinv route1414 (by decide +kernel)

/-- n = 821371 (mod 8388608): B = 946219474 (mod 9663676416), clock 30, endpoint 12644768 + 129140163 z. -/
def route1415 : Chain :=
  ⟨⟨946219474, 9663676416⟩, 30, [], 30⟩

theorem line1415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 946219474 9663676416 :=
  path (face J) hinv route1415 (by decide +kernel)

/-- n = 821381 (mod 8388608): B = 946230994 (mod 9663676416), clock 30, endpoint 113804291 + 1162261467 z. -/
def route1416 : Chain :=
  ⟨⟨946230994, 9663676416⟩, 30, [], 30⟩

theorem line1416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 946230994 9663676416 :=
  path (face J) hinv route1416 (by decide +kernel)

/-- n = 821523 (mod 8388608): B = 946394578 (mod 9663676416), clock 30, endpoint 1405235 + 14348907 z. -/
def route1417 : Chain :=
  ⟨⟨946394578, 9663676416⟩, 30, [], 30⟩

theorem line1417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 946394578 9663676416 :=
  path (face J) hinv route1417 (by decide +kernel)

/-- n = 821598 (mod 8388608): B = 946480978 (mod 9663676416), clock 30, endpoint 341503067 + 3486784401 z. -/
def route1418 : Chain :=
  ⟨⟨946480978, 9663676416⟩, 30, [], 30⟩

theorem line1418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 946480978 9663676416 :=
  path (face J) hinv route1418 (by decide +kernel)

/-- n = 821630 (mod 8388608): B = 946517842 (mod 9663676416), clock 30, endpoint 12648755 + 129140163 z. -/
def route1419 : Chain :=
  ⟨⟨946517842, 9663676416⟩, 30, [], 30⟩

theorem line1419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 946517842 9663676416 :=
  path (face J) hinv route1419 (by decide +kernel)

/-- n = 821718 (mod 8388608): B = 946619218 (mod 9663676416), clock 30, endpoint 341552945 + 3486784401 z. -/
def route1420 : Chain :=
  ⟨⟨946619218, 9663676416⟩, 30, [], 30⟩

theorem line1420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 946619218 9663676416 :=
  path (face J) hinv route1420 (by decide +kernel)

/-- n = 821719 (mod 8388608): B = 946620370 (mod 9663676416), clock 30, endpoint 37950374 + 387420489 z. -/
def route1421 : Chain :=
  ⟨⟨946620370, 9663676416⟩, 30, [], 30⟩

theorem line1421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 946620370 9663676416 :=
  path (face J) hinv route1421 (by decide +kernel)

/-- n = 821726 (mod 8388608): B = 946628434 (mod 9663676416), clock 30, endpoint 4216745 + 43046721 z. -/
def route1422 : Chain :=
  ⟨⟨946628434, 9663676416⟩, 30, [], 30⟩

theorem line1422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 946628434 9663676416 :=
  path (face J) hinv route1422 (by decide +kernel)

/-- n = 822023 (mod 8388608): B = 946970578 (mod 9663676416), clock 30, endpoint 37964414 + 387420489 z. -/
def route1423 : Chain :=
  ⟨⟨946970578, 9663676416⟩, 30, [], 30⟩

theorem line1423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 946970578 9663676416 :=
  path (face J) hinv route1423 (by decide +kernel)

/-- n = 822086 (mod 8388608): B = 947043154 (mod 9663676416), clock 30, endpoint 12655775 + 129140163 z. -/
def route1424 : Chain :=
  ⟨⟨947043154, 9663676416⟩, 30, [], 30⟩

theorem line1424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 947043154 9663676416 :=
  path (face J) hinv route1424 (by decide +kernel)

/-- n = 823067 (mod 8388608): B = 948173266 (mod 9663676416), clock 30, endpoint 12670877 + 129140163 z. -/
def route1425 : Chain :=
  ⟨⟨948173266, 9663676416⟩, 30, [], 30⟩

theorem line1425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 948173266 9663676416 :=
  path (face J) hinv route1425 (by decide +kernel)

/-- n = 823509 (mod 8388608): B = 948682450 (mod 9663676416), clock 30, endpoint 114099131 + 1162261467 z. -/
def route1426 : Chain :=
  ⟨⟨948682450, 9663676416⟩, 30, [], 30⟩

theorem line1426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 948682450 9663676416 :=
  path (face J) hinv route1426 (by decide +kernel)

/-- n = 823765 (mod 8388608): B = 948977362 (mod 9663676416), clock 30, endpoint 12681623 + 129140163 z. -/
def route1427 : Chain :=
  ⟨⟨948977362, 9663676416⟩, 30, [], 30⟩

theorem line1427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 948977362 9663676416 :=
  path (face J) hinv route1427 (by decide +kernel)

/-- n = 824245 (mod 8388608): B = 949530322 (mod 9663676416), clock 30, endpoint 12689012 + 129140163 z. -/
def route1428 : Chain :=
  ⟨⟨949530322, 9663676416⟩, 30, [], 30⟩

theorem line1428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 949530322 9663676416 :=
  path (face J) hinv route1428 (by decide +kernel)

/-- n = 824335 (mod 8388608): B = 949634002 (mod 9663676416), clock 30, endpoint 12690398 + 129140163 z. -/
def route1429 : Chain :=
  ⟨⟨949634002, 9663676416⟩, 30, [], 30⟩

theorem line1429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 949634002 9663676416 :=
  path (face J) hinv route1429 (by decide +kernel)

/-- n = 824343 (mod 8388608): B = 949643218 (mod 9663676416), clock 30, endpoint 114214682 + 1162261467 z. -/
def route1430 : Chain :=
  ⟨⟨949643218, 9663676416⟩, 30, [], 30⟩

theorem line1430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 949643218 9663676416 :=
  path (face J) hinv route1430 (by decide +kernel)

/-- n = 825193 (mod 8388608): B = 950622418 (mod 9663676416), clock 30, endpoint 342997355 + 3486784401 z. -/
def route1431 : Chain :=
  ⟨⟨950622418, 9663676416⟩, 30, [], 30⟩

theorem line1431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 950622418 9663676416 :=
  path (face J) hinv route1431 (by decide +kernel)

/-- n = 825209 (mod 8388608): B = 950640850 (mod 9663676416), clock 30, endpoint 4234619 + 43046721 z. -/
def route1432 : Chain :=
  ⟨⟨950640850, 9663676416⟩, 30, [], 30⟩

theorem line1432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 950640850 9663676416 :=
  path (face J) hinv route1432 (by decide +kernel)

/-- n = 825283 (mod 8388608): B = 950726098 (mod 9663676416), clock 30, endpoint 38114975 + 387420489 z. -/
def route1433 : Chain :=
  ⟨⟨950726098, 9663676416⟩, 30, [], 30⟩

theorem line1433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 950726098 9663676416 :=
  path (face J) hinv route1433 (by decide +kernel)

/-- n = 825459 (mod 8388608): B = 950928850 (mod 9663676416), clock 30, endpoint 343107920 + 3486784401 z. -/
def route1434 : Chain :=
  ⟨⟨950928850, 9663676416⟩, 30, [], 30⟩

theorem line1434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 950928850 9663676416 :=
  path (face J) hinv route1434 (by decide +kernel)

/-- n = 825499 (mod 8388608): B = 950974930 (mod 9663676416), clock 30, endpoint 12708317 + 129140163 z. -/
def route1435 : Chain :=
  ⟨⟨950974930, 9663676416⟩, 30, [], 30⟩

theorem line1435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 950974930 9663676416 :=
  path (face J) hinv route1435 (by decide +kernel)

/-- n = 825730 (mod 8388608): B = 951241042 (mod 9663676416), clock 30, endpoint 343220561 + 3486784401 z. -/
def route1436 : Chain :=
  ⟨⟨951241042, 9663676416⟩, 30, [], 30⟩

theorem line1436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 951241042 9663676416 :=
  path (face J) hinv route1436 (by decide +kernel)

/-- n = 825791 (mod 8388608): B = 951311314 (mod 9663676416), clock 30, endpoint 343245917 + 3486784401 z. -/
def route1437 : Chain :=
  ⟨⟨951311314, 9663676416⟩, 30, [], 30⟩

theorem line1437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 951311314 9663676416 :=
  path (face J) hinv route1437 (by decide +kernel)

/-- n = 825806 (mod 8388608): B = 951328594 (mod 9663676416), clock 30, endpoint 343252151 + 3486784401 z. -/
def route1438 : Chain :=
  ⟨⟨951328594, 9663676416⟩, 30, [], 30⟩

theorem line1438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 951328594 9663676416 :=
  path (face J) hinv route1438 (by decide +kernel)

/-- n = 826639 (mod 8388608): B = 952288210 (mod 9663676416), clock 30, endpoint 12725867 + 129140163 z. -/
def route1439 : Chain :=
  ⟨⟨952288210, 9663676416⟩, 30, [], 30⟩

theorem line1439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 952288210 9663676416 :=
  path (face J) hinv route1439 (by decide +kernel)

/-- n = 826880 (mod 8388608): B = 952565842 (mod 9663676416), clock 30, endpoint 38188730 + 387420489 z. -/
def route1440 : Chain :=
  ⟨⟨952565842, 9663676416⟩, 30, [], 30⟩

theorem line1440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 952565842 9663676416 :=
  path (face J) hinv route1440 (by decide +kernel)

/-- n = 826994 (mod 8388608): B = 952697170 (mod 9663676416), clock 30, endpoint 38193995 + 387420489 z. -/
def route1441 : Chain :=
  ⟨⟨952697170, 9663676416⟩, 30, [], 30⟩

theorem line1441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 952697170 9663676416 :=
  path (face J) hinv route1441 (by decide +kernel)

/-- n = 827176 (mod 8388608): B = 952906834 (mod 9663676416), clock 30, endpoint 38202401 + 387420489 z. -/
def route1442 : Chain :=
  ⟨⟨952906834, 9663676416⟩, 30, [], 30⟩

theorem line1442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 952906834 9663676416 :=
  path (face J) hinv route1442 (by decide +kernel)

/-- n = 827413 (mod 8388608): B = 953179858 (mod 9663676416), clock 30, endpoint 12737783 + 129140163 z. -/
def route1443 : Chain :=
  ⟨⟨953179858, 9663676416⟩, 30, [], 30⟩

theorem line1443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 953179858 9663676416 :=
  path (face J) hinv route1443 (by decide +kernel)

/-- n = 827416 (mod 8388608): B = 953183314 (mod 9663676416), clock 30, endpoint 114640454 + 1162261467 z. -/
def route1444 : Chain :=
  ⟨⟨953183314, 9663676416⟩, 30, [], 30⟩

theorem line1444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 953183314 9663676416 :=
  path (face J) hinv route1444 (by decide +kernel)

/-- n = 827727 (mod 8388608): B = 953541586 (mod 9663676416), clock 30, endpoint 114683546 + 1162261467 z. -/
def route1445 : Chain :=
  ⟨⟨953541586, 9663676416⟩, 30, [], 30⟩

theorem line1445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 953541586 9663676416 :=
  path (face J) hinv route1445 (by decide +kernel)

/-- n = 827830 (mod 8388608): B = 953660242 (mod 9663676416), clock 30, endpoint 38232605 + 387420489 z. -/
def route1446 : Chain :=
  ⟨⟨953660242, 9663676416⟩, 30, [], 30⟩

theorem line1446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 953660242 9663676416 :=
  path (face J) hinv route1446 (by decide +kernel)

/-- n = 828210 (mod 8388608): B = 954098002 (mod 9663676416), clock 30, endpoint 38250155 + 387420489 z. -/
def route1447 : Chain :=
  ⟨⟨954098002, 9663676416⟩, 30, [], 30⟩

theorem line1447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 954098002 9663676416 :=
  path (face J) hinv route1447 (by decide +kernel)

/-- n = 828658 (mod 8388608): B = 954614098 (mod 9663676416), clock 30, endpoint 38270846 + 387420489 z. -/
def route1448 : Chain :=
  ⟨⟨954614098, 9663676416⟩, 30, [], 30⟩

theorem line1448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 954614098 9663676416 :=
  path (face J) hinv route1448 (by decide +kernel)

/-- n = 828670 (mod 8388608): B = 954627922 (mod 9663676416), clock 30, endpoint 114814199 + 1162261467 z. -/
def route1449 : Chain :=
  ⟨⟨954627922, 9663676416⟩, 30, [], 30⟩

theorem line1449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 954627922 9663676416 :=
  path (face J) hinv route1449 (by decide +kernel)

/-- n = 828691 (mod 8388608): B = 954652114 (mod 9663676416), clock 30, endpoint 12757457 + 129140163 z. -/
def route1450 : Chain :=
  ⟨⟨954652114, 9663676416⟩, 30, [], 30⟩

theorem line1450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 954652114 9663676416 :=
  path (face J) hinv route1450 (by decide +kernel)

/-- n = 829033 (mod 8388608): B = 955046098 (mod 9663676416), clock 30, endpoint 12762722 + 129140163 z. -/
def route1451 : Chain :=
  ⟨⟨955046098, 9663676416⟩, 30, [], 30⟩

theorem line1451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 955046098 9663676416 :=
  path (face J) hinv route1451 (by decide +kernel)

/-- n = 829240 (mod 8388608): B = 955284562 (mod 9663676416), clock 30, endpoint 114893174 + 1162261467 z. -/
def route1452 : Chain :=
  ⟨⟨955284562, 9663676416⟩, 30, [], 30⟩

theorem line1452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 955284562 9663676416 :=
  path (face J) hinv route1452 (by decide +kernel)

/-- n = 829426 (mod 8388608): B = 955498834 (mod 9663676416), clock 30, endpoint 38306315 + 387420489 z. -/
def route1453 : Chain :=
  ⟨⟨955498834, 9663676416⟩, 30, [], 30⟩

theorem line1453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 955498834 9663676416 :=
  path (face J) hinv route1453 (by decide +kernel)

/-- n = 829719 (mod 8388608): B = 955836370 (mod 9663676416), clock 30, endpoint 114959540 + 1162261467 z. -/
def route1454 : Chain :=
  ⟨⟨955836370, 9663676416⟩, 30, [], 30⟩

theorem line1454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 955836370 9663676416 :=
  path (face J) hinv route1454 (by decide +kernel)

/-- n = 829799 (mod 8388608): B = 955928530 (mod 9663676416), clock 30, endpoint 344911871 + 3486784401 z. -/
def route1455 : Chain :=
  ⟨⟨955928530, 9663676416⟩, 30, [], 30⟩

theorem line1455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 955928530 9663676416 :=
  path (face J) hinv route1455 (by decide +kernel)

/-- n = 829875 (mod 8388608): B = 956016082 (mod 9663676416), clock 30, endpoint 344943461 + 3486784401 z. -/
def route1456 : Chain :=
  ⟨⟨956016082, 9663676416⟩, 30, [], 30⟩

theorem line1456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 956016082 9663676416 :=
  path (face J) hinv route1456 (by decide +kernel)

/-- n = 829886 (mod 8388608): B = 956028754 (mod 9663676416), clock 30, endpoint 114982679 + 1162261467 z. -/
def route1457 : Chain :=
  ⟨⟨956028754, 9663676416⟩, 30, [], 30⟩

theorem line1457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 956028754 9663676416 :=
  path (face J) hinv route1457 (by decide +kernel)

/-- n = 830099 (mod 8388608): B = 956274130 (mod 9663676416), clock 30, endpoint 115012190 + 1162261467 z. -/
def route1458 : Chain :=
  ⟨⟨956274130, 9663676416⟩, 30, [], 30⟩

theorem line1458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 956274130 9663676416 :=
  path (face J) hinv route1458 (by decide +kernel)

/-- n = 830323 (mod 8388608): B = 956532178 (mod 9663676416), clock 30, endpoint 38347742 + 387420489 z. -/
def route1459 : Chain :=
  ⟨⟨956532178, 9663676416⟩, 30, [], 30⟩

theorem line1459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 956532178 9663676416 :=
  path (face J) hinv route1459 (by decide +kernel)

/-- n = 830403 (mod 8388608): B = 956624338 (mod 9663676416), clock 30, endpoint 115054310 + 1162261467 z. -/
def route1460 : Chain :=
  ⟨⟨956624338, 9663676416⟩, 30, [], 30⟩

theorem line1460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 956624338 9663676416 :=
  path (face J) hinv route1460 (by decide +kernel)

/-- n = 830811 (mod 8388608): B = 957094354 (mod 9663676416), clock 30, endpoint 4263365 + 43046721 z. -/
def route1461 : Chain :=
  ⟨⟨957094354, 9663676416⟩, 30, [], 30⟩

theorem line1461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 957094354 9663676416 :=
  path (face J) hinv route1461 (by decide +kernel)

/-- n = 830847 (mod 8388608): B = 957135826 (mod 9663676416), clock 30, endpoint 12790649 + 129140163 z. -/
def route1462 : Chain :=
  ⟨⟨957135826, 9663676416⟩, 30, [], 30⟩

theorem line1462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 957135826 9663676416 :=
  path (face J) hinv route1462 (by decide +kernel)

/-- n = 830931 (mod 8388608): B = 957232594 (mod 9663676416), clock 30, endpoint 38375822 + 387420489 z. -/
def route1463 : Chain :=
  ⟨⟨957232594, 9663676416⟩, 30, [], 30⟩

theorem line1463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 957232594 9663676416 :=
  path (face J) hinv route1463 (by decide +kernel)

/-- n = 831078 (mod 8388608): B = 957401938 (mod 9663676416), clock 30, endpoint 12794204 + 129140163 z. -/
def route1464 : Chain :=
  ⟨⟨957401938, 9663676416⟩, 30, [], 30⟩

theorem line1464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 957401938 9663676416 :=
  path (face J) hinv route1464 (by decide +kernel)

/-- n = 831746 (mod 8388608): B = 958171474 (mod 9663676416), clock 30, endpoint 115240385 + 1162261467 z. -/
def route1465 : Chain :=
  ⟨⟨958171474, 9663676416⟩, 30, [], 30⟩

theorem line1465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 958171474 9663676416 :=
  path (face J) hinv route1465 (by decide +kernel)

/-- n = 832468 (mod 8388608): B = 959003218 (mod 9663676416), clock 30, endpoint 115340420 + 1162261467 z. -/
def route1466 : Chain :=
  ⟨⟨959003218, 9663676416⟩, 30, [], 30⟩

theorem line1466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 959003218 9663676416 :=
  path (face J) hinv route1466 (by decide +kernel)

/-- n = 832560 (mod 8388608): B = 959109202 (mod 9663676416), clock 30, endpoint 12817019 + 129140163 z. -/
def route1467 : Chain :=
  ⟨⟨959109202, 9663676416⟩, 30, [], 30⟩

theorem line1467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 959109202 9663676416 :=
  path (face J) hinv route1467 (by decide +kernel)

/-- n = 832824 (mod 8388608): B = 959413330 (mod 9663676416), clock 30, endpoint 346169234 + 3486784401 z. -/
def route1468 : Chain :=
  ⟨⟨959413330, 9663676416⟩, 30, [], 30⟩

theorem line1468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 959413330 9663676416 :=
  path (face J) hinv route1468 (by decide +kernel)

/-- n = 833275 (mod 8388608): B = 959932882 (mod 9663676416), clock 30, endpoint 4276010 + 43046721 z. -/
def route1469 : Chain :=
  ⟨⟨959932882, 9663676416⟩, 30, [], 30⟩

theorem line1469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 959932882 9663676416 :=
  path (face J) hinv route1469 (by decide +kernel)

/-- n = 833733 (mod 8388608): B = 960460498 (mod 9663676416), clock 30, endpoint 38505233 + 387420489 z. -/
def route1470 : Chain :=
  ⟨⟨960460498, 9663676416⟩, 30, [], 30⟩

theorem line1470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 960460498 9663676416 :=
  path (face J) hinv route1470 (by decide +kernel)

/-- n = 833998 (mod 8388608): B = 960765778 (mod 9663676416), clock 30, endpoint 346657214 + 3486784401 z. -/
def route1471 : Chain :=
  ⟨⟨960765778, 9663676416⟩, 30, [], 30⟩

theorem line1471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 960765778 9663676416 :=
  path (face J) hinv route1471 (by decide +kernel)

/-- n = 834538 (mod 8388608): B = 961387858 (mod 9663676416), clock 30, endpoint 115627223 + 1162261467 z. -/
def route1472 : Chain :=
  ⟨⟨961387858, 9663676416⟩, 30, [], 30⟩

theorem line1472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 961387858 9663676416 :=
  path (face J) hinv route1472 (by decide +kernel)

/-- n = 834559 (mod 8388608): B = 961412050 (mod 9663676416), clock 30, endpoint 4282598 + 43046721 z. -/
def route1473 : Chain :=
  ⟨⟨961412050, 9663676416⟩, 30, [], 30⟩

theorem line1473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 961412050 9663676416 :=
  path (face J) hinv route1473 (by decide +kernel)

/-- n = 834693 (mod 8388608): B = 961566418 (mod 9663676416), clock 30, endpoint 38549567 + 387420489 z. -/
def route1474 : Chain :=
  ⟨⟨961566418, 9663676416⟩, 30, [], 30⟩

theorem line1474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 961566418 9663676416 :=
  path (face J) hinv route1474 (by decide +kernel)

/-- n = 834915 (mod 8388608): B = 961822162 (mod 9663676416), clock 30, endpoint 4284425 + 43046721 z. -/
def route1475 : Chain :=
  ⟨⟨961822162, 9663676416⟩, 30, [], 30⟩

theorem line1475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 961822162 9663676416 :=
  path (face J) hinv route1475 (by decide +kernel)

/-- n = 835351 (mod 8388608): B = 962324434 (mod 9663676416), clock 30, endpoint 1041658805 + 10460353203 z. -/
def route1476 : Chain :=
  ⟨⟨962324434, 9663676416⟩, 30, [], 30⟩

theorem line1476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 962324434 9663676416 :=
  path (face J) hinv route1476 (by decide +kernel)

/-- n = 835377 (mod 8388608): B = 962354386 (mod 9663676416), clock 30, endpoint 38581157 + 387420489 z. -/
def route1477 : Chain :=
  ⟨⟨962354386, 9663676416⟩, 30, [], 30⟩

theorem line1477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 962354386 9663676416 :=
  path (face J) hinv route1477 (by decide +kernel)

/-- n = 835415 (mod 8388608): B = 962398162 (mod 9663676416), clock 30, endpoint 38582912 + 387420489 z. -/
def route1478 : Chain :=
  ⟨⟨962398162, 9663676416⟩, 30, [], 30⟩

theorem line1478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 962398162 9663676416 :=
  path (face J) hinv route1478 (by decide +kernel)

/-- n = 836175 (mod 8388608): B = 963273682 (mod 9663676416), clock 30, endpoint 38618012 + 387420489 z. -/
def route1479 : Chain :=
  ⟨⟨963273682, 9663676416⟩, 30, [], 30⟩

theorem line1479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 963273682 9663676416 :=
  path (face J) hinv route1479 (by decide +kernel)

/-- n = 836248 (mod 8388608): B = 963357778 (mod 9663676416), clock 30, endpoint 115864148 + 1162261467 z. -/
def route1480 : Chain :=
  ⟨⟨963357778, 9663676416⟩, 30, [], 30⟩

theorem line1480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 963357778 9663676416 :=
  path (face J) hinv route1480 (by decide +kernel)

/-- n = 836550 (mod 8388608): B = 963705682 (mod 9663676416), clock 30, endpoint 12878444 + 129140163 z. -/
def route1481 : Chain :=
  ⟨⟨963705682, 9663676416⟩, 30, [], 30⟩

theorem line1481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 963705682 9663676416 :=
  path (face J) hinv route1481 (by decide +kernel)

/-- n = 836867 (mod 8388608): B = 964070866 (mod 9663676416), clock 30, endpoint 38649971 + 387420489 z. -/
def route1482 : Chain :=
  ⟨⟨964070866, 9663676416⟩, 30, [], 30⟩

theorem line1482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 964070866 9663676416 :=
  path (face J) hinv route1482 (by decide +kernel)

/-- n = 836974 (mod 8388608): B = 964194130 (mod 9663676416), clock 30, endpoint 347894210 + 3486784401 z. -/
def route1483 : Chain :=
  ⟨⟨964194130, 9663676416⟩, 30, [], 30⟩

theorem line1483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 964194130 9663676416 :=
  path (face J) hinv route1483 (by decide +kernel)

/-- n = 837046 (mod 8388608): B = 964277074 (mod 9663676416), clock 30, endpoint 115974713 + 1162261467 z. -/
def route1484 : Chain :=
  ⟨⟨964277074, 9663676416⟩, 30, [], 30⟩

theorem line1484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 964277074 9663676416 :=
  path (face J) hinv route1484 (by decide +kernel)

/-- n = 837122 (mod 8388608): B = 964364626 (mod 9663676416), clock 30, endpoint 115985243 + 1162261467 z. -/
def route1485 : Chain :=
  ⟨⟨964364626, 9663676416⟩, 30, [], 30⟩

theorem line1485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 964364626 9663676416 :=
  path (face J) hinv route1485 (by decide +kernel)

/-- n = 837171 (mod 8388608): B = 964421074 (mod 9663676416), clock 30, endpoint 38664011 + 387420489 z. -/
def route1486 : Chain :=
  ⟨⟨964421074, 9663676416⟩, 30, [], 30⟩

theorem line1486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 964421074 9663676416 :=
  path (face J) hinv route1486 (by decide +kernel)

/-- n = 837253 (mod 8388608): B = 964515538 (mod 9663676416), clock 30, endpoint 38667800 + 387420489 z. -/
def route1487 : Chain :=
  ⟨⟨964515538, 9663676416⟩, 30, [], 30⟩

theorem line1487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 964515538 9663676416 :=
  path (face J) hinv route1487 (by decide +kernel)

/-- n = 837278 (mod 8388608): B = 964544338 (mod 9663676416), clock 30, endpoint 348020570 + 3486784401 z. -/
def route1488 : Chain :=
  ⟨⟨964544338, 9663676416⟩, 30, [], 30⟩

theorem line1488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 964544338 9663676416 :=
  path (face J) hinv route1488 (by decide +kernel)

/-- n = 837460 (mod 8388608): B = 964754002 (mod 9663676416), clock 30, endpoint 38677358 + 387420489 z. -/
def route1489 : Chain :=
  ⟨⟨964754002, 9663676416⟩, 30, [], 30⟩

theorem line1489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 964754002 9663676416 :=
  path (face J) hinv route1489 (by decide +kernel)

/-- n = 837574 (mod 8388608): B = 964885330 (mod 9663676416), clock 30, endpoint 348143609 + 3486784401 z. -/
def route1490 : Chain :=
  ⟨⟨964885330, 9663676416⟩, 30, [], 30⟩

theorem line1490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 964885330 9663676416 :=
  path (face J) hinv route1490 (by decide +kernel)

/-- n = 837611 (mod 8388608): B = 964927954 (mod 9663676416), clock 30, endpoint 116052995 + 1162261467 z. -/
def route1491 : Chain :=
  ⟨⟨964927954, 9663676416⟩, 30, [], 30⟩

theorem line1491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 964927954 9663676416 :=
  path (face J) hinv route1491 (by decide +kernel)

/-- n = 838062 (mod 8388608): B = 965447506 (mod 9663676416), clock 30, endpoint 116115482 + 1162261467 z. -/
def route1492 : Chain :=
  ⟨⟨965447506, 9663676416⟩, 30, [], 30⟩

theorem line1492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 965447506 9663676416 :=
  path (face J) hinv route1492 (by decide +kernel)

/-- n = 838115 (mod 8388608): B = 965508562 (mod 9663676416), clock 30, endpoint 12902537 + 129140163 z. -/
def route1493 : Chain :=
  ⟨⟨965508562, 9663676416⟩, 30, [], 30⟩

theorem line1493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 965508562 9663676416 :=
  path (face J) hinv route1493 (by decide +kernel)

/-- n = 838443 (mod 8388608): B = 965886418 (mod 9663676416), clock 30, endpoint 12907586 + 129140163 z. -/
def route1494 : Chain :=
  ⟨⟨965886418, 9663676416⟩, 30, [], 30⟩

theorem line1494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 965886418 9663676416 :=
  path (face J) hinv route1494 (by decide +kernel)

/-- n = 838463 (mod 8388608): B = 965909458 (mod 9663676416), clock 30, endpoint 38723681 + 387420489 z. -/
def route1495 : Chain :=
  ⟨⟨965909458, 9663676416⟩, 30, [], 30⟩

theorem line1495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 965909458 9663676416 :=
  path (face J) hinv route1495 (by decide +kernel)

/-- n = 838513 (mod 8388608): B = 965967058 (mod 9663676416), clock 30, endpoint 116177969 + 1162261467 z. -/
def route1496 : Chain :=
  ⟨⟨965967058, 9663676416⟩, 30, [], 30⟩

theorem line1496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 965967058 9663676416 :=
  path (face J) hinv route1496 (by decide +kernel)

/-- n = 838771 (mod 8388608): B = 966264274 (mod 9663676416), clock 30, endpoint 116213717 + 1162261467 z. -/
def route1497 : Chain :=
  ⟨⟨966264274, 9663676416⟩, 30, [], 30⟩

theorem line1497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 966264274 9663676416 :=
  path (face J) hinv route1497 (by decide +kernel)

/-- n = 839098 (mod 8388608): B = 966640978 (mod 9663676416), clock 30, endpoint 348777065 + 3486784401 z. -/
def route1498 : Chain :=
  ⟨⟨966640978, 9663676416⟩, 30, [], 30⟩

theorem line1498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 966640978 9663676416 :=
  path (face J) hinv route1498 (by decide +kernel)

/-- n = 839569 (mod 8388608): B = 967183570 (mod 9663676416), clock 30, endpoint 116324282 + 1162261467 z. -/
def route1499 : Chain :=
  ⟨⟨967183570, 9663676416⟩, 30, [], 30⟩

theorem line1499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 967183570 9663676416 :=
  path (face J) hinv route1499 (by decide +kernel)

/-- n = 839795 (mod 8388608): B = 967443922 (mod 9663676416), clock 30, endpoint 116355593 + 1162261467 z. -/
def route1500 : Chain :=
  ⟨⟨967443922, 9663676416⟩, 30, [], 30⟩

theorem line1500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 967443922 9663676416 :=
  path (face J) hinv route1500 (by decide +kernel)

/-- n = 839953 (mod 8388608): B = 967625938 (mod 9663676416), clock 30, endpoint 38792495 + 387420489 z. -/
def route1501 : Chain :=
  ⟨⟨967625938, 9663676416⟩, 30, [], 30⟩

theorem line1501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 967625938 9663676416 :=
  path (face J) hinv route1501 (by decide +kernel)

/-- n = 840025 (mod 8388608): B = 967708882 (mod 9663676416), clock 30, endpoint 116387462 + 1162261467 z. -/
def route1502 : Chain :=
  ⟨⟨967708882, 9663676416⟩, 30, [], 30⟩

theorem line1502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 967708882 9663676416 :=
  path (face J) hinv route1502 (by decide +kernel)

/-- n = 840053 (mod 8388608): B = 967741138 (mod 9663676416), clock 30, endpoint 12932372 + 129140163 z. -/
def route1503 : Chain :=
  ⟨⟨967741138, 9663676416⟩, 30, [], 30⟩

theorem line1503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 967741138 9663676416 :=
  path (face J) hinv route1503 (by decide +kernel)

/-- n = 840167 (mod 8388608): B = 967872466 (mod 9663676416), clock 30, endpoint 12934127 + 129140163 z. -/
def route1504 : Chain :=
  ⟨⟨967872466, 9663676416⟩, 30, [], 30⟩

theorem line1504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 967872466 9663676416 :=
  path (face J) hinv route1504 (by decide +kernel)

/-- n = 840709 (mod 8388608): B = 968496850 (mod 9663676416), clock 30, endpoint 116482232 + 1162261467 z. -/
def route1505 : Chain :=
  ⟨⟨968496850, 9663676416⟩, 30, [], 30⟩

theorem line1505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 968496850 9663676416 :=
  path (face J) hinv route1505 (by decide +kernel)

/-- n = 840951 (mod 8388608): B = 968775634 (mod 9663676416), clock 30, endpoint 12946196 + 129140163 z. -/
def route1506 : Chain :=
  ⟨⟨968775634, 9663676416⟩, 30, [], 30⟩

theorem line1506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 968775634 9663676416 :=
  path (face J) hinv route1506 (by decide +kernel)

/-- n = 841063 (mod 8388608): B = 968904658 (mod 9663676416), clock 30, endpoint 349593833 + 3486784401 z. -/
def route1507 : Chain :=
  ⟨⟨968904658, 9663676416⟩, 30, [], 30⟩

theorem line1507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 968904658 9663676416 :=
  path (face J) hinv route1507 (by decide +kernel)

/-- n = 841445 (mod 8388608): B = 969344722 (mod 9663676416), clock 30, endpoint 12953801 + 129140163 z. -/
def route1508 : Chain :=
  ⟨⟨969344722, 9663676416⟩, 30, [], 30⟩

theorem line1508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 969344722 9663676416 :=
  path (face J) hinv route1508 (by decide +kernel)

/-- n = 841457 (mod 8388608): B = 969358546 (mod 9663676416), clock 30, endpoint 38861957 + 387420489 z. -/
def route1509 : Chain :=
  ⟨⟨969358546, 9663676416⟩, 30, [], 30⟩

theorem line1509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 969358546 9663676416 :=
  path (face J) hinv route1509 (by decide +kernel)

/-- n = 841877 (mod 8388608): B = 969842386 (mod 9663676416), clock 30, endpoint 12960452 + 129140163 z. -/
def route1510 : Chain :=
  ⟨⟨969842386, 9663676416⟩, 30, [], 30⟩

theorem line1510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 969842386 9663676416 :=
  path (face J) hinv route1510 (by decide +kernel)

/-- n = 842065 (mod 8388608): B = 970058962 (mod 9663676416), clock 30, endpoint 116670107 + 1162261467 z. -/
def route1511 : Chain :=
  ⟨⟨970058962, 9663676416⟩, 30, [], 30⟩

theorem line1511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 970058962 9663676416 :=
  path (face J) hinv route1511 (by decide +kernel)

/-- n = 842264 (mod 8388608): B = 970288210 (mod 9663676416), clock 30, endpoint 350093036 + 3486784401 z. -/
def route1512 : Chain :=
  ⟨⟨970288210, 9663676416⟩, 30, [], 30⟩

theorem line1512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 970288210 9663676416 :=
  path (face J) hinv route1512 (by decide +kernel)

/-- n = 842355 (mod 8388608): B = 970393042 (mod 9663676416), clock 30, endpoint 350130863 + 3486784401 z. -/
def route1513 : Chain :=
  ⟨⟨970393042, 9663676416⟩, 30, [], 30⟩

theorem line1513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 970393042 9663676416 :=
  path (face J) hinv route1513 (by decide +kernel)

/-- n = 842471 (mod 8388608): B = 970526674 (mod 9663676416), clock 30, endpoint 12969596 + 129140163 z. -/
def route1514 : Chain :=
  ⟨⟨970526674, 9663676416⟩, 30, [], 30⟩

theorem line1514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 970526674 9663676416 :=
  path (face J) hinv route1514 (by decide +kernel)

/-- n = 842552 (mod 8388608): B = 970619986 (mod 9663676416), clock 30, endpoint 38912528 + 387420489 z. -/
def route1515 : Chain :=
  ⟨⟨970619986, 9663676416⟩, 30, [], 30⟩

theorem line1515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 970619986 9663676416 :=
  path (face J) hinv route1515 (by decide +kernel)

/-- n = 842597 (mod 8388608): B = 970671826 (mod 9663676416), clock 30, endpoint 38914607 + 387420489 z. -/
def route1516 : Chain :=
  ⟨⟨970671826, 9663676416⟩, 30, [], 30⟩

theorem line1516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 970671826 9663676416 :=
  path (face J) hinv route1516 (by decide +kernel)

/-- n = 842690 (mod 8388608): B = 970778962 (mod 9663676416), clock 30, endpoint 116756702 + 1162261467 z. -/
def route1517 : Chain :=
  ⟨⟨970778962, 9663676416⟩, 30, [], 30⟩

theorem line1517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 970778962 9663676416 :=
  path (face J) hinv route1517 (by decide +kernel)

/-- n = 842744 (mod 8388608): B = 970841170 (mod 9663676416), clock 30, endpoint 116764184 + 1162261467 z. -/
def route1518 : Chain :=
  ⟨⟨970841170, 9663676416⟩, 30, [], 30⟩

theorem line1518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 970841170 9663676416 :=
  path (face J) hinv route1518 (by decide +kernel)

/-- n = 842767 (mod 8388608): B = 970867666 (mod 9663676416), clock 30, endpoint 4324718 + 43046721 z. -/
def route1519 : Chain :=
  ⟨⟨970867666, 9663676416⟩, 30, [], 30⟩

theorem line1519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 970867666 9663676416 :=
  path (face J) hinv route1519 (by decide +kernel)

/-- n = 843091 (mod 8388608): B = 971240914 (mod 9663676416), clock 30, endpoint 116812262 + 1162261467 z. -/
def route1520 : Chain :=
  ⟨⟨971240914, 9663676416⟩, 30, [], 30⟩

theorem line1520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 971240914 9663676416 :=
  path (face J) hinv route1520 (by decide +kernel)

/-- n = 843362 (mod 8388608): B = 971553106 (mod 9663676416), clock 30, endpoint 116849810 + 1162261467 z. -/
def route1521 : Chain :=
  ⟨⟨971553106, 9663676416⟩, 30, [], 30⟩

theorem line1521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 971553106 9663676416 :=
  path (face J) hinv route1521 (by decide +kernel)

/-- n = 843624 (mod 8388608): B = 971854930 (mod 9663676416), clock 30, endpoint 38962037 + 387420489 z. -/
def route1522 : Chain :=
  ⟨⟨971854930, 9663676416⟩, 30, [], 30⟩

theorem line1522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 971854930 9663676416 :=
  path (face J) hinv route1522 (by decide +kernel)

/-- n = 843736 (mod 8388608): B = 971983954 (mod 9663676416), clock 30, endpoint 350704883 + 3486784401 z. -/
def route1523 : Chain :=
  ⟨⟨971983954, 9663676416⟩, 30, [], 30⟩

theorem line1523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 971983954 9663676416 :=
  path (face J) hinv route1523 (by decide +kernel)

/-- n = 843839 (mod 8388608): B = 972102610 (mod 9663676416), clock 30, endpoint 12990656 + 129140163 z. -/
def route1524 : Chain :=
  ⟨⟨972102610, 9663676416⟩, 30, [], 30⟩

theorem line1524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 972102610 9663676416 :=
  path (face J) hinv route1524 (by decide +kernel)

/-- n = 843928 (mod 8388608): B = 972205138 (mod 9663676416), clock 30, endpoint 38976077 + 387420489 z. -/
def route1525 : Chain :=
  ⟨⟨972205138, 9663676416⟩, 30, [], 30⟩

theorem line1525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 972205138 9663676416 :=
  path (face J) hinv route1525 (by decide +kernel)

/-- n = 843951 (mod 8388608): B = 972231634 (mod 9663676416), clock 30, endpoint 350794253 + 3486784401 z. -/
def route1526 : Chain :=
  ⟨⟨972231634, 9663676416⟩, 30, [], 30⟩

theorem line1526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 972231634 9663676416 :=
  path (face J) hinv route1526 (by decide +kernel)

/-- n = 844046 (mod 8388608): B = 972341074 (mod 9663676416), clock 30, endpoint 116944580 + 1162261467 z. -/
def route1527 : Chain :=
  ⟨⟨972341074, 9663676416⟩, 30, [], 30⟩

theorem line1527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 972341074 9663676416 :=
  path (face J) hinv route1527 (by decide +kernel)

/-- n = 844183 (mod 8388608): B = 972498898 (mod 9663676416), clock 30, endpoint 116963561 + 1162261467 z. -/
def route1528 : Chain :=
  ⟨⟨972498898, 9663676416⟩, 30, [], 30⟩

theorem line1528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 972498898 9663676416 :=
  path (face J) hinv route1528 (by decide +kernel)

/-- n = 844271 (mod 8388608): B = 972600274 (mod 9663676416), clock 30, endpoint 12997307 + 129140163 z. -/
def route1529 : Chain :=
  ⟨⟨972600274, 9663676416⟩, 30, [], 30⟩

theorem line1529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 972600274 9663676416 :=
  path (face J) hinv route1529 (by decide +kernel)

/-- n = 844502 (mod 8388608): B = 972866386 (mod 9663676416), clock 30, endpoint 117007760 + 1162261467 z. -/
def route1530 : Chain :=
  ⟨⟨972866386, 9663676416⟩, 30, [], 30⟩

theorem line1530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 972866386 9663676416 :=
  path (face J) hinv route1530 (by decide +kernel)

/-- n = 844639 (mod 8388608): B = 973024210 (mod 9663676416), clock 30, endpoint 117026741 + 1162261467 z. -/
def route1531 : Chain :=
  ⟨⟨973024210, 9663676416⟩, 30, [], 30⟩

theorem line1531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 973024210 9663676416 :=
  path (face J) hinv route1531 (by decide +kernel)

/-- n = 844802 (mod 8388608): B = 973211986 (mod 9663676416), clock 30, endpoint 39016442 + 387420489 z. -/
def route1532 : Chain :=
  ⟨⟨973211986, 9663676416⟩, 30, [], 30⟩

theorem line1532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 973211986 9663676416 :=
  path (face J) hinv route1532 (by decide +kernel)

/-- n = 844867 (mod 8388608): B = 973286866 (mod 9663676416), clock 30, endpoint 117058331 + 1162261467 z. -/
def route1533 : Chain :=
  ⟨⟨973286866, 9663676416⟩, 30, [], 30⟩

theorem line1533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 973286866 9663676416 :=
  path (face J) hinv route1533 (by decide +kernel)

/-- n = 844870 (mod 8388608): B = 973290322 (mod 9663676416), clock 30, endpoint 39019583 + 387420489 z. -/
def route1534 : Chain :=
  ⟨⟨973290322, 9663676416⟩, 30, [], 30⟩

theorem line1534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 973290322 9663676416 :=
  path (face J) hinv route1534 (by decide +kernel)

/-- n = 844946 (mod 8388608): B = 973377874 (mod 9663676416), clock 30, endpoint 39023093 + 387420489 z. -/
def route1535 : Chain :=
  ⟨⟨973377874, 9663676416⟩, 30, [], 30⟩

theorem line1535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 973377874 9663676416 :=
  path (face J) hinv route1535 (by decide +kernel)

/-- n = 845176 (mod 8388608): B = 973642834 (mod 9663676416), clock 30, endpoint 13011239 + 129140163 z. -/
def route1536 : Chain :=
  ⟨⟨973642834, 9663676416⟩, 30, [], 30⟩

theorem line1536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 973642834 9663676416 :=
  path (face J) hinv route1536 (by decide +kernel)

/-- n = 845258 (mod 8388608): B = 973737298 (mod 9663676416), clock 30, endpoint 39037502 + 387420489 z. -/
def route1537 : Chain :=
  ⟨⟨973737298, 9663676416⟩, 30, [], 30⟩

theorem line1537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 973737298 9663676416 :=
  path (face J) hinv route1537 (by decide +kernel)

/-- n = 845435 (mod 8388608): B = 973941202 (mod 9663676416), clock 30, endpoint 13015226 + 129140163 z. -/
def route1538 : Chain :=
  ⟨⟨973941202, 9663676416⟩, 30, [], 30⟩

theorem line1538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 973941202 9663676416 :=
  path (face J) hinv route1538 (by decide +kernel)

/-- n = 845551 (mod 8388608): B = 974074834 (mod 9663676416), clock 30, endpoint 117153101 + 1162261467 z. -/
def route1539 : Chain :=
  ⟨⟨974074834, 9663676416⟩, 30, [], 30⟩

theorem line1539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 974074834 9663676416 :=
  path (face J) hinv route1539 (by decide +kernel)

/-- n = 845631 (mod 8388608): B = 974166994 (mod 9663676416), clock 30, endpoint 351492554 + 3486784401 z. -/
def route1540 : Chain :=
  ⟨⟨974166994, 9663676416⟩, 30, [], 30⟩

theorem line1540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 974166994 9663676416 :=
  path (face J) hinv route1540 (by decide +kernel)

/-- n = 846200 (mod 8388608): B = 974822482 (mod 9663676416), clock 30, endpoint 39081008 + 387420489 z. -/
def route1541 : Chain :=
  ⟨⟨974822482, 9663676416⟩, 30, [], 30⟩

theorem line1541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 974822482 9663676416 :=
  path (face J) hinv route1541 (by decide +kernel)

/-- n = 846387 (mod 8388608): B = 975037906 (mod 9663676416), clock 30, endpoint 117268931 + 1162261467 z. -/
def route1542 : Chain :=
  ⟨⟨975037906, 9663676416⟩, 30, [], 30⟩

theorem line1542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 975037906 9663676416 :=
  path (face J) hinv route1542 (by decide +kernel)

/-- n = 847578 (mod 8388608): B = 976409938 (mod 9663676416), clock 30, endpoint 117433946 + 1162261467 z. -/
def route1543 : Chain :=
  ⟨⟨976409938, 9663676416⟩, 30, [], 30⟩

theorem line1543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 976409938 9663676416 :=
  path (face J) hinv route1543 (by decide +kernel)

/-- n = 847828 (mod 8388608): B = 976697938 (mod 9663676416), clock 30, endpoint 117468584 + 1162261467 z. -/
def route1544 : Chain :=
  ⟨⟨976697938, 9663676416⟩, 30, [], 30⟩

theorem line1544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 976697938 9663676416 :=
  path (face J) hinv route1544 (by decide +kernel)

/-- n = 848454 (mod 8388608): B = 977419090 (mod 9663676416), clock 30, endpoint 117555320 + 1162261467 z. -/
def route1545 : Chain :=
  ⟨⟨977419090, 9663676416⟩, 30, [], 30⟩

theorem line1545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 977419090 9663676416 :=
  path (face J) hinv route1545 (by decide +kernel)

/-- n = 848475 (mod 8388608): B = 977443282 (mod 9663676416), clock 30, endpoint 13062026 + 129140163 z. -/
def route1546 : Chain :=
  ⟨⟨977443282, 9663676416⟩, 30, [], 30⟩

theorem line1546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 977443282 9663676416 :=
  path (face J) hinv route1546 (by decide +kernel)

/-- n = 848694 (mod 8388608): B = 977695570 (mod 9663676416), clock 30, endpoint 352765712 + 3486784401 z. -/
def route1547 : Chain :=
  ⟨⟨977695570, 9663676416⟩, 30, [], 30⟩

theorem line1547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 977695570 9663676416 :=
  path (face J) hinv route1547 (by decide +kernel)

/-- n = 849368 (mod 8388608): B = 978472018 (mod 9663676416), clock 30, endpoint 353045864 + 3486784401 z. -/
def route1548 : Chain :=
  ⟨⟨978472018, 9663676416⟩, 30, [], 30⟩

theorem line1548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 978472018 9663676416 :=
  path (face J) hinv route1548 (by decide +kernel)

/-- n = 849406 (mod 8388608): B = 978515794 (mod 9663676416), clock 30, endpoint 353061659 + 3486784401 z. -/
def route1549 : Chain :=
  ⟨⟨978515794, 9663676416⟩, 30, [], 30⟩

theorem line1549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 978515794 9663676416 :=
  path (face J) hinv route1549 (by decide +kernel)

/-- n = 849841 (mod 8388608): B = 979016914 (mod 9663676416), clock 30, endpoint 39249164 + 387420489 z. -/
def route1550 : Chain :=
  ⟨⟨979016914, 9663676416⟩, 30, [], 30⟩

theorem line1550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 979016914 9663676416 :=
  path (face J) hinv route1550 (by decide +kernel)

/-- n = 850214 (mod 8388608): B = 979446610 (mod 9663676416), clock 30, endpoint 353397512 + 3486784401 z. -/
def route1551 : Chain :=
  ⟨⟨979446610, 9663676416⟩, 30, [], 30⟩

theorem line1551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 979446610 9663676416 :=
  path (face J) hinv route1551 (by decide +kernel)

/-- n = 850403 (mod 8388608): B = 979664338 (mod 9663676416), clock 30, endpoint 39275120 + 387420489 z. -/
def route1552 : Chain :=
  ⟨⟨979664338, 9663676416⟩, 30, [], 30⟩

theorem line1552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 979664338 9663676416 :=
  path (face J) hinv route1552 (by decide +kernel)

/-- n = 850809 (mod 8388608): B = 980132050 (mod 9663676416), clock 30, endpoint 1455329 + 14348907 z. -/
def route1553 : Chain :=
  ⟨⟨980132050, 9663676416⟩, 30, [], 30⟩

theorem line1553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 980132050 9663676416 :=
  path (face J) hinv route1553 (by decide +kernel)

/-- n = 851054 (mod 8388608): B = 980414290 (mod 9663676416), clock 30, endpoint 117915554 + 1162261467 z. -/
def route1554 : Chain :=
  ⟨⟨980414290, 9663676416⟩, 30, [], 30⟩

theorem line1554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 980414290 9663676416 :=
  path (face J) hinv route1554 (by decide +kernel)

/-- n = 851103 (mod 8388608): B = 980470738 (mod 9663676416), clock 30, endpoint 39307448 + 387420489 z. -/
def route1555 : Chain :=
  ⟨⟨980470738, 9663676416⟩, 30, [], 30⟩

theorem line1555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 980470738 9663676416 :=
  path (face J) hinv route1555 (by decide +kernel)

/-- n = 851431 (mod 8388608): B = 980848594 (mod 9663676416), clock 30, endpoint 4369178 + 43046721 z. -/
def route1556 : Chain :=
  ⟨⟨980848594, 9663676416⟩, 30, [], 30⟩

theorem line1556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 980848594 9663676416 :=
  path (face J) hinv route1556 (by decide +kernel)

/-- n = 851589 (mod 8388608): B = 981030610 (mod 9663676416), clock 30, endpoint 39329894 + 387420489 z. -/
def route1557 : Chain :=
  ⟨⟨981030610, 9663676416⟩, 30, [], 30⟩

theorem line1557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 981030610 9663676416 :=
  path (face J) hinv route1557 (by decide +kernel)

/-- n = 851890 (mod 8388608): B = 981377362 (mod 9663676416), clock 30, endpoint 118031384 + 1162261467 z. -/
def route1558 : Chain :=
  ⟨⟨981377362, 9663676416⟩, 30, [], 30⟩

theorem line1558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 981377362 9663676416 :=
  path (face J) hinv route1558 (by decide +kernel)

/-- n = 851975 (mod 8388608): B = 981475282 (mod 9663676416), clock 30, endpoint 354129482 + 3486784401 z. -/
def route1559 : Chain :=
  ⟨⟨981475282, 9663676416⟩, 30, [], 30⟩

theorem line1559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 981475282 9663676416 :=
  path (face J) hinv route1559 (by decide +kernel)

/-- n = 852270 (mod 8388608): B = 981815122 (mod 9663676416), clock 30, endpoint 118084034 + 1162261467 z. -/
def route1560 : Chain :=
  ⟨⟨981815122, 9663676416⟩, 30, [], 30⟩

theorem line1560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 981815122 9663676416 :=
  path (face J) hinv route1560 (by decide +kernel)

/-- n = 852319 (mod 8388608): B = 981871570 (mod 9663676416), clock 30, endpoint 39363608 + 387420489 z. -/
def route1561 : Chain :=
  ⟨⟨981871570, 9663676416⟩, 30, [], 30⟩

theorem line1561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 981871570 9663676416 :=
  path (face J) hinv route1561 (by decide +kernel)

/-- n = 852536 (mod 8388608): B = 982121554 (mod 9663676416), clock 30, endpoint 118120889 + 1162261467 z. -/
def route1562 : Chain :=
  ⟨⟨982121554, 9663676416⟩, 30, [], 30⟩

theorem line1562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 982121554 9663676416 :=
  path (face J) hinv route1562 (by decide +kernel)

/-- n = 852579 (mod 8388608): B = 982171090 (mod 9663676416), clock 30, endpoint 13125206 + 129140163 z. -/
def route1563 : Chain :=
  ⟨⟨982171090, 9663676416⟩, 30, [], 30⟩

theorem line1563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 982171090 9663676416 :=
  path (face J) hinv route1563 (by decide +kernel)

/-- n = 852615 (mod 8388608): B = 982212562 (mod 9663676416), clock 30, endpoint 39377279 + 387420489 z. -/
def route1564 : Chain :=
  ⟨⟨982212562, 9663676416⟩, 30, [], 30⟩

theorem line1564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 982212562 9663676416 :=
  path (face J) hinv route1564 (by decide +kernel)

/-- n = 852931 (mod 8388608): B = 982576594 (mod 9663676416), clock 30, endpoint 118175618 + 1162261467 z. -/
def route1565 : Chain :=
  ⟨⟨982576594, 9663676416⟩, 30, [], 30⟩

theorem line1565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 982576594 9663676416 :=
  path (face J) hinv route1565 (by decide +kernel)

/-- n = 853041 (mod 8388608): B = 982703314 (mod 9663676416), clock 30, endpoint 39396953 + 387420489 z. -/
def route1566 : Chain :=
  ⟨⟨982703314, 9663676416⟩, 30, [], 30⟩

theorem line1566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 982703314 9663676416 :=
  path (face J) hinv route1566 (by decide +kernel)

/-- n = 853159 (mod 8388608): B = 982839250 (mod 9663676416), clock 30, endpoint 118207208 + 1162261467 z. -/
def route1567 : Chain :=
  ⟨⟨982839250, 9663676416⟩, 30, [], 30⟩

theorem line1567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 982839250 9663676416 :=
  path (face J) hinv route1567 (by decide +kernel)

/-- n = 853839 (mod 8388608): B = 983622610 (mod 9663676416), clock 30, endpoint 39433808 + 387420489 z. -/
def route1568 : Chain :=
  ⟨⟨983622610, 9663676416⟩, 30, [], 30⟩

theorem line1568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 983622610 9663676416 :=
  path (face J) hinv route1568 (by decide +kernel)

/-- n = 854046 (mod 8388608): B = 983861074 (mod 9663676416), clock 30, endpoint 118330103 + 1162261467 z. -/
def route1569 : Chain :=
  ⟨⟨983861074, 9663676416⟩, 30, [], 30⟩

theorem line1569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 983861074 9663676416 :=
  path (face J) hinv route1569 (by decide +kernel)

/-- n = 854126 (mod 8388608): B = 983953234 (mod 9663676416), clock 30, endpoint 355023560 + 3486784401 z. -/
def route1570 : Chain :=
  ⟨⟨983953234, 9663676416⟩, 30, [], 30⟩

theorem line1570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 983953234 9663676416 :=
  path (face J) hinv route1570 (by decide +kernel)

/-- n = 854257 (mod 8388608): B = 984104146 (mod 9663676416), clock 30, endpoint 39453113 + 387420489 z. -/
def route1571 : Chain :=
  ⟨⟨984104146, 9663676416⟩, 30, [], 30⟩

theorem line1571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 984104146 9663676416 :=
  path (face J) hinv route1571 (by decide +kernel)

/-- n = 855643 (mod 8388608): B = 985700818 (mod 9663676416), clock 30, endpoint 13172375 + 129140163 z. -/
def route1572 : Chain :=
  ⟨⟨985700818, 9663676416⟩, 30, [], 30⟩

theorem line1572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 985700818 9663676416 :=
  path (face J) hinv route1572 (by decide +kernel)

/-- n = 856199 (mod 8388608): B = 986341330 (mod 9663676416), clock 30, endpoint 118628408 + 1162261467 z. -/
def route1573 : Chain :=
  ⟨⟨986341330, 9663676416⟩, 30, [], 30⟩

theorem line1573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 986341330 9663676416 :=
  path (face J) hinv route1573 (by decide +kernel)

/-- n = 856327 (mod 8388608): B = 986488786 (mod 9663676416), clock 30, endpoint 13182905 + 129140163 z. -/
def route1574 : Chain :=
  ⟨⟨986488786, 9663676416⟩, 30, [], 30⟩

theorem line1574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 986488786 9663676416 :=
  path (face J) hinv route1574 (by decide +kernel)

/-- n = 856683 (mod 8388608): B = 986898898 (mod 9663676416), clock 30, endpoint 13188386 + 129140163 z. -/
def route1575 : Chain :=
  ⟨⟨986898898, 9663676416⟩, 30, [], 30⟩

theorem line1575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 986898898 9663676416 :=
  path (face J) hinv route1575 (by decide +kernel)

/-- n = 856895 (mod 8388608): B = 987143122 (mod 9663676416), clock 30, endpoint 356174516 + 3486784401 z. -/
def route1576 : Chain :=
  ⟨⟨987143122, 9663676416⟩, 30, [], 30⟩

theorem line1576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 987143122 9663676416 :=
  path (face J) hinv route1576 (by decide +kernel)

/-- n = 857626 (mod 8388608): B = 987985234 (mod 9663676416), clock 30, endpoint 118826120 + 1162261467 z. -/
def route1577 : Chain :=
  ⟨⟨987985234, 9663676416⟩, 30, [], 30⟩

theorem line1577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 987985234 9663676416 :=
  path (face J) hinv route1577 (by decide +kernel)

/-- n = 857847 (mod 8388608): B = 988239826 (mod 9663676416), clock 30, endpoint 13206305 + 129140163 z. -/
def route1578 : Chain :=
  ⟨⟨988239826, 9663676416⟩, 30, [], 30⟩

theorem line1578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 988239826 9663676416 :=
  path (face J) hinv route1578 (by decide +kernel)

/-- n = 858027 (mod 8388608): B = 988447186 (mod 9663676416), clock 30, endpoint 39627227 + 387420489 z. -/
def route1579 : Chain :=
  ⟨⟨988447186, 9663676416⟩, 30, [], 30⟩

theorem line1579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 988447186 9663676416 :=
  path (face J) hinv route1579 (by decide +kernel)

/-- n = 859456 (mod 8388608): B = 990093394 (mod 9663676416), clock 30, endpoint 39693224 + 387420489 z. -/
def route1580 : Chain :=
  ⟨⟨990093394, 9663676416⟩, 30, [], 30⟩

theorem line1580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 990093394 9663676416 :=
  path (face J) hinv route1580 (by decide +kernel)

/-- n = 859494 (mod 8388608): B = 990137170 (mod 9663676416), clock 30, endpoint 39694979 + 387420489 z. -/
def route1581 : Chain :=
  ⟨⟨990137170, 9663676416⟩, 30, [], 30⟩

theorem line1581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 990137170 9663676416 :=
  path (face J) hinv route1581 (by decide +kernel)

/-- n = 859630 (mod 8388608): B = 990293842 (mod 9663676416), clock 30, endpoint 119103779 + 1162261467 z. -/
def route1582 : Chain :=
  ⟨⟨990293842, 9663676416⟩, 30, [], 30⟩

theorem line1582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 990293842 9663676416 :=
  path (face J) hinv route1582 (by decide +kernel)

/-- n = 859783 (mod 8388608): B = 990470098 (mod 9663676416), clock 30, endpoint 357374936 + 3486784401 z. -/
def route1583 : Chain :=
  ⟨⟨990470098, 9663676416⟩, 30, [], 30⟩

theorem line1583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 990470098 9663676416 :=
  path (face J) hinv route1583 (by decide +kernel)

/-- n = 860070 (mod 8388608): B = 990800722 (mod 9663676416), clock 30, endpoint 119164742 + 1162261467 z. -/
def route1584 : Chain :=
  ⟨⟨990800722, 9663676416⟩, 30, [], 30⟩

theorem line1584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 990800722 9663676416 :=
  path (face J) hinv route1584 (by decide +kernel)

/-- n = 860319 (mod 8388608): B = 991087570 (mod 9663676416), clock 30, endpoint 119199242 + 1162261467 z. -/
def route1585 : Chain :=
  ⟨⟨991087570, 9663676416⟩, 30, [], 30⟩

theorem line1585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 991087570 9663676416 :=
  path (face J) hinv route1585 (by decide +kernel)

/-- n = 860596 (mod 8388608): B = 991406674 (mod 9663676416), clock 30, endpoint 39745874 + 387420489 z. -/
def route1586 : Chain :=
  ⟨⟨991406674, 9663676416⟩, 30, [], 30⟩

theorem line1586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 991406674 9663676416 :=
  path (face J) hinv route1586 (by decide +kernel)

/-- n = 861101 (mod 8388608): B = 991988434 (mod 9663676416), clock 30, endpoint 119307593 + 1162261467 z. -/
def route1587 : Chain :=
  ⟨⟨991988434, 9663676416⟩, 30, [], 30⟩

theorem line1587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 991988434 9663676416 :=
  path (face J) hinv route1587 (by decide +kernel)

/-- n = 861231 (mod 8388608): B = 992138194 (mod 9663676416), clock 30, endpoint 119325602 + 1162261467 z. -/
def route1588 : Chain :=
  ⟨⟨992138194, 9663676416⟩, 30, [], 30⟩

theorem line1588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 992138194 9663676416 :=
  path (face J) hinv route1588 (by decide +kernel)

/-- n = 861759 (mod 8388608): B = 992746450 (mod 9663676416), clock 30, endpoint 39799586 + 387420489 z. -/
def route1589 : Chain :=
  ⟨⟨992746450, 9663676416⟩, 30, [], 30⟩

theorem line1589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 992746450 9663676416 :=
  path (face J) hinv route1589 (by decide +kernel)

/-- n = 862257 (mod 8388608): B = 993320146 (mod 9663676416), clock 30, endpoint 119467757 + 1162261467 z. -/
def route1590 : Chain :=
  ⟨⟨993320146, 9663676416⟩, 30, [], 30⟩

theorem line1590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 993320146 9663676416 :=
  path (face J) hinv route1590 (by decide +kernel)

/-- n = 863602 (mod 8388608): B = 994869586 (mod 9663676416), clock 30, endpoint 119654111 + 1162261467 z. -/
def route1591 : Chain :=
  ⟨⟨994869586, 9663676416⟩, 30, [], 30⟩

theorem line1591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 994869586 9663676416 :=
  path (face J) hinv route1591 (by decide +kernel)

/-- n = 863638 (mod 8388608): B = 994911058 (mod 9663676416), clock 30, endpoint 119659097 + 1162261467 z. -/
def route1592 : Chain :=
  ⟨⟨994911058, 9663676416⟩, 30, [], 30⟩

theorem line1592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 994911058 9663676416 :=
  path (face J) hinv route1592 (by decide +kernel)

/-- n = 864184 (mod 8388608): B = 995540050 (mod 9663676416), clock 30, endpoint 359204240 + 3486784401 z. -/
def route1593 : Chain :=
  ⟨⟨995540050, 9663676416⟩, 30, [], 30⟩

theorem line1593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 995540050 9663676416 :=
  path (face J) hinv route1593 (by decide +kernel)

/-- n = 864488 (mod 8388608): B = 995890258 (mod 9663676416), clock 30, endpoint 359330600 + 3486784401 z. -/
def route1594 : Chain :=
  ⟨⟨995890258, 9663676416⟩, 30, [], 30⟩

theorem line1594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 995890258 9663676416 :=
  path (face J) hinv route1594 (by decide +kernel)

/-- n = 864692 (mod 8388608): B = 996125266 (mod 9663676416), clock 30, endpoint 39935045 + 387420489 z. -/
def route1595 : Chain :=
  ⟨⟨996125266, 9663676416⟩, 30, [], 30⟩

theorem line1595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 996125266 9663676416 :=
  path (face J) hinv route1595 (by decide +kernel)

/-- n = 864806 (mod 8388608): B = 996256594 (mod 9663676416), clock 30, endpoint 39940310 + 387420489 z. -/
def route1596 : Chain :=
  ⟨⟨996256594, 9663676416⟩, 30, [], 30⟩

theorem line1596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 996256594 9663676416 :=
  path (face J) hinv route1596 (by decide +kernel)

/-- n = 865022 (mod 8388608): B = 996505426 (mod 9663676416), clock 30, endpoint 13316762 + 129140163 z. -/
def route1597 : Chain :=
  ⟨⟨996505426, 9663676416⟩, 30, [], 30⟩

theorem line1597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 996505426 9663676416 :=
  path (face J) hinv route1597 (by decide +kernel)

/-- n = 865238 (mod 8388608): B = 996754258 (mod 9663676416), clock 30, endpoint 359642342 + 3486784401 z. -/
def route1598 : Chain :=
  ⟨⟨996754258, 9663676416⟩, 30, [], 30⟩

theorem line1598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 996754258 9663676416 :=
  path (face J) hinv route1598 (by decide +kernel)

/-- n = 865273 (mod 8388608): B = 996794578 (mod 9663676416), clock 30, endpoint 1480070 + 14348907 z. -/
def route1599 : Chain :=
  ⟨⟨996794578, 9663676416⟩, 30, [], 30⟩

theorem line1599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 996794578 9663676416 :=
  path (face J) hinv route1599 (by decide +kernel)

/-- n = 865749 (mod 8388608): B = 997342930 (mod 9663676416), clock 30, endpoint 39983861 + 387420489 z. -/
def route1600 : Chain :=
  ⟨⟨997342930, 9663676416⟩, 30, [], 30⟩

theorem line1600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 997342930 9663676416 :=
  path (face J) hinv route1600 (by decide +kernel)

/-- n = 866015 (mod 8388608): B = 997649362 (mod 9663676416), clock 30, endpoint 39996146 + 387420489 z. -/
def route1601 : Chain :=
  ⟨⟨997649362, 9663676416⟩, 30, [], 30⟩

theorem line1601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 997649362 9663676416 :=
  path (face J) hinv route1601 (by decide +kernel)

/-- n = 866927 (mod 8388608): B = 998699986 (mod 9663676416), clock 30, endpoint 40038266 + 387420489 z. -/
def route1602 : Chain :=
  ⟨⟨998699986, 9663676416⟩, 30, [], 30⟩

theorem line1602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 998699986 9663676416 :=
  path (face J) hinv route1602 (by decide +kernel)

/-- n = 867079 (mod 8388608): B = 998875090 (mod 9663676416), clock 30, endpoint 40045286 + 387420489 z. -/
def route1603 : Chain :=
  ⟨⟨998875090, 9663676416⟩, 30, [], 30⟩

theorem line1603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 998875090 9663676416 :=
  path (face J) hinv route1603 (by decide +kernel)

/-- n = 867383 (mod 8388608): B = 999225298 (mod 9663676416), clock 30, endpoint 40059326 + 387420489 z. -/
def route1604 : Chain :=
  ⟨⟨999225298, 9663676416⟩, 30, [], 30⟩

theorem line1604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 999225298 9663676416 :=
  path (face J) hinv route1604 (by decide +kernel)

/-- n = 867429 (mod 8388608): B = 999278290 (mod 9663676416), clock 30, endpoint 40061450 + 387420489 z. -/
def route1605 : Chain :=
  ⟨⟨999278290, 9663676416⟩, 30, [], 30⟩

theorem line1605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 999278290 9663676416 :=
  path (face J) hinv route1605 (by decide +kernel)

/-- n = 867438 (mod 8388608): B = 999288658 (mod 9663676416), clock 30, endpoint 360556787 + 3486784401 z. -/
def route1606 : Chain :=
  ⟨⟨999288658, 9663676416⟩, 30, [], 30⟩

theorem line1606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 999288658 9663676416 :=
  path (face J) hinv route1606 (by decide +kernel)

/-- n = 867763 (mod 8388608): B = 999663058 (mod 9663676416), clock 30, endpoint 40076876 + 387420489 z. -/
def route1607 : Chain :=
  ⟨⟨999663058, 9663676416⟩, 30, [], 30⟩

theorem line1607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 999663058 9663676416 :=
  path (face J) hinv route1607 (by decide +kernel)

/-- n = 867807 (mod 8388608): B = 999713746 (mod 9663676416), clock 30, endpoint 360710165 + 3486784401 z. -/
def route1608 : Chain :=
  ⟨⟨999713746, 9663676416⟩, 30, [], 30⟩

theorem line1608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 999713746 9663676416 :=
  path (face J) hinv route1608 (by decide +kernel)

/-- n = 867909 (mod 8388608): B = 999831250 (mod 9663676416), clock 30, endpoint 1484579 + 14348907 z. -/
def route1609 : Chain :=
  ⟨⟨999831250, 9663676416⟩, 30, [], 30⟩

theorem line1609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 999831250 9663676416 :=
  path (face J) hinv route1609 (by decide +kernel)

/-- n = 867950 (mod 8388608): B = 999878482 (mod 9663676416), clock 30, endpoint 120256535 + 1162261467 z. -/
def route1610 : Chain :=
  ⟨⟨999878482, 9663676416⟩, 30, [], 30⟩

theorem line1610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 999878482 9663676416 :=
  path (face J) hinv route1610 (by decide +kernel)

/-- n = 868178 (mod 8388608): B = 1000141138 (mod 9663676416), clock 30, endpoint 120288125 + 1162261467 z. -/
def route1611 : Chain :=
  ⟨⟨1000141138, 9663676416⟩, 30, [], 30⟩

theorem line1611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1000141138 9663676416 :=
  path (face J) hinv route1611 (by decide +kernel)

/-- n = 868307 (mod 8388608): B = 1000289746 (mod 9663676416), clock 30, endpoint 120305999 + 1162261467 z. -/
def route1612 : Chain :=
  ⟨⟨1000289746, 9663676416⟩, 30, [], 30⟩

theorem line1612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1000289746 9663676416 :=
  path (face J) hinv route1612 (by decide +kernel)

/-- n = 868525 (mod 8388608): B = 1000540882 (mod 9663676416), clock 30, endpoint 13370690 + 129140163 z. -/
def route1613 : Chain :=
  ⟨⟨1000540882, 9663676416⟩, 30, [], 30⟩

theorem line1613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1000540882 9663676416 :=
  path (face J) hinv route1613 (by decide +kernel)

/-- n = 868558 (mod 8388608): B = 1000578898 (mod 9663676416), clock 30, endpoint 120340775 + 1162261467 z. -/
def route1614 : Chain :=
  ⟨⟨1000578898, 9663676416⟩, 30, [], 30⟩

theorem line1614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1000578898 9663676416 :=
  path (face J) hinv route1614 (by decide +kernel)

/-- n = 869022 (mod 8388608): B = 1001113426 (mod 9663676416), clock 30, endpoint 361215188 + 3486784401 z. -/
def route1615 : Chain :=
  ⟨⟨1001113426, 9663676416⟩, 30, [], 30⟩

theorem line1615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1001113426 9663676416 :=
  path (face J) hinv route1615 (by decide +kernel)

/-- n = 869105 (mod 8388608): B = 1001209042 (mod 9663676416), clock 30, endpoint 120416564 + 1162261467 z. -/
def route1616 : Chain :=
  ⟨⟨1001209042, 9663676416⟩, 30, [], 30⟩

theorem line1616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1001209042 9663676416 :=
  path (face J) hinv route1616 (by decide +kernel)

/-- n = 869295 (mod 8388608): B = 1001427922 (mod 9663676416), clock 30, endpoint 120442889 + 1162261467 z. -/
def route1617 : Chain :=
  ⟨⟨1001427922, 9663676416⟩, 30, [], 30⟩

theorem line1617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1001427922 9663676416 :=
  path (face J) hinv route1617 (by decide +kernel)

/-- n = 869359 (mod 8388608): B = 1001501650 (mod 9663676416), clock 30, endpoint 361355276 + 3486784401 z. -/
def route1618 : Chain :=
  ⟨⟨1001501650, 9663676416⟩, 30, [], 30⟩

theorem line1618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1001501650 9663676416 :=
  path (face J) hinv route1618 (by decide +kernel)

/-- n = 869432 (mod 8388608): B = 1001585746 (mod 9663676416), clock 30, endpoint 120461870 + 1162261467 z. -/
def route1619 : Chain :=
  ⟨⟨1001585746, 9663676416⟩, 30, [], 30⟩

theorem line1619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1001585746 9663676416 :=
  path (face J) hinv route1619 (by decide +kernel)

/-- n = 869551 (mod 8388608): B = 1001722834 (mod 9663676416), clock 30, endpoint 13386485 + 129140163 z. -/
def route1620 : Chain :=
  ⟨⟨1001722834, 9663676416⟩, 30, [], 30⟩

theorem line1620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1001722834 9663676416 :=
  path (face J) hinv route1620 (by decide +kernel)

/-- n = 869779 (mod 8388608): B = 1001985490 (mod 9663676416), clock 30, endpoint 13389995 + 129140163 z. -/
def route1621 : Chain :=
  ⟨⟨1001985490, 9663676416⟩, 30, [], 30⟩

theorem line1621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1001985490 9663676416 :=
  path (face J) hinv route1621 (by decide +kernel)

/-- n = 869861 (mod 8388608): B = 1002079954 (mod 9663676416), clock 30, endpoint 40173770 + 387420489 z. -/
def route1622 : Chain :=
  ⟨⟨1002079954, 9663676416⟩, 30, [], 30⟩

theorem line1622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1002079954 9663676416 :=
  path (face J) hinv route1622 (by decide +kernel)

/-- n = 870214 (mod 8388608): B = 1002486610 (mod 9663676416), clock 30, endpoint 120570221 + 1162261467 z. -/
def route1623 : Chain :=
  ⟨⟨1002486610, 9663676416⟩, 30, [], 30⟩

theorem line1623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1002486610 9663676416 :=
  path (face J) hinv route1623 (by decide +kernel)

/-- n = 870465 (mod 8388608): B = 1002775762 (mod 9663676416), clock 30, endpoint 120604994 + 1162261467 z. -/
def route1624 : Chain :=
  ⟨⟨1002775762, 9663676416⟩, 30, [], 30⟩

theorem line1624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1002775762 9663676416 :=
  path (face J) hinv route1624 (by decide +kernel)

/-- n = 870605 (mod 8388608): B = 1002937042 (mod 9663676416), clock 30, endpoint 120624392 + 1162261467 z. -/
def route1625 : Chain :=
  ⟨⟨1002937042, 9663676416⟩, 30, [], 30⟩

theorem line1625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1002937042 9663676416 :=
  path (face J) hinv route1625 (by decide +kernel)

/-- n = 871057 (mod 8388608): B = 1003457746 (mod 9663676416), clock 30, endpoint 13409669 + 129140163 z. -/
def route1626 : Chain :=
  ⟨⟨1003457746, 9663676416⟩, 30, [], 30⟩

theorem line1626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1003457746 9663676416 :=
  path (face J) hinv route1626 (by decide +kernel)

/-- n = 871171 (mod 8388608): B = 1003589074 (mod 9663676416), clock 30, endpoint 13411424 + 129140163 z. -/
def route1627 : Chain :=
  ⟨⟨1003589074, 9663676416⟩, 30, [], 30⟩

theorem line1627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1003589074 9663676416 :=
  path (face J) hinv route1627 (by decide +kernel)

/-- n = 871530 (mod 8388608): B = 1004002642 (mod 9663676416), clock 30, endpoint 120752552 + 1162261467 z. -/
def route1628 : Chain :=
  ⟨⟨1004002642, 9663676416⟩, 30, [], 30⟩

theorem line1628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1004002642 9663676416 :=
  path (face J) hinv route1628 (by decide +kernel)

/-- n = 871589 (mod 8388608): B = 1004070610 (mod 9663676416), clock 30, endpoint 13417859 + 129140163 z. -/
def route1629 : Chain :=
  ⟨⟨1004070610, 9663676416⟩, 30, [], 30⟩

theorem line1629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1004070610 9663676416 :=
  path (face J) hinv route1629 (by decide +kernel)

/-- n = 871839 (mod 8388608): B = 1004358610 (mod 9663676416), clock 30, endpoint 120795365 + 1162261467 z. -/
def route1630 : Chain :=
  ⟨⟨1004358610, 9663676416⟩, 30, [], 30⟩

theorem line1630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1004358610 9663676416 :=
  path (face J) hinv route1630 (by decide +kernel)

/-- n = 872187 (mod 8388608): B = 1004759506 (mod 9663676416), clock 30, endpoint 13427066 + 129140163 z. -/
def route1631 : Chain :=
  ⟨⟨1004759506, 9663676416⟩, 30, [], 30⟩

theorem line1631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1004759506 9663676416 :=
  path (face J) hinv route1631 (by decide +kernel)

/-- n = 872615 (mod 8388608): B = 1005252562 (mod 9663676416), clock 30, endpoint 13433654 + 129140163 z. -/
def route1632 : Chain :=
  ⟨⟨1005252562, 9663676416⟩, 30, [], 30⟩

theorem line1632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1005252562 9663676416 :=
  path (face J) hinv route1632 (by decide +kernel)

/-- n = 873043 (mod 8388608): B = 1005745618 (mod 9663676416), clock 30, endpoint 40320728 + 387420489 z. -/
def route1633 : Chain :=
  ⟨⟨1005745618, 9663676416⟩, 30, [], 30⟩

theorem line1633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1005745618 9663676416 :=
  path (face J) hinv route1633 (by decide +kernel)

/-- n = 873876 (mod 8388608): B = 1006705234 (mod 9663676416), clock 30, endpoint 121077596 + 1162261467 z. -/
def route1634 : Chain :=
  ⟨⟨1006705234, 9663676416⟩, 30, [], 30⟩

theorem line1634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1006705234 9663676416 :=
  path (face J) hinv route1634 (by decide +kernel)

/-- n = 873914 (mod 8388608): B = 1006749010 (mod 9663676416), clock 30, endpoint 121082861 + 1162261467 z. -/
def route1635 : Chain :=
  ⟨⟨1006749010, 9663676416⟩, 30, [], 30⟩

theorem line1635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1006749010 9663676416 :=
  path (face J) hinv route1635 (by decide +kernel)

/-- n = 874203 (mod 8388608): B = 1007081938 (mod 9663676416), clock 30, endpoint 4486034 + 43046721 z. -/
def route1636 : Chain :=
  ⟨⟨1007081938, 9663676416⟩, 30, [], 30⟩

theorem line1636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1007081938 9663676416 :=
  path (face J) hinv route1636 (by decide +kernel)

/-- n = 874261 (mod 8388608): B = 1007148754 (mod 9663676416), clock 30, endpoint 40376981 + 387420489 z. -/
def route1637 : Chain :=
  ⟨⟨1007148754, 9663676416⟩, 30, [], 30⟩

theorem line1637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1007148754 9663676416 :=
  path (face J) hinv route1637 (by decide +kernel)

/-- n = 874603 (mod 8388608): B = 1007542738 (mod 9663676416), clock 30, endpoint 40392776 + 387420489 z. -/
def route1638 : Chain :=
  ⟨⟨1007542738, 9663676416⟩, 30, [], 30⟩

theorem line1638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1007542738 9663676416 :=
  path (face J) hinv route1638 (by decide +kernel)

/-- n = 874809 (mod 8388608): B = 1007780050 (mod 9663676416), clock 30, endpoint 40402289 + 387420489 z. -/
def route1639 : Chain :=
  ⟨⟨1007780050, 9663676416⟩, 30, [], 30⟩

theorem line1639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1007780050 9663676416 :=
  path (face J) hinv route1639 (by decide +kernel)

/-- n = 874885 (mod 8388608): B = 1007867602 (mod 9663676416), clock 30, endpoint 40405799 + 387420489 z. -/
def route1640 : Chain :=
  ⟨⟨1007867602, 9663676416⟩, 30, [], 30⟩

theorem line1640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1007867602 9663676416 :=
  path (face J) hinv route1640 (by decide +kernel)

/-- n = 874915 (mod 8388608): B = 1007902162 (mod 9663676416), clock 30, endpoint 4489688 + 43046721 z. -/
def route1641 : Chain :=
  ⟨⟨1007902162, 9663676416⟩, 30, [], 30⟩

theorem line1641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1007902162 9663676416 :=
  path (face J) hinv route1641 (by decide +kernel)

/-- n = 875174 (mod 8388608): B = 1008200530 (mod 9663676416), clock 30, endpoint 40419146 + 387420489 z. -/
def route1642 : Chain :=
  ⟨⟨1008200530, 9663676416⟩, 30, [], 30⟩

theorem line1642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1008200530 9663676416 :=
  path (face J) hinv route1642 (by decide +kernel)

/-- n = 875287 (mod 8388608): B = 1008330706 (mod 9663676416), clock 30, endpoint 40424366 + 387420489 z. -/
def route1643 : Chain :=
  ⟨⟨1008330706, 9663676416⟩, 30, [], 30⟩

theorem line1643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1008330706 9663676416 :=
  path (face J) hinv route1643 (by decide +kernel)

/-- n = 875646 (mod 8388608): B = 1008744274 (mod 9663676416), clock 30, endpoint 121322834 + 1162261467 z. -/
def route1644 : Chain :=
  ⟨⟨1008744274, 9663676416⟩, 30, [], 30⟩

theorem line1644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1008744274 9663676416 :=
  path (face J) hinv route1644 (by decide +kernel)

/-- n = 876277 (mod 8388608): B = 1009471186 (mod 9663676416), clock 30, endpoint 13490030 + 129140163 z. -/
def route1645 : Chain :=
  ⟨⟨1009471186, 9663676416⟩, 30, [], 30⟩

theorem line1645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1009471186 9663676416 :=
  path (face J) hinv route1645 (by decide +kernel)

/-- n = 876390 (mod 8388608): B = 1009601362 (mod 9663676416), clock 30, endpoint 40475306 + 387420489 z. -/
def route1646 : Chain :=
  ⟨⟨1009601362, 9663676416⟩, 30, [], 30⟩

theorem line1646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1009601362 9663676416 :=
  path (face J) hinv route1646 (by decide +kernel)

/-- n = 877215 (mod 8388608): B = 1010551762 (mod 9663676416), clock 30, endpoint 121540223 + 1162261467 z. -/
def route1647 : Chain :=
  ⟨⟨1010551762, 9663676416⟩, 30, [], 30⟩

theorem line1647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1010551762 9663676416 :=
  path (face J) hinv route1647 (by decide +kernel)

/-- n = 877296 (mod 8388608): B = 1010645074 (mod 9663676416), clock 30, endpoint 13505717 + 129140163 z. -/
def route1648 : Chain :=
  ⟨⟨1010645074, 9663676416⟩, 30, [], 30⟩

theorem line1648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1010645074 9663676416 :=
  path (face J) hinv route1648 (by decide +kernel)

/-- n = 877417 (mod 8388608): B = 1010784466 (mod 9663676416), clock 30, endpoint 121568210 + 1162261467 z. -/
def route1649 : Chain :=
  ⟨⟨1010784466, 9663676416⟩, 30, [], 30⟩

theorem line1649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1010784466 9663676416 :=
  path (face J) hinv route1649 (by decide +kernel)

/-- n = 877747 (mod 8388608): B = 1011164626 (mod 9663676416), clock 30, endpoint 121613933 + 1162261467 z. -/
def route1650 : Chain :=
  ⟨⟨1011164626, 9663676416⟩, 30, [], 30⟩

theorem line1650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1011164626 9663676416 :=
  path (face J) hinv route1650 (by decide +kernel)

/-- n = 878096 (mod 8388608): B = 1011566674 (mod 9663676416), clock 30, endpoint 121662287 + 1162261467 z. -/
def route1651 : Chain :=
  ⟨⟨1011566674, 9663676416⟩, 30, [], 30⟩

theorem line1651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1011566674 9663676416 :=
  path (face J) hinv route1651 (by decide +kernel)

/-- n = 878387 (mod 8388608): B = 1011901906 (mod 9663676416), clock 30, endpoint 365107817 + 3486784401 z. -/
def route1652 : Chain :=
  ⟨⟨1011901906, 9663676416⟩, 30, [], 30⟩

theorem line1652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1011901906 9663676416 :=
  path (face J) hinv route1652 (by decide +kernel)

/-- n = 878554 (mod 8388608): B = 1012094290 (mod 9663676416), clock 30, endpoint 365177231 + 3486784401 z. -/
def route1653 : Chain :=
  ⟨⟨1012094290, 9663676416⟩, 30, [], 30⟩

theorem line1653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1012094290 9663676416 :=
  path (face J) hinv route1653 (by decide +kernel)

/-- n = 878974 (mod 8388608): B = 1012578130 (mod 9663676416), clock 30, endpoint 40594646 + 387420489 z. -/
def route1654 : Chain :=
  ⟨⟨1012578130, 9663676416⟩, 30, [], 30⟩

theorem line1654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1012578130 9663676416 :=
  path (face J) hinv route1654 (by decide +kernel)

/-- n = 879077 (mod 8388608): B = 1012696786 (mod 9663676416), clock 30, endpoint 121798208 + 1162261467 z. -/
def route1655 : Chain :=
  ⟨⟨1012696786, 9663676416⟩, 30, [], 30⟩

theorem line1655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1012696786 9663676416 :=
  path (face J) hinv route1655 (by decide +kernel)

/-- n = 879470 (mod 8388608): B = 1013149522 (mod 9663676416), clock 30, endpoint 121852658 + 1162261467 z. -/
def route1656 : Chain :=
  ⟨⟨1013149522, 9663676416⟩, 30, [], 30⟩

theorem line1656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1013149522 9663676416 :=
  path (face J) hinv route1656 (by decide +kernel)

/-- n = 879795 (mod 8388608): B = 1013523922 (mod 9663676416), clock 30, endpoint 40632563 + 387420489 z. -/
def route1657 : Chain :=
  ⟨⟨1013523922, 9663676416⟩, 30, [], 30⟩

theorem line1657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1013523922 9663676416 :=
  path (face J) hinv route1657 (by decide +kernel)

/-- n = 879926 (mod 8388608): B = 1013674834 (mod 9663676416), clock 30, endpoint 121915838 + 1162261467 z. -/
def route1658 : Chain :=
  ⟨⟨1013674834, 9663676416⟩, 30, [], 30⟩

theorem line1658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1013674834 9663676416 :=
  path (face J) hinv route1658 (by decide +kernel)

/-- n = 880062 (mod 8388608): B = 1013831506 (mod 9663676416), clock 30, endpoint 121934681 + 1162261467 z. -/
def route1659 : Chain :=
  ⟨⟨1013831506, 9663676416⟩, 30, [], 30⟩

theorem line1659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1013831506 9663676416 :=
  path (face J) hinv route1659 (by decide +kernel)

/-- n = 880772 (mod 8388608): B = 1014649426 (mod 9663676416), clock 30, endpoint 122033054 + 1162261467 z. -/
def route1660 : Chain :=
  ⟨⟨1014649426, 9663676416⟩, 30, [], 30⟩

theorem line1660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1014649426 9663676416 :=
  path (face J) hinv route1660 (by decide +kernel)

/-- n = 880817 (mod 8388608): B = 1014701266 (mod 9663676416), clock 30, endpoint 122039288 + 1162261467 z. -/
def route1661 : Chain :=
  ⟨⟨1014701266, 9663676416⟩, 30, [], 30⟩

theorem line1661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1014701266 9663676416 :=
  path (face J) hinv route1661 (by decide +kernel)

/-- n = 881474 (mod 8388608): B = 1015458130 (mod 9663676416), clock 30, endpoint 122130317 + 1162261467 z. -/
def route1662 : Chain :=
  ⟨⟨1015458130, 9663676416⟩, 30, [], 30⟩

theorem line1662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1015458130 9663676416 :=
  path (face J) hinv route1662 (by decide +kernel)

/-- n = 881702 (mod 8388608): B = 1015720786 (mod 9663676416), clock 30, endpoint 122161907 + 1162261467 z. -/
def route1663 : Chain :=
  ⟨⟨1015720786, 9663676416⟩, 30, [], 30⟩

theorem line1663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1015720786 9663676416 :=
  path (face J) hinv route1663 (by decide +kernel)

/-- n = 883049 (mod 8388608): B = 1017272530 (mod 9663676416), clock 30, endpoint 122348537 + 1162261467 z. -/
def route1664 : Chain :=
  ⟨⟨1017272530, 9663676416⟩, 30, [], 30⟩

theorem line1664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1017272530 9663676416 :=
  path (face J) hinv route1664 (by decide +kernel)

/-- n = 883155 (mod 8388608): B = 1017394642 (mod 9663676416), clock 30, endpoint 367089671 + 3486784401 z. -/
def route1665 : Chain :=
  ⟨⟨1017394642, 9663676416⟩, 30, [], 30⟩

theorem line1665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1017394642 9663676416 :=
  path (face J) hinv route1665 (by decide +kernel)

/-- n = 883459 (mod 8388608): B = 1017744850 (mod 9663676416), clock 30, endpoint 367216031 + 3486784401 z. -/
def route1666 : Chain :=
  ⟨⟨1017744850, 9663676416⟩, 30, [], 30⟩

theorem line1666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1017744850 9663676416 :=
  path (face J) hinv route1666 (by decide +kernel)

/-- n = 883717 (mod 8388608): B = 1018042066 (mod 9663676416), clock 30, endpoint 40813697 + 387420489 z. -/
def route1667 : Chain :=
  ⟨⟨1018042066, 9663676416⟩, 30, [], 30⟩

theorem line1667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1018042066 9663676416 :=
  path (face J) hinv route1667 (by decide +kernel)

/-- n = 884010 (mod 8388608): B = 1018379602 (mod 9663676416), clock 30, endpoint 122481686 + 1162261467 z. -/
def route1668 : Chain :=
  ⟨⟨1018379602, 9663676416⟩, 30, [], 30⟩

theorem line1668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1018379602 9663676416 :=
  path (face J) hinv route1668 (by decide +kernel)

/-- n = 884466 (mod 8388608): B = 1018904914 (mod 9663676416), clock 30, endpoint 122544866 + 1162261467 z. -/
def route1669 : Chain :=
  ⟨⟨1018904914, 9663676416⟩, 30, [], 30⟩

theorem line1669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1018904914 9663676416 :=
  path (face J) hinv route1669 (by decide +kernel)

/-- n = 884563 (mod 8388608): B = 1019016658 (mod 9663676416), clock 30, endpoint 4539197 + 43046721 z. -/
def route1670 : Chain :=
  ⟨⟨1019016658, 9663676416⟩, 30, [], 30⟩

theorem line1670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1019016658 9663676416 :=
  path (face J) hinv route1670 (by decide +kernel)

/-- n = 884583 (mod 8388608): B = 1019039698 (mod 9663676416), clock 30, endpoint 40853693 + 387420489 z. -/
def route1671 : Chain :=
  ⟨⟨1019039698, 9663676416⟩, 30, [], 30⟩

theorem line1671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1019039698 9663676416 :=
  path (face J) hinv route1671 (by decide +kernel)

/-- n = 884591 (mod 8388608): B = 1019048914 (mod 9663676416), clock 30, endpoint 40854062 + 387420489 z. -/
def route1672 : Chain :=
  ⟨⟨1019048914, 9663676416⟩, 30, [], 30⟩

theorem line1672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1019048914 9663676416 :=
  path (face J) hinv route1672 (by decide +kernel)

/-- n = 884595 (mod 8388608): B = 1019053522 (mod 9663676416), clock 30, endpoint 122562740 + 1162261467 z. -/
def route1673 : Chain :=
  ⟨⟨1019053522, 9663676416⟩, 30, [], 30⟩

theorem line1673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1019053522 9663676416 :=
  path (face J) hinv route1673 (by decide +kernel)

/-- n = 884626 (mod 8388608): B = 1019089234 (mod 9663676416), clock 30, endpoint 367701101 + 3486784401 z. -/
def route1674 : Chain :=
  ⟨⟨1019089234, 9663676416⟩, 30, [], 30⟩

theorem line1674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1019089234 9663676416 :=
  path (face J) hinv route1674 (by decide +kernel)

/-- n = 884630 (mod 8388608): B = 1019093842 (mod 9663676416), clock 30, endpoint 122567588 + 1162261467 z. -/
def route1675 : Chain :=
  ⟨⟨1019093842, 9663676416⟩, 30, [], 30⟩

theorem line1675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1019093842 9663676416 :=
  path (face J) hinv route1675 (by decide +kernel)

/-- n = 884689 (mod 8388608): B = 1019161810 (mod 9663676416), clock 30, endpoint 122575763 + 1162261467 z. -/
def route1676 : Chain :=
  ⟨⟨1019161810, 9663676416⟩, 30, [], 30⟩

theorem line1676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1019161810 9663676416 :=
  path (face J) hinv route1676 (by decide +kernel)

/-- n = 884699 (mod 8388608): B = 1019173330 (mod 9663676416), clock 30, endpoint 13619684 + 129140163 z. -/
def route1677 : Chain :=
  ⟨⟨1019173330, 9663676416⟩, 30, [], 30⟩

theorem line1677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1019173330 9663676416 :=
  path (face J) hinv route1677 (by decide +kernel)

/-- n = 884709 (mod 8388608): B = 1019184850 (mod 9663676416), clock 30, endpoint 122578535 + 1162261467 z. -/
def route1678 : Chain :=
  ⟨⟨1019184850, 9663676416⟩, 30, [], 30⟩

theorem line1678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1019184850 9663676416 :=
  path (face J) hinv route1678 (by decide +kernel)

/-- n = 884803 (mod 8388608): B = 1019293138 (mod 9663676416), clock 30, endpoint 122591558 + 1162261467 z. -/
def route1679 : Chain :=
  ⟨⟨1019293138, 9663676416⟩, 30, [], 30⟩

theorem line1679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1019293138 9663676416 :=
  path (face J) hinv route1679 (by decide +kernel)

/-- n = 884971 (mod 8388608): B = 1019486674 (mod 9663676416), clock 30, endpoint 40871612 + 387420489 z. -/
def route1680 : Chain :=
  ⟨⟨1019486674, 9663676416⟩, 30, [], 30⟩

theorem line1680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1019486674 9663676416 :=
  path (face J) hinv route1680 (by decide +kernel)

/-- n = 884975 (mod 8388608): B = 1019491282 (mod 9663676416), clock 30, endpoint 122615390 + 1162261467 z. -/
def route1681 : Chain :=
  ⟨⟨1019491282, 9663676416⟩, 30, [], 30⟩

theorem line1681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1019491282 9663676416 :=
  path (face J) hinv route1681 (by decide +kernel)

/-- n = 885146 (mod 8388608): B = 1019688274 (mod 9663676416), clock 30, endpoint 40879694 + 387420489 z. -/
def route1682 : Chain :=
  ⟨⟨1019688274, 9663676416⟩, 30, [], 30⟩

theorem line1682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1019688274 9663676416 :=
  path (face J) hinv route1682 (by decide +kernel)

/-- n = 885267 (mod 8388608): B = 1019827666 (mod 9663676416), clock 30, endpoint 40885283 + 387420489 z. -/
def route1683 : Chain :=
  ⟨⟨1019827666, 9663676416⟩, 30, [], 30⟩

theorem line1683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1019827666 9663676416 :=
  path (face J) hinv route1683 (by decide +kernel)

/-- n = 885611 (mod 8388608): B = 1020223954 (mod 9663676416), clock 30, endpoint 13633724 + 129140163 z. -/
def route1684 : Chain :=
  ⟨⟨1020223954, 9663676416⟩, 30, [], 30⟩

theorem line1684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1020223954 9663676416 :=
  path (face J) hinv route1684 (by decide +kernel)

/-- n = 885710 (mod 8388608): B = 1020338002 (mod 9663676416), clock 30, endpoint 122717225 + 1162261467 z. -/
def route1685 : Chain :=
  ⟨⟨1020338002, 9663676416⟩, 30, [], 30⟩

theorem line1685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1020338002 9663676416 :=
  path (face J) hinv route1685 (by decide +kernel)

/-- n = 885967 (mod 8388608): B = 1020634066 (mod 9663676416), clock 30, endpoint 13639205 + 129140163 z. -/
def route1686 : Chain :=
  ⟨⟨1020634066, 9663676416⟩, 30, [], 30⟩

theorem line1686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1020634066 9663676416 :=
  path (face J) hinv route1686 (by decide +kernel)

/-- n = 885977 (mod 8388608): B = 1020645586 (mod 9663676416), clock 30, endpoint 13639358 + 129140163 z. -/
def route1687 : Chain :=
  ⟨⟨1020645586, 9663676416⟩, 30, [], 30⟩

theorem line1687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1020645586 9663676416 :=
  path (face J) hinv route1687 (by decide +kernel)

/-- n = 886179 (mod 8388608): B = 1020878290 (mod 9663676416), clock 30, endpoint 40927403 + 387420489 z. -/
def route1688 : Chain :=
  ⟨⟨1020878290, 9663676416⟩, 30, [], 30⟩

theorem line1688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1020878290 9663676416 :=
  path (face J) hinv route1688 (by decide +kernel)

/-- n = 886377 (mod 8388608): B = 1021106386 (mod 9663676416), clock 30, endpoint 40936547 + 387420489 z. -/
def route1689 : Chain :=
  ⟨⟨1021106386, 9663676416⟩, 30, [], 30⟩

theorem line1689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1021106386 9663676416 :=
  path (face J) hinv route1689 (by decide +kernel)

/-- n = 886495 (mod 8388608): B = 1021242322 (mod 9663676416), clock 30, endpoint 122825990 + 1162261467 z. -/
def route1690 : Chain :=
  ⟨⟨1021242322, 9663676416⟩, 30, [], 30⟩

theorem line1690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1021242322 9663676416 :=
  path (face J) hinv route1690 (by decide +kernel)

/-- n = 886612 (mod 8388608): B = 1021377106 (mod 9663676416), clock 30, endpoint 122842199 + 1162261467 z. -/
def route1691 : Chain :=
  ⟨⟨1021377106, 9663676416⟩, 30, [], 30⟩

theorem line1691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1021377106 9663676416 :=
  path (face J) hinv route1691 (by decide +kernel)

/-- n = 886709 (mod 8388608): B = 1021488850 (mod 9663676416), clock 30, endpoint 40951880 + 387420489 z. -/
def route1692 : Chain :=
  ⟨⟨1021488850, 9663676416⟩, 30, [], 30⟩

theorem line1692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1021488850 9663676416 :=
  path (face J) hinv route1692 (by decide +kernel)

/-- n = 887198 (mod 8388608): B = 1022052178 (mod 9663676416), clock 30, endpoint 40974464 + 387420489 z. -/
def route1693 : Chain :=
  ⟨⟨1022052178, 9663676416⟩, 30, [], 30⟩

theorem line1693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1022052178 9663676416 :=
  path (face J) hinv route1693 (by decide +kernel)

/-- n = 887975 (mod 8388608): B = 1022947282 (mod 9663676416), clock 30, endpoint 123031046 + 1162261467 z. -/
def route1694 : Chain :=
  ⟨⟨1022947282, 9663676416⟩, 30, [], 30⟩

theorem line1694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1022947282 9663676416 :=
  path (face J) hinv route1694 (by decide +kernel)

/-- n = 888051 (mod 8388608): B = 1023034834 (mod 9663676416), clock 30, endpoint 123041576 + 1162261467 z. -/
def route1695 : Chain :=
  ⟨⟨1023034834, 9663676416⟩, 30, [], 30⟩

theorem line1695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1023034834 9663676416 :=
  path (face J) hinv route1695 (by decide +kernel)

/-- n = 888127 (mod 8388608): B = 1023122386 (mod 9663676416), clock 30, endpoint 123052106 + 1162261467 z. -/
def route1696 : Chain :=
  ⟨⟨1023122386, 9663676416⟩, 30, [], 30⟩

theorem line1696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1023122386 9663676416 :=
  path (face J) hinv route1696 (by decide +kernel)

/-- n = 888269 (mod 8388608): B = 1023285970 (mod 9663676416), clock 30, endpoint 41023928 + 387420489 z. -/
def route1697 : Chain :=
  ⟨⟨1023285970, 9663676416⟩, 30, [], 30⟩

theorem line1697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1023285970 9663676416 :=
  path (face J) hinv route1697 (by decide +kernel)

/-- n = 888383 (mod 8388608): B = 1023417298 (mod 9663676416), clock 30, endpoint 41029193 + 387420489 z. -/
def route1698 : Chain :=
  ⟨⟨1023417298, 9663676416⟩, 30, [], 30⟩

theorem line1698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1023417298 9663676416 :=
  path (face J) hinv route1698 (by decide +kernel)

/-- n = 888485 (mod 8388608): B = 1023534802 (mod 9663676416), clock 30, endpoint 13677968 + 129140163 z. -/
def route1699 : Chain :=
  ⟨⟨1023534802, 9663676416⟩, 30, [], 30⟩

theorem line1699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1023534802 9663676416 :=
  path (face J) hinv route1699 (by decide +kernel)

/-- n = 888599 (mod 8388608): B = 1023666130 (mod 9663676416), clock 30, endpoint 13679723 + 129140163 z. -/
def route1700 : Chain :=
  ⟨⟨1023666130, 9663676416⟩, 30, [], 30⟩

theorem line1700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1023666130 9663676416 :=
  path (face J) hinv route1700 (by decide +kernel)

/-- n = 889691 (mod 8388608): B = 1024924114 (mod 9663676416), clock 30, endpoint 41089601 + 387420489 z. -/
def route1701 : Chain :=
  ⟨⟨1024924114, 9663676416⟩, 30, [], 30⟩

theorem line1701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1024924114 9663676416 :=
  path (face J) hinv route1701 (by decide +kernel)

/-- n = 889744 (mod 8388608): B = 1024985170 (mod 9663676416), clock 30, endpoint 41092049 + 387420489 z. -/
def route1702 : Chain :=
  ⟨⟨1024985170, 9663676416⟩, 30, [], 30⟩

theorem line1702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1024985170 9663676416 :=
  path (face J) hinv route1702 (by decide +kernel)

/-- n = 890072 (mod 8388608): B = 1025363026 (mod 9663676416), clock 30, endpoint 123321590 + 1162261467 z. -/
def route1703 : Chain :=
  ⟨⟨1025363026, 9663676416⟩, 30, [], 30⟩

theorem line1703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1025363026 9663676416 :=
  path (face J) hinv route1703 (by decide +kernel)

/-- n = 890142 (mod 8388608): B = 1025443666 (mod 9663676416), clock 30, endpoint 4567826 + 43046721 z. -/
def route1704 : Chain :=
  ⟨⟨1025443666, 9663676416⟩, 30, [], 30⟩

theorem line1704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1025443666 9663676416 :=
  path (face J) hinv route1704 (by decide +kernel)

/-- n = 890298 (mod 8388608): B = 1025623378 (mod 9663676416), clock 30, endpoint 370058708 + 3486784401 z. -/
def route1705 : Chain :=
  ⟨⟨1025623378, 9663676416⟩, 30, [], 30⟩

theorem line1705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1025623378 9663676416 :=
  path (face J) hinv route1705 (by decide +kernel)

/-- n = 890354 (mod 8388608): B = 1025687890 (mod 9663676416), clock 30, endpoint 123360662 + 1162261467 z. -/
def route1706 : Chain :=
  ⟨⟨1025687890, 9663676416⟩, 30, [], 30⟩

theorem line1706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1025687890 9663676416 :=
  path (face J) hinv route1706 (by decide +kernel)

/-- n = 890463 (mod 8388608): B = 1025813458 (mod 9663676416), clock 30, endpoint 123375764 + 1162261467 z. -/
def route1707 : Chain :=
  ⟨⟨1025813458, 9663676416⟩, 30, [], 30⟩

theorem line1707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1025813458 9663676416 :=
  path (face J) hinv route1707 (by decide +kernel)

/-- n = 890747 (mod 8388608): B = 1026140626 (mod 9663676416), clock 30, endpoint 4570931 + 43046721 z. -/
def route1708 : Chain :=
  ⟨⟨1026140626, 9663676416⟩, 30, [], 30⟩

theorem line1708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1026140626 9663676416 :=
  path (face J) hinv route1708 (by decide +kernel)

/-- n = 890858 (mod 8388608): B = 1026268498 (mod 9663676416), clock 30, endpoint 123430493 + 1162261467 z. -/
def route1709 : Chain :=
  ⟨⟨1026268498, 9663676416⟩, 30, [], 30⟩

theorem line1709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1026268498 9663676416 :=
  path (face J) hinv route1709 (by decide +kernel)

/-- n = 891107 (mod 8388608): B = 1026555346 (mod 9663676416), clock 30, endpoint 13718333 + 129140163 z. -/
def route1710 : Chain :=
  ⟨⟨1026555346, 9663676416⟩, 30, [], 30⟩

theorem line1710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1026555346 9663676416 :=
  path (face J) hinv route1710 (by decide +kernel)

/-- n = 891119 (mod 8388608): B = 1026569170 (mod 9663676416), clock 30, endpoint 41155553 + 387420489 z. -/
def route1711 : Chain :=
  ⟨⟨1026569170, 9663676416⟩, 30, [], 30⟩

theorem line1711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1026569170 9663676416 :=
  path (face J) hinv route1711 (by decide +kernel)

/-- n = 891390 (mod 8388608): B = 1026881362 (mod 9663676416), clock 30, endpoint 123504203 + 1162261467 z. -/
def route1712 : Chain :=
  ⟨⟨1026881362, 9663676416⟩, 30, [], 30⟩

theorem line1712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1026881362 9663676416 :=
  path (face J) hinv route1712 (by decide +kernel)

/-- n = 891646 (mod 8388608): B = 1027176274 (mod 9663676416), clock 30, endpoint 123539672 + 1162261467 z. -/
def route1713 : Chain :=
  ⟨⟨1027176274, 9663676416⟩, 30, [], 30⟩

theorem line1713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1027176274 9663676416 :=
  path (face J) hinv route1713 (by decide +kernel)

/-- n = 891864 (mod 8388608): B = 1027427410 (mod 9663676416), clock 30, endpoint 123569876 + 1162261467 z. -/
def route1714 : Chain :=
  ⟨⟨1027427410, 9663676416⟩, 30, [], 30⟩

theorem line1714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1027427410 9663676416 :=
  path (face J) hinv route1714 (by decide +kernel)

/-- n = 891966 (mod 8388608): B = 1027544914 (mod 9663676416), clock 30, endpoint 4577186 + 43046721 z. -/
def route1715 : Chain :=
  ⟨⟨1027544914, 9663676416⟩, 30, [], 30⟩

theorem line1715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1027544914 9663676416 :=
  path (face J) hinv route1715 (by decide +kernel)

/-- n = 892298 (mod 8388608): B = 1027927378 (mod 9663676416), clock 30, endpoint 41210003 + 387420489 z. -/
def route1716 : Chain :=
  ⟨⟨1027927378, 9663676416⟩, 30, [], 30⟩

theorem line1716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1027927378 9663676416 :=
  path (face J) hinv route1716 (by decide +kernel)

/-- n = 892439 (mod 8388608): B = 1028089810 (mod 9663676416), clock 30, endpoint 123649544 + 1162261467 z. -/
def route1717 : Chain :=
  ⟨⟨1028089810, 9663676416⟩, 30, [], 30⟩

theorem line1717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1028089810 9663676416 :=
  path (face J) hinv route1717 (by decide +kernel)

/-- n = 893059 (mod 8388608): B = 1028804050 (mod 9663676416), clock 30, endpoint 123735446 + 1162261467 z. -/
def route1718 : Chain :=
  ⟨⟨1028804050, 9663676416⟩, 30, [], 30⟩

theorem line1718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1028804050 9663676416 :=
  path (face J) hinv route1718 (by decide +kernel)

/-- n = 893107 (mod 8388608): B = 1028859346 (mod 9663676416), clock 30, endpoint 123742100 + 1162261467 z. -/
def route1719 : Chain :=
  ⟨⟨1028859346, 9663676416⟩, 30, [], 30⟩

theorem line1719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1028859346 9663676416 :=
  path (face J) hinv route1719 (by decide +kernel)

/-- n = 894666 (mod 8388608): B = 1030655314 (mod 9663676416), clock 30, endpoint 123958100 + 1162261467 z. -/
def route1720 : Chain :=
  ⟨⟨1030655314, 9663676416⟩, 30, [], 30⟩

theorem line1720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1030655314 9663676416 :=
  path (face J) hinv route1720 (by decide +kernel)

/-- n = 894974 (mod 8388608): B = 1031010130 (mod 9663676416), clock 30, endpoint 3348020891 + 31381059609 z. -/
def route1721 : Chain :=
  ⟨⟨1031010130, 9663676416⟩, 30, [], 30⟩

theorem line1721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1031010130 9663676416 :=
  path (face J) hinv route1721 (by decide +kernel)

/-- n = 895416 (mod 8388608): B = 1031519314 (mod 9663676416), clock 30, endpoint 124062014 + 1162261467 z. -/
def route1722 : Chain :=
  ⟨⟨1031519314, 9663676416⟩, 30, [], 30⟩

theorem line1722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1031519314 9663676416 :=
  path (face J) hinv route1722 (by decide +kernel)

/-- n = 896092 (mod 8388608): B = 1032298066 (mod 9663676416), clock 30, endpoint 13795076 + 129140163 z. -/
def route1723 : Chain :=
  ⟨⟨1032298066, 9663676416⟩, 30, [], 30⟩

theorem line1723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1032298066 9663676416 :=
  path (face J) hinv route1723 (by decide +kernel)

/-- n = 896152 (mod 8388608): B = 1032367186 (mod 9663676416), clock 30, endpoint 372491966 + 3486784401 z. -/
def route1724 : Chain :=
  ⟨⟨1032367186, 9663676416⟩, 30, [], 30⟩

theorem line1724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1032367186 9663676416 :=
  path (face J) hinv route1724 (by decide +kernel)

/-- n = 896855 (mod 8388608): B = 1033177042 (mod 9663676416), clock 30, endpoint 1118352521 + 10460353203 z. -/
def route1725 : Chain :=
  ⟨⟨1033177042, 9663676416⟩, 30, [], 30⟩

theorem line1725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1033177042 9663676416 :=
  path (face J) hinv route1725 (by decide +kernel)

/-- n = 896919 (mod 8388608): B = 1033250770 (mod 9663676416), clock 30, endpoint 372810782 + 3486784401 z. -/
def route1726 : Chain :=
  ⟨⟨1033250770, 9663676416⟩, 30, [], 30⟩

theorem line1726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1033250770 9663676416 :=
  path (face J) hinv route1726 (by decide +kernel)

/-- n = 897332 (mod 8388608): B = 1033726546 (mod 9663676416), clock 30, endpoint 13814165 + 129140163 z. -/
def route1727 : Chain :=
  ⟨⟨1033726546, 9663676416⟩, 30, [], 30⟩

theorem line1727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1033726546 9663676416 :=
  path (face J) hinv route1727 (by decide +kernel)

/-- n = 897554 (mod 8388608): B = 1033982290 (mod 9663676416), clock 30, endpoint 373074716 + 3486784401 z. -/
def route1728 : Chain :=
  ⟨⟨1033982290, 9663676416⟩, 30, [], 30⟩

theorem line1728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1033982290 9663676416 :=
  path (face J) hinv route1728 (by decide +kernel)

/-- n = 897905 (mod 8388608): B = 1034386642 (mod 9663676416), clock 30, endpoint 373220612 + 3486784401 z. -/
def route1729 : Chain :=
  ⟨⟨1034386642, 9663676416⟩, 30, [], 30⟩

theorem line1729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1034386642 9663676416 :=
  path (face J) hinv route1729 (by decide +kernel)

/-- n = 898168 (mod 8388608): B = 1034689618 (mod 9663676416), clock 30, endpoint 13827035 + 129140163 z. -/
def route1730 : Chain :=
  ⟨⟨1034689618, 9663676416⟩, 30, [], 30⟩

theorem line1730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1034689618 9663676416 :=
  path (face J) hinv route1730 (by decide +kernel)

/-- n = 898280 (mod 8388608): B = 1034818642 (mod 9663676416), clock 30, endpoint 373376486 + 3486784401 z. -/
def route1731 : Chain :=
  ⟨⟨1034818642, 9663676416⟩, 30, [], 30⟩

theorem line1731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1034818642 9663676416 :=
  path (face J) hinv route1731 (by decide +kernel)

/-- n = 898289 (mod 8388608): B = 1034829010 (mod 9663676416), clock 30, endpoint 124460075 + 1162261467 z. -/
def route1732 : Chain :=
  ⟨⟨1034829010, 9663676416⟩, 30, [], 30⟩

theorem line1732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1034829010 9663676416 :=
  path (face J) hinv route1732 (by decide +kernel)

/-- n = 898343 (mod 8388608): B = 1034891218 (mod 9663676416), clock 30, endpoint 4609910 + 43046721 z. -/
def route1733 : Chain :=
  ⟨⟨1034891218, 9663676416⟩, 30, [], 30⟩

theorem line1733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1034891218 9663676416 :=
  path (face J) hinv route1733 (by decide +kernel)

/-- n = 898515 (mod 8388608): B = 1035089362 (mod 9663676416), clock 30, endpoint 41497130 + 387420489 z. -/
def route1734 : Chain :=
  ⟨⟨1035089362, 9663676416⟩, 30, [], 30⟩

theorem line1734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1035089362 9663676416 :=
  path (face J) hinv route1734 (by decide +kernel)

/-- n = 898751 (mod 8388608): B = 1035361234 (mod 9663676416), clock 30, endpoint 41508029 + 387420489 z. -/
def route1735 : Chain :=
  ⟨⟨1035361234, 9663676416⟩, 30, [], 30⟩

theorem line1735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1035361234 9663676416 :=
  path (face J) hinv route1735 (by decide +kernel)

/-- n = 899213 (mod 8388608): B = 1035893458 (mod 9663676416), clock 30, endpoint 41529368 + 387420489 z. -/
def route1736 : Chain :=
  ⟨⟨1035893458, 9663676416⟩, 30, [], 30⟩

theorem line1736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1035893458 9663676416 :=
  path (face J) hinv route1736 (by decide +kernel)

/-- n = 899269 (mod 8388608): B = 1035957970 (mod 9663676416), clock 30, endpoint 4614662 + 43046721 z. -/
def route1737 : Chain :=
  ⟨⟨1035957970, 9663676416⟩, 30, [], 30⟩

theorem line1737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1035957970 9663676416 :=
  path (face J) hinv route1737 (by decide +kernel)

/-- n = 899543 (mod 8388608): B = 1036273618 (mod 9663676416), clock 30, endpoint 124633820 + 1162261467 z. -/
def route1738 : Chain :=
  ⟨⟨1036273618, 9663676416⟩, 30, [], 30⟩

theorem line1738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1036273618 9663676416 :=
  path (face J) hinv route1738 (by decide +kernel)

/-- n = 899842 (mod 8388608): B = 1036618066 (mod 9663676416), clock 30, endpoint 124675247 + 1162261467 z. -/
def route1739 : Chain :=
  ⟨⟨1036618066, 9663676416⟩, 30, [], 30⟩

theorem line1739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1036618066 9663676416 :=
  path (face J) hinv route1739 (by decide +kernel)

/-- n = 899878 (mod 8388608): B = 1036659538 (mod 9663676416), clock 30, endpoint 13853360 + 129140163 z. -/
def route1740 : Chain :=
  ⟨⟨1036659538, 9663676416⟩, 30, [], 30⟩

theorem line1740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1036659538 9663676416 :=
  path (face J) hinv route1740 (by decide +kernel)

/-- n = 899929 (mod 8388608): B = 1036718290 (mod 9663676416), clock 30, endpoint 41562434 + 387420489 z. -/
def route1741 : Chain :=
  ⟨⟨1036718290, 9663676416⟩, 30, [], 30⟩

theorem line1741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1036718290 9663676416 :=
  path (face J) hinv route1741 (by decide +kernel)

/-- n = 900005 (mod 8388608): B = 1036805842 (mod 9663676416), clock 30, endpoint 41565944 + 387420489 z. -/
def route1742 : Chain :=
  ⟨⟨1036805842, 9663676416⟩, 30, [], 30⟩

theorem line1742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1036805842 9663676416 :=
  path (face J) hinv route1742 (by decide +kernel)

/-- n = 900081 (mod 8388608): B = 1036893394 (mod 9663676416), clock 30, endpoint 41569454 + 387420489 z. -/
def route1743 : Chain :=
  ⟨⟨1036893394, 9663676416⟩, 30, [], 30⟩

theorem line1743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1036893394 9663676416 :=
  path (face J) hinv route1743 (by decide +kernel)

/-- n = 900184 (mod 8388608): B = 1037012050 (mod 9663676416), clock 30, endpoint 124722632 + 1162261467 z. -/
def route1744 : Chain :=
  ⟨⟨1037012050, 9663676416⟩, 30, [], 30⟩

theorem line1744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1037012050 9663676416 :=
  path (face J) hinv route1744 (by decide +kernel)

/-- n = 900250 (mod 8388608): B = 1037088082 (mod 9663676416), clock 30, endpoint 124731776 + 1162261467 z. -/
def route1745 : Chain :=
  ⟨⟨1037088082, 9663676416⟩, 30, [], 30⟩

theorem line1745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1037088082 9663676416 :=
  path (face J) hinv route1745 (by decide +kernel)

/-- n = 900423 (mod 8388608): B = 1037287378 (mod 9663676416), clock 30, endpoint 41585249 + 387420489 z. -/
def route1746 : Chain :=
  ⟨⟨1037287378, 9663676416⟩, 30, [], 30⟩

theorem line1746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1037287378 9663676416 :=
  path (face J) hinv route1746 (by decide +kernel)

/-- n = 900574 (mod 8388608): B = 1037461330 (mod 9663676416), clock 30, endpoint 41592224 + 387420489 z. -/
def route1747 : Chain :=
  ⟨⟨1037461330, 9663676416⟩, 30, [], 30⟩

theorem line1747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1037461330 9663676416 :=
  path (face J) hinv route1747 (by decide +kernel)

/-- n = 900871 (mod 8388608): B = 1037803474 (mod 9663676416), clock 30, endpoint 41605940 + 387420489 z. -/
def route1748 : Chain :=
  ⟨⟨1037803474, 9663676416⟩, 30, [], 30⟩

theorem line1748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1037803474 9663676416 :=
  path (face J) hinv route1748 (by decide +kernel)

/-- n = 900872 (mod 8388608): B = 1037804626 (mod 9663676416), clock 30, endpoint 374453867 + 3486784401 z. -/
def route1749 : Chain :=
  ⟨⟨1037804626, 9663676416⟩, 30, [], 30⟩

theorem line1749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1037804626 9663676416 :=
  path (face J) hinv route1749 (by decide +kernel)

/-- n = 900916 (mod 8388608): B = 1037855314 (mod 9663676416), clock 30, endpoint 41608019 + 387420489 z. -/
def route1750 : Chain :=
  ⟨⟨1037855314, 9663676416⟩, 30, [], 30⟩

theorem line1750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1037855314 9663676416 :=
  path (face J) hinv route1750 (by decide +kernel)

/-- n = 901130 (mod 8388608): B = 1038101842 (mod 9663676416), clock 30, endpoint 41617901 + 387420489 z. -/
def route1751 : Chain :=
  ⟨⟨1038101842, 9663676416⟩, 30, [], 30⟩

theorem line1751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1038101842 9663676416 :=
  path (face J) hinv route1751 (by decide +kernel)

/-- n = 901183 (mod 8388608): B = 1038162898 (mod 9663676416), clock 30, endpoint 41620349 + 387420489 z. -/
def route1752 : Chain :=
  ⟨⟨1038162898, 9663676416⟩, 30, [], 30⟩

theorem line1752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1038162898 9663676416 :=
  path (face J) hinv route1752 (by decide +kernel)

/-- n = 901624 (mod 8388608): B = 1038670930 (mod 9663676416), clock 30, endpoint 41640716 + 387420489 z. -/
def route1753 : Chain :=
  ⟨⟨1038670930, 9663676416⟩, 30, [], 30⟩

theorem line1753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1038670930 9663676416 :=
  path (face J) hinv route1753 (by decide +kernel)

/-- n = 902023 (mod 8388608): B = 1039130578 (mod 9663676416), clock 30, endpoint 124977431 + 1162261467 z. -/
def route1754 : Chain :=
  ⟨⟨1039130578, 9663676416⟩, 30, [], 30⟩

theorem line1754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1039130578 9663676416 :=
  path (face J) hinv route1754 (by decide +kernel)

/-- n = 902469 (mod 8388608): B = 1039644370 (mod 9663676416), clock 30, endpoint 13893248 + 129140163 z. -/
def route1755 : Chain :=
  ⟨⟨1039644370, 9663676416⟩, 30, [], 30⟩

theorem line1755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1039644370 9663676416 :=
  path (face J) hinv route1755 (by decide +kernel)

/-- n = 902574 (mod 8388608): B = 1039765330 (mod 9663676416), clock 30, endpoint 41684591 + 387420489 z. -/
def route1756 : Chain :=
  ⟨⟨1039765330, 9663676416⟩, 30, [], 30⟩

theorem line1756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1039765330 9663676416 :=
  path (face J) hinv route1756 (by decide +kernel)

/-- n = 902789 (mod 8388608): B = 1040013010 (mod 9663676416), clock 30, endpoint 4632725 + 43046721 z. -/
def route1757 : Chain :=
  ⟨⟨1040013010, 9663676416⟩, 30, [], 30⟩

theorem line1757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1040013010 9663676416 :=
  path (face J) hinv route1757 (by decide +kernel)

/-- n = 902931 (mod 8388608): B = 1040176594 (mod 9663676416), clock 30, endpoint 41701079 + 387420489 z. -/
def route1758 : Chain :=
  ⟨⟨1040176594, 9663676416⟩, 30, [], 30⟩

theorem line1758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1040176594 9663676416 :=
  path (face J) hinv route1758 (by decide +kernel)

/-- n = 903317 (mod 8388608): B = 1040621266 (mod 9663676416), clock 30, endpoint 41718908 + 387420489 z. -/
def route1759 : Chain :=
  ⟨⟨1040621266, 9663676416⟩, 30, [], 30⟩

theorem line1759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1040621266 9663676416 :=
  path (face J) hinv route1759 (by decide +kernel)

/-- n = 904151 (mod 8388608): B = 1041582034 (mod 9663676416), clock 30, endpoint 125272271 + 1162261467 z. -/
def route1760 : Chain :=
  ⟨⟨1041582034, 9663676416⟩, 30, [], 30⟩

theorem line1760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1041582034 9663676416 :=
  path (face J) hinv route1760 (by decide +kernel)

/-- n = 904511 (mod 8388608): B = 1041996754 (mod 9663676416), clock 30, endpoint 375966443 + 3486784401 z. -/
def route1761 : Chain :=
  ⟨⟨1041996754, 9663676416⟩, 30, [], 30⟩

theorem line1761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1041996754 9663676416 :=
  path (face J) hinv route1761 (by decide +kernel)

/-- n = 904877 (mod 8388608): B = 1042418386 (mod 9663676416), clock 30, endpoint 13930319 + 129140163 z. -/
def route1762 : Chain :=
  ⟨⟨1042418386, 9663676416⟩, 30, [], 30⟩

theorem line1762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1042418386 9663676416 :=
  path (face J) hinv route1762 (by decide +kernel)

/-- n = 905331 (mod 8388608): B = 1042941394 (mod 9663676416), clock 30, endpoint 376307282 + 3486784401 z. -/
def route1763 : Chain :=
  ⟨⟨1042941394, 9663676416⟩, 30, [], 30⟩

theorem line1763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1042941394 9663676416 :=
  path (face J) hinv route1763 (by decide +kernel)

/-- n = 905858 (mod 8388608): B = 1043548498 (mod 9663676416), clock 30, endpoint 376526333 + 3486784401 z. -/
def route1764 : Chain :=
  ⟨⟨1043548498, 9663676416⟩, 30, [], 30⟩

theorem line1764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1043548498 9663676416 :=
  path (face J) hinv route1764 (by decide +kernel)

/-- n = 905880 (mod 8388608): B = 1043573842 (mod 9663676416), clock 30, endpoint 41837276 + 387420489 z. -/
def route1765 : Chain :=
  ⟨⟨1043573842, 9663676416⟩, 30, [], 30⟩

theorem line1765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1043573842 9663676416 :=
  path (face J) hinv route1765 (by decide +kernel)

/-- n = 906186 (mod 8388608): B = 1043926354 (mod 9663676416), clock 30, endpoint 125554223 + 1162261467 z. -/
def route1766 : Chain :=
  ⟨⟨1043926354, 9663676416⟩, 30, [], 30⟩

theorem line1766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1043926354 9663676416 :=
  path (face J) hinv route1766 (by decide +kernel)

/-- n = 906359 (mod 8388608): B = 1044125650 (mod 9663676416), clock 30, endpoint 41859398 + 387420489 z. -/
def route1767 : Chain :=
  ⟨⟨1044125650, 9663676416⟩, 30, [], 30⟩

theorem line1767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1044125650 9663676416 :=
  path (face J) hinv route1767 (by decide +kernel)

/-- n = 906381 (mod 8388608): B = 1044150994 (mod 9663676416), clock 30, endpoint 41860415 + 387420489 z. -/
def route1768 : Chain :=
  ⟨⟨1044150994, 9663676416⟩, 30, [], 30⟩

theorem line1768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1044150994 9663676416 :=
  path (face J) hinv route1768 (by decide +kernel)

/-- n = 906597 (mod 8388608): B = 1044399826 (mod 9663676416), clock 30, endpoint 13956797 + 129140163 z. -/
def route1769 : Chain :=
  ⟨⟨1044399826, 9663676416⟩, 30, [], 30⟩

theorem line1769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1044399826 9663676416 :=
  path (face J) hinv route1769 (by decide +kernel)

/-- n = 906616 (mod 8388608): B = 1044421714 (mod 9663676416), clock 30, endpoint 41871269 + 387420489 z. -/
def route1770 : Chain :=
  ⟨⟨1044421714, 9663676416⟩, 30, [], 30⟩

theorem line1770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1044421714 9663676416 :=
  path (face J) hinv route1770 (by decide +kernel)

/-- n = 906761 (mod 8388608): B = 1044588754 (mod 9663676416), clock 30, endpoint 125633891 + 1162261467 z. -/
def route1771 : Chain :=
  ⟨⟨1044588754, 9663676416⟩, 30, [], 30⟩

theorem line1771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1044588754 9663676416 :=
  path (face J) hinv route1771 (by decide +kernel)

/-- n = 907146 (mod 8388608): B = 1045032274 (mod 9663676416), clock 30, endpoint 125687234 + 1162261467 z. -/
def route1772 : Chain :=
  ⟨⟨1045032274, 9663676416⟩, 30, [], 30⟩

theorem line1772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1045032274 9663676416 :=
  path (face J) hinv route1772 (by decide +kernel)

/-- n = 907222 (mod 8388608): B = 1045119826 (mod 9663676416), clock 30, endpoint 125697764 + 1162261467 z. -/
def route1773 : Chain :=
  ⟨⟨1045119826, 9663676416⟩, 30, [], 30⟩

theorem line1773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1045119826 9663676416 :=
  path (face J) hinv route1773 (by decide +kernel)

/-- n = 907590 (mod 8388608): B = 1045543762 (mod 9663676416), clock 30, endpoint 41916251 + 387420489 z. -/
def route1774 : Chain :=
  ⟨⟨1045543762, 9663676416⟩, 30, [], 30⟩

theorem line1774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1045543762 9663676416 :=
  path (face J) hinv route1774 (by decide +kernel)

/-- n = 907598 (mod 8388608): B = 1045552978 (mod 9663676416), clock 30, endpoint 41916620 + 387420489 z. -/
def route1775 : Chain :=
  ⟨⟨1045552978, 9663676416⟩, 30, [], 30⟩

theorem line1775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1045552978 9663676416 :=
  path (face J) hinv route1775 (by decide +kernel)

/-- n = 907678 (mod 8388608): B = 1045645138 (mod 9663676416), clock 30, endpoint 125760944 + 1162261467 z. -/
def route1776 : Chain :=
  ⟨⟨1045645138, 9663676416⟩, 30, [], 30⟩

theorem line1776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1045645138 9663676416 :=
  path (face J) hinv route1776 (by decide +kernel)

/-- n = 907680 (mod 8388608): B = 1045647442 (mod 9663676416), clock 30, endpoint 125761220 + 1162261467 z. -/
def route1777 : Chain :=
  ⟨⟨1045647442, 9663676416⟩, 30, [], 30⟩

theorem line1777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1045647442 9663676416 :=
  path (face J) hinv route1777 (by decide +kernel)

/-- n = 907830 (mod 8388608): B = 1045820242 (mod 9663676416), clock 30, endpoint 125782004 + 1162261467 z. -/
def route1778 : Chain :=
  ⟨⟨1045820242, 9663676416⟩, 30, [], 30⟩

theorem line1778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1045820242 9663676416 :=
  path (face J) hinv route1778 (by decide +kernel)

/-- n = 909221 (mod 8388608): B = 1047422674 (mod 9663676416), clock 30, endpoint 125974730 + 1162261467 z. -/
def route1779 : Chain :=
  ⟨⟨1047422674, 9663676416⟩, 30, [], 30⟩

theorem line1779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1047422674 9663676416 :=
  path (face J) hinv route1779 (by decide +kernel)

/-- n = 909407 (mod 8388608): B = 1047636946 (mod 9663676416), clock 30, endpoint 42000167 + 387420489 z. -/
def route1780 : Chain :=
  ⟨⟨1047636946, 9663676416⟩, 30, [], 30⟩

theorem line1780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1047636946 9663676416 :=
  path (face J) hinv route1780 (by decide +kernel)

/-- n = 910238 (mod 8388608): B = 1048594258 (mod 9663676416), clock 30, endpoint 14012849 + 129140163 z. -/
def route1781 : Chain :=
  ⟨⟨1048594258, 9663676416⟩, 30, [], 30⟩

theorem line1781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1048594258 9663676416 :=
  path (face J) hinv route1781 (by decide +kernel)

/-- n = 910428 (mod 8388608): B = 1048813138 (mod 9663676416), clock 30, endpoint 14015774 + 129140163 z. -/
def route1782 : Chain :=
  ⟨⟨1048813138, 9663676416⟩, 30, [], 30⟩

theorem line1782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1048813138 9663676416 :=
  path (face J) hinv route1782 (by decide +kernel)

/-- n = 911522 (mod 8388608): B = 1050073426 (mod 9663676416), clock 30, endpoint 1559180 + 14348907 z. -/
def route1783 : Chain :=
  ⟨⟨1050073426, 9663676416⟩, 30, [], 30⟩

theorem line1783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1050073426 9663676416 :=
  path (face J) hinv route1783 (by decide +kernel)

/-- n = 912706 (mod 8388608): B = 1051437394 (mod 9663676416), clock 30, endpoint 379372754 + 3486784401 z. -/
def route1784 : Chain :=
  ⟨⟨1051437394, 9663676416⟩, 30, [], 30⟩

theorem line1784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1051437394 9663676416 :=
  path (face J) hinv route1784 (by decide +kernel)

/-- n = 913734 (mod 8388608): B = 1052621650 (mod 9663676416), clock 30, endpoint 14066669 + 129140163 z. -/
def route1785 : Chain :=
  ⟨⟨1052621650, 9663676416⟩, 30, [], 30⟩

theorem line1785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1052621650 9663676416 :=
  path (face J) hinv route1785 (by decide +kernel)

/-- n = 914228 (mod 8388608): B = 1053190738 (mod 9663676416), clock 30, endpoint 14074274 + 129140163 z. -/
def route1786 : Chain :=
  ⟨⟨1053190738, 9663676416⟩, 30, [], 30⟩

theorem line1786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1053190738 9663676416 :=
  path (face J) hinv route1786 (by decide +kernel)

/-- n = 914545 (mod 8388608): B = 1053555922 (mod 9663676416), clock 30, endpoint 42237461 + 387420489 z. -/
def route1787 : Chain :=
  ⟨⟨1053555922, 9663676416⟩, 30, [], 30⟩

theorem line1787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1053555922 9663676416 :=
  path (face J) hinv route1787 (by decide +kernel)

/-- n = 914757 (mod 8388608): B = 1053800146 (mod 9663676416), clock 30, endpoint 42247253 + 387420489 z. -/
def route1788 : Chain :=
  ⟨⟨1053800146, 9663676416⟩, 30, [], 30⟩

theorem line1788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1053800146 9663676416 :=
  path (face J) hinv route1788 (by decide +kernel)

/-- n = 914993 (mod 8388608): B = 1054072018 (mod 9663676416), clock 30, endpoint 42258152 + 387420489 z. -/
def route1789 : Chain :=
  ⟨⟨1054072018, 9663676416⟩, 30, [], 30⟩

theorem line1789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1054072018 9663676416 :=
  path (face J) hinv route1789 (by decide +kernel)

/-- n = 915550 (mod 8388608): B = 1054713682 (mod 9663676416), clock 30, endpoint 4698209 + 43046721 z. -/
def route1790 : Chain :=
  ⟨⟨1054713682, 9663676416⟩, 30, [], 30⟩

theorem line1790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1054713682 9663676416 :=
  path (face J) hinv route1790 (by decide +kernel)

/-- n = 915907 (mod 8388608): B = 1055124946 (mod 9663676416), clock 30, endpoint 14100122 + 129140163 z. -/
def route1791 : Chain :=
  ⟨⟨1055124946, 9663676416⟩, 30, [], 30⟩

theorem line1791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1055124946 9663676416 :=
  path (face J) hinv route1791 (by decide +kernel)

/-- n = 916103 (mod 8388608): B = 1055350738 (mod 9663676416), clock 30, endpoint 42309416 + 387420489 z. -/
def route1792 : Chain :=
  ⟨⟨1055350738, 9663676416⟩, 30, [], 30⟩

theorem line1792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1055350738 9663676416 :=
  path (face J) hinv route1792 (by decide +kernel)

/-- n = 916206 (mod 8388608): B = 1055469394 (mod 9663676416), clock 30, endpoint 126942518 + 1162261467 z. -/
def route1793 : Chain :=
  ⟨⟨1055469394, 9663676416⟩, 30, [], 30⟩

theorem line1793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1055469394 9663676416 :=
  path (face J) hinv route1793 (by decide +kernel)

/-- n = 916247 (mod 8388608): B = 1055516626 (mod 9663676416), clock 30, endpoint 42316067 + 387420489 z. -/
def route1794 : Chain :=
  ⟨⟨1055516626, 9663676416⟩, 30, [], 30⟩

theorem line1794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1055516626 9663676416 :=
  path (face J) hinv route1794 (by decide +kernel)

/-- n = 916690 (mod 8388608): B = 1056026962 (mod 9663676416), clock 30, endpoint 127009577 + 1162261467 z. -/
def route1795 : Chain :=
  ⟨⟨1056026962, 9663676416⟩, 30, [], 30⟩

theorem line1795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1056026962 9663676416 :=
  path (face J) hinv route1795 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow1Depth23B
