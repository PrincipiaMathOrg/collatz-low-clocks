import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,1) depth 23 N: 1796 of 32315 merged classes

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

namespace CollatzConjecture.UnifiedMergedRow1Depth23N
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 6073666 (mod 8388608): B = 6996863314 (mod 9663676416), clock 30, endpoint 841520792 + 1162261467 z. -/
def route0 : Chain :=
  ⟨⟨6996863314, 9663676416⟩, 30, [], 30⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6996863314 9663676416 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 6073746 (mod 8388608): B = 6996955474 (mod 9663676416), clock 30, endpoint 2524595627 + 3486784401 z. -/
def route1 : Chain :=
  ⟨⟨6996955474, 9663676416⟩, 30, [], 30⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6996955474 9663676416 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 6074095 (mod 8388608): B = 6997357522 (mod 9663676416), clock 30, endpoint 280526744 + 387420489 z. -/
def route2 : Chain :=
  ⟨⟨6997357522, 9663676416⟩, 30, [], 30⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6997357522 9663676416 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 6074175 (mod 8388608): B = 6997449682 (mod 9663676416), clock 30, endpoint 841591316 + 1162261467 z. -/
def route3 : Chain :=
  ⟨⟨6997449682, 9663676416⟩, 30, [], 30⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6997449682 9663676416 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 6074201 (mod 8388608): B = 6997479634 (mod 9663676416), clock 30, endpoint 280531640 + 387420489 z. -/
def route4 : Chain :=
  ⟨⟨6997479634, 9663676416⟩, 30, [], 30⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6997479634 9663676416 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 6074323 (mod 8388608): B = 6997620178 (mod 9663676416), clock 30, endpoint 280537274 + 387420489 z. -/
def route5 : Chain :=
  ⟨⟨6997620178, 9663676416⟩, 30, [], 30⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6997620178 9663676416 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 6074543 (mod 8388608): B = 6997873618 (mod 9663676416), clock 30, endpoint 280547435 + 387420489 z. -/
def route6 : Chain :=
  ⟨⟨6997873618, 9663676416⟩, 30, [], 30⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6997873618 9663676416 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 6074612 (mod 8388608): B = 6997953106 (mod 9663676416), clock 30, endpoint 280550621 + 387420489 z. -/
def route7 : Chain :=
  ⟨⟨6997953106, 9663676416⟩, 30, [], 30⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6997953106 9663676416 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 6074751 (mod 8388608): B = 6998113234 (mod 9663676416), clock 30, endpoint 31173005 + 43046721 z. -/
def route8 : Chain :=
  ⟨⟨6998113234, 9663676416⟩, 30, [], 30⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6998113234 9663676416 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 6075223 (mod 8388608): B = 6998656978 (mod 9663676416), clock 30, endpoint 2525209553 + 3486784401 z. -/
def route9 : Chain :=
  ⟨⟨6998656978, 9663676416⟩, 30, [], 30⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6998656978 9663676416 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 6075557 (mod 8388608): B = 6999041746 (mod 9663676416), clock 30, endpoint 93531422 + 129140163 z. -/
def route10 : Chain :=
  ⟨⟨6999041746, 9663676416⟩, 30, [], 30⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6999041746 9663676416 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 6076083 (mod 8388608): B = 6999647698 (mod 9663676416), clock 30, endpoint 841855673 + 1162261467 z. -/
def route11 : Chain :=
  ⟨⟨6999647698, 9663676416⟩, 30, [], 30⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6999647698 9663676416 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 6076355 (mod 8388608): B = 6999961042 (mod 9663676416), clock 30, endpoint 93543707 + 129140163 z. -/
def route12 : Chain :=
  ⟨⟨6999961042, 9663676416⟩, 30, [], 30⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6999961042 9663676416 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 6076845 (mod 8388608): B = 7000525522 (mod 9663676416), clock 30, endpoint 31183751 + 43046721 z. -/
def route13 : Chain :=
  ⟨⟨7000525522, 9663676416⟩, 30, [], 30⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7000525522 9663676416 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 6077191 (mod 8388608): B = 7000924114 (mod 9663676416), clock 30, endpoint 93556577 + 129140163 z. -/
def route14 : Chain :=
  ⟨⟨7000924114, 9663676416⟩, 30, [], 30⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7000924114 9663676416 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 6077395 (mod 8388608): B = 7001159122 (mod 9663676416), clock 30, endpoint 93559718 + 129140163 z. -/
def route15 : Chain :=
  ⟨⟨7001159122, 9663676416⟩, 30, [], 30⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7001159122 9663676416 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 6077545 (mod 8388608): B = 7001331922 (mod 9663676416), clock 30, endpoint 280686080 + 387420489 z. -/
def route16 : Chain :=
  ⟨⟨7001331922, 9663676416⟩, 30, [], 30⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7001331922 9663676416 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 6077683 (mod 8388608): B = 7001490898 (mod 9663676416), clock 30, endpoint 2526232070 + 3486784401 z. -/
def route17 : Chain :=
  ⟨⟨7001490898, 9663676416⟩, 30, [], 30⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7001490898 9663676416 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 6078336 (mod 8388608): B = 7002243154 (mod 9663676416), clock 30, endpoint 280722611 + 387420489 z. -/
def route18 : Chain :=
  ⟨⟨7002243154, 9663676416⟩, 30, [], 30⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7002243154 9663676416 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 6078754 (mod 8388608): B = 7002724690 (mod 9663676416), clock 30, endpoint 280741916 + 387420489 z. -/
def route19 : Chain :=
  ⟨⟨7002724690, 9663676416⟩, 30, [], 30⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7002724690 9663676416 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 6079339 (mod 8388608): B = 7003398610 (mod 9663676416), clock 30, endpoint 31196549 + 43046721 z. -/
def route20 : Chain :=
  ⟨⟨7003398610, 9663676416⟩, 30, [], 30⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7003398610 9663676416 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 6080008 (mod 8388608): B = 7004169298 (mod 9663676416), clock 30, endpoint 280799831 + 387420489 z. -/
def route21 : Chain :=
  ⟨⟨7004169298, 9663676416⟩, 30, [], 30⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7004169298 9663676416 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 6080248 (mod 8388608): B = 7004445778 (mod 9663676416), clock 30, endpoint 842432744 + 1162261467 z. -/
def route22 : Chain :=
  ⟨⟨7004445778, 9663676416⟩, 30, [], 30⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7004445778 9663676416 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 6080776 (mod 8388608): B = 7005054034 (mod 9663676416), clock 30, endpoint 280835300 + 387420489 z. -/
def route23 : Chain :=
  ⟨⟨7005054034, 9663676416⟩, 30, [], 30⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7005054034 9663676416 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 6080830 (mod 8388608): B = 7005116242 (mod 9663676416), clock 30, endpoint 842513381 + 1162261467 z. -/
def route24 : Chain :=
  ⟨⟨7005116242, 9663676416⟩, 30, [], 30⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7005116242 9663676416 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 6080900 (mod 8388608): B = 7005196882 (mod 9663676416), clock 30, endpoint 31204559 + 43046721 z. -/
def route25 : Chain :=
  ⟨⟨7005196882, 9663676416⟩, 30, [], 30⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7005196882 9663676416 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 6080958 (mod 8388608): B = 7005263698 (mod 9663676416), clock 30, endpoint 280843706 + 387420489 z. -/
def route26 : Chain :=
  ⟨⟨7005263698, 9663676416⟩, 30, [], 30⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7005263698 9663676416 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 6081026 (mod 8388608): B = 7005342034 (mod 9663676416), clock 30, endpoint 842540537 + 1162261467 z. -/
def route27 : Chain :=
  ⟨⟨7005342034, 9663676416⟩, 30, [], 30⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7005342034 9663676416 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 6081606 (mod 8388608): B = 7006010194 (mod 9663676416), clock 30, endpoint 842620898 + 1162261467 z. -/
def route28 : Chain :=
  ⟨⟨7006010194, 9663676416⟩, 30, [], 30⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7006010194 9663676416 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 6081905 (mod 8388608): B = 7006354642 (mod 9663676416), clock 30, endpoint 842662325 + 1162261467 z. -/
def route29 : Chain :=
  ⟨⟨7006354642, 9663676416⟩, 30, [], 30⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7006354642 9663676416 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 6082095 (mod 8388608): B = 7006573522 (mod 9663676416), clock 30, endpoint 842688650 + 1162261467 z. -/
def route30 : Chain :=
  ⟨⟨7006573522, 9663676416⟩, 30, [], 30⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7006573522 9663676416 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 6082288 (mod 8388608): B = 7006795858 (mod 9663676416), clock 30, endpoint 280905131 + 387420489 z. -/
def route31 : Chain :=
  ⟨⟨7006795858, 9663676416⟩, 30, [], 30⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7006795858 9663676416 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 6082334 (mod 8388608): B = 7006848850 (mod 9663676416), clock 30, endpoint 7584495869 + 10460353203 z. -/
def route32 : Chain :=
  ⟨⟨7006848850, 9663676416⟩, 30, [], 30⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7006848850 9663676416 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 6082383 (mod 8388608): B = 7006905298 (mod 9663676416), clock 30, endpoint 842728556 + 1162261467 z. -/
def route33 : Chain :=
  ⟨⟨7006905298, 9663676416⟩, 30, [], 30⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7006905298 9663676416 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 6082665 (mod 8388608): B = 7007230162 (mod 9663676416), clock 30, endpoint 842767625 + 1162261467 z. -/
def route34 : Chain :=
  ⟨⟨7007230162, 9663676416⟩, 30, [], 30⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7007230162 9663676416 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 6082775 (mod 8388608): B = 7007356882 (mod 9663676416), clock 30, endpoint 2528348600 + 3486784401 z. -/
def route35 : Chain :=
  ⟨⟨7007356882, 9663676416⟩, 30, [], 30⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7007356882 9663676416 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 6083079 (mod 8388608): B = 7007707090 (mod 9663676416), clock 30, endpoint 280941662 + 387420489 z. -/
def route36 : Chain :=
  ⟨⟨7007707090, 9663676416⟩, 30, [], 30⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7007707090 9663676416 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 6083258 (mod 8388608): B = 7007913298 (mod 9663676416), clock 30, endpoint 842849786 + 1162261467 z. -/
def route37 : Chain :=
  ⟨⟨7007913298, 9663676416⟩, 30, [], 30⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7007913298 9663676416 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 6084366 (mod 8388608): B = 7009189714 (mod 9663676416), clock 30, endpoint 93667034 + 129140163 z. -/
def route38 : Chain :=
  ⟨⟨7009189714, 9663676416⟩, 30, [], 30⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7009189714 9663676416 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 6084447 (mod 8388608): B = 7009283026 (mod 9663676416), clock 30, endpoint 281004842 + 387420489 z. -/
def route39 : Chain :=
  ⟨⟨7009283026, 9663676416⟩, 30, [], 30⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7009283026 9663676416 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 6084616 (mod 8388608): B = 7009477714 (mod 9663676416), clock 30, endpoint 843037940 + 1162261467 z. -/
def route40 : Chain :=
  ⟨⟨7009477714, 9663676416⟩, 30, [], 30⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7009477714 9663676416 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 6084654 (mod 8388608): B = 7009521490 (mod 9663676416), clock 30, endpoint 843043205 + 1162261467 z. -/
def route41 : Chain :=
  ⟨⟨7009521490, 9663676416⟩, 30, [], 30⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7009521490 9663676416 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 6084980 (mod 8388608): B = 7009897042 (mod 9663676416), clock 30, endpoint 843088373 + 1162261467 z. -/
def route42 : Chain :=
  ⟨⟨7009897042, 9663676416⟩, 30, [], 30⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7009897042 9663676416 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 6085212 (mod 8388608): B = 7010164306 (mod 9663676416), clock 30, endpoint 281040173 + 387420489 z. -/
def route43 : Chain :=
  ⟨⟨7010164306, 9663676416⟩, 30, [], 30⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7010164306 9663676416 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 6085358 (mod 8388608): B = 7010332498 (mod 9663676416), clock 30, endpoint 2529422237 + 3486784401 z. -/
def route44 : Chain :=
  ⟨⟨7010332498, 9663676416⟩, 30, [], 30⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7010332498 9663676416 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 6085722 (mod 8388608): B = 7010751826 (mod 9663676416), clock 30, endpoint 2529573536 + 3486784401 z. -/
def route45 : Chain :=
  ⟨⟨7010751826, 9663676416⟩, 30, [], 30⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7010751826 9663676416 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 6086152 (mod 8388608): B = 7011247186 (mod 9663676416), clock 30, endpoint 93694529 + 129140163 z. -/
def route46 : Chain :=
  ⟨⟨7011247186, 9663676416⟩, 30, [], 30⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7011247186 9663676416 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 6086198 (mod 8388608): B = 7011300178 (mod 9663676416), clock 30, endpoint 2529771389 + 3486784401 z. -/
def route47 : Chain :=
  ⟨⟨7011300178, 9663676416⟩, 30, [], 30⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7011300178 9663676416 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 6086264 (mod 8388608): B = 7011376210 (mod 9663676416), clock 30, endpoint 2529798824 + 3486784401 z. -/
def route48 : Chain :=
  ⟨⟨7011376210, 9663676416⟩, 30, [], 30⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7011376210 9663676416 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 6086482 (mod 8388608): B = 7011627346 (mod 9663676416), clock 30, endpoint 2529889436 + 3486784401 z. -/
def route49 : Chain :=
  ⟨⟨7011627346, 9663676416⟩, 30, [], 30⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7011627346 9663676416 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 6086521 (mod 8388608): B = 7011672274 (mod 9663676416), clock 30, endpoint 31233404 + 43046721 z. -/
def route50 : Chain :=
  ⟨⟨7011672274, 9663676416⟩, 30, [], 30⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7011672274 9663676416 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 6086686 (mod 8388608): B = 7011862354 (mod 9663676416), clock 30, endpoint 7589922689 + 10460353203 z. -/
def route51 : Chain :=
  ⟨⟨7011862354, 9663676416⟩, 30, [], 30⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7011862354 9663676416 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 6086993 (mod 8388608): B = 7012216018 (mod 9663676416), clock 30, endpoint 281122427 + 387420489 z. -/
def route52 : Chain :=
  ⟨⟨7012216018, 9663676416⟩, 30, [], 30⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7012216018 9663676416 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 6087071 (mod 8388608): B = 7012305874 (mod 9663676416), clock 30, endpoint 843378086 + 1162261467 z. -/
def route53 : Chain :=
  ⟨⟨7012305874, 9663676416⟩, 30, [], 30⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7012305874 9663676416 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 6087102 (mod 8388608): B = 7012341586 (mod 9663676416), clock 30, endpoint 93709154 + 129140163 z. -/
def route54 : Chain :=
  ⟨⟨7012341586, 9663676416⟩, 30, [], 30⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7012341586 9663676416 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 6087921 (mod 8388608): B = 7013285074 (mod 9663676416), clock 30, endpoint 2530487567 + 3486784401 z. -/
def route55 : Chain :=
  ⟨⟨7013285074, 9663676416⟩, 30, [], 30⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7013285074 9663676416 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 6088019 (mod 8388608): B = 7013397970 (mod 9663676416), clock 30, endpoint 281169812 + 387420489 z. -/
def route56 : Chain :=
  ⟨⟨7013397970, 9663676416⟩, 30, [], 30⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7013397970 9663676416 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 6088293 (mod 8388608): B = 7013713618 (mod 9663676416), clock 30, endpoint 281182466 + 387420489 z. -/
def route57 : Chain :=
  ⟨⟨7013713618, 9663676416⟩, 30, [], 30⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7013713618 9663676416 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 6088926 (mod 8388608): B = 7014442834 (mod 9663676416), clock 30, endpoint 2530905302 + 3486784401 z. -/
def route58 : Chain :=
  ⟨⟨7014442834, 9663676416⟩, 30, [], 30⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7014442834 9663676416 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 6089042 (mod 8388608): B = 7014576466 (mod 9663676416), clock 30, endpoint 843651173 + 1162261467 z. -/
def route59 : Chain :=
  ⟨⟨7014576466, 9663676416⟩, 30, [], 30⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7014576466 9663676416 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 6089349 (mod 8388608): B = 7014930130 (mod 9663676416), clock 30, endpoint 281231237 + 387420489 z. -/
def route60 : Chain :=
  ⟨⟨7014930130, 9663676416⟩, 30, [], 30⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7014930130 9663676416 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 6089475 (mod 8388608): B = 7015075282 (mod 9663676416), clock 30, endpoint 843711167 + 1162261467 z. -/
def route61 : Chain :=
  ⟨⟨7015075282, 9663676416⟩, 30, [], 30⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7015075282 9663676416 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 6089738 (mod 8388608): B = 7015378258 (mod 9663676416), clock 30, endpoint 843747605 + 1162261467 z. -/
def route62 : Chain :=
  ⟨⟨7015378258, 9663676416⟩, 30, [], 30⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7015378258 9663676416 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 6089775 (mod 8388608): B = 7015420882 (mod 9663676416), clock 30, endpoint 281250911 + 387420489 z. -/
def route63 : Chain :=
  ⟨⟨7015420882, 9663676416⟩, 30, [], 30⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7015420882 9663676416 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 6090117 (mod 8388608): B = 7015814866 (mod 9663676416), clock 30, endpoint 281266706 + 387420489 z. -/
def route64 : Chain :=
  ⟨⟨7015814866, 9663676416⟩, 30, [], 30⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7015814866 9663676416 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 6090149 (mod 8388608): B = 7015851730 (mod 9663676416), clock 30, endpoint 93756062 + 129140163 z. -/
def route65 : Chain :=
  ⟨⟨7015851730, 9663676416⟩, 30, [], 30⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7015851730 9663676416 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 6090231 (mod 8388608): B = 7015946194 (mod 9663676416), clock 30, endpoint 281271971 + 387420489 z. -/
def route66 : Chain :=
  ⟨⟨7015946194, 9663676416⟩, 30, [], 30⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7015946194 9663676416 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 6090375 (mod 8388608): B = 7016112082 (mod 9663676416), clock 30, endpoint 281278622 + 387420489 z. -/
def route67 : Chain :=
  ⟨⟨7016112082, 9663676416⟩, 30, [], 30⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7016112082 9663676416 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 6090831 (mod 8388608): B = 7016637394 (mod 9663676416), clock 30, endpoint 281299682 + 387420489 z. -/
def route68 : Chain :=
  ⟨⟨7016637394, 9663676416⟩, 30, [], 30⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7016637394 9663676416 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 6090925 (mod 8388608): B = 7016745682 (mod 9663676416), clock 30, endpoint 31256003 + 43046721 z. -/
def route69 : Chain :=
  ⟨⟨7016745682, 9663676416⟩, 30, [], 30⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7016745682 9663676416 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 6091362 (mod 8388608): B = 7017249106 (mod 9663676416), clock 30, endpoint 843972614 + 1162261467 z. -/
def route70 : Chain :=
  ⟨⟨7017249106, 9663676416⟩, 30, [], 30⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7017249106 9663676416 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 6091781 (mod 8388608): B = 7017731794 (mod 9663676416), clock 30, endpoint 281343557 + 387420489 z. -/
def route71 : Chain :=
  ⟨⟨7017731794, 9663676416⟩, 30, [], 30⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7017731794 9663676416 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 6091931 (mod 8388608): B = 7017904594 (mod 9663676416), clock 30, endpoint 281350484 + 387420489 z. -/
def route72 : Chain :=
  ⟨⟨7017904594, 9663676416⟩, 30, [], 30⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7017904594 9663676416 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 6092318 (mod 8388608): B = 7018350418 (mod 9663676416), clock 30, endpoint 7596945632 + 10460353203 z. -/
def route73 : Chain :=
  ⟨⟨7018350418, 9663676416⟩, 30, [], 30⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7018350418 9663676416 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 6092382 (mod 8388608): B = 7018424146 (mod 9663676416), clock 30, endpoint 281371313 + 387420489 z. -/
def route74 : Chain :=
  ⟨⟨7018424146, 9663676416⟩, 30, [], 30⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7018424146 9663676416 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 6092629 (mod 8388608): B = 7018708690 (mod 9663676416), clock 30, endpoint 844148162 + 1162261467 z. -/
def route75 : Chain :=
  ⟨⟨7018708690, 9663676416⟩, 30, [], 30⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7018708690 9663676416 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 6092648 (mod 8388608): B = 7018730578 (mod 9663676416), clock 30, endpoint 281383598 + 387420489 z. -/
def route76 : Chain :=
  ⟨⟨7018730578, 9663676416⟩, 30, [], 30⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7018730578 9663676416 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 6092703 (mod 8388608): B = 7018793938 (mod 9663676416), clock 30, endpoint 844158413 + 1162261467 z. -/
def route77 : Chain :=
  ⟨⟨7018793938, 9663676416⟩, 30, [], 30⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7018793938 9663676416 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 6092815 (mod 8388608): B = 7018922962 (mod 9663676416), clock 30, endpoint 281391311 + 387420489 z. -/
def route78 : Chain :=
  ⟨⟨7018922962, 9663676416⟩, 30, [], 30⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7018922962 9663676416 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 6092931 (mod 8388608): B = 7019056594 (mod 9663676416), clock 30, endpoint 844190003 + 1162261467 z. -/
def route79 : Chain :=
  ⟨⟨7019056594, 9663676416⟩, 30, [], 30⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7019056594 9663676416 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 6093251 (mod 8388608): B = 7019425234 (mod 9663676416), clock 30, endpoint 93803816 + 129140163 z. -/
def route80 : Chain :=
  ⟨⟨7019425234, 9663676416⟩, 30, [], 30⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7019425234 9663676416 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 6093455 (mod 8388608): B = 7019660242 (mod 9663676416), clock 30, endpoint 93806957 + 129140163 z. -/
def route81 : Chain :=
  ⟨⟨7019660242, 9663676416⟩, 30, [], 30⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7019660242 9663676416 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 6093997 (mod 8388608): B = 7020284626 (mod 9663676416), clock 30, endpoint 844337702 + 1162261467 z. -/
def route82 : Chain :=
  ⟨⟨7020284626, 9663676416⟩, 30, [], 30⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7020284626 9663676416 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 6094239 (mod 8388608): B = 7020563410 (mod 9663676416), clock 30, endpoint 93819026 + 129140163 z. -/
def route83 : Chain :=
  ⟨⟨7020563410, 9663676416⟩, 30, [], 30⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7020563410 9663676416 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 6094429 (mod 8388608): B = 7020782290 (mod 9663676416), clock 30, endpoint 93821951 + 129140163 z. -/
def route84 : Chain :=
  ⟨⟨7020782290, 9663676416⟩, 30, [], 30⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7020782290 9663676416 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 6094459 (mod 8388608): B = 7020816850 (mod 9663676416), clock 30, endpoint 31274138 + 43046721 z. -/
def route85 : Chain :=
  ⟨⟨7020816850, 9663676416⟩, 30, [], 30⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7020816850 9663676416 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 6094799 (mod 8388608): B = 7021208530 (mod 9663676416), clock 30, endpoint 281482940 + 387420489 z. -/
def route86 : Chain :=
  ⟨⟨7021208530, 9663676416⟩, 30, [], 30⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7021208530 9663676416 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 6094897 (mod 8388608): B = 7021321426 (mod 9663676416), clock 30, endpoint 844462397 + 1162261467 z. -/
def route87 : Chain :=
  ⟨⟨7021321426, 9663676416⟩, 30, [], 30⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7021321426 9663676416 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 6095310 (mod 8388608): B = 7021797202 (mod 9663676416), clock 30, endpoint 844519619 + 1162261467 z. -/
def route88 : Chain :=
  ⟨⟨7021797202, 9663676416⟩, 30, [], 30⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7021797202 9663676416 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 6095498 (mod 8388608): B = 7022013778 (mod 9663676416), clock 30, endpoint 281515223 + 387420489 z. -/
def route89 : Chain :=
  ⟨⟨7022013778, 9663676416⟩, 30, [], 30⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7022013778 9663676416 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 6095600 (mod 8388608): B = 7022131282 (mod 9663676416), clock 30, endpoint 844559804 + 1162261467 z. -/
def route90 : Chain :=
  ⟨⟨7022131282, 9663676416⟩, 30, [], 30⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7022131282 9663676416 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 6096182 (mod 8388608): B = 7022801746 (mod 9663676416), clock 30, endpoint 281546813 + 387420489 z. -/
def route91 : Chain :=
  ⟨⟨7022801746, 9663676416⟩, 30, [], 30⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7022801746 9663676416 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 6096227 (mod 8388608): B = 7022853586 (mod 9663676416), clock 30, endpoint 281548892 + 387420489 z. -/
def route92 : Chain :=
  ⟨⟨7022853586, 9663676416⟩, 30, [], 30⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7022853586 9663676416 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 6096334 (mod 8388608): B = 7022976850 (mod 9663676416), clock 30, endpoint 281553833 + 387420489 z. -/
def route93 : Chain :=
  ⟨⟨7022976850, 9663676416⟩, 30, [], 30⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7022976850 9663676416 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 6096390 (mod 8388608): B = 7023041362 (mod 9663676416), clock 30, endpoint 31284047 + 43046721 z. -/
def route94 : Chain :=
  ⟨⟨7023041362, 9663676416⟩, 30, [], 30⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7023041362 9663676416 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 6096494 (mod 8388608): B = 7023161170 (mod 9663676416), clock 30, endpoint 281561222 + 387420489 z. -/
def route95 : Chain :=
  ⟨⟨7023161170, 9663676416⟩, 30, [], 30⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7023161170 9663676416 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 6096511 (mod 8388608): B = 7023180754 (mod 9663676416), clock 30, endpoint 31284668 + 43046721 z. -/
def route96 : Chain :=
  ⟨⟨7023180754, 9663676416⟩, 30, [], 30⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7023180754 9663676416 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 6096526 (mod 8388608): B = 7023198034 (mod 9663676416), clock 30, endpoint 93854234 + 129140163 z. -/
def route97 : Chain :=
  ⟨⟨7023198034, 9663676416⟩, 30, [], 30⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7023198034 9663676416 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 6096802 (mod 8388608): B = 7023515986 (mod 9663676416), clock 30, endpoint 844726340 + 1162261467 z. -/
def route98 : Chain :=
  ⟨⟨7023515986, 9663676416⟩, 30, [], 30⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7023515986 9663676416 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 6096847 (mod 8388608): B = 7023567826 (mod 9663676416), clock 30, endpoint 844732577 + 1162261467 z. -/
def route99 : Chain :=
  ⟨⟨7023567826, 9663676416⟩, 30, [], 30⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7023567826 9663676416 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 6096950 (mod 8388608): B = 7023686482 (mod 9663676416), clock 30, endpoint 281582282 + 387420489 z. -/
def route100 : Chain :=
  ⟨⟨7023686482, 9663676416⟩, 30, [], 30⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7023686482 9663676416 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 6097253 (mod 8388608): B = 7024035538 (mod 9663676416), clock 30, endpoint 281596277 + 387420489 z. -/
def route101 : Chain :=
  ⟨⟨7024035538, 9663676416⟩, 30, [], 30⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7024035538 9663676416 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 6097775 (mod 8388608): B = 7024636882 (mod 9663676416), clock 30, endpoint 844861151 + 1162261467 z. -/
def route102 : Chain :=
  ⟨⟨7024636882, 9663676416⟩, 30, [], 30⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7024636882 9663676416 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 6098242 (mod 8388608): B = 7025174866 (mod 9663676416), clock 30, endpoint 281641952 + 387420489 z. -/
def route103 : Chain :=
  ⟨⟨7025174866, 9663676416⟩, 30, [], 30⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7025174866 9663676416 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 6098535 (mod 8388608): B = 7025512402 (mod 9663676416), clock 30, endpoint 844966451 + 1162261467 z. -/
def route104 : Chain :=
  ⟨⟨7025512402, 9663676416⟩, 30, [], 30⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7025512402 9663676416 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 6099188 (mod 8388608): B = 7026264658 (mod 9663676416), clock 30, endpoint 845056925 + 1162261467 z. -/
def route105 : Chain :=
  ⟨⟨7026264658, 9663676416⟩, 30, [], 30⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7026264658 9663676416 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 6099294 (mod 8388608): B = 7026386770 (mod 9663676416), clock 30, endpoint 2535214835 + 3486784401 z. -/
def route106 : Chain :=
  ⟨⟨7026386770, 9663676416⟩, 30, [], 30⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7026386770 9663676416 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 6099832 (mod 8388608): B = 7027006546 (mod 9663676416), clock 30, endpoint 93905129 + 129140163 z. -/
def route107 : Chain :=
  ⟨⟨7027006546, 9663676416⟩, 30, [], 30⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7027006546 9663676416 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 6100002 (mod 8388608): B = 7027202386 (mod 9663676416), clock 30, endpoint 845169707 + 1162261467 z. -/
def route108 : Chain :=
  ⟨⟨7027202386, 9663676416⟩, 30, [], 30⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7027202386 9663676416 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 6100090 (mod 8388608): B = 7027303762 (mod 9663676416), clock 30, endpoint 845181899 + 1162261467 z. -/
def route109 : Chain :=
  ⟨⟨7027303762, 9663676416⟩, 30, [], 30⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7027303762 9663676416 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 6101110 (mod 8388608): B = 7028478802 (mod 9663676416), clock 30, endpoint 93924803 + 129140163 z. -/
def route110 : Chain :=
  ⟨⟨7028478802, 9663676416⟩, 30, [], 30⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7028478802 9663676416 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 6101246 (mod 8388608): B = 7028635474 (mod 9663676416), clock 30, endpoint 845342066 + 1162261467 z. -/
def route111 : Chain :=
  ⟨⟨7028635474, 9663676416⟩, 30, [], 30⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7028635474 9663676416 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 6101300 (mod 8388608): B = 7028697682 (mod 9663676416), clock 30, endpoint 93927728 + 129140163 z. -/
def route112 : Chain :=
  ⟨⟨7028697682, 9663676416⟩, 30, [], 30⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7028697682 9663676416 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 6101677 (mod 8388608): B = 7029131986 (mod 9663676416), clock 30, endpoint 93933533 + 129140163 z. -/
def route113 : Chain :=
  ⟨⟨7029131986, 9663676416⟩, 30, [], 30⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7029131986 9663676416 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 6102022 (mod 8388608): B = 7029529426 (mod 9663676416), clock 30, endpoint 93938843 + 129140163 z. -/
def route114 : Chain :=
  ⟨⟨7029529426, 9663676416⟩, 30, [], 30⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7029529426 9663676416 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 6102136 (mod 8388608): B = 7029660754 (mod 9663676416), clock 30, endpoint 93940598 + 129140163 z. -/
def route115 : Chain :=
  ⟨⟨7029660754, 9663676416⟩, 30, [], 30⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7029660754 9663676416 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 6102326 (mod 8388608): B = 7029879634 (mod 9663676416), clock 30, endpoint 93943523 + 129140163 z. -/
def route116 : Chain :=
  ⟨⟨7029879634, 9663676416⟩, 30, [], 30⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7029879634 9663676416 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 6102756 (mod 8388608): B = 7030374994 (mod 9663676416), clock 30, endpoint 845551280 + 1162261467 z. -/
def route117 : Chain :=
  ⟨⟨7030374994, 9663676416⟩, 30, [], 30⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7030374994 9663676416 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 6102853 (mod 8388608): B = 7030486738 (mod 9663676416), clock 30, endpoint 281854910 + 387420489 z. -/
def route118 : Chain :=
  ⟨⟨7030486738, 9663676416⟩, 30, [], 30⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7030486738 9663676416 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 6103003 (mod 8388608): B = 7030659538 (mod 9663676416), clock 30, endpoint 845585507 + 1162261467 z. -/
def route119 : Chain :=
  ⟨⟨7030659538, 9663676416⟩, 30, [], 30⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7030659538 9663676416 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 6103110 (mod 8388608): B = 7030782802 (mod 9663676416), clock 30, endpoint 845600330 + 1162261467 z. -/
def route120 : Chain :=
  ⟨⟨7030782802, 9663676416⟩, 30, [], 30⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7030782802 9663676416 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 6103230 (mod 8388608): B = 7030921042 (mod 9663676416), clock 30, endpoint 31319147 + 43046721 z. -/
def route121 : Chain :=
  ⟨⟨7030921042, 9663676416⟩, 30, [], 30⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7030921042 9663676416 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 6103243 (mod 8388608): B = 7030936018 (mod 9663676416), clock 30, endpoint 281872919 + 387420489 z. -/
def route122 : Chain :=
  ⟨⟨7030936018, 9663676416⟩, 30, [], 30⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7030936018 9663676416 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 6103281 (mod 8388608): B = 7030979794 (mod 9663676416), clock 30, endpoint 281874674 + 387420489 z. -/
def route123 : Chain :=
  ⟨⟨7030979794, 9663676416⟩, 30, [], 30⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7030979794 9663676416 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 6103679 (mod 8388608): B = 7031438290 (mod 9663676416), clock 30, endpoint 31321451 + 43046721 z. -/
def route124 : Chain :=
  ⟨⟨7031438290, 9663676416⟩, 30, [], 30⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7031438290 9663676416 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 6103710 (mod 8388608): B = 7031474002 (mod 9663676416), clock 30, endpoint 2537050376 + 3486784401 z. -/
def route125 : Chain :=
  ⟨⟨7031474002, 9663676416⟩, 30, [], 30⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7031474002 9663676416 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 6104035 (mod 8388608): B = 7031848402 (mod 9663676416), clock 30, endpoint 31323278 + 43046721 z. -/
def route126 : Chain :=
  ⟨⟨7031848402, 9663676416⟩, 30, [], 30⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7031848402 9663676416 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 6104056 (mod 8388608): B = 7031872594 (mod 9663676416), clock 30, endpoint 2537194193 + 3486784401 z. -/
def route127 : Chain :=
  ⟨⟨7031872594, 9663676416⟩, 30, [], 30⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7031872594 9663676416 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 6104530 (mod 8388608): B = 7032418642 (mod 9663676416), clock 30, endpoint 93977453 + 129140163 z. -/
def route128 : Chain :=
  ⟨⟨7032418642, 9663676416⟩, 30, [], 30⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7032418642 9663676416 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 6104722 (mod 8388608): B = 7032639826 (mod 9663676416), clock 30, endpoint 845823674 + 1162261467 z. -/
def route129 : Chain :=
  ⟨⟨7032639826, 9663676416⟩, 30, [], 30⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7032639826 9663676416 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 6104839 (mod 8388608): B = 7032774610 (mod 9663676416), clock 30, endpoint 281946629 + 387420489 z. -/
def route130 : Chain :=
  ⟨⟨7032774610, 9663676416⟩, 30, [], 30⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7032774610 9663676416 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 6104841 (mod 8388608): B = 7032776914 (mod 9663676416), clock 30, endpoint 93982241 + 129140163 z. -/
def route131 : Chain :=
  ⟨⟨7032776914, 9663676416⟩, 30, [], 30⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7032776914 9663676416 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 6104874 (mod 8388608): B = 7032814930 (mod 9663676416), clock 30, endpoint 845844734 + 1162261467 z. -/
def route132 : Chain :=
  ⟨⟨7032814930, 9663676416⟩, 30, [], 30⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7032814930 9663676416 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 6105330 (mod 8388608): B = 7033340242 (mod 9663676416), clock 30, endpoint 845907914 + 1162261467 z. -/
def route133 : Chain :=
  ⟨⟨7033340242, 9663676416⟩, 30, [], 30⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7033340242 9663676416 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 6105433 (mod 8388608): B = 7033458898 (mod 9663676416), clock 30, endpoint 845922185 + 1162261467 z. -/
def route134 : Chain :=
  ⟨⟨7033458898, 9663676416⟩, 30, [], 30⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7033458898 9663676416 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 6105482 (mod 8388608): B = 7033515346 (mod 9663676416), clock 30, endpoint 845928974 + 1162261467 z. -/
def route135 : Chain :=
  ⟨⟨7033515346, 9663676416⟩, 30, [], 30⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7033515346 9663676416 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 6105865 (mod 8388608): B = 7033956562 (mod 9663676416), clock 30, endpoint 281994014 + 387420489 z. -/
def route136 : Chain :=
  ⟨⟨7033956562, 9663676416⟩, 30, [], 30⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7033956562 9663676416 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 6106166 (mod 8388608): B = 7034303314 (mod 9663676416), clock 30, endpoint 846023744 + 1162261467 z. -/
def route137 : Chain :=
  ⟨⟨7034303314, 9663676416⟩, 30, [], 30⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7034303314 9663676416 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 6106291 (mod 8388608): B = 7034447314 (mod 9663676416), clock 30, endpoint 282013688 + 387420489 z. -/
def route138 : Chain :=
  ⟨⟨7034447314, 9663676416⟩, 30, [], 30⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7034447314 9663676416 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 6106519 (mod 8388608): B = 7034709970 (mod 9663676416), clock 30, endpoint 282024218 + 387420489 z. -/
def route139 : Chain :=
  ⟨⟨7034709970, 9663676416⟩, 30, [], 30⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7034709970 9663676416 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 6106583 (mod 8388608): B = 7034783698 (mod 9663676416), clock 30, endpoint 2538244559 + 3486784401 z. -/
def route140 : Chain :=
  ⟨⟨7034783698, 9663676416⟩, 30, [], 30⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7034783698 9663676416 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 6106671 (mod 8388608): B = 7034885074 (mod 9663676416), clock 30, endpoint 282031238 + 387420489 z. -/
def route141 : Chain :=
  ⟨⟨7034885074, 9663676416⟩, 30, [], 30⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7034885074 9663676416 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 6106694 (mod 8388608): B = 7034911570 (mod 9663676416), clock 30, endpoint 2538290702 + 3486784401 z. -/
def route142 : Chain :=
  ⟨⟨7034911570, 9663676416⟩, 30, [], 30⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7034911570 9663676416 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 6106899 (mod 8388608): B = 7035147730 (mod 9663676416), clock 30, endpoint 282041768 + 387420489 z. -/
def route143 : Chain :=
  ⟨⟨7035147730, 9663676416⟩, 30, [], 30⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7035147730 9663676416 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 6107078 (mod 8388608): B = 7035353938 (mod 9663676416), clock 30, endpoint 846150104 + 1162261467 z. -/
def route144 : Chain :=
  ⟨⟨7035353938, 9663676416⟩, 30, [], 30⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7035353938 9663676416 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 6107339 (mod 8388608): B = 7035654610 (mod 9663676416), clock 30, endpoint 846186266 + 1162261467 z. -/
def route145 : Chain :=
  ⟨⟨7035654610, 9663676416⟩, 30, [], 30⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7035654610 9663676416 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 6107449 (mod 8388608): B = 7035781330 (mod 9663676416), clock 30, endpoint 94022390 + 129140163 z. -/
def route146 : Chain :=
  ⟨⟨7035781330, 9663676416⟩, 30, [], 30⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7035781330 9663676416 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 6107897 (mod 8388608): B = 7036297426 (mod 9663676416), clock 30, endpoint 31343096 + 43046721 z. -/
def route147 : Chain :=
  ⟨⟨7036297426, 9663676416⟩, 30, [], 30⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7036297426 9663676416 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 6108480 (mod 8388608): B = 7036969042 (mod 9663676416), clock 30, endpoint 282114785 + 387420489 z. -/
def route148 : Chain :=
  ⟨⟨7036969042, 9663676416⟩, 30, [], 30⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7036969042 9663676416 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 6108627 (mod 8388608): B = 7037138386 (mod 9663676416), clock 30, endpoint 94040525 + 129140163 z. -/
def route149 : Chain :=
  ⟨⟨7037138386, 9663676416⟩, 30, [], 30⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7037138386 9663676416 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 6108839 (mod 8388608): B = 7037382610 (mod 9663676416), clock 30, endpoint 846394094 + 1162261467 z. -/
def route150 : Chain :=
  ⟨⟨7037382610, 9663676416⟩, 30, [], 30⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7037382610 9663676416 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 6108991 (mod 8388608): B = 7037557714 (mod 9663676416), clock 30, endpoint 846415154 + 1162261467 z. -/
def route151 : Chain :=
  ⟨⟨7037557714, 9663676416⟩, 30, [], 30⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7037557714 9663676416 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 6109506 (mod 8388608): B = 7038150994 (mod 9663676416), clock 30, endpoint 282162170 + 387420489 z. -/
def route152 : Chain :=
  ⟨⟨7038150994, 9663676416⟩, 30, [], 30⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7038150994 9663676416 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 6109539 (mod 8388608): B = 7038189010 (mod 9663676416), clock 30, endpoint 94054565 + 129140163 z. -/
def route153 : Chain :=
  ⟨⟨7038189010, 9663676416⟩, 30, [], 30⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7038189010 9663676416 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 6110223 (mod 8388608): B = 7038976978 (mod 9663676416), clock 30, endpoint 94065095 + 129140163 z. -/
def route154 : Chain :=
  ⟨⟨7038976978, 9663676416⟩, 30, [], 30⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7038976978 9663676416 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 6110291 (mod 8388608): B = 7039055314 (mod 9663676416), clock 30, endpoint 31355381 + 43046721 z. -/
def route155 : Chain :=
  ⟨⟨7039055314, 9663676416⟩, 30, [], 30⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7039055314 9663676416 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 6110565 (mod 8388608): B = 7039370962 (mod 9663676416), clock 30, endpoint 94070360 + 129140163 z. -/
def route156 : Chain :=
  ⟨⟨7039370962, 9663676416⟩, 30, [], 30⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7039370962 9663676416 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 6110743 (mod 8388608): B = 7039576018 (mod 9663676416), clock 30, endpoint 2539973693 + 3486784401 z. -/
def route157 : Chain :=
  ⟨⟨7039576018, 9663676416⟩, 30, [], 30⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7039576018 9663676416 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 6111142 (mod 8388608): B = 7040035666 (mod 9663676416), clock 30, endpoint 846713180 + 1162261467 z. -/
def route158 : Chain :=
  ⟨⟨7040035666, 9663676416⟩, 30, [], 30⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7040035666 9663676416 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 6111216 (mod 8388608): B = 7040120914 (mod 9663676416), clock 30, endpoint 282241145 + 387420489 z. -/
def route159 : Chain :=
  ⟨⟨7040120914, 9663676416⟩, 30, [], 30⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7040120914 9663676416 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 6111392 (mod 8388608): B = 7040323666 (mod 9663676416), clock 30, endpoint 846747818 + 1162261467 z. -/
def route160 : Chain :=
  ⟨⟨7040323666, 9663676416⟩, 30, [], 30⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7040323666 9663676416 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 6111475 (mod 8388608): B = 7040419282 (mod 9663676416), clock 30, endpoint 2540277956 + 3486784401 z. -/
def route161 : Chain :=
  ⟨⟨7040419282, 9663676416⟩, 30, [], 30⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7040419282 9663676416 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 6111570 (mod 8388608): B = 7040528722 (mod 9663676416), clock 30, endpoint 846772481 + 1162261467 z. -/
def route162 : Chain :=
  ⟨⟨7040528722, 9663676416⟩, 30, [], 30⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7040528722 9663676416 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 6111604 (mod 8388608): B = 7040567890 (mod 9663676416), clock 30, endpoint 282259064 + 387420489 z. -/
def route163 : Chain :=
  ⟨⟨7040567890, 9663676416⟩, 30, [], 30⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7040567890 9663676416 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 6111794 (mod 8388608): B = 7040786770 (mod 9663676416), clock 30, endpoint 282267839 + 387420489 z. -/
def route164 : Chain :=
  ⟨⟨7040786770, 9663676416⟩, 30, [], 30⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7040786770 9663676416 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 6111911 (mod 8388608): B = 7040921554 (mod 9663676416), clock 30, endpoint 2540459180 + 3486784401 z. -/
def route165 : Chain :=
  ⟨⟨7040921554, 9663676416⟩, 30, [], 30⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7040921554 9663676416 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 6111950 (mod 8388608): B = 7040966482 (mod 9663676416), clock 30, endpoint 846825131 + 1162261467 z. -/
def route166 : Chain :=
  ⟨⟨7040966482, 9663676416⟩, 30, [], 30⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7040966482 9663676416 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 6112047 (mod 8388608): B = 7041078226 (mod 9663676416), clock 30, endpoint 94093175 + 129140163 z. -/
def route167 : Chain :=
  ⟨⟨7041078226, 9663676416⟩, 30, [], 30⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7041078226 9663676416 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 6112190 (mod 8388608): B = 7041242962 (mod 9663676416), clock 30, endpoint 846858383 + 1162261467 z. -/
def route168 : Chain :=
  ⟨⟨7041242962, 9663676416⟩, 30, [], 30⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7041242962 9663676416 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 6112248 (mod 8388608): B = 7041309778 (mod 9663676416), clock 30, endpoint 2540599256 + 3486784401 z. -/
def route169 : Chain :=
  ⟨⟨7041309778, 9663676416⟩, 30, [], 30⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7041309778 9663676416 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 6112318 (mod 8388608): B = 7041390418 (mod 9663676416), clock 30, endpoint 282292040 + 387420489 z. -/
def route170 : Chain :=
  ⟨⟨7041390418, 9663676416⟩, 30, [], 30⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7041390418 9663676416 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 6112514 (mod 8388608): B = 7041616210 (mod 9663676416), clock 30, endpoint 2540709821 + 3486784401 z. -/
def route171 : Chain :=
  ⟨⟨7041616210, 9663676416⟩, 30, [], 30⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7041616210 9663676416 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 6112782 (mod 8388608): B = 7041924946 (mod 9663676416), clock 30, endpoint 282313469 + 387420489 z. -/
def route172 : Chain :=
  ⟨⟨7041924946, 9663676416⟩, 30, [], 30⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7041924946 9663676416 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 6113010 (mod 8388608): B = 7042187602 (mod 9663676416), clock 30, endpoint 282323999 + 387420489 z. -/
def route173 : Chain :=
  ⟨⟨7042187602, 9663676416⟩, 30, [], 30⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7042187602 9663676416 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 6113200 (mod 8388608): B = 7042406482 (mod 9663676416), clock 30, endpoint 282332774 + 387420489 z. -/
def route174 : Chain :=
  ⟨⟨7042406482, 9663676416⟩, 30, [], 30⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7042406482 9663676416 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 6113265 (mod 8388608): B = 7042481362 (mod 9663676416), clock 30, endpoint 847007327 + 1162261467 z. -/
def route175 : Chain :=
  ⟨⟨7042481362, 9663676416⟩, 30, [], 30⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7042481362 9663676416 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 6113415 (mod 8388608): B = 7042654162 (mod 9663676416), clock 30, endpoint 94114235 + 129140163 z. -/
def route176 : Chain :=
  ⟨⟨7042654162, 9663676416⟩, 30, [], 30⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7042654162 9663676416 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 6113529 (mod 8388608): B = 7042785490 (mod 9663676416), clock 30, endpoint 94115990 + 129140163 z. -/
def route177 : Chain :=
  ⟨⟨7042785490, 9663676416⟩, 30, [], 30⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7042785490 9663676416 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 6113694 (mod 8388608): B = 7042975570 (mod 9663676416), clock 30, endpoint 282355589 + 387420489 z. -/
def route178 : Chain :=
  ⟨⟨7042975570, 9663676416⟩, 30, [], 30⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7042975570 9663676416 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 6114298 (mod 8388608): B = 7043671378 (mod 9663676416), clock 30, endpoint 847150451 + 1162261467 z. -/
def route179 : Chain :=
  ⟨⟨7043671378, 9663676416⟩, 30, [], 30⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7043671378 9663676416 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 6114517 (mod 8388608): B = 7043923666 (mod 9663676416), clock 30, endpoint 94131200 + 129140163 z. -/
def route180 : Chain :=
  ⟨⟨7043923666, 9663676416⟩, 30, [], 30⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7043923666 9663676416 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 6115079 (mod 8388608): B = 7044571090 (mod 9663676416), clock 30, endpoint 847258661 + 1162261467 z. -/
def route181 : Chain :=
  ⟨⟨7044571090, 9663676416⟩, 30, [], 30⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7044571090 9663676416 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 6115126 (mod 8388608): B = 7044625234 (mod 9663676416), clock 30, endpoint 2541795518 + 3486784401 z. -/
def route182 : Chain :=
  ⟨⟨7044625234, 9663676416⟩, 30, [], 30⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7044625234 9663676416 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 6115193 (mod 8388608): B = 7044702418 (mod 9663676416), clock 30, endpoint 31380536 + 43046721 z. -/
def route183 : Chain :=
  ⟨⟨7044702418, 9663676416⟩, 30, [], 30⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7044702418 9663676416 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 6115610 (mod 8388608): B = 7045182802 (mod 9663676416), clock 30, endpoint 2541996695 + 3486784401 z. -/
def route184 : Chain :=
  ⟨⟨7045182802, 9663676416⟩, 30, [], 30⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7045182802 9663676416 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 6115636 (mod 8388608): B = 7045212754 (mod 9663676416), clock 30, endpoint 847335836 + 1162261467 z. -/
def route185 : Chain :=
  ⟨⟨7045212754, 9663676416⟩, 30, [], 30⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7045212754 9663676416 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 6115764 (mod 8388608): B = 7045360210 (mod 9663676416), clock 30, endpoint 94150397 + 129140163 z. -/
def route186 : Chain :=
  ⟨⟨7045360210, 9663676416⟩, 30, [], 30⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7045360210 9663676416 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 6115976 (mod 8388608): B = 7045604434 (mod 9663676416), clock 30, endpoint 847382942 + 1162261467 z. -/
def route187 : Chain :=
  ⟨⟨7045604434, 9663676416⟩, 30, [], 30⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7045604434 9663676416 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 6116199 (mod 8388608): B = 7045861330 (mod 9663676416), clock 30, endpoint 68640520979 + 94143178827 z. -/
def route188 : Chain :=
  ⟨⟨7045861330, 9663676416⟩, 30, [], 30⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7045861330 9663676416 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 6116270 (mod 8388608): B = 7045943122 (mod 9663676416), clock 30, endpoint 7626813086 + 10460353203 z. -/
def route189 : Chain :=
  ⟨⟨7045943122, 9663676416⟩, 30, [], 30⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7045943122 9663676416 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 6116280 (mod 8388608): B = 7045954642 (mod 9663676416), clock 30, endpoint 847425062 + 1162261467 z. -/
def route190 : Chain :=
  ⟨⟨7045954642, 9663676416⟩, 30, [], 30⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7045954642 9663676416 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 6116416 (mod 8388608): B = 7046111314 (mod 9663676416), clock 30, endpoint 847443905 + 1162261467 z. -/
def route191 : Chain :=
  ⟨⟨7046111314, 9663676416⟩, 30, [], 30⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7046111314 9663676416 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 6116600 (mod 8388608): B = 7046323282 (mod 9663676416), clock 30, endpoint 94163267 + 129140163 z. -/
def route192 : Chain :=
  ⟨⟨7046323282, 9663676416⟩, 30, [], 30⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7046323282 9663676416 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 6116612 (mod 8388608): B = 7046337106 (mod 9663676416), clock 30, endpoint 282490355 + 387420489 z. -/
def route193 : Chain :=
  ⟨⟨7046337106, 9663676416⟩, 30, [], 30⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7046337106 9663676416 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 6117814 (mod 8388608): B = 7047721810 (mod 9663676416), clock 30, endpoint 2542912805 + 3486784401 z. -/
def route194 : Chain :=
  ⟨⟨7047721810, 9663676416⟩, 30, [], 30⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7047721810 9663676416 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 6117842 (mod 8388608): B = 7047754066 (mod 9663676416), clock 30, endpoint 2542924442 + 3486784401 z. -/
def route195 : Chain :=
  ⟨⟨7047754066, 9663676416⟩, 30, [], 30⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7047754066 9663676416 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 6118146 (mod 8388608): B = 7048104274 (mod 9663676416), clock 30, endpoint 2543050802 + 3486784401 z. -/
def route196 : Chain :=
  ⟨⟨7048104274, 9663676416⟩, 30, [], 30⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7048104274 9663676416 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 6118718 (mod 8388608): B = 7048763218 (mod 9663676416), clock 30, endpoint 282587618 + 387420489 z. -/
def route197 : Chain :=
  ⟨⟨7048763218, 9663676416⟩, 30, [], 30⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7048763218 9663676416 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 6118798 (mod 8388608): B = 7048855378 (mod 9663676416), clock 30, endpoint 2543321810 + 3486784401 z. -/
def route198 : Chain :=
  ⟨⟨7048855378, 9663676416⟩, 30, [], 30⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7048855378 9663676416 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 6119562 (mod 8388608): B = 7049735506 (mod 9663676416), clock 30, endpoint 2543639375 + 3486784401 z. -/
def route199 : Chain :=
  ⟨⟨7049735506, 9663676416⟩, 30, [], 30⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7049735506 9663676416 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 6119759 (mod 8388608): B = 7049962450 (mod 9663676416), clock 30, endpoint 282635696 + 387420489 z. -/
def route200 : Chain :=
  ⟨⟨7049962450, 9663676416⟩, 30, [], 30⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7049962450 9663676416 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 6119949 (mod 8388608): B = 7050181330 (mod 9663676416), clock 30, endpoint 282644471 + 387420489 z. -/
def route201 : Chain :=
  ⟨⟨7050181330, 9663676416⟩, 30, [], 30⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7050181330 9663676416 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 6119967 (mod 8388608): B = 7050202066 (mod 9663676416), clock 30, endpoint 31405034 + 43046721 z. -/
def route202 : Chain :=
  ⟨⟨7050202066, 9663676416⟩, 30, [], 30⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7050202066 9663676416 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 6120101 (mod 8388608): B = 7050356434 (mod 9663676416), clock 30, endpoint 282651491 + 387420489 z. -/
def route203 : Chain :=
  ⟨⟨7050356434, 9663676416⟩, 30, [], 30⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7050356434 9663676416 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 6120590 (mod 8388608): B = 7050919762 (mod 9663676416), clock 30, endpoint 2544066668 + 3486784401 z. -/
def route204 : Chain :=
  ⟨⟨7050919762, 9663676416⟩, 30, [], 30⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7050919762 9663676416 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 6120755 (mod 8388608): B = 7051109842 (mod 9663676416), clock 30, endpoint 282681695 + 387420489 z. -/
def route205 : Chain :=
  ⟨⟨7051109842, 9663676416⟩, 30, [], 30⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7051109842 9663676416 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 6120782 (mod 8388608): B = 7051140946 (mod 9663676416), clock 30, endpoint 848048825 + 1162261467 z. -/
def route206 : Chain :=
  ⟨⟨7051140946, 9663676416⟩, 30, [], 30⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7051140946 9663676416 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 6120869 (mod 8388608): B = 7051241170 (mod 9663676416), clock 30, endpoint 282686960 + 387420489 z. -/
def route207 : Chain :=
  ⟨⟨7051241170, 9663676416⟩, 30, [], 30⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7051241170 9663676416 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 6121287 (mod 8388608): B = 7051722706 (mod 9663676416), clock 30, endpoint 282706265 + 387420489 z. -/
def route208 : Chain :=
  ⟨⟨7051722706, 9663676416⟩, 30, [], 30⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7051722706 9663676416 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 6121699 (mod 8388608): B = 7052197330 (mod 9663676416), clock 30, endpoint 94241765 + 129140163 z. -/
def route209 : Chain :=
  ⟨⟨7052197330, 9663676416⟩, 30, [], 30⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7052197330 9663676416 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 6122039 (mod 8388608): B = 7052589010 (mod 9663676416), clock 30, endpoint 282740996 + 387420489 z. -/
def route210 : Chain :=
  ⟨⟨7052589010, 9663676416⟩, 30, [], 30⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7052589010 9663676416 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 6122078 (mod 8388608): B = 7052633938 (mod 9663676416), clock 30, endpoint 2544685166 + 3486784401 z. -/
def route211 : Chain :=
  ⟨⟨7052633938, 9663676416⟩, 30, [], 30⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7052633938 9663676416 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 6122085 (mod 8388608): B = 7052642002 (mod 9663676416), clock 30, endpoint 282743120 + 387420489 z. -/
def route212 : Chain :=
  ⟨⟨7052642002, 9663676416⟩, 30, [], 30⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7052642002 9663676416 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 6122388 (mod 8388608): B = 7052991058 (mod 9663676416), clock 30, endpoint 2544814019 + 3486784401 z. -/
def route213 : Chain :=
  ⟨⟨7052991058, 9663676416⟩, 30, [], 30⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7052991058 9663676416 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 6122714 (mod 8388608): B = 7053366610 (mod 9663676416), clock 30, endpoint 2544949523 + 3486784401 z. -/
def route214 : Chain :=
  ⟨⟨7053366610, 9663676416⟩, 30, [], 30⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7053366610 9663676416 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 6122904 (mod 8388608): B = 7053585490 (mod 9663676416), clock 30, endpoint 2545028498 + 3486784401 z. -/
def route215 : Chain :=
  ⟨⟨7053585490, 9663676416⟩, 30, [], 30⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7053585490 9663676416 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 6122959 (mod 8388608): B = 7053648850 (mod 9663676416), clock 30, endpoint 282783485 + 387420489 z. -/
def route216 : Chain :=
  ⟨⟨7053648850, 9663676416⟩, 30, [], 30⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7053648850 9663676416 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 6123156 (mod 8388608): B = 7053875794 (mod 9663676416), clock 30, endpoint 848377748 + 1162261467 z. -/
def route217 : Chain :=
  ⟨⟨7053875794, 9663676416⟩, 30, [], 30⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7053875794 9663676416 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 6123181 (mod 8388608): B = 7053904594 (mod 9663676416), clock 30, endpoint 94264580 + 129140163 z. -/
def route218 : Chain :=
  ⟨⟨7053904594, 9663676416⟩, 30, [], 30⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7053904594 9663676416 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 6123187 (mod 8388608): B = 7053911506 (mod 9663676416), clock 30, endpoint 282794015 + 387420489 z. -/
def route219 : Chain :=
  ⟨⟨7053911506, 9663676416⟩, 30, [], 30⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7053911506 9663676416 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 6123327 (mod 8388608): B = 7054072786 (mod 9663676416), clock 30, endpoint 2545204322 + 3486784401 z. -/
def route220 : Chain :=
  ⟨⟨7054072786, 9663676416⟩, 30, [], 30⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7054072786 9663676416 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 6123539 (mod 8388608): B = 7054317010 (mod 9663676416), clock 30, endpoint 2545292441 + 3486784401 z. -/
def route221 : Chain :=
  ⟨⟨7054317010, 9663676416⟩, 30, [], 30⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7054317010 9663676416 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 6123906 (mod 8388608): B = 7054739794 (mod 9663676416), clock 30, endpoint 7636334960 + 10460353203 z. -/
def route222 : Chain :=
  ⟨⟨7054739794, 9663676416⟩, 30, [], 30⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7054739794 9663676416 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 6124549 (mod 8388608): B = 7055480530 (mod 9663676416), clock 30, endpoint 94285640 + 129140163 z. -/
def route223 : Chain :=
  ⟨⟨7055480530, 9663676416⟩, 30, [], 30⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7055480530 9663676416 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 6124785 (mod 8388608): B = 7055752402 (mod 9663676416), clock 30, endpoint 848603450 + 1162261467 z. -/
def route224 : Chain :=
  ⟨⟨7055752402, 9663676416⟩, 30, [], 30⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7055752402 9663676416 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 6124920 (mod 8388608): B = 7055907922 (mod 9663676416), clock 30, endpoint 2545866470 + 3486784401 z. -/
def route225 : Chain :=
  ⟨⟨7055907922, 9663676416⟩, 30, [], 30⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7055907922 9663676416 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 6125319 (mod 8388608): B = 7056367570 (mod 9663676416), clock 30, endpoint 848677439 + 1162261467 z. -/
def route226 : Chain :=
  ⟨⟨7056367570, 9663676416⟩, 30, [], 30⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7056367570 9663676416 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 6125383 (mod 8388608): B = 7056441298 (mod 9663676416), clock 30, endpoint 282895436 + 387420489 z. -/
def route227 : Chain :=
  ⟨⟨7056441298, 9663676416⟩, 30, [], 30⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7056441298 9663676416 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 6125439 (mod 8388608): B = 7056505810 (mod 9663676416), clock 30, endpoint 31433114 + 43046721 z. -/
def route228 : Chain :=
  ⟨⟨7056505810, 9663676416⟩, 30, [], 30⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7056505810 9663676416 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 6125931 (mod 8388608): B = 7057072594 (mod 9663676416), clock 30, endpoint 282920744 + 387420489 z. -/
def route229 : Chain :=
  ⟨⟨7057072594, 9663676416⟩, 30, [], 30⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7057072594 9663676416 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 6126402 (mod 8388608): B = 7057615186 (mod 9663676416), clock 30, endpoint 282942497 + 387420489 z. -/
def route230 : Chain :=
  ⟨⟨7057615186, 9663676416⟩, 30, [], 30⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7057615186 9663676416 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 6126590 (mod 8388608): B = 7057831762 (mod 9663676416), clock 30, endpoint 2546560610 + 3486784401 z. -/
def route231 : Chain :=
  ⟨⟨7057831762, 9663676416⟩, 30, [], 30⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7057831762 9663676416 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 6126706 (mod 8388608): B = 7057965394 (mod 9663676416), clock 30, endpoint 282956537 + 387420489 z. -/
def route232 : Chain :=
  ⟨⟨7057965394, 9663676416⟩, 30, [], 30⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7057965394 9663676416 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 6127250 (mod 8388608): B = 7058592082 (mod 9663676416), clock 30, endpoint 848944982 + 1162261467 z. -/
def route233 : Chain :=
  ⟨⟨7058592082, 9663676416⟩, 30, [], 30⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7058592082 9663676416 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 6127390 (mod 8388608): B = 7058753362 (mod 9663676416), clock 30, endpoint 2546893136 + 3486784401 z. -/
def route234 : Chain :=
  ⟨⟨7058753362, 9663676416⟩, 30, [], 30⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7058753362 9663676416 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 6127573 (mod 8388608): B = 7058964178 (mod 9663676416), clock 30, endpoint 2546969204 + 3486784401 z. -/
def route235 : Chain :=
  ⟨⟨7058964178, 9663676416⟩, 30, [], 30⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7058964178 9663676416 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 6127626 (mod 8388608): B = 7059025234 (mod 9663676416), clock 30, endpoint 282999026 + 387420489 z. -/
def route236 : Chain :=
  ⟨⟨7059025234, 9663676416⟩, 30, [], 30⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7059025234 9663676416 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 6127879 (mod 8388608): B = 7059316690 (mod 9663676416), clock 30, endpoint 94336904 + 129140163 z. -/
def route237 : Chain :=
  ⟨⟨7059316690, 9663676416⟩, 30, [], 30⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7059316690 9663676416 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 6128500 (mod 8388608): B = 7060032082 (mod 9663676416), clock 30, endpoint 283039391 + 387420489 z. -/
def route238 : Chain :=
  ⟨⟨7060032082, 9663676416⟩, 30, [], 30⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7060032082 9663676416 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 6128522 (mod 8388608): B = 7060057426 (mod 9663676416), clock 30, endpoint 849121220 + 1162261467 z. -/
def route239 : Chain :=
  ⟨⟨7060057426, 9663676416⟩, 30, [], 30⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7060057426 9663676416 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 6128853 (mod 8388608): B = 7060438738 (mod 9663676416), clock 30, endpoint 849167084 + 1162261467 z. -/
def route240 : Chain :=
  ⟨⟨7060438738, 9663676416⟩, 30, [], 30⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7060438738 9663676416 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 6128872 (mod 8388608): B = 7060460626 (mod 9663676416), clock 30, endpoint 283056572 + 387420489 z. -/
def route241 : Chain :=
  ⟨⟨7060460626, 9663676416⟩, 30, [], 30⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7060460626 9663676416 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 6128917 (mod 8388608): B = 7060512466 (mod 9663676416), clock 30, endpoint 283058651 + 387420489 z. -/
def route242 : Chain :=
  ⟨⟨7060512466, 9663676416⟩, 30, [], 30⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7060512466 9663676416 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 6129006 (mod 8388608): B = 7060614994 (mod 9663676416), clock 30, endpoint 7642694513 + 10460353203 z. -/
def route243 : Chain :=
  ⟨⟨7060614994, 9663676416⟩, 30, [], 30⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7060614994 9663676416 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 6129070 (mod 8388608): B = 7060688722 (mod 9663676416), clock 30, endpoint 283065716 + 387420489 z. -/
def route244 : Chain :=
  ⟨⟨7060688722, 9663676416⟩, 30, [], 30⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7060688722 9663676416 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 6129108 (mod 8388608): B = 7060732498 (mod 9663676416), clock 30, endpoint 283067471 + 387420489 z. -/
def route245 : Chain :=
  ⟨⟨7060732498, 9663676416⟩, 30, [], 30⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7060732498 9663676416 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 6129287 (mod 8388608): B = 7060938706 (mod 9663676416), clock 30, endpoint 849227213 + 1162261467 z. -/
def route246 : Chain :=
  ⟨⟨7060938706, 9663676416⟩, 30, [], 30⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7060938706 9663676416 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 6129682 (mod 8388608): B = 7061393746 (mod 9663676416), clock 30, endpoint 849281942 + 1162261467 z. -/
def route247 : Chain :=
  ⟨⟨7061393746, 9663676416⟩, 30, [], 30⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7061393746 9663676416 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 6129906 (mod 8388608): B = 7061651794 (mod 9663676416), clock 30, endpoint 283104326 + 387420489 z. -/
def route248 : Chain :=
  ⟨⟨7061651794, 9663676416⟩, 30, [], 30⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7061651794 9663676416 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 6130470 (mod 8388608): B = 7062301522 (mod 9663676416), clock 30, endpoint 94376792 + 129140163 z. -/
def route249 : Chain :=
  ⟨⟨7062301522, 9663676416⟩, 30, [], 30⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7062301522 9663676416 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 6131696 (mod 8388608): B = 7063713874 (mod 9663676416), clock 30, endpoint 849560987 + 1162261467 z. -/
def route250 : Chain :=
  ⟨⟨7063713874, 9663676416⟩, 30, [], 30⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7063713874 9663676416 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 6132038 (mod 8388608): B = 7064107858 (mod 9663676416), clock 30, endpoint 849608372 + 1162261467 z. -/
def route251 : Chain :=
  ⟨⟨7064107858, 9663676416⟩, 30, [], 30⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7064107858 9663676416 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 6132180 (mod 8388608): B = 7064271442 (mod 9663676416), clock 30, endpoint 94403117 + 129140163 z. -/
def route252 : Chain :=
  ⟨⟨7064271442, 9663676416⟩, 30, [], 30⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7064271442 9663676416 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 6132209 (mod 8388608): B = 7064304850 (mod 9663676416), clock 30, endpoint 283210688 + 387420489 z. -/
def route253 : Chain :=
  ⟨⟨7064304850, 9663676416⟩, 30, [], 30⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7064304850 9663676416 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 6132530 (mod 8388608): B = 7064674642 (mod 9663676416), clock 30, endpoint 849676538 + 1162261467 z. -/
def route254 : Chain :=
  ⟨⟨7064674642, 9663676416⟩, 30, [], 30⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7064674642 9663676416 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 6133625 (mod 8388608): B = 7065936082 (mod 9663676416), clock 30, endpoint 94425365 + 129140163 z. -/
def route255 : Chain :=
  ⟨⟨7065936082, 9663676416⟩, 30, [], 30⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7065936082 9663676416 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 6133747 (mod 8388608): B = 7066076626 (mod 9663676416), clock 30, endpoint 31475747 + 43046721 z. -/
def route256 : Chain :=
  ⟨⟨7066076626, 9663676416⟩, 30, [], 30⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7066076626 9663676416 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 6134558 (mod 8388608): B = 7067010898 (mod 9663676416), clock 30, endpoint 2549872568 + 3486784401 z. -/
def route257 : Chain :=
  ⟨⟨7067010898, 9663676416⟩, 30, [], 30⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7067010898 9663676416 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 6134782 (mod 8388608): B = 7067268946 (mod 9663676416), clock 30, endpoint 2549965673 + 3486784401 z. -/
def route258 : Chain :=
  ⟨⟨7067268946, 9663676416⟩, 30, [], 30⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7067268946 9663676416 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 6134838 (mod 8388608): B = 7067333458 (mod 9663676416), clock 30, endpoint 283332107 + 387420489 z. -/
def route259 : Chain :=
  ⟨⟨7067333458, 9663676416⟩, 30, [], 30⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7067333458 9663676416 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 6135007 (mod 8388608): B = 7067528146 (mod 9663676416), clock 30, endpoint 850019732 + 1162261467 z. -/
def route260 : Chain :=
  ⟨⟨7067528146, 9663676416⟩, 30, [], 30⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7067528146 9663676416 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 6136047 (mod 8388608): B = 7068726226 (mod 9663676416), clock 30, endpoint 283387943 + 387420489 z. -/
def route261 : Chain :=
  ⟨⟨7068726226, 9663676416⟩, 30, [], 30⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7068726226 9663676416 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 6136299 (mod 8388608): B = 7069016530 (mod 9663676416), clock 30, endpoint 850198742 + 1162261467 z. -/
def route262 : Chain :=
  ⟨⟨7069016530, 9663676416⟩, 30, [], 30⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7069016530 9663676416 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 6136743 (mod 8388608): B = 7069528018 (mod 9663676416), clock 30, endpoint 850260260 + 1162261467 z. -/
def route263 : Chain :=
  ⟨⟨7069528018, 9663676416⟩, 30, [], 30⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7069528018 9663676416 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 6136747 (mod 8388608): B = 7069532626 (mod 9663676416), clock 30, endpoint 2550782441 + 3486784401 z. -/
def route264 : Chain :=
  ⟨⟨7069532626, 9663676416⟩, 30, [], 30⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7069532626 9663676416 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 6137271 (mod 8388608): B = 7070136274 (mod 9663676416), clock 30, endpoint 283444472 + 387420489 z. -/
def route265 : Chain :=
  ⟨⟨7070136274, 9663676416⟩, 30, [], 30⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7070136274 9663676416 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 6137605 (mod 8388608): B = 7070521042 (mod 9663676416), clock 30, endpoint 283459898 + 387420489 z. -/
def route266 : Chain :=
  ⟨⟨7070521042, 9663676416⟩, 30, [], 30⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7070521042 9663676416 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 6137871 (mod 8388608): B = 7070827474 (mod 9663676416), clock 30, endpoint 283472183 + 387420489 z. -/
def route267 : Chain :=
  ⟨⟨7070827474, 9663676416⟩, 30, [], 30⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7070827474 9663676416 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 6137879 (mod 8388608): B = 7070836690 (mod 9663676416), clock 30, endpoint 283472552 + 387420489 z. -/
def route268 : Chain :=
  ⟨⟨7070836690, 9663676416⟩, 30, [], 30⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7070836690 9663676416 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 6138395 (mod 8388608): B = 7071431122 (mod 9663676416), clock 30, endpoint 850489148 + 1162261467 z. -/
def route269 : Chain :=
  ⟨⟨7071431122, 9663676416⟩, 30, [], 30⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7071431122 9663676416 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 6138510 (mod 8388608): B = 7071563602 (mod 9663676416), clock 30, endpoint 283501694 + 387420489 z. -/
def route270 : Chain :=
  ⟨⟨7071563602, 9663676416⟩, 30, [], 30⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7071563602 9663676416 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 6138671 (mod 8388608): B = 7071749074 (mod 9663676416), clock 30, endpoint 94503044 + 129140163 z. -/
def route271 : Chain :=
  ⟨⟨7071749074, 9663676416⟩, 30, [], 30⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7071749074 9663676416 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 6138747 (mod 8388608): B = 7071836626 (mod 9663676416), clock 30, endpoint 31501406 + 43046721 z. -/
def route272 : Chain :=
  ⟨⟨7071836626, 9663676416⟩, 30, [], 30⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7071836626 9663676416 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 6138874 (mod 8388608): B = 7071982930 (mod 9663676416), clock 30, endpoint 850555514 + 1162261467 z. -/
def route273 : Chain :=
  ⟨⟨7071982930, 9663676416⟩, 30, [], 30⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7071982930 9663676416 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 6139461 (mod 8388608): B = 7072659154 (mod 9663676416), clock 30, endpoint 31505069 + 43046721 z. -/
def route274 : Chain :=
  ⟨⟨7072659154, 9663676416⟩, 30, [], 30⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7072659154 9663676416 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 6139683 (mod 8388608): B = 7072914898 (mod 9663676416), clock 30, endpoint 94518623 + 129140163 z. -/
def route275 : Chain :=
  ⟨⟨7072914898, 9663676416⟩, 30, [], 30⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7072914898 9663676416 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 6139753 (mod 8388608): B = 7072995538 (mod 9663676416), clock 30, endpoint 850677302 + 1162261467 z. -/
def route276 : Chain :=
  ⟨⟨7072995538, 9663676416⟩, 30, [], 30⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7072995538 9663676416 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 6139925 (mod 8388608): B = 7073193682 (mod 9663676416), clock 30, endpoint 94522349 + 129140163 z. -/
def route277 : Chain :=
  ⟨⟨7073193682, 9663676416⟩, 30, [], 30⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7073193682 9663676416 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 6140753 (mod 8388608): B = 7074147538 (mod 9663676416), clock 30, endpoint 850815854 + 1162261467 z. -/
def route278 : Chain :=
  ⟨⟨7074147538, 9663676416⟩, 30, [], 30⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7074147538 9663676416 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 6141187 (mod 8388608): B = 7074647506 (mod 9663676416), clock 30, endpoint 850875986 + 1162261467 z. -/
def route279 : Chain :=
  ⟨⟨7074647506, 9663676416⟩, 30, [], 30⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7074647506 9663676416 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 6141307 (mod 8388608): B = 7074785746 (mod 9663676416), clock 30, endpoint 94543625 + 129140163 z. -/
def route280 : Chain :=
  ⟨⟨7074785746, 9663676416⟩, 30, [], 30⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7074785746 9663676416 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 6141492 (mod 8388608): B = 7074998866 (mod 9663676416), clock 30, endpoint 31515491 + 43046721 z. -/
def route281 : Chain :=
  ⟨⟨7074998866, 9663676416⟩, 30, [], 30⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7074998866 9663676416 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 6141619 (mod 8388608): B = 7075145170 (mod 9663676416), clock 30, endpoint 2552807522 + 3486784401 z. -/
def route282 : Chain :=
  ⟨⟨7075145170, 9663676416⟩, 30, [], 30⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7075145170 9663676416 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 6141763 (mod 8388608): B = 7075311058 (mod 9663676416), clock 30, endpoint 283651931 + 387420489 z. -/
def route283 : Chain :=
  ⟨⟨7075311058, 9663676416⟩, 30, [], 30⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7075311058 9663676416 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 6142065 (mod 8388608): B = 7075658962 (mod 9663676416), clock 30, endpoint 2552992904 + 3486784401 z. -/
def route284 : Chain :=
  ⟨⟨7075658962, 9663676416⟩, 30, [], 30⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7075658962 9663676416 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 6142355 (mod 8388608): B = 7075993042 (mod 9663676416), clock 30, endpoint 283679273 + 387420489 z. -/
def route285 : Chain :=
  ⟨⟨7075993042, 9663676416⟩, 30, [], 30⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7075993042 9663676416 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 6142407 (mod 8388608): B = 7076052946 (mod 9663676416), clock 30, endpoint 2553135059 + 3486784401 z. -/
def route286 : Chain :=
  ⟨⟨7076052946, 9663676416⟩, 30, [], 30⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7076052946 9663676416 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 6142422 (mod 8388608): B = 7076070226 (mod 9663676416), clock 30, endpoint 2553141293 + 3486784401 z. -/
def route287 : Chain :=
  ⟨⟨7076070226, 9663676416⟩, 30, [], 30⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7076070226 9663676416 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 6142545 (mod 8388608): B = 7076211922 (mod 9663676416), clock 30, endpoint 851064140 + 1162261467 z. -/
def route288 : Chain :=
  ⟨⟨7076211922, 9663676416⟩, 30, [], 30⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7076211922 9663676416 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 6142554 (mod 8388608): B = 7076222290 (mod 9663676416), clock 30, endpoint 2553196160 + 3486784401 z. -/
def route289 : Chain :=
  ⟨⟨7076222290, 9663676416⟩, 30, [], 30⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7076222290 9663676416 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 6142714 (mod 8388608): B = 7076406610 (mod 9663676416), clock 30, endpoint 851087555 + 1162261467 z. -/
def route290 : Chain :=
  ⟨⟨7076406610, 9663676416⟩, 30, [], 30⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7076406610 9663676416 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 6143186 (mod 8388608): B = 7076950354 (mod 9663676416), clock 30, endpoint 851152952 + 1162261467 z. -/
def route291 : Chain :=
  ⟨⟨7076950354, 9663676416⟩, 30, [], 30⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7076950354 9663676416 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 6143359 (mod 8388608): B = 7077149650 (mod 9663676416), clock 30, endpoint 94575215 + 129140163 z. -/
def route292 : Chain :=
  ⟨⟨7077149650, 9663676416⟩, 30, [], 30⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7077149650 9663676416 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 6143564 (mod 8388608): B = 7077385810 (mod 9663676416), clock 30, endpoint 283735109 + 387420489 z. -/
def route293 : Chain :=
  ⟨⟨7077385810, 9663676416⟩, 30, [], 30⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7077385810 9663676416 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 6143576 (mod 8388608): B = 7077399634 (mod 9663676416), clock 30, endpoint 851206988 + 1162261467 z. -/
def route294 : Chain :=
  ⟨⟨7077399634, 9663676416⟩, 30, [], 30⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7077399634 9663676416 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 6143846 (mod 8388608): B = 7077710674 (mod 9663676416), clock 30, endpoint 2553733190 + 3486784401 z. -/
def route295 : Chain :=
  ⟨⟨7077710674, 9663676416⟩, 30, [], 30⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7077710674 9663676416 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 6143880 (mod 8388608): B = 7077749842 (mod 9663676416), clock 30, endpoint 851249108 + 1162261467 z. -/
def route296 : Chain :=
  ⟨⟨7077749842, 9663676416⟩, 30, [], 30⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7077749842 9663676416 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 6144104 (mod 8388608): B = 7078007890 (mod 9663676416), clock 30, endpoint 283760048 + 387420489 z. -/
def route297 : Chain :=
  ⟨⟨7078007890, 9663676416⟩, 30, [], 30⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7078007890 9663676416 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 6144286 (mod 8388608): B = 7078217554 (mod 9663676416), clock 30, endpoint 283768454 + 387420489 z. -/
def route298 : Chain :=
  ⟨⟨7078217554, 9663676416⟩, 30, [], 30⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7078217554 9663676416 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 6144330 (mod 8388608): B = 7078268242 (mod 9663676416), clock 30, endpoint 2553934367 + 3486784401 z. -/
def route299 : Chain :=
  ⟨⟨7078268242, 9663676416⟩, 30, [], 30⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7078268242 9663676416 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 6144446 (mod 8388608): B = 7078401874 (mod 9663676416), clock 30, endpoint 283775843 + 387420489 z. -/
def route300 : Chain :=
  ⟨⟨7078401874, 9663676416⟩, 30, [], 30⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7078401874 9663676416 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 6145380 (mod 8388608): B = 7079477842 (mod 9663676416), clock 30, endpoint 851456936 + 1162261467 z. -/
def route301 : Chain :=
  ⟨⟨7079477842, 9663676416⟩, 30, [], 30⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7079477842 9663676416 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 6145631 (mod 8388608): B = 7079766994 (mod 9663676416), clock 30, endpoint 7663425410 + 10460353203 z. -/
def route302 : Chain :=
  ⟨⟨7079766994, 9663676416⟩, 30, [], 30⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7079766994 9663676416 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 6146105 (mod 8388608): B = 7080313042 (mod 9663676416), clock 30, endpoint 94617488 + 129140163 z. -/
def route303 : Chain :=
  ⟨⟨7080313042, 9663676416⟩, 30, [], 30⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7080313042 9663676416 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 6146487 (mod 8388608): B = 7080753106 (mod 9663676416), clock 30, endpoint 851610314 + 1162261467 z. -/
def route304 : Chain :=
  ⟨⟨7080753106, 9663676416⟩, 30, [], 30⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7080753106 9663676416 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 6147186 (mod 8388608): B = 7081558354 (mod 9663676416), clock 30, endpoint 851707163 + 1162261467 z. -/
def route305 : Chain :=
  ⟨⟨7081558354, 9663676416⟩, 30, [], 30⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7081558354 9663676416 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 6147427 (mod 8388608): B = 7081835986 (mod 9663676416), clock 30, endpoint 31545947 + 43046721 z. -/
def route306 : Chain :=
  ⟨⟨7081835986, 9663676416⟩, 30, [], 30⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7081835986 9663676416 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 6147982 (mod 8388608): B = 7082475346 (mod 9663676416), clock 30, endpoint 851817449 + 1162261467 z. -/
def route307 : Chain :=
  ⟨⟨7082475346, 9663676416⟩, 30, [], 30⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7082475346 9663676416 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 6148212 (mod 8388608): B = 7082740306 (mod 9663676416), clock 30, endpoint 851849318 + 1162261467 z. -/
def route308 : Chain :=
  ⟨⟨7082740306, 9663676416⟩, 30, [], 30⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7082740306 9663676416 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 6148308 (mod 8388608): B = 7082850898 (mod 9663676416), clock 30, endpoint 851862617 + 1162261467 z. -/
def route309 : Chain :=
  ⟨⟨7082850898, 9663676416⟩, 30, [], 30⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7082850898 9663676416 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 6150152 (mod 8388608): B = 7084975186 (mod 9663676416), clock 30, endpoint 2556354323 + 3486784401 z. -/
def route310 : Chain :=
  ⟨⟨7084975186, 9663676416⟩, 30, [], 30⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7084975186 9663676416 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 6150285 (mod 8388608): B = 7085128402 (mod 9663676416), clock 30, endpoint 94681838 + 129140163 z. -/
def route311 : Chain :=
  ⟨⟨7085128402, 9663676416⟩, 30, [], 30⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7085128402 9663676416 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 6150542 (mod 8388608): B = 7085424466 (mod 9663676416), clock 30, endpoint 2556516431 + 3486784401 z. -/
def route312 : Chain :=
  ⟨⟨7085424466, 9663676416⟩, 30, [], 30⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7085424466 9663676416 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 6151000 (mod 8388608): B = 7085952082 (mod 9663676416), clock 30, endpoint 94692845 + 129140163 z. -/
def route313 : Chain :=
  ⟨⟨7085952082, 9663676416⟩, 30, [], 30⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7085952082 9663676416 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 6151154 (mod 8388608): B = 7086129490 (mod 9663676416), clock 30, endpoint 852256937 + 1162261467 z. -/
def route314 : Chain :=
  ⟨⟨7086129490, 9663676416⟩, 30, [], 30⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7086129490 9663676416 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 6152031 (mod 8388608): B = 7087139794 (mod 9663676416), clock 30, endpoint 284126150 + 387420489 z. -/
def route315 : Chain :=
  ⟨⟨7087139794, 9663676416⟩, 30, [], 30⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7087139794 9663676416 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 6152140 (mod 8388608): B = 7087265362 (mod 9663676416), clock 30, endpoint 94710395 + 129140163 z. -/
def route316 : Chain :=
  ⟨⟨7087265362, 9663676416⟩, 30, [], 30⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7087265362 9663676416 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 6152522 (mod 8388608): B = 7087705426 (mod 9663676416), clock 30, endpoint 852446477 + 1162261467 z. -/
def route317 : Chain :=
  ⟨⟨7087705426, 9663676416⟩, 30, [], 30⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7087705426 9663676416 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 6152598 (mod 8388608): B = 7087792978 (mod 9663676416), clock 30, endpoint 852457007 + 1162261467 z. -/
def route318 : Chain :=
  ⟨⟨7087792978, 9663676416⟩, 30, [], 30⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7087792978 9663676416 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 6152607 (mod 8388608): B = 7087803346 (mod 9663676416), clock 30, endpoint 2557374761 + 3486784401 z. -/
def route319 : Chain :=
  ⟨⟨7087803346, 9663676416⟩, 30, [], 30⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7087803346 9663676416 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 6152750 (mod 8388608): B = 7087968082 (mod 9663676416), clock 30, endpoint 852478067 + 1162261467 z. -/
def route320 : Chain :=
  ⟨⟨7087968082, 9663676416⟩, 30, [], 30⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7087968082 9663676416 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 6152767 (mod 8388608): B = 7087987666 (mod 9663676416), clock 30, endpoint 852480422 + 1162261467 z. -/
def route321 : Chain :=
  ⟨⟨7087987666, 9663676416⟩, 30, [], 30⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7087987666 9663676416 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 6153239 (mod 8388608): B = 7088531410 (mod 9663676416), clock 30, endpoint 852545819 + 1162261467 z. -/
def route322 : Chain :=
  ⟨⟨7088531410, 9663676416⟩, 30, [], 30⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7088531410 9663676416 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 6153320 (mod 8388608): B = 7088624722 (mod 9663676416), clock 30, endpoint 852557042 + 1162261467 z. -/
def route323 : Chain :=
  ⟨⟨7088624722, 9663676416⟩, 30, [], 30⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7088624722 9663676416 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 6153559 (mod 8388608): B = 7088900050 (mod 9663676416), clock 30, endpoint 284196719 + 387420489 z. -/
def route324 : Chain :=
  ⟨⟨7088900050, 9663676416⟩, 30, [], 30⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7088900050 9663676416 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 6153662 (mod 8388608): B = 7089018706 (mod 9663676416), clock 30, endpoint 852604427 + 1162261467 z. -/
def route325 : Chain :=
  ⟨⟨7089018706, 9663676416⟩, 30, [], 30⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7089018706 9663676416 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 6153738 (mod 8388608): B = 7089106258 (mod 9663676416), clock 30, endpoint 852614957 + 1162261467 z. -/
def route326 : Chain :=
  ⟨⟨7089106258, 9663676416⟩, 30, [], 30⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7089106258 9663676416 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 6153939 (mod 8388608): B = 7089337810 (mod 9663676416), clock 30, endpoint 284214269 + 387420489 z. -/
def route327 : Chain :=
  ⟨⟨7089337810, 9663676416⟩, 30, [], 30⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7089337810 9663676416 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 6154114 (mod 8388608): B = 7089539410 (mod 9663676416), clock 30, endpoint 284222351 + 387420489 z. -/
def route328 : Chain :=
  ⟨⟨7089539410, 9663676416⟩, 30, [], 30⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7089539410 9663676416 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 6154159 (mod 8388608): B = 7089591250 (mod 9663676416), clock 30, endpoint 284224430 + 387420489 z. -/
def route329 : Chain :=
  ⟨⟨7089591250, 9663676416⟩, 30, [], 30⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7089591250 9663676416 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 6154270 (mod 8388608): B = 7089719122 (mod 9663676416), clock 30, endpoint 852688667 + 1162261467 z. -/
def route330 : Chain :=
  ⟨⟨7089719122, 9663676416⟩, 30, [], 30⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7089719122 9663676416 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 6154387 (mod 8388608): B = 7089853906 (mod 9663676416), clock 30, endpoint 284234960 + 387420489 z. -/
def route331 : Chain :=
  ⟨⟨7089853906, 9663676416⟩, 30, [], 30⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7089853906 9663676416 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 6154389 (mod 8388608): B = 7089856210 (mod 9663676416), clock 30, endpoint 94745018 + 129140163 z. -/
def route332 : Chain :=
  ⟨⟨7089856210, 9663676416⟩, 30, [], 30⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7089856210 9663676416 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 6154526 (mod 8388608): B = 7090014034 (mod 9663676416), clock 30, endpoint 852724136 + 1162261467 z. -/
def route333 : Chain :=
  ⟨⟨7090014034, 9663676416⟩, 30, [], 30⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7090014034 9663676416 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 6155155 (mod 8388608): B = 7090738642 (mod 9663676416), clock 30, endpoint 284270429 + 387420489 z. -/
def route334 : Chain :=
  ⟨⟨7090738642, 9663676416⟩, 30, [], 30⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7090738642 9663676416 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 6156123 (mod 8388608): B = 7091853778 (mod 9663676416), clock 30, endpoint 94771712 + 129140163 z. -/
def route335 : Chain :=
  ⟨⟨7091853778, 9663676416⟩, 30, [], 30⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7091853778 9663676416 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 6156523 (mod 8388608): B = 7092314578 (mod 9663676416), clock 30, endpoint 284333609 + 387420489 z. -/
def route336 : Chain :=
  ⟨⟨7092314578, 9663676416⟩, 30, [], 30⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7092314578 9663676416 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 6156737 (mod 8388608): B = 7092561106 (mod 9663676416), clock 30, endpoint 853030475 + 1162261467 z. -/
def route337 : Chain :=
  ⟨⟨7092561106, 9663676416⟩, 30, [], 30⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7092561106 9663676416 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 6156783 (mod 8388608): B = 7092614098 (mod 9663676416), clock 30, endpoint 94781873 + 129140163 z. -/
def route338 : Chain :=
  ⟨⟨7092614098, 9663676416⟩, 30, [], 30⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7092614098 9663676416 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 6157139 (mod 8388608): B = 7093024210 (mod 9663676416), clock 30, endpoint 94787354 + 129140163 z. -/
def route339 : Chain :=
  ⟨⟨7093024210, 9663676416⟩, 30, [], 30⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7093024210 9663676416 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 6157171 (mod 8388608): B = 7093061074 (mod 9663676416), clock 30, endpoint 853090607 + 1162261467 z. -/
def route340 : Chain :=
  ⟨⟨7093061074, 9663676416⟩, 30, [], 30⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7093061074 9663676416 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 6157491 (mod 8388608): B = 7093429714 (mod 9663676416), clock 30, endpoint 94792772 + 129140163 z. -/
def route341 : Chain :=
  ⟨⟨7093429714, 9663676416⟩, 30, [], 30⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7093429714 9663676416 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 6157955 (mod 8388608): B = 7093964242 (mod 9663676416), clock 30, endpoint 2559597695 + 3486784401 z. -/
def route342 : Chain :=
  ⟨⟨7093964242, 9663676416⟩, 30, [], 30⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7093964242 9663676416 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 6158239 (mod 8388608): B = 7094291410 (mod 9663676416), clock 30, endpoint 2559715742 + 3486784401 z. -/
def route343 : Chain :=
  ⟨⟨7094291410, 9663676416⟩, 30, [], 30⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7094291410 9663676416 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 6158351 (mod 8388608): B = 7094420434 (mod 9663676416), clock 30, endpoint 853254101 + 1162261467 z. -/
def route344 : Chain :=
  ⟨⟨7094420434, 9663676416⟩, 30, [], 30⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7094420434 9663676416 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 6158370 (mod 8388608): B = 7094442322 (mod 9663676416), clock 30, endpoint 284418911 + 387420489 z. -/
def route345 : Chain :=
  ⟨⟨7094442322, 9663676416⟩, 30, [], 30⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7094442322 9663676416 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 6158382 (mod 8388608): B = 7094456146 (mod 9663676416), clock 30, endpoint 853258394 + 1162261467 z. -/
def route346 : Chain :=
  ⟨⟨7094456146, 9663676416⟩, 30, [], 30⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7094456146 9663676416 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 6158467 (mod 8388608): B = 7094554066 (mod 9663676416), clock 30, endpoint 2559810512 + 3486784401 z. -/
def route347 : Chain :=
  ⟨⟨7094554066, 9663676416⟩, 30, [], 30⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7094554066 9663676416 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 6158813 (mod 8388608): B = 7094952658 (mod 9663676416), clock 30, endpoint 31604375 + 43046721 z. -/
def route348 : Chain :=
  ⟨⟨7094952658, 9663676416⟩, 30, [], 30⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7094952658 9663676416 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 6159087 (mod 8388608): B = 7095268306 (mod 9663676416), clock 30, endpoint 94817342 + 129140163 z. -/
def route349 : Chain :=
  ⟨⟨7095268306, 9663676416⟩, 30, [], 30⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7095268306 9663676416 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 6159526 (mod 8388608): B = 7095774034 (mod 9663676416), clock 30, endpoint 2560250693 + 3486784401 z. -/
def route350 : Chain :=
  ⟨⟨7095774034, 9663676416⟩, 30, [], 30⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7095774034 9663676416 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 6160510 (mod 8388608): B = 7096907602 (mod 9663676416), clock 30, endpoint 853553234 + 1162261467 z. -/
def route351 : Chain :=
  ⟨⟨7096907602, 9663676416⟩, 30, [], 30⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7096907602 9663676416 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 6160581 (mod 8388608): B = 7096989394 (mod 9663676416), clock 30, endpoint 284521025 + 387420489 z. -/
def route352 : Chain :=
  ⟨⟨7096989394, 9663676416⟩, 30, [], 30⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7096989394 9663676416 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 6160642 (mod 8388608): B = 7097059666 (mod 9663676416), clock 30, endpoint 853571522 + 1162261467 z. -/
def route353 : Chain :=
  ⟨⟨7097059666, 9663676416⟩, 30, [], 30⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7097059666 9663676416 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 6161559 (mod 8388608): B = 7098116050 (mod 9663676416), clock 30, endpoint 853698575 + 1162261467 z. -/
def route354 : Chain :=
  ⟨⟨7098116050, 9663676416⟩, 30, [], 30⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7098116050 9663676416 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 6161874 (mod 8388608): B = 7098478930 (mod 9663676416), clock 30, endpoint 284580740 + 387420489 z. -/
def route355 : Chain :=
  ⟨⟨7098478930, 9663676416⟩, 30, [], 30⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7098478930 9663676416 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 6161891 (mod 8388608): B = 7098498514 (mod 9663676416), clock 30, endpoint 31620170 + 43046721 z. -/
def route356 : Chain :=
  ⟨⟨7098498514, 9663676416⟩, 30, [], 30⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7098498514 9663676416 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 6161938 (mod 8388608): B = 7098552658 (mod 9663676416), clock 30, endpoint 2561253257 + 3486784401 z. -/
def route357 : Chain :=
  ⟨⟨7098552658, 9663676416⟩, 30, [], 30⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7098552658 9663676416 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 6162352 (mod 8388608): B = 7099029586 (mod 9663676416), clock 30, endpoint 853808447 + 1162261467 z. -/
def route358 : Chain :=
  ⟨⟨7099029586, 9663676416⟩, 30, [], 30⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7099029586 9663676416 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 6163943 (mod 8388608): B = 7100862418 (mod 9663676416), clock 30, endpoint 31630700 + 43046721 z. -/
def route359 : Chain :=
  ⟨⟨7100862418, 9663676416⟩, 30, [], 30⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7100862418 9663676416 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 6164213 (mod 8388608): B = 7101173458 (mod 9663676416), clock 30, endpoint 31632086 + 43046721 z. -/
def route360 : Chain :=
  ⟨⟨7101173458, 9663676416⟩, 30, [], 30⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7101173458 9663676416 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 6164232 (mod 8388608): B = 7101195346 (mod 9663676416), clock 30, endpoint 854068925 + 1162261467 z. -/
def route361 : Chain :=
  ⟨⟨7101195346, 9663676416⟩, 30, [], 30⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7101195346 9663676416 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 6165400 (mod 8388608): B = 7102540882 (mod 9663676416), clock 30, endpoint 854230754 + 1162261467 z. -/
def route362 : Chain :=
  ⟨⟨7102540882, 9663676416⟩, 30, [], 30⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7102540882 9663676416 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 6165753 (mod 8388608): B = 7102947538 (mod 9663676416), clock 30, endpoint 31639988 + 43046721 z. -/
def route363 : Chain :=
  ⟨⟨7102947538, 9663676416⟩, 30, [], 30⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7102947538 9663676416 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 6166374 (mod 8388608): B = 7103662930 (mod 9663676416), clock 30, endpoint 2563097114 + 3486784401 z. -/
def route364 : Chain :=
  ⟨⟨7103662930, 9663676416⟩, 30, [], 30⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7103662930 9663676416 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 6166533 (mod 8388608): B = 7103846098 (mod 9663676416), clock 30, endpoint 284795912 + 387420489 z. -/
def route365 : Chain :=
  ⟨⟨7103846098, 9663676416⟩, 30, [], 30⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7103846098 9663676416 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 6166986 (mod 8388608): B = 7104367954 (mod 9663676416), clock 30, endpoint 854450498 + 1162261467 z. -/
def route366 : Chain :=
  ⟨⟨7104367954, 9663676416⟩, 30, [], 30⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7104367954 9663676416 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 6168167 (mod 8388608): B = 7105728466 (mod 9663676416), clock 30, endpoint 284871377 + 387420489 z. -/
def route367 : Chain :=
  ⟨⟨7105728466, 9663676416⟩, 30, [], 30⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7105728466 9663676416 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 6168389 (mod 8388608): B = 7105984210 (mod 9663676416), clock 30, endpoint 31653515 + 43046721 z. -/
def route368 : Chain :=
  ⟨⟨7105984210, 9663676416⟩, 30, [], 30⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7105984210 9663676416 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 6168734 (mod 8388608): B = 7106381650 (mod 9663676416), clock 30, endpoint 854692688 + 1162261467 z. -/
def route369 : Chain :=
  ⟨⟨7106381650, 9663676416⟩, 30, [], 30⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7106381650 9663676416 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 6168935 (mod 8388608): B = 7106613202 (mod 9663676416), clock 30, endpoint 284906846 + 387420489 z. -/
def route370 : Chain :=
  ⟨⟨7106613202, 9663676416⟩, 30, [], 30⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7106613202 9663676416 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 6169059 (mod 8388608): B = 7106756050 (mod 9663676416), clock 30, endpoint 31656953 + 43046721 z. -/
def route371 : Chain :=
  ⟨⟨7106756050, 9663676416⟩, 30, [], 30⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7106756050 9663676416 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 6169195 (mod 8388608): B = 7106912722 (mod 9663676416), clock 30, endpoint 94972952 + 129140163 z. -/
def route372 : Chain :=
  ⟨⟨7106912722, 9663676416⟩, 30, [], 30⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7106912722 9663676416 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 6169573 (mod 8388608): B = 7107348178 (mod 9663676416), clock 30, endpoint 284936312 + 387420489 z. -/
def route373 : Chain :=
  ⟨⟨7107348178, 9663676416⟩, 30, [], 30⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7107348178 9663676416 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 6169619 (mod 8388608): B = 7107401170 (mod 9663676416), clock 30, endpoint 284938436 + 387420489 z. -/
def route374 : Chain :=
  ⟨⟨7107401170, 9663676416⟩, 30, [], 30⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7107401170 9663676416 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 6169650 (mod 8388608): B = 7107436882 (mod 9663676416), clock 30, endpoint 2564458805 + 3486784401 z. -/
def route375 : Chain :=
  ⟨⟨7107436882, 9663676416⟩, 30, [], 30⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7107436882 9663676416 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 6169877 (mod 8388608): B = 7107698386 (mod 9663676416), clock 30, endpoint 284950352 + 387420489 z. -/
def route376 : Chain :=
  ⟨⟨7107698386, 9663676416⟩, 30, [], 30⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7107698386 9663676416 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 6169950 (mod 8388608): B = 7107782482 (mod 9663676416), clock 30, endpoint 854861168 + 1162261467 z. -/
def route377 : Chain :=
  ⟨⟨7107782482, 9663676416⟩, 30, [], 30⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7107782482 9663676416 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 6170098 (mod 8388608): B = 7107952978 (mod 9663676416), clock 30, endpoint 284960558 + 387420489 z. -/
def route378 : Chain :=
  ⟨⟨7107952978, 9663676416⟩, 30, [], 30⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7107952978 9663676416 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 6170216 (mod 8388608): B = 7108088914 (mod 9663676416), clock 30, endpoint 854898023 + 1162261467 z. -/
def route379 : Chain :=
  ⟨⟨7108088914, 9663676416⟩, 30, [], 30⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7108088914 9663676416 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 6170258 (mod 8388608): B = 7108137298 (mod 9663676416), clock 30, endpoint 2564711525 + 3486784401 z. -/
def route380 : Chain :=
  ⟨⟨7108137298, 9663676416⟩, 30, [], 30⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7108137298 9663676416 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 6170341 (mod 8388608): B = 7108232914 (mod 9663676416), clock 30, endpoint 284971781 + 387420489 z. -/
def route381 : Chain :=
  ⟨⟨7108232914, 9663676416⟩, 30, [], 30⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7108232914 9663676416 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 6170563 (mod 8388608): B = 7108488658 (mod 9663676416), clock 30, endpoint 94994012 + 129140163 z. -/
def route382 : Chain :=
  ⟨⟨7108488658, 9663676416⟩, 30, [], 30⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7108488658 9663676416 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 6170744 (mod 8388608): B = 7108697170 (mod 9663676416), clock 30, endpoint 284990393 + 387420489 z. -/
def route383 : Chain :=
  ⟨⟨7108697170, 9663676416⟩, 30, [], 30⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7108697170 9663676416 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 6170815 (mod 8388608): B = 7108778962 (mod 9663676416), clock 30, endpoint 94997891 + 129140163 z. -/
def route384 : Chain :=
  ⟨⟨7108778962, 9663676416⟩, 30, [], 30⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7108778962 9663676416 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 6170818 (mod 8388608): B = 7108782418 (mod 9663676416), clock 30, endpoint 2564944292 + 3486784401 z. -/
def route385 : Chain :=
  ⟨⟨7108782418, 9663676416⟩, 30, [], 30⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7108782418 9663676416 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 6171694 (mod 8388608): B = 7109791570 (mod 9663676416), clock 30, endpoint 285034268 + 387420489 z. -/
def route386 : Chain :=
  ⟨⟨7109791570, 9663676416⟩, 30, [], 30⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7109791570 9663676416 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 6172437 (mod 8388608): B = 7110647506 (mod 9663676416), clock 30, endpoint 285068585 + 387420489 z. -/
def route387 : Chain :=
  ⟨⟨7110647506, 9663676416⟩, 30, [], 30⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7110647506 9663676416 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 6173169 (mod 8388608): B = 7111490770 (mod 9663676416), clock 30, endpoint 2565921503 + 3486784401 z. -/
def route388 : Chain :=
  ⟨⟨7111490770, 9663676416⟩, 30, [], 30⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7111490770 9663676416 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 6173893 (mod 8388608): B = 7112324818 (mod 9663676416), clock 30, endpoint 95045276 + 129140163 z. -/
def route389 : Chain :=
  ⟨⟨7112324818, 9663676416⟩, 30, [], 30⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7112324818 9663676416 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 6175023 (mod 8388608): B = 7113626578 (mod 9663676416), clock 30, endpoint 95062673 + 129140163 z. -/
def route390 : Chain :=
  ⟨⟨7113626578, 9663676416⟩, 30, [], 30⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7113626578 9663676416 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 6175038 (mod 8388608): B = 7113643858 (mod 9663676416), clock 30, endpoint 285188708 + 387420489 z. -/
def route391 : Chain :=
  ⟨⟨7113643858, 9663676416⟩, 30, [], 30⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7113643858 9663676416 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 6175487 (mod 8388608): B = 7114161106 (mod 9663676416), clock 30, endpoint 2566884998 + 3486784401 z. -/
def route392 : Chain :=
  ⟨⟨7114161106, 9663676416⟩, 30, [], 30⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7114161106 9663676416 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 6175501 (mod 8388608): B = 7114177234 (mod 9663676416), clock 30, endpoint 285210092 + 387420489 z. -/
def route393 : Chain :=
  ⟨⟨7114177234, 9663676416⟩, 30, [], 30⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7114177234 9663676416 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 6175620 (mod 8388608): B = 7114314322 (mod 9663676416), clock 30, endpoint 855646760 + 1162261467 z. -/
def route394 : Chain :=
  ⟨⟨7114314322, 9663676416⟩, 30, [], 30⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7114314322 9663676416 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 6175696 (mod 8388608): B = 7114401874 (mod 9663676416), clock 30, endpoint 855657290 + 1162261467 z. -/
def route395 : Chain :=
  ⟨⟨7114401874, 9663676416⟩, 30, [], 30⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7114401874 9663676416 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 6175810 (mod 8388608): B = 7114533202 (mod 9663676416), clock 30, endpoint 855673085 + 1162261467 z. -/
def route396 : Chain :=
  ⟨⟨7114533202, 9663676416⟩, 30, [], 30⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7114533202 9663676416 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 6175923 (mod 8388608): B = 7114663378 (mod 9663676416), clock 30, endpoint 2567066222 + 3486784401 z. -/
def route397 : Chain :=
  ⟨⟨7114663378, 9663676416⟩, 30, [], 30⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7114663378 9663676416 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 6176110 (mod 8388608): B = 7114878802 (mod 9663676416), clock 30, endpoint 285238217 + 387420489 z. -/
def route398 : Chain :=
  ⟨⟨7114878802, 9663676416⟩, 30, [], 30⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7114878802 9663676416 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 6176135 (mod 8388608): B = 7114907602 (mod 9663676416), clock 30, endpoint 95079791 + 129140163 z. -/
def route399 : Chain :=
  ⟨⟨7114907602, 9663676416⟩, 30, [], 30⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7114907602 9663676416 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 6176184 (mod 8388608): B = 7114964050 (mod 9663676416), clock 30, endpoint 2567174708 + 3486784401 z. -/
def route400 : Chain :=
  ⟨⟨7114964050, 9663676416⟩, 30, [], 30⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7114964050 9663676416 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 6176413 (mod 8388608): B = 7115227858 (mod 9663676416), clock 30, endpoint 285252212 + 387420489 z. -/
def route401 : Chain :=
  ⟨⟨7115227858, 9663676416⟩, 30, [], 30⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7115227858 9663676416 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 6176490 (mod 8388608): B = 7115316562 (mod 9663676416), clock 30, endpoint 285255767 + 387420489 z. -/
def route402 : Chain :=
  ⟨⟨7115316562, 9663676416⟩, 30, [], 30⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7115316562 9663676416 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 6176678 (mod 8388608): B = 7115533138 (mod 9663676416), clock 30, endpoint 2567380043 + 3486784401 z. -/
def route403 : Chain :=
  ⟨⟨7115533138, 9663676416⟩, 30, [], 30⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7115533138 9663676416 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 6177087 (mod 8388608): B = 7116004306 (mod 9663676416), clock 30, endpoint 855850016 + 1162261467 z. -/
def route404 : Chain :=
  ⟨⟨7116004306, 9663676416⟩, 30, [], 30⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7116004306 9663676416 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 6177543 (mod 8388608): B = 7116529618 (mod 9663676416), clock 30, endpoint 855913196 + 1162261467 z. -/
def route405 : Chain :=
  ⟨⟨7116529618, 9663676416⟩, 30, [], 30⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7116529618 9663676416 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 6177630 (mod 8388608): B = 7116629842 (mod 9663676416), clock 30, endpoint 285308417 + 387420489 z. -/
def route406 : Chain :=
  ⟨⟨7116629842, 9663676416⟩, 30, [], 30⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7116629842 9663676416 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 6177721 (mod 8388608): B = 7116734674 (mod 9663676416), clock 30, endpoint 285312620 + 387420489 z. -/
def route407 : Chain :=
  ⟨⟨7116734674, 9663676416⟩, 30, [], 30⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7116734674 9663676416 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 6177934 (mod 8388608): B = 7116980050 (mod 9663676416), clock 30, endpoint 285322457 + 387420489 z. -/
def route408 : Chain :=
  ⟨⟨7116980050, 9663676416⟩, 30, [], 30⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7116980050 9663676416 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 6178835 (mod 8388608): B = 7118018002 (mod 9663676416), clock 30, endpoint 856092206 + 1162261467 z. -/
def route409 : Chain :=
  ⟨⟨7118018002, 9663676416⟩, 30, [], 30⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7118018002 9663676416 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 6179418 (mod 8388608): B = 7118689618 (mod 9663676416), clock 30, endpoint 856172981 + 1162261467 z. -/
def route410 : Chain :=
  ⟨⟨7118689618, 9663676416⟩, 30, [], 30⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7118689618 9663676416 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 6179433 (mod 8388608): B = 7118706898 (mod 9663676416), clock 30, endpoint 856175060 + 1162261467 z. -/
def route411 : Chain :=
  ⟨⟨7118706898, 9663676416⟩, 30, [], 30⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7118706898 9663676416 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 6179689 (mod 8388608): B = 7119001810 (mod 9663676416), clock 30, endpoint 856210529 + 1162261467 z. -/
def route412 : Chain :=
  ⟨⟨7119001810, 9663676416⟩, 30, [], 30⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7119001810 9663676416 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 6180254 (mod 8388608): B = 7119652690 (mod 9663676416), clock 30, endpoint 856288811 + 1162261467 z. -/
def route413 : Chain :=
  ⟨⟨7119652690, 9663676416⟩, 30, [], 30⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7119652690 9663676416 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 6180426 (mod 8388608): B = 7119850834 (mod 9663676416), clock 30, endpoint 2568937925 + 3486784401 z. -/
def route414 : Chain :=
  ⟨⟨7119850834, 9663676416⟩, 30, [], 30⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7119850834 9663676416 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 6181512 (mod 8388608): B = 7121101906 (mod 9663676416), clock 30, endpoint 2569389329 + 3486784401 z. -/
def route415 : Chain :=
  ⟨⟨7121101906, 9663676416⟩, 30, [], 30⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7121101906 9663676416 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 6181807 (mod 8388608): B = 7121441746 (mod 9663676416), clock 30, endpoint 7708535849 + 10460353203 z. -/
def route416 : Chain :=
  ⟨⟨7121441746, 9663676416⟩, 30, [], 30⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7121441746 9663676416 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 6181816 (mod 8388608): B = 7121452114 (mod 9663676416), clock 30, endpoint 2569515689 + 3486784401 z. -/
def route417 : Chain :=
  ⟨⟨7121452114, 9663676416⟩, 30, [], 30⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7121452114 9663676416 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 6182854 (mod 8388608): B = 7122647890 (mod 9663676416), clock 30, endpoint 95183228 + 129140163 z. -/
def route418 : Chain :=
  ⟨⟨7122647890, 9663676416⟩, 30, [], 30⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7122647890 9663676416 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 6183006 (mod 8388608): B = 7122822994 (mod 9663676416), clock 30, endpoint 95185568 + 129140163 z. -/
def route419 : Chain :=
  ⟨⟨7122822994, 9663676416⟩, 30, [], 30⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7122822994 9663676416 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 6183139 (mod 8388608): B = 7122976210 (mod 9663676416), clock 30, endpoint 285562847 + 387420489 z. -/
def route420 : Chain :=
  ⟨⟨7122976210, 9663676416⟩, 30, [], 30⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7122976210 9663676416 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 6183627 (mod 8388608): B = 7123538386 (mod 9663676416), clock 30, endpoint 285585383 + 387420489 z. -/
def route421 : Chain :=
  ⟨⟨7123538386, 9663676416⟩, 30, [], 30⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7123538386 9663676416 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 6183999 (mod 8388608): B = 7123966930 (mod 9663676416), clock 30, endpoint 285602564 + 387420489 z. -/
def route422 : Chain :=
  ⟨⟨7123966930, 9663676416⟩, 30, [], 30⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7123966930 9663676416 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 6184235 (mod 8388608): B = 7124238802 (mod 9663676416), clock 30, endpoint 285613463 + 387420489 z. -/
def route423 : Chain :=
  ⟨⟨7124238802, 9663676416⟩, 30, [], 30⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7124238802 9663676416 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 6184338 (mod 8388608): B = 7124357458 (mod 9663676416), clock 30, endpoint 856854659 + 1162261467 z. -/
def route424 : Chain :=
  ⟨⟨7124357458, 9663676416⟩, 30, [], 30⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7124357458 9663676416 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 6184670 (mod 8388608): B = 7124739922 (mod 9663676416), clock 30, endpoint 31737062 + 43046721 z. -/
def route425 : Chain :=
  ⟨⟨7124739922, 9663676416⟩, 30, [], 30⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7124739922 9663676416 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 6184683 (mod 8388608): B = 7124754898 (mod 9663676416), clock 30, endpoint 285634154 + 387420489 z. -/
def route426 : Chain :=
  ⟨⟨7124754898, 9663676416⟩, 30, [], 30⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7124754898 9663676416 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 6184946 (mod 8388608): B = 7125057874 (mod 9663676416), clock 30, endpoint 856938899 + 1162261467 z. -/
def route427 : Chain :=
  ⟨⟨7125057874, 9663676416⟩, 30, [], 30⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7125057874 9663676416 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 6184984 (mod 8388608): B = 7125101650 (mod 9663676416), clock 30, endpoint 856944164 + 1162261467 z. -/
def route428 : Chain :=
  ⟨⟨7125101650, 9663676416⟩, 30, [], 30⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7125101650 9663676416 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 6185101 (mod 8388608): B = 7125236434 (mod 9663676416), clock 30, endpoint 285653459 + 387420489 z. -/
def route429 : Chain :=
  ⟨⟨7125236434, 9663676416⟩, 30, [], 30⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7125236434 9663676416 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 6185664 (mod 8388608): B = 7125885010 (mod 9663676416), clock 30, endpoint 285679460 + 387420489 z. -/
def route430 : Chain :=
  ⟨⟨7125885010, 9663676416⟩, 30, [], 30⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7125885010 9663676416 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 6185782 (mod 8388608): B = 7126020946 (mod 9663676416), clock 30, endpoint 857054729 + 1162261467 z. -/
def route431 : Chain :=
  ⟨⟨7126020946, 9663676416⟩, 30, [], 30⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7126020946 9663676416 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 6185930 (mod 8388608): B = 7126191442 (mod 9663676416), clock 30, endpoint 285691745 + 387420489 z. -/
def route432 : Chain :=
  ⟨⟨7126191442, 9663676416⟩, 30, [], 30⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7126191442 9663676416 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 6186494 (mod 8388608): B = 7126841170 (mod 9663676416), clock 30, endpoint 857153378 + 1162261467 z. -/
def route433 : Chain :=
  ⟨⟨7126841170, 9663676416⟩, 30, [], 30⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7126841170 9663676416 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 6186574 (mod 8388608): B = 7126933330 (mod 9663676416), clock 30, endpoint 2571493385 + 3486784401 z. -/
def route434 : Chain :=
  ⟨⟨7126933330, 9663676416⟩, 30, [], 30⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7126933330 9663676416 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 6187421 (mod 8388608): B = 7127909074 (mod 9663676416), clock 30, endpoint 95253536 + 129140163 z. -/
def route435 : Chain :=
  ⟨⟨7127909074, 9663676416⟩, 30, [], 30⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7127909074 9663676416 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 6187621 (mod 8388608): B = 7128139474 (mod 9663676416), clock 30, endpoint 857309528 + 1162261467 z. -/
def route436 : Chain :=
  ⟨⟨7128139474, 9663676416⟩, 30, [], 30⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7128139474 9663676416 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 6187787 (mod 8388608): B = 7128330706 (mod 9663676416), clock 30, endpoint 95259170 + 129140163 z. -/
def route437 : Chain :=
  ⟨⟨7128330706, 9663676416⟩, 30, [], 30⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7128330706 9663676416 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 6188455 (mod 8388608): B = 7129100242 (mod 9663676416), clock 30, endpoint 857425079 + 1162261467 z. -/
def route438 : Chain :=
  ⟨⟨7129100242, 9663676416⟩, 30, [], 30⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7129100242 9663676416 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 6188654 (mod 8388608): B = 7129329490 (mod 9663676416), clock 30, endpoint 2572357952 + 3486784401 z. -/
def route439 : Chain :=
  ⟨⟨7129329490, 9663676416⟩, 30, [], 30⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7129329490 9663676416 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 6188974 (mod 8388608): B = 7129698130 (mod 9663676416), clock 30, endpoint 7717472885 + 10460353203 z. -/
def route440 : Chain :=
  ⟨⟨7129698130, 9663676416⟩, 30, [], 30⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7129698130 9663676416 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 6189103 (mod 8388608): B = 7129846738 (mod 9663676416), clock 30, endpoint 857514863 + 1162261467 z. -/
def route441 : Chain :=
  ⟨⟨7129846738, 9663676416⟩, 30, [], 30⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7129846738 9663676416 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 6189231 (mod 8388608): B = 7129994194 (mod 9663676416), clock 30, endpoint 95281400 + 129140163 z. -/
def route442 : Chain :=
  ⟨⟨7129994194, 9663676416⟩, 30, [], 30⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7129994194 9663676416 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 6189395 (mod 8388608): B = 7130183122 (mod 9663676416), clock 30, endpoint 285851774 + 387420489 z. -/
def route443 : Chain :=
  ⟨⟨7130183122, 9663676416⟩, 30, [], 30⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7130183122 9663676416 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 6189459 (mod 8388608): B = 7130256850 (mod 9663676416), clock 30, endpoint 95284910 + 129140163 z. -/
def route444 : Chain :=
  ⟨⟨7130256850, 9663676416⟩, 30, [], 30⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7130256850 9663676416 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 6190262 (mod 8388608): B = 7131181906 (mod 9663676416), clock 30, endpoint 285891815 + 387420489 z. -/
def route445 : Chain :=
  ⟨⟨7131181906, 9663676416⟩, 30, [], 30⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7131181906 9663676416 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 6190357 (mod 8388608): B = 7131291346 (mod 9663676416), clock 30, endpoint 857688608 + 1162261467 z. -/
def route446 : Chain :=
  ⟨⟨7131291346, 9663676416⟩, 30, [], 30⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7131291346 9663676416 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 6191011 (mod 8388608): B = 7132044754 (mod 9663676416), clock 30, endpoint 857779220 + 1162261467 z. -/
def route447 : Chain :=
  ⟨⟨7132044754, 9663676416⟩, 30, [], 30⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7132044754 9663676416 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 6191350 (mod 8388608): B = 7132435282 (mod 9663676416), clock 30, endpoint 857826188 + 1162261467 z. -/
def route448 : Chain :=
  ⟨⟨7132435282, 9663676416⟩, 30, [], 30⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7132435282 9663676416 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 6191414 (mod 8388608): B = 7132509010 (mod 9663676416), clock 30, endpoint 857835056 + 1162261467 z. -/
def route449 : Chain :=
  ⟨⟨7132509010, 9663676416⟩, 30, [], 30⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7132509010 9663676416 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 6191525 (mod 8388608): B = 7132636882 (mod 9663676416), clock 30, endpoint 95316716 + 129140163 z. -/
def route450 : Chain :=
  ⟨⟨7132636882, 9663676416⟩, 30, [], 30⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7132636882 9663676416 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 6192078 (mod 8388608): B = 7133273938 (mod 9663676416), clock 30, endpoint 857927054 + 1162261467 z. -/
def route451 : Chain :=
  ⟨⟨7133273938, 9663676416⟩, 30, [], 30⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7133273938 9663676416 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 6192192 (mod 8388608): B = 7133405266 (mod 9663676416), clock 30, endpoint 857942849 + 1162261467 z. -/
def route452 : Chain :=
  ⟨⟨7133405266, 9663676416⟩, 30, [], 30⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7133405266 9663676416 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 6192212 (mod 8388608): B = 7133428306 (mod 9663676416), clock 30, endpoint 857945621 + 1162261467 z. -/
def route453 : Chain :=
  ⟨⟨7133428306, 9663676416⟩, 30, [], 30⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7133428306 9663676416 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 6192233 (mod 8388608): B = 7133452498 (mod 9663676416), clock 30, endpoint 95327615 + 129140163 z. -/
def route454 : Chain :=
  ⟨⟨7133452498, 9663676416⟩, 30, [], 30⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7133452498 9663676416 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 6192246 (mod 8388608): B = 7133467474 (mod 9663676416), clock 30, endpoint 285983444 + 387420489 z. -/
def route455 : Chain :=
  ⟨⟨7133467474, 9663676416⟩, 30, [], 30⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7133467474 9663676416 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 6192778 (mod 8388608): B = 7134080338 (mod 9663676416), clock 30, endpoint 286008014 + 387420489 z. -/
def route456 : Chain :=
  ⟨⟨7134080338, 9663676416⟩, 30, [], 30⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7134080338 9663676416 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 6192782 (mod 8388608): B = 7134084946 (mod 9663676416), clock 30, endpoint 858024596 + 1162261467 z. -/
def route457 : Chain :=
  ⟨⟨7134084946, 9663676416⟩, 30, [], 30⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7134084946 9663676416 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 6192904 (mod 8388608): B = 7134225490 (mod 9663676416), clock 30, endpoint 7722373484 + 10460353203 z. -/
def route458 : Chain :=
  ⟨⟨7134225490, 9663676416⟩, 30, [], 30⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7134225490 9663676416 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 6193235 (mod 8388608): B = 7134606802 (mod 9663676416), clock 30, endpoint 95343041 + 129140163 z. -/
def route459 : Chain :=
  ⟨⟨7134606802, 9663676416⟩, 30, [], 30⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7134606802 9663676416 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 6193257 (mod 8388608): B = 7134632146 (mod 9663676416), clock 30, endpoint 2574271226 + 3486784401 z. -/
def route460 : Chain :=
  ⟨⟨7134632146, 9663676416⟩, 30, [], 30⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7134632146 9663676416 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 6193489 (mod 8388608): B = 7134899410 (mod 9663676416), clock 30, endpoint 858122552 + 1162261467 z. -/
def route461 : Chain :=
  ⟨⟨7134899410, 9663676416⟩, 30, [], 30⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7134899410 9663676416 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 6194215 (mod 8388608): B = 7135735762 (mod 9663676416), clock 30, endpoint 2574669422 + 3486784401 z. -/
def route462 : Chain :=
  ⟨⟨7135735762, 9663676416⟩, 30, [], 30⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7135735762 9663676416 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 6194435 (mod 8388608): B = 7135989202 (mod 9663676416), clock 30, endpoint 286084541 + 387420489 z. -/
def route463 : Chain :=
  ⟨⟨7135989202, 9663676416⟩, 30, [], 30⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7135989202 9663676416 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 6194506 (mod 8388608): B = 7136070994 (mod 9663676416), clock 30, endpoint 95362607 + 129140163 z. -/
def route464 : Chain :=
  ⟨⟨7136070994, 9663676416⟩, 30, [], 30⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7136070994 9663676416 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 6194515 (mod 8388608): B = 7136081362 (mod 9663676416), clock 30, endpoint 858264707 + 1162261467 z. -/
def route465 : Chain :=
  ⟨⟨7136081362, 9663676416⟩, 30, [], 30⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7136081362 9663676416 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 6195653 (mod 8388608): B = 7137392338 (mod 9663676416), clock 30, endpoint 95380265 + 129140163 z. -/
def route466 : Chain :=
  ⟨⟨7137392338, 9663676416⟩, 30, [], 30⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7137392338 9663676416 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 6195807 (mod 8388608): B = 7137569746 (mod 9663676416), clock 30, endpoint 2575331147 + 3486784401 z. -/
def route467 : Chain :=
  ⟨⟨7137569746, 9663676416⟩, 30, [], 30⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7137569746 9663676416 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 6195858 (mod 8388608): B = 7137628498 (mod 9663676416), clock 30, endpoint 858450782 + 1162261467 z. -/
def route468 : Chain :=
  ⟨⟨7137628498, 9663676416⟩, 30, [], 30⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7137628498 9663676416 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 6196050 (mod 8388608): B = 7137849682 (mod 9663676416), clock 30, endpoint 858477386 + 1162261467 z. -/
def route469 : Chain :=
  ⟨⟨7137849682, 9663676416⟩, 30, [], 30⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7137849682 9663676416 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 6196183 (mod 8388608): B = 7138002898 (mod 9663676416), clock 30, endpoint 286165271 + 387420489 z. -/
def route470 : Chain :=
  ⟨⟨7138002898, 9663676416⟩, 30, [], 30⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7138002898 9663676416 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 6196450 (mod 8388608): B = 7138310482 (mod 9663676416), clock 30, endpoint 858532805 + 1162261467 z. -/
def route471 : Chain :=
  ⟨⟨7138310482, 9663676416⟩, 30, [], 30⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7138310482 9663676416 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 6196819 (mod 8388608): B = 7138735570 (mod 9663676416), clock 30, endpoint 286194647 + 387420489 z. -/
def route472 : Chain :=
  ⟨⟨7138735570, 9663676416⟩, 30, [], 30⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7138735570 9663676416 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 6196976 (mod 8388608): B = 7138916434 (mod 9663676416), clock 30, endpoint 95400632 + 129140163 z. -/
def route473 : Chain :=
  ⟨⟨7138916434, 9663676416⟩, 30, [], 30⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7138916434 9663676416 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 6197095 (mod 8388608): B = 7139053522 (mod 9663676416), clock 30, endpoint 286207391 + 387420489 z. -/
def route474 : Chain :=
  ⟨⟨7139053522, 9663676416⟩, 30, [], 30⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7139053522 9663676416 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 6197178 (mod 8388608): B = 7139149138 (mod 9663676416), clock 30, endpoint 858633671 + 1162261467 z. -/
def route475 : Chain :=
  ⟨⟨7139149138, 9663676416⟩, 30, [], 30⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7139149138 9663676416 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 6197931 (mod 8388608): B = 7140016594 (mod 9663676416), clock 30, endpoint 286246001 + 387420489 z. -/
def route476 : Chain :=
  ⟨⟨7140016594, 9663676416⟩, 30, [], 30⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7140016594 9663676416 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 6199361 (mod 8388608): B = 7141663954 (mod 9663676416), clock 30, endpoint 858936131 + 1162261467 z. -/
def route477 : Chain :=
  ⟨⟨7141663954, 9663676416⟩, 30, [], 30⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7141663954 9663676416 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 6199665 (mod 8388608): B = 7142014162 (mod 9663676416), clock 30, endpoint 858978251 + 1162261467 z. -/
def route478 : Chain :=
  ⟨⟨7142014162, 9663676416⟩, 30, [], 30⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7142014162 9663676416 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 6200105 (mod 8388608): B = 7142521042 (mod 9663676416), clock 30, endpoint 286346405 + 387420489 z. -/
def route479 : Chain :=
  ⟨⟨7142521042, 9663676416⟩, 30, [], 30⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7142521042 9663676416 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 6200371 (mod 8388608): B = 7142827474 (mod 9663676416), clock 30, endpoint 286358690 + 387420489 z. -/
def route480 : Chain :=
  ⟨⟨7142827474, 9663676416⟩, 30, [], 30⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7142827474 9663676416 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 6200436 (mod 8388608): B = 7142902354 (mod 9663676416), clock 30, endpoint 859085075 + 1162261467 z. -/
def route481 : Chain :=
  ⟨⟨7142902354, 9663676416⟩, 30, [], 30⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7142902354 9663676416 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 6200626 (mod 8388608): B = 7143121234 (mod 9663676416), clock 30, endpoint 859111400 + 1162261467 z. -/
def route482 : Chain :=
  ⟨⟨7143121234, 9663676416⟩, 30, [], 30⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7143121234 9663676416 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 6200778 (mod 8388608): B = 7143296338 (mod 9663676416), clock 30, endpoint 859132460 + 1162261467 z. -/
def route483 : Chain :=
  ⟨⟨7143296338, 9663676416⟩, 30, [], 30⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7143296338 9663676416 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 6200930 (mod 8388608): B = 7143471442 (mod 9663676416), clock 30, endpoint 859153520 + 1162261467 z. -/
def route484 : Chain :=
  ⟨⟨7143471442, 9663676416⟩, 30, [], 30⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7143471442 9663676416 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 6201199 (mod 8388608): B = 7143781330 (mod 9663676416), clock 30, endpoint 286396931 + 387420489 z. -/
def route485 : Chain :=
  ⟨⟨7143781330, 9663676416⟩, 30, [], 30⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7143781330 9663676416 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 6201360 (mod 8388608): B = 7143966802 (mod 9663676416), clock 30, endpoint 859213097 + 1162261467 z. -/
def route486 : Chain :=
  ⟨⟨7143966802, 9663676416⟩, 30, [], 30⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7143966802 9663676416 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 6201390 (mod 8388608): B = 7144001362 (mod 9663676416), clock 30, endpoint 2577651761 + 3486784401 z. -/
def route487 : Chain :=
  ⟨⟨7144001362, 9663676416⟩, 30, [], 30⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7144001362 9663676416 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 6201624 (mod 8388608): B = 7144270930 (mod 9663676416), clock 30, endpoint 2577749024 + 3486784401 z. -/
def route488 : Chain :=
  ⟨⟨7144270930, 9663676416⟩, 30, [], 30⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7144270930 9663676416 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 6201663 (mod 8388608): B = 7144315858 (mod 9663676416), clock 30, endpoint 286418360 + 387420489 z. -/
def route489 : Chain :=
  ⟨⟨7144315858, 9663676416⟩, 30, [], 30⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7144315858 9663676416 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 6201688 (mod 8388608): B = 7144344658 (mod 9663676416), clock 30, endpoint 95473172 + 129140163 z. -/
def route490 : Chain :=
  ⟨⟨7144344658, 9663676416⟩, 30, [], 30⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7144344658 9663676416 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 6201701 (mod 8388608): B = 7144359634 (mod 9663676416), clock 30, endpoint 286420115 + 387420489 z. -/
def route491 : Chain :=
  ⟨⟨7144359634, 9663676416⟩, 30, [], 30⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7144359634 9663676416 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 6201724 (mod 8388608): B = 7144386130 (mod 9663676416), clock 30, endpoint 286421177 + 387420489 z. -/
def route492 : Chain :=
  ⟨⟨7144386130, 9663676416⟩, 30, [], 30⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7144386130 9663676416 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 6202326 (mod 8388608): B = 7145079634 (mod 9663676416), clock 30, endpoint 859346939 + 1162261467 z. -/
def route493 : Chain :=
  ⟨⟨7145079634, 9663676416⟩, 30, [], 30⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7145079634 9663676416 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 6202925 (mod 8388608): B = 7145769682 (mod 9663676416), clock 30, endpoint 95492216 + 129140163 z. -/
def route494 : Chain :=
  ⟨⟨7145769682, 9663676416⟩, 30, [], 30⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7145769682 9663676416 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 6203978 (mod 8388608): B = 7146982738 (mod 9663676416), clock 30, endpoint 859575827 + 1162261467 z. -/
def route495 : Chain :=
  ⟨⟨7146982738, 9663676416⟩, 30, [], 30⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7146982738 9663676416 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 6204037 (mod 8388608): B = 7147050706 (mod 9663676416), clock 30, endpoint 95509334 + 129140163 z. -/
def route496 : Chain :=
  ⟨⟨7147050706, 9663676416⟩, 30, [], 30⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7147050706 9663676416 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 6204201 (mod 8388608): B = 7147239634 (mod 9663676416), clock 30, endpoint 286535576 + 387420489 z. -/
def route497 : Chain :=
  ⟨⟨7147239634, 9663676416⟩, 30, [], 30⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7147239634 9663676416 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 6204211 (mod 8388608): B = 7147251154 (mod 9663676416), clock 30, endpoint 859608110 + 1162261467 z. -/
def route498 : Chain :=
  ⟨⟨7147251154, 9663676416⟩, 30, [], 30⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7147251154 9663676416 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 6204293 (mod 8388608): B = 7147345618 (mod 9663676416), clock 30, endpoint 95513276 + 129140163 z. -/
def route499 : Chain :=
  ⟨⟨7147345618, 9663676416⟩, 30, [], 30⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7147345618 9663676416 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 6204483 (mod 8388608): B = 7147564498 (mod 9663676416), clock 30, endpoint 286548599 + 387420489 z. -/
def route500 : Chain :=
  ⟨⟨7147564498, 9663676416⟩, 30, [], 30⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7147564498 9663676416 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 6205063 (mod 8388608): B = 7148232658 (mod 9663676416), clock 30, endpoint 95525129 + 129140163 z. -/
def route501 : Chain :=
  ⟨⟨7148232658, 9663676416⟩, 30, [], 30⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7148232658 9663676416 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 6205138 (mod 8388608): B = 7148319058 (mod 9663676416), clock 30, endpoint 2579209643 + 3486784401 z. -/
def route502 : Chain :=
  ⟨⟨7148319058, 9663676416⟩, 30, [], 30⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7148319058 9663676416 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 6205281 (mod 8388608): B = 7148483794 (mod 9663676416), clock 30, endpoint 286585454 + 387420489 z. -/
def route503 : Chain :=
  ⟨⟨7148483794, 9663676416⟩, 30, [], 30⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7148483794 9663676416 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 6206322 (mod 8388608): B = 7149683026 (mod 9663676416), clock 30, endpoint 286633532 + 387420489 z. -/
def route504 : Chain :=
  ⟨⟨7149683026, 9663676416⟩, 30, [], 30⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7149683026 9663676416 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 6206355 (mod 8388608): B = 7149721042 (mod 9663676416), clock 30, endpoint 95545019 + 129140163 z. -/
def route505 : Chain :=
  ⟨⟨7149721042, 9663676416⟩, 30, [], 30⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7149721042 9663676416 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 6206664 (mod 8388608): B = 7150077010 (mod 9663676416), clock 30, endpoint 286649327 + 387420489 z. -/
def route506 : Chain :=
  ⟨⟨7150077010, 9663676416⟩, 30, [], 30⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7150077010 9663676416 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 6206702 (mod 8388608): B = 7150120786 (mod 9663676416), clock 30, endpoint 286651082 + 387420489 z. -/
def route507 : Chain :=
  ⟨⟨7150120786, 9663676416⟩, 30, [], 30⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7150120786 9663676416 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 6206930 (mod 8388608): B = 7150383442 (mod 9663676416), clock 30, endpoint 286661612 + 387420489 z. -/
def route508 : Chain :=
  ⟨⟨7150383442, 9663676416⟩, 30, [], 30⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7150383442 9663676416 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 6207021 (mod 8388608): B = 7150488274 (mod 9663676416), clock 30, endpoint 31851758 + 43046721 z. -/
def route509 : Chain :=
  ⟨⟨7150488274, 9663676416⟩, 30, [], 30⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7150488274 9663676416 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 6207182 (mod 8388608): B = 7150673746 (mod 9663676416), clock 30, endpoint 860019749 + 1162261467 z. -/
def route510 : Chain :=
  ⟨⟨7150673746, 9663676416⟩, 30, [], 30⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7150673746 9663676416 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 6207348 (mod 8388608): B = 7150864978 (mod 9663676416), clock 30, endpoint 286680917 + 387420489 z. -/
def route511 : Chain :=
  ⟨⟨7150864978, 9663676416⟩, 30, [], 30⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7150864978 9663676416 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 6207350 (mod 8388608): B = 7150867282 (mod 9663676416), clock 30, endpoint 95560337 + 129140163 z. -/
def route512 : Chain :=
  ⟨⟨7150867282, 9663676416⟩, 30, [], 30⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7150867282 9663676416 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 6207735 (mod 8388608): B = 7151310802 (mod 9663676416), clock 30, endpoint 286698791 + 387420489 z. -/
def route513 : Chain :=
  ⟨⟨7151310802, 9663676416⟩, 30, [], 30⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7151310802 9663676416 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 6208024 (mod 8388608): B = 7151643730 (mod 9663676416), clock 30, endpoint 860136410 + 1162261467 z. -/
def route514 : Chain :=
  ⟨⟨7151643730, 9663676416⟩, 30, [], 30⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7151643730 9663676416 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 6208272 (mod 8388608): B = 7151929426 (mod 9663676416), clock 30, endpoint 860170772 + 1162261467 z. -/
def route515 : Chain :=
  ⟨⟨7151929426, 9663676416⟩, 30, [], 30⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7151929426 9663676416 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 6208295 (mod 8388608): B = 7151955922 (mod 9663676416), clock 30, endpoint 860173958 + 1162261467 z. -/
def route516 : Chain :=
  ⟨⟨7151955922, 9663676416⟩, 30, [], 30⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7151955922 9663676416 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 6208366 (mod 8388608): B = 7152037714 (mod 9663676416), clock 30, endpoint 860183795 + 1162261467 z. -/
def route517 : Chain :=
  ⟨⟨7152037714, 9663676416⟩, 30, [], 30⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7152037714 9663676416 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 6208383 (mod 8388608): B = 7152057298 (mod 9663676416), clock 30, endpoint 95576240 + 129140163 z. -/
def route518 : Chain :=
  ⟨⟨7152057298, 9663676416⟩, 30, [], 30⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7152057298 9663676416 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 6208914 (mod 8388608): B = 7152669010 (mod 9663676416), clock 30, endpoint 286753241 + 387420489 z. -/
def route519 : Chain :=
  ⟨⟨7152669010, 9663676416⟩, 30, [], 30⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7152669010 9663676416 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 6209587 (mod 8388608): B = 7153444306 (mod 9663676416), clock 30, endpoint 860352968 + 1162261467 z. -/
def route520 : Chain :=
  ⟨⟨7153444306, 9663676416⟩, 30, [], 30⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7153444306 9663676416 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 6209663 (mod 8388608): B = 7153531858 (mod 9663676416), clock 30, endpoint 860363498 + 1162261467 z. -/
def route521 : Chain :=
  ⟨⟨7153531858, 9663676416⟩, 30, [], 30⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7153531858 9663676416 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 6210499 (mod 8388608): B = 7154494930 (mod 9663676416), clock 30, endpoint 860479328 + 1162261467 z. -/
def route522 : Chain :=
  ⟨⟨7154494930, 9663676416⟩, 30, [], 30⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7154494930 9663676416 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 6210652 (mod 8388608): B = 7154671186 (mod 9663676416), clock 30, endpoint 286833509 + 387420489 z. -/
def route523 : Chain :=
  ⟨⟨7154671186, 9663676416⟩, 30, [], 30⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7154671186 9663676416 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 6211002 (mod 8388608): B = 7155074386 (mod 9663676416), clock 30, endpoint 2581647056 + 3486784401 z. -/
def route524 : Chain :=
  ⟨⟨7155074386, 9663676416⟩, 30, [], 30⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7155074386 9663676416 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 6211091 (mod 8388608): B = 7155176914 (mod 9663676416), clock 30, endpoint 860561354 + 1162261467 z. -/
def route525 : Chain :=
  ⟨⟨7155176914, 9663676416⟩, 30, [], 30⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7155176914 9663676416 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 6211439 (mod 8388608): B = 7155577810 (mod 9663676416), clock 30, endpoint 860609567 + 1162261467 z. -/
def route526 : Chain :=
  ⟨⟨7155577810, 9663676416⟩, 30, [], 30⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7155577810 9663676416 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 6211538 (mod 8388608): B = 7155691858 (mod 9663676416), clock 30, endpoint 860623283 + 1162261467 z. -/
def route527 : Chain :=
  ⟨⟨7155691858, 9663676416⟩, 30, [], 30⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7155691858 9663676416 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 6211781 (mod 8388608): B = 7155971794 (mod 9663676416), clock 30, endpoint 31876184 + 43046721 z. -/
def route528 : Chain :=
  ⟨⟨7155971794, 9663676416⟩, 30, [], 30⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7155971794 9663676416 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 6212146 (mod 8388608): B = 7156392274 (mod 9663676416), clock 30, endpoint 860707523 + 1162261467 z. -/
def route529 : Chain :=
  ⟨⟨7156392274, 9663676416⟩, 30, [], 30⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7156392274 9663676416 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 6212243 (mod 8388608): B = 7156504018 (mod 9663676416), clock 30, endpoint 286906988 + 387420489 z. -/
def route530 : Chain :=
  ⟨⟨7156504018, 9663676416⟩, 30, [], 30⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7156504018 9663676416 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 6212338 (mod 8388608): B = 7156613458 (mod 9663676416), clock 30, endpoint 860734127 + 1162261467 z. -/
def route531 : Chain :=
  ⟨⟨7156613458, 9663676416⟩, 30, [], 30⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7156613458 9663676416 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 6212787 (mod 8388608): B = 7157130706 (mod 9663676416), clock 30, endpoint 7747167017 + 10460353203 z. -/
def route532 : Chain :=
  ⟨⟨7157130706, 9663676416⟩, 30, [], 30⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7157130706 9663676416 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 6213492 (mod 8388608): B = 7157942866 (mod 9663676416), clock 30, endpoint 95654891 + 129140163 z. -/
def route533 : Chain :=
  ⟨⟨7157942866, 9663676416⟩, 30, [], 30⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7157942866 9663676416 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 6213518 (mod 8388608): B = 7157972818 (mod 9663676416), clock 30, endpoint 2582692850 + 3486784401 z. -/
def route534 : Chain :=
  ⟨⟨7157972818, 9663676416⟩, 30, [], 30⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7157972818 9663676416 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 6214098 (mod 8388608): B = 7158640978 (mod 9663676416), clock 30, endpoint 2582933933 + 3486784401 z. -/
def route535 : Chain :=
  ⟨⟨7158640978, 9663676416⟩, 30, [], 30⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7158640978 9663676416 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 6214789 (mod 8388608): B = 7159437010 (mod 9663676416), clock 30, endpoint 287024573 + 387420489 z. -/
def route536 : Chain :=
  ⟨⟨7159437010, 9663676416⟩, 30, [], 30⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7159437010 9663676416 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 6215256 (mod 8388608): B = 7159974994 (mod 9663676416), clock 30, endpoint 2583415262 + 3486784401 z. -/
def route537 : Chain :=
  ⟨⟨7159974994, 9663676416⟩, 30, [], 30⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7159974994 9663676416 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 6215367 (mod 8388608): B = 7160102866 (mod 9663676416), clock 30, endpoint 287051267 + 387420489 z. -/
def route538 : Chain :=
  ⟨⟨7160102866, 9663676416⟩, 30, [], 30⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7160102866 9663676416 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 6215829 (mod 8388608): B = 7160635090 (mod 9663676416), clock 30, endpoint 287072606 + 387420489 z. -/
def route539 : Chain :=
  ⟨⟨7160635090, 9663676416⟩, 30, [], 30⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7160635090 9663676416 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 6216344 (mod 8388608): B = 7161228370 (mod 9663676416), clock 30, endpoint 861289166 + 1162261467 z. -/
def route540 : Chain :=
  ⟨⟨7161228370, 9663676416⟩, 30, [], 30⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7161228370 9663676416 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 6216349 (mod 8388608): B = 7161234130 (mod 9663676416), clock 30, endpoint 95698874 + 129140163 z. -/
def route541 : Chain :=
  ⟨⟨7161234130, 9663676416⟩, 30, [], 30⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7161234130 9663676416 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 6216689 (mod 8388608): B = 7161625810 (mod 9663676416), clock 30, endpoint 287112323 + 387420489 z. -/
def route542 : Chain :=
  ⟨⟨7161625810, 9663676416⟩, 30, [], 30⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7161625810 9663676416 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 6216727 (mod 8388608): B = 7161669586 (mod 9663676416), clock 30, endpoint 287114078 + 387420489 z. -/
def route543 : Chain :=
  ⟨⟨7161669586, 9663676416⟩, 30, [], 30⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7161669586 9663676416 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 6217039 (mod 8388608): B = 7162029010 (mod 9663676416), clock 30, endpoint 287128487 + 387420489 z. -/
def route544 : Chain :=
  ⟨⟨7162029010, 9663676416⟩, 30, [], 30⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7162029010 9663676416 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 6217147 (mod 8388608): B = 7162153426 (mod 9663676416), clock 30, endpoint 95711159 + 129140163 z. -/
def route545 : Chain :=
  ⟨⟨7162153426, 9663676416⟩, 30, [], 30⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7162153426 9663676416 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 6217219 (mod 8388608): B = 7162236370 (mod 9663676416), clock 30, endpoint 287136800 + 387420489 z. -/
def route546 : Chain :=
  ⟨⟨7162236370, 9663676416⟩, 30, [], 30⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7162236370 9663676416 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 6217374 (mod 8388608): B = 7162414930 (mod 9663676416), clock 30, endpoint 2584295624 + 3486784401 z. -/
def route547 : Chain :=
  ⟨⟨7162414930, 9663676416⟩, 30, [], 30⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7162414930 9663676416 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 6218158 (mod 8388608): B = 7163318098 (mod 9663676416), clock 30, endpoint 861540500 + 1162261467 z. -/
def route548 : Chain :=
  ⟨⟨7163318098, 9663676416⟩, 30, [], 30⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7163318098 9663676416 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 6220097 (mod 8388608): B = 7165551826 (mod 9663676416), clock 30, endpoint 95756573 + 129140163 z. -/
def route549 : Chain :=
  ⟨⟨7165551826, 9663676416⟩, 30, [], 30⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7165551826 9663676416 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 6220190 (mod 8388608): B = 7165658962 (mod 9663676416), clock 30, endpoint 7756398344 + 10460353203 z. -/
def route550 : Chain :=
  ⟨⟨7165658962, 9663676416⟩, 30, [], 30⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7165658962 9663676416 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 6220311 (mod 8388608): B = 7165798354 (mod 9663676416), clock 30, endpoint 861838805 + 1162261467 z. -/
def route551 : Chain :=
  ⟨⟨7165798354, 9663676416⟩, 30, [], 30⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7165798354 9663676416 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 6220439 (mod 8388608): B = 7165945810 (mod 9663676416), clock 30, endpoint 95761838 + 129140163 z. -/
def route552 : Chain :=
  ⟨⟨7165945810, 9663676416⟩, 30, [], 30⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7165945810 9663676416 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 6220595 (mod 8388608): B = 7166125522 (mod 9663676416), clock 30, endpoint 2585634455 + 3486784401 z. -/
def route553 : Chain :=
  ⟨⟨7166125522, 9663676416⟩, 30, [], 30⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7166125522 9663676416 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 6220795 (mod 8388608): B = 7166355922 (mod 9663676416), clock 30, endpoint 95767319 + 129140163 z. -/
def route554 : Chain :=
  ⟨⟨7166355922, 9663676416⟩, 30, [], 30⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7166355922 9663676416 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 6221235 (mod 8388608): B = 7166862802 (mod 9663676416), clock 30, endpoint 2585900477 + 3486784401 z. -/
def route555 : Chain :=
  ⟨⟨7166862802, 9663676416⟩, 30, [], 30⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7166862802 9663676416 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 6221681 (mod 8388608): B = 7167376594 (mod 9663676416), clock 30, endpoint 2586085859 + 3486784401 z. -/
def route556 : Chain :=
  ⟨⟨7167376594, 9663676416⟩, 30, [], 30⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7167376594 9663676416 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 6222187 (mod 8388608): B = 7167959506 (mod 9663676416), clock 30, endpoint 95788748 + 129140163 z. -/
def route557 : Chain :=
  ⟨⟨7167959506, 9663676416⟩, 30, [], 30⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7167959506 9663676416 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 6222415 (mod 8388608): B = 7168222162 (mod 9663676416), clock 30, endpoint 95792258 + 129140163 z. -/
def route558 : Chain :=
  ⟨⟨7168222162, 9663676416⟩, 30, [], 30⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7168222162 9663676416 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 6222520 (mod 8388608): B = 7168343122 (mod 9663676416), clock 30, endpoint 862144865 + 1162261467 z. -/
def route559 : Chain :=
  ⟨⟨7168343122, 9663676416⟩, 30, [], 30⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7168343122 9663676416 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 6222802 (mod 8388608): B = 7168667986 (mod 9663676416), clock 30, endpoint 862183937 + 1162261467 z. -/
def route560 : Chain :=
  ⟨⟨7168667986, 9663676416⟩, 30, [], 30⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7168667986 9663676416 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 6222883 (mod 8388608): B = 7168761298 (mod 9663676416), clock 30, endpoint 287398388 + 387420489 z. -/
def route561 : Chain :=
  ⟨⟨7168761298, 9663676416⟩, 30, [], 30⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7168761298 9663676416 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 6222983 (mod 8388608): B = 7168876498 (mod 9663676416), clock 30, endpoint 2586627047 + 3486784401 z. -/
def route562 : Chain :=
  ⟨⟨7168876498, 9663676416⟩, 30, [], 30⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7168876498 9663676416 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 6222998 (mod 8388608): B = 7168893778 (mod 9663676416), clock 30, endpoint 287403698 + 387420489 z. -/
def route563 : Chain :=
  ⟨⟨7168893778, 9663676416⟩, 30, [], 30⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7168893778 9663676416 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 6223486 (mod 8388608): B = 7169455954 (mod 9663676416), clock 30, endpoint 862278707 + 1162261467 z. -/
def route564 : Chain :=
  ⟨⟨7169455954, 9663676416⟩, 30, [], 30⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7169455954 9663676416 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 6223496 (mod 8388608): B = 7169467474 (mod 9663676416), clock 30, endpoint 862280093 + 1162261467 z. -/
def route565 : Chain :=
  ⟨⟨7169467474, 9663676416⟩, 30, [], 30⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7169467474 9663676416 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 6223522 (mod 8388608): B = 7169497426 (mod 9663676416), clock 30, endpoint 287427899 + 387420489 z. -/
def route566 : Chain :=
  ⟨⟨7169497426, 9663676416⟩, 30, [], 30⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7169497426 9663676416 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 6223832 (mod 8388608): B = 7169854546 (mod 9663676416), clock 30, endpoint 2586979937 + 3486784401 z. -/
def route567 : Chain :=
  ⟨⟨7169854546, 9663676416⟩, 30, [], 30⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7169854546 9663676416 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 6223910 (mod 8388608): B = 7169944402 (mod 9663676416), clock 30, endpoint 287445818 + 387420489 z. -/
def route568 : Chain :=
  ⟨⟨7169944402, 9663676416⟩, 30, [], 30⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7169944402 9663676416 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 6224094 (mod 8388608): B = 7170156370 (mod 9663676416), clock 30, endpoint 862362947 + 1162261467 z. -/
def route569 : Chain :=
  ⟨⟨7170156370, 9663676416⟩, 30, [], 30⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7170156370 9663676416 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 6224312 (mod 8388608): B = 7170407506 (mod 9663676416), clock 30, endpoint 862393151 + 1162261467 z. -/
def route570 : Chain :=
  ⟨⟨7170407506, 9663676416⟩, 30, [], 30⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7170407506 9663676416 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 6224508 (mod 8388608): B = 7170633298 (mod 9663676416), clock 30, endpoint 287473436 + 387420489 z. -/
def route571 : Chain :=
  ⟨⟨7170633298, 9663676416⟩, 30, [], 30⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7170633298 9663676416 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 6224898 (mod 8388608): B = 7171082578 (mod 9663676416), clock 30, endpoint 287491448 + 387420489 z. -/
def route572 : Chain :=
  ⟨⟨7171082578, 9663676416⟩, 30, [], 30⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7171082578 9663676416 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 6225037 (mod 8388608): B = 7171242706 (mod 9663676416), clock 30, endpoint 95832623 + 129140163 z. -/
def route573 : Chain :=
  ⟨⟨7171242706, 9663676416⟩, 30, [], 30⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7171242706 9663676416 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 6225240 (mod 8388608): B = 7171476562 (mod 9663676416), clock 30, endpoint 287507243 + 387420489 z. -/
def route574 : Chain :=
  ⟨⟨7171476562, 9663676416⟩, 30, [], 30⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7171476562 9663676416 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 6225555 (mod 8388608): B = 7171839442 (mod 9663676416), clock 30, endpoint 862565375 + 1162261467 z. -/
def route575 : Chain :=
  ⟨⟨7171839442, 9663676416⟩, 30, [], 30⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7171839442 9663676416 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 6225575 (mod 8388608): B = 7171862482 (mod 9663676416), clock 30, endpoint 2587704428 + 3486784401 z. -/
def route576 : Chain :=
  ⟨⟨7171862482, 9663676416⟩, 30, [], 30⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7171862482 9663676416 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 6225879 (mod 8388608): B = 7172212690 (mod 9663676416), clock 30, endpoint 2587830788 + 3486784401 z. -/
def route577 : Chain :=
  ⟨⟨7172212690, 9663676416⟩, 30, [], 30⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7172212690 9663676416 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 6226245 (mod 8388608): B = 7172634322 (mod 9663676416), clock 30, endpoint 31950407 + 43046721 z. -/
def route578 : Chain :=
  ⟨⟨7172634322, 9663676416⟩, 30, [], 30⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7172634322 9663676416 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 6226483 (mod 8388608): B = 7172908498 (mod 9663676416), clock 30, endpoint 862693949 + 1162261467 z. -/
def route579 : Chain :=
  ⟨⟨7172908498, 9663676416⟩, 30, [], 30⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7172908498 9663676416 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 6226929 (mod 8388608): B = 7173422290 (mod 9663676416), clock 30, endpoint 862755743 + 1162261467 z. -/
def route580 : Chain :=
  ⟨⟨7173422290, 9663676416⟩, 30, [], 30⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7173422290 9663676416 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 6228206 (mod 8388608): B = 7174893394 (mod 9663676416), clock 30, endpoint 862932674 + 1162261467 z. -/
def route581 : Chain :=
  ⟨⟨7174893394, 9663676416⟩, 30, [], 30⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7174893394 9663676416 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 6228530 (mod 8388608): B = 7175266642 (mod 9663676416), clock 30, endpoint 2588932694 + 3486784401 z. -/
def route582 : Chain :=
  ⟨⟨7175266642, 9663676416⟩, 30, [], 30⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7175266642 9663676416 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 6229070 (mod 8388608): B = 7175888722 (mod 9663676416), clock 30, endpoint 863052383 + 1162261467 z. -/
def route583 : Chain :=
  ⟨⟨7175888722, 9663676416⟩, 30, [], 30⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7175888722 9663676416 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 6229081 (mod 8388608): B = 7175901394 (mod 9663676416), clock 30, endpoint 31964960 + 43046721 z. -/
def route584 : Chain :=
  ⟨⟨7175901394, 9663676416⟩, 30, [], 30⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7175901394 9663676416 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 6229134 (mod 8388608): B = 7175962450 (mod 9663676416), clock 30, endpoint 95895695 + 129140163 z. -/
def route585 : Chain :=
  ⟨⟨7175962450, 9663676416⟩, 30, [], 30⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7175962450 9663676416 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 6230635 (mod 8388608): B = 7177691602 (mod 9663676416), clock 30, endpoint 287756408 + 387420489 z. -/
def route586 : Chain :=
  ⟨⟨7177691602, 9663676416⟩, 30, [], 30⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7177691602 9663676416 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 6230963 (mod 8388608): B = 7178069458 (mod 9663676416), clock 30, endpoint 287771555 + 387420489 z. -/
def route587 : Chain :=
  ⟨⟨7178069458, 9663676416⟩, 30, [], 30⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7178069458 9663676416 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 6231039 (mod 8388608): B = 7178157010 (mod 9663676416), clock 30, endpoint 287775065 + 387420489 z. -/
def route588 : Chain :=
  ⟨⟨7178157010, 9663676416⟩, 30, [], 30⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7178157010 9663676416 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 6231191 (mod 8388608): B = 7178332114 (mod 9663676416), clock 30, endpoint 287782085 + 387420489 z. -/
def route589 : Chain :=
  ⟨⟨7178332114, 9663676416⟩, 30, [], 30⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7178332114 9663676416 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 6231283 (mod 8388608): B = 7178438098 (mod 9663676416), clock 30, endpoint 2590076999 + 3486784401 z. -/
def route590 : Chain :=
  ⟨⟨7178438098, 9663676416⟩, 30, [], 30⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7178438098 9663676416 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 6231427 (mod 8388608): B = 7178603986 (mod 9663676416), clock 30, endpoint 287792984 + 387420489 z. -/
def route591 : Chain :=
  ⟨⟨7178603986, 9663676416⟩, 30, [], 30⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7178603986 9663676416 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 6232305 (mod 8388608): B = 7179615442 (mod 9663676416), clock 30, endpoint 863500601 + 1162261467 z. -/
def route592 : Chain :=
  ⟨⟨7179615442, 9663676416⟩, 30, [], 30⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7179615442 9663676416 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 6232632 (mod 8388608): B = 7179992146 (mod 9663676416), clock 30, endpoint 863545907 + 1162261467 z. -/
def route593 : Chain :=
  ⟨⟨7179992146, 9663676416⟩, 30, [], 30⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7179992146 9663676416 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 6232723 (mod 8388608): B = 7180096978 (mod 9663676416), clock 30, endpoint 863558516 + 1162261467 z. -/
def route594 : Chain :=
  ⟨⟨7180096978, 9663676416⟩, 30, [], 30⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7180096978 9663676416 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 6232898 (mod 8388608): B = 7180298578 (mod 9663676416), clock 30, endpoint 863582762 + 1162261467 z. -/
def route595 : Chain :=
  ⟨⟨7180298578, 9663676416⟩, 30, [], 30⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7180298578 9663676416 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 6233126 (mod 8388608): B = 7180561234 (mod 9663676416), clock 30, endpoint 863614352 + 1162261467 z. -/
def route596 : Chain :=
  ⟨⟨7180561234, 9663676416⟩, 30, [], 30⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7180561234 9663676416 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 6233134 (mod 8388608): B = 7180570450 (mod 9663676416), clock 30, endpoint 2590846379 + 3486784401 z. -/
def route597 : Chain :=
  ⟨⟨7180570450, 9663676416⟩, 30, [], 30⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7180570450 9663676416 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 6233387 (mod 8388608): B = 7180861906 (mod 9663676416), clock 30, endpoint 863650514 + 1162261467 z. -/
def route598 : Chain :=
  ⟨⟨7180861906, 9663676416⟩, 30, [], 30⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7180861906 9663676416 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 6233413 (mod 8388608): B = 7180891858 (mod 9663676416), clock 30, endpoint 31987190 + 43046721 z. -/
def route599 : Chain :=
  ⟨⟨7180891858, 9663676416⟩, 30, [], 30⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7180891858 9663676416 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 6233471 (mod 8388608): B = 7180958674 (mod 9663676416), clock 30, endpoint 2590986467 + 3486784401 z. -/
def route600 : Chain :=
  ⟨⟨7180958674, 9663676416⟩, 30, [], 30⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7180958674 9663676416 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 6233935 (mod 8388608): B = 7181493202 (mod 9663676416), clock 30, endpoint 287908814 + 387420489 z. -/
def route601 : Chain :=
  ⟨⟨7181493202, 9663676416⟩, 30, [], 30⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7181493202 9663676416 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 6234003 (mod 8388608): B = 7181571538 (mod 9663676416), clock 30, endpoint 287911955 + 387420489 z. -/
def route602 : Chain :=
  ⟨⟨7181571538, 9663676416⟩, 30, [], 30⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7181571538 9663676416 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 6234110 (mod 8388608): B = 7181694802 (mod 9663676416), clock 30, endpoint 287916896 + 387420489 z. -/
def route603 : Chain :=
  ⟨⟨7181694802, 9663676416⟩, 30, [], 30⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7181694802 9663676416 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 6234257 (mod 8388608): B = 7181864146 (mod 9663676416), clock 30, endpoint 95974562 + 129140163 z. -/
def route604 : Chain :=
  ⟨⟨7181864146, 9663676416⟩, 30, [], 30⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7181864146 9663676416 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 6234270 (mod 8388608): B = 7181879122 (mod 9663676416), clock 30, endpoint 2591318567 + 3486784401 z. -/
def route605 : Chain :=
  ⟨⟨7181879122, 9663676416⟩, 30, [], 30⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7181879122 9663676416 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 6234750 (mod 8388608): B = 7182432082 (mod 9663676416), clock 30, endpoint 863839361 + 1162261467 z. -/
def route606 : Chain :=
  ⟨⟨7182432082, 9663676416⟩, 30, [], 30⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7182432082 9663676416 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 6235715 (mod 8388608): B = 7183543762 (mod 9663676416), clock 30, endpoint 95997008 + 129140163 z. -/
def route607 : Chain :=
  ⟨⟨7183543762, 9663676416⟩, 30, [], 30⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7183543762 9663676416 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 6236162 (mod 8388608): B = 7184058706 (mod 9663676416), clock 30, endpoint 288011666 + 387420489 z. -/
def route608 : Chain :=
  ⟨⟨7184058706, 9663676416⟩, 30, [], 30⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7184058706 9663676416 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 6236727 (mod 8388608): B = 7184709586 (mod 9663676416), clock 30, endpoint 96012587 + 129140163 z. -/
def route609 : Chain :=
  ⟨⟨7184709586, 9663676416⟩, 30, [], 30⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7184709586 9663676416 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 6236839 (mod 8388608): B = 7184838610 (mod 9663676416), clock 30, endpoint 2592386390 + 3486784401 z. -/
def route610 : Chain :=
  ⟨⟨7184838610, 9663676416⟩, 30, [], 30⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7184838610 9663676416 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 6236912 (mod 8388608): B = 7184922706 (mod 9663676416), clock 30, endpoint 288046307 + 387420489 z. -/
def route611 : Chain :=
  ⟨⟨7184922706, 9663676416⟩, 30, [], 30⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7184922706 9663676416 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 6237168 (mod 8388608): B = 7185217618 (mod 9663676416), clock 30, endpoint 32006459 + 43046721 z. -/
def route612 : Chain :=
  ⟨⟨7185217618, 9663676416⟩, 30, [], 30⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7185217618 9663676416 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 6237510 (mod 8388608): B = 7185611602 (mod 9663676416), clock 30, endpoint 32008214 + 43046721 z. -/
def route613 : Chain :=
  ⟨⟨7185611602, 9663676416⟩, 30, [], 30⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7185611602 9663676416 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 6237595 (mod 8388608): B = 7185709522 (mod 9663676416), clock 30, endpoint 864233543 + 1162261467 z. -/
def route614 : Chain :=
  ⟨⟨7185709522, 9663676416⟩, 30, [], 30⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7185709522 9663676416 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 6237973 (mod 8388608): B = 7186144978 (mod 9663676416), clock 30, endpoint 32010590 + 43046721 z. -/
def route615 : Chain :=
  ⟨⟨7186144978, 9663676416⟩, 30, [], 30⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7186144978 9663676416 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 6238171 (mod 8388608): B = 7186373074 (mod 9663676416), clock 30, endpoint 96034817 + 129140163 z. -/
def route616 : Chain :=
  ⟨⟨7186373074, 9663676416⟩, 30, [], 30⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7186373074 9663676416 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 6238426 (mod 8388608): B = 7186666834 (mod 9663676416), clock 30, endpoint 2593046036 + 3486784401 z. -/
def route617 : Chain :=
  ⟨⟨7186666834, 9663676416⟩, 30, [], 30⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7186666834 9663676416 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 6238900 (mod 8388608): B = 7187212882 (mod 9663676416), clock 30, endpoint 96046040 + 129140163 z. -/
def route618 : Chain :=
  ⟨⟨7187212882, 9663676416⟩, 30, [], 30⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7187212882 9663676416 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 6238906 (mod 8388608): B = 7187219794 (mod 9663676416), clock 30, endpoint 288138395 + 387420489 z. -/
def route619 : Chain :=
  ⟨⟨7187219794, 9663676416⟩, 30, [], 30⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7187219794 9663676416 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 6238997 (mod 8388608): B = 7187324626 (mod 9663676416), clock 30, endpoint 288142598 + 387420489 z. -/
def route620 : Chain :=
  ⟨⟨7187324626, 9663676416⟩, 30, [], 30⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7187324626 9663676416 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 6239220 (mod 8388608): B = 7187581522 (mod 9663676416), clock 30, endpoint 32016989 + 43046721 z. -/
def route621 : Chain :=
  ⟨⟨7187581522, 9663676416⟩, 30, [], 30⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7187581522 9663676416 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 6239438 (mod 8388608): B = 7187832658 (mod 9663676416), clock 30, endpoint 288162965 + 387420489 z. -/
def route622 : Chain :=
  ⟨⟨7187832658, 9663676416⟩, 30, [], 30⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7187832658 9663676416 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 6239848 (mod 8388608): B = 7188304978 (mod 9663676416), clock 30, endpoint 288181901 + 387420489 z. -/
def route623 : Chain :=
  ⟨⟨7188304978, 9663676416⟩, 30, [], 30⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7188304978 9663676416 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 6240008 (mod 8388608): B = 7188489298 (mod 9663676416), clock 30, endpoint 288189290 + 387420489 z. -/
def route624 : Chain :=
  ⟨⟨7188489298, 9663676416⟩, 30, [], 30⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7188489298 9663676416 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 6240047 (mod 8388608): B = 7188534226 (mod 9663676416), clock 30, endpoint 96063698 + 129140163 z. -/
def route625 : Chain :=
  ⟨⟨7188534226, 9663676416⟩, 30, [], 30⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7188534226 9663676416 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 6240168 (mod 8388608): B = 7188673618 (mod 9663676416), clock 30, endpoint 2593770113 + 3486784401 z. -/
def route626 : Chain :=
  ⟨⟨7188673618, 9663676416⟩, 30, [], 30⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7188673618 9663676416 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 6240502 (mod 8388608): B = 7189058386 (mod 9663676416), clock 30, endpoint 288212105 + 387420489 z. -/
def route627 : Chain :=
  ⟨⟨7189058386, 9663676416⟩, 30, [], 30⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7189058386 9663676416 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 6240920 (mod 8388608): B = 7189539922 (mod 9663676416), clock 30, endpoint 288231410 + 387420489 z. -/
def route628 : Chain :=
  ⟨⟨7189539922, 9663676416⟩, 30, [], 30⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7189539922 9663676416 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 6241076 (mod 8388608): B = 7189719634 (mod 9663676416), clock 30, endpoint 864715844 + 1162261467 z. -/
def route629 : Chain :=
  ⟨⟨7189719634, 9663676416⟩, 30, [], 30⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7189719634 9663676416 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 6241429 (mod 8388608): B = 7190126290 (mod 9663676416), clock 30, endpoint 96084974 + 129140163 z. -/
def route630 : Chain :=
  ⟨⟨7190126290, 9663676416⟩, 30, [], 30⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7190126290 9663676416 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 6241431 (mod 8388608): B = 7190128594 (mod 9663676416), clock 30, endpoint 864765029 + 1162261467 z. -/
def route631 : Chain :=
  ⟨⟨7190128594, 9663676416⟩, 30, [], 30⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7190128594 9663676416 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 6241763 (mod 8388608): B = 7190511058 (mod 9663676416), clock 30, endpoint 32030039 + 43046721 z. -/
def route632 : Chain :=
  ⟨⟨7190511058, 9663676416⟩, 30, [], 30⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7190511058 9663676416 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 6242277 (mod 8388608): B = 7191103186 (mod 9663676416), clock 30, endpoint 864882245 + 1162261467 z. -/
def route633 : Chain :=
  ⟨⟨7191103186, 9663676416⟩, 30, [], 30⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7191103186 9663676416 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 6242419 (mod 8388608): B = 7191266770 (mod 9663676416), clock 30, endpoint 864901919 + 1162261467 z. -/
def route634 : Chain :=
  ⟨⟨7191266770, 9663676416⟩, 30, [], 30⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7191266770 9663676416 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 6243174 (mod 8388608): B = 7192136530 (mod 9663676416), clock 30, endpoint 865006526 + 1162261467 z. -/
def route635 : Chain :=
  ⟨⟨7192136530, 9663676416⟩, 30, [], 30⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7192136530 9663676416 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 6243202 (mod 8388608): B = 7192168786 (mod 9663676416), clock 30, endpoint 865010405 + 1162261467 z. -/
def route636 : Chain :=
  ⟨⟨7192168786, 9663676416⟩, 30, [], 30⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7192168786 9663676416 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 6243506 (mod 8388608): B = 7192518994 (mod 9663676416), clock 30, endpoint 865052525 + 1162261467 z. -/
def route637 : Chain :=
  ⟨⟨7192518994, 9663676416⟩, 30, [], 30⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7192518994 9663676416 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 6243679 (mod 8388608): B = 7192718290 (mod 9663676416), clock 30, endpoint 288358832 + 387420489 z. -/
def route638 : Chain :=
  ⟨⟨7192718290, 9663676416⟩, 30, [], 30⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7192718290 9663676416 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 6244875 (mod 8388608): B = 7194096082 (mod 9663676416), clock 30, endpoint 10682003 + 14348907 z. -/
def route639 : Chain :=
  ⟨⟨7194096082, 9663676416⟩, 30, [], 30⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7194096082 9663676416 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 6244913 (mod 8388608): B = 7194139858 (mod 9663676416), clock 30, endpoint 32046203 + 43046721 z. -/
def route640 : Chain :=
  ⟨⟨7194139858, 9663676416⟩, 30, [], 30⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7194139858 9663676416 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 6244954 (mod 8388608): B = 7194187090 (mod 9663676416), clock 30, endpoint 2595759446 + 3486784401 z. -/
def route641 : Chain :=
  ⟨⟨7194187090, 9663676416⟩, 30, [], 30⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7194187090 9663676416 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 6245199 (mod 8388608): B = 7194469330 (mod 9663676416), clock 30, endpoint 2595861290 + 3486784401 z. -/
def route642 : Chain :=
  ⟨⟨7194469330, 9663676416⟩, 30, [], 30⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7194469330 9663676416 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 6245392 (mod 8388608): B = 7194691666 (mod 9663676416), clock 30, endpoint 2595941504 + 3486784401 z. -/
def route643 : Chain :=
  ⟨⟨7194691666, 9663676416⟩, 30, [], 30⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7194691666 9663676416 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 6245598 (mod 8388608): B = 7194928978 (mod 9663676416), clock 30, endpoint 865342379 + 1162261467 z. -/
def route644 : Chain :=
  ⟨⟨7194928978, 9663676416⟩, 30, [], 30⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7194928978 9663676416 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 6245814 (mod 8388608): B = 7195177810 (mod 9663676416), clock 30, endpoint 865372304 + 1162261467 z. -/
def route645 : Chain :=
  ⟨⟨7195177810, 9663676416⟩, 30, [], 30⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7195177810 9663676416 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 6246196 (mod 8388608): B = 7195617874 (mod 9663676416), clock 30, endpoint 96158360 + 129140163 z. -/
def route646 : Chain :=
  ⟨⟨7195617874, 9663676416⟩, 30, [], 30⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7195617874 9663676416 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 6246757 (mod 8388608): B = 7196264146 (mod 9663676416), clock 30, endpoint 288500987 + 387420489 z. -/
def route647 : Chain :=
  ⟨⟨7196264146, 9663676416⟩, 30, [], 30⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7196264146 9663676416 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 6246959 (mod 8388608): B = 7196496850 (mod 9663676416), clock 30, endpoint 7789778525 + 10460353203 z. -/
def route648 : Chain :=
  ⟨⟨7196496850, 9663676416⟩, 30, [], 30⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7196496850 9663676416 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 6247080 (mod 8388608): B = 7196636242 (mod 9663676416), clock 30, endpoint 865547714 + 1162261467 z. -/
def route649 : Chain :=
  ⟨⟨7196636242, 9663676416⟩, 30, [], 30⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7196636242 9663676416 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 6247550 (mod 8388608): B = 7197177682 (mod 9663676416), clock 30, endpoint 96179204 + 129140163 z. -/
def route650 : Chain :=
  ⟨⟨7197177682, 9663676416⟩, 30, [], 30⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7197177682 9663676416 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 6248158 (mod 8388608): B = 7197878098 (mod 9663676416), clock 30, endpoint 96188564 + 129140163 z. -/
def route651 : Chain :=
  ⟨⟨7197878098, 9663676416⟩, 30, [], 30⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7197878098 9663676416 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 6248469 (mod 8388608): B = 7198236370 (mod 9663676416), clock 30, endpoint 96193352 + 129140163 z. -/
def route652 : Chain :=
  ⟨⟨7198236370, 9663676416⟩, 30, [], 30⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7198236370 9663676416 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 6248675 (mod 8388608): B = 7198473682 (mod 9663676416), clock 30, endpoint 32065508 + 43046721 z. -/
def route653 : Chain :=
  ⟨⟨7198473682, 9663676416⟩, 30, [], 30⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7198473682 9663676416 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 6248697 (mod 8388608): B = 7198499026 (mod 9663676416), clock 30, endpoint 96196862 + 129140163 z. -/
def route654 : Chain :=
  ⟨⟨7198499026, 9663676416⟩, 30, [], 30⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7198499026 9663676416 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 6248703 (mod 8388608): B = 7198505938 (mod 9663676416), clock 30, endpoint 288590861 + 387420489 z. -/
def route655 : Chain :=
  ⟨⟨7198505938, 9663676416⟩, 30, [], 30⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7198505938 9663676416 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 6248707 (mod 8388608): B = 7198510546 (mod 9663676416), clock 30, endpoint 865773137 + 1162261467 z. -/
def route656 : Chain :=
  ⟨⟨7198510546, 9663676416⟩, 30, [], 30⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7198510546 9663676416 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 6248817 (mod 8388608): B = 7198637266 (mod 9663676416), clock 30, endpoint 288596126 + 387420489 z. -/
def route657 : Chain :=
  ⟨⟨7198637266, 9663676416⟩, 30, [], 30⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7198637266 9663676416 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 6248958 (mod 8388608): B = 7198799698 (mod 9663676416), clock 30, endpoint 865807913 + 1162261467 z. -/
def route658 : Chain :=
  ⟨⟨7198799698, 9663676416⟩, 30, [], 30⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7198799698 9663676416 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 6249087 (mod 8388608): B = 7198948306 (mod 9663676416), clock 30, endpoint 865825787 + 1162261467 z. -/
def route659 : Chain :=
  ⟨⟨7198948306, 9663676416⟩, 30, [], 30⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7198948306 9663676416 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 6249219 (mod 8388608): B = 7199100370 (mod 9663676416), clock 30, endpoint 865844075 + 1162261467 z. -/
def route660 : Chain :=
  ⟨⟨7199100370, 9663676416⟩, 30, [], 30⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7199100370 9663676416 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 6249455 (mod 8388608): B = 7199372242 (mod 9663676416), clock 30, endpoint 288625592 + 387420489 z. -/
def route661 : Chain :=
  ⟨⟨7199372242, 9663676416⟩, 30, [], 30⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7199372242 9663676416 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 6249638 (mod 8388608): B = 7199583058 (mod 9663676416), clock 30, endpoint 288634043 + 387420489 z. -/
def route662 : Chain :=
  ⟨⟨7199583058, 9663676416⟩, 30, [], 30⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7199583058 9663676416 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 6250496 (mod 8388608): B = 7200571474 (mod 9663676416), clock 30, endpoint 866021006 + 1162261467 z. -/
def route663 : Chain :=
  ⟨⟨7200571474, 9663676416⟩, 30, [], 30⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7200571474 9663676416 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 6250853 (mod 8388608): B = 7200982738 (mod 9663676416), clock 30, endpoint 866070470 + 1162261467 z. -/
def route664 : Chain :=
  ⟨⟨7200982738, 9663676416⟩, 30, [], 30⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7200982738 9663676416 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 6250904 (mod 8388608): B = 7201041490 (mod 9663676416), clock 30, endpoint 7794697817 + 10460353203 z. -/
def route665 : Chain :=
  ⟨⟨7201041490, 9663676416⟩, 30, [], 30⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7201041490 9663676416 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 6251799 (mod 8388608): B = 7202072530 (mod 9663676416), clock 30, endpoint 96244616 + 129140163 z. -/
def route666 : Chain :=
  ⟨⟨7202072530, 9663676416⟩, 30, [], 30⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7202072530 9663676416 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 6251935 (mod 8388608): B = 7202229202 (mod 9663676416), clock 30, endpoint 866220383 + 1162261467 z. -/
def route667 : Chain :=
  ⟨⟨7202229202, 9663676416⟩, 30, [], 30⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7202229202 9663676416 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 6251975 (mod 8388608): B = 7202275282 (mod 9663676416), clock 30, endpoint 866225927 + 1162261467 z. -/
def route668 : Chain :=
  ⟨⟨7202275282, 9663676416⟩, 30, [], 30⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7202275282 9663676416 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 6252459 (mod 8388608): B = 7202832850 (mod 9663676416), clock 30, endpoint 96254777 + 129140163 z. -/
def route669 : Chain :=
  ⟨⟨7202832850, 9663676416⟩, 30, [], 30⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7202832850 9663676416 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 6252467 (mod 8388608): B = 7202842066 (mod 9663676416), clock 30, endpoint 866294093 + 1162261467 z. -/
def route670 : Chain :=
  ⟨⟨7202842066, 9663676416⟩, 30, [], 30⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7202842066 9663676416 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 6252597 (mod 8388608): B = 7202991826 (mod 9663676416), clock 30, endpoint 96256901 + 129140163 z. -/
def route671 : Chain :=
  ⟨⟨7202991826, 9663676416⟩, 30, [], 30⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7202991826 9663676416 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 6254254 (mod 8388608): B = 7204900690 (mod 9663676416), clock 30, endpoint 32094137 + 43046721 z. -/
def route672 : Chain :=
  ⟨⟨7204900690, 9663676416⟩, 30, [], 30⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7204900690 9663676416 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 6254511 (mod 8388608): B = 7205196754 (mod 9663676416), clock 30, endpoint 96286367 + 129140163 z. -/
def route673 : Chain :=
  ⟨⟨7205196754, 9663676416⟩, 30, [], 30⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7205196754 9663676416 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 6254725 (mod 8388608): B = 7205443282 (mod 9663676416), clock 30, endpoint 96289661 + 129140163 z. -/
def route674 : Chain :=
  ⟨⟨7205443282, 9663676416⟩, 30, [], 30⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7205443282 9663676416 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 6254867 (mod 8388608): B = 7205606866 (mod 9663676416), clock 30, endpoint 96291848 + 129140163 z. -/
def route675 : Chain :=
  ⟨⟨7205606866, 9663676416⟩, 30, [], 30⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7205606866 9663676416 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 6255231 (mod 8388608): B = 7206026194 (mod 9663676416), clock 30, endpoint 288892352 + 387420489 z. -/
def route676 : Chain :=
  ⟨⟨7206026194, 9663676416⟩, 30, [], 30⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7206026194 9663676416 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 6255248 (mod 8388608): B = 7206045778 (mod 9663676416), clock 30, endpoint 866679407 + 1162261467 z. -/
def route677 : Chain :=
  ⟨⟨7206045778, 9663676416⟩, 30, [], 30⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7206045778 9663676416 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 6255365 (mod 8388608): B = 7206180562 (mod 9663676416), clock 30, endpoint 866695619 + 1162261467 z. -/
def route678 : Chain :=
  ⟨⟨7206180562, 9663676416⟩, 30, [], 30⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7206180562 9663676416 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 6255502 (mod 8388608): B = 7206338386 (mod 9663676416), clock 30, endpoint 866714600 + 1162261467 z. -/
def route679 : Chain :=
  ⟨⟨7206338386, 9663676416⟩, 30, [], 30⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7206338386 9663676416 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 6255758 (mod 8388608): B = 7206633298 (mod 9663676416), clock 30, endpoint 866750069 + 1162261467 z. -/
def route680 : Chain :=
  ⟨⟨7206633298, 9663676416⟩, 30, [], 30⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7206633298 9663676416 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 6255870 (mod 8388608): B = 7206762322 (mod 9663676416), clock 30, endpoint 288921863 + 387420489 z. -/
def route681 : Chain :=
  ⟨⟨7206762322, 9663676416⟩, 30, [], 30⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7206762322 9663676416 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 6255954 (mod 8388608): B = 7206859090 (mod 9663676416), clock 30, endpoint 288925742 + 387420489 z. -/
def route682 : Chain :=
  ⟨⟨7206859090, 9663676416⟩, 30, [], 30⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7206859090 9663676416 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 6256095 (mod 8388608): B = 7207021522 (mod 9663676416), clock 30, endpoint 866796761 + 1162261467 z. -/
def route683 : Chain :=
  ⟨⟨7207021522, 9663676416⟩, 30, [], 30⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7207021522 9663676416 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 6256478 (mod 8388608): B = 7207462738 (mod 9663676416), clock 30, endpoint 288949943 + 387420489 z. -/
def route684 : Chain :=
  ⟨⟨7207462738, 9663676416⟩, 30, [], 30⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7207462738 9663676416 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 6256551 (mod 8388608): B = 7207546834 (mod 9663676416), clock 30, endpoint 866859941 + 1162261467 z. -/
def route685 : Chain :=
  ⟨⟨7207546834, 9663676416⟩, 30, [], 30⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7207546834 9663676416 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 6256984 (mod 8388608): B = 7208045650 (mod 9663676416), clock 30, endpoint 866919935 + 1162261467 z. -/
def route686 : Chain :=
  ⟨⟨7208045650, 9663676416⟩, 30, [], 30⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7208045650 9663676416 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 6257810 (mod 8388608): B = 7208997202 (mod 9663676416), clock 30, endpoint 96337154 + 129140163 z. -/
def route687 : Chain :=
  ⟨⟨7208997202, 9663676416⟩, 30, [], 30⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7208997202 9663676416 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 6258252 (mod 8388608): B = 7209506386 (mod 9663676416), clock 30, endpoint 96343958 + 129140163 z. -/
def route688 : Chain :=
  ⟨⟨7209506386, 9663676416⟩, 30, [], 30⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7209506386 9663676416 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 6258555 (mod 8388608): B = 7209855442 (mod 9663676416), clock 30, endpoint 10705403 + 14348907 z. -/
def route689 : Chain :=
  ⟨⟨7209855442, 9663676416⟩, 30, [], 30⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7209855442 9663676416 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 6258808 (mod 8388608): B = 7210146898 (mod 9663676416), clock 30, endpoint 867172655 + 1162261467 z. -/
def route690 : Chain :=
  ⟨⟨7210146898, 9663676416⟩, 30, [], 30⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7210146898 9663676416 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 6259055 (mod 8388608): B = 7210431442 (mod 9663676416), clock 30, endpoint 289068959 + 387420489 z. -/
def route691 : Chain :=
  ⟨⟨7210431442, 9663676416⟩, 30, [], 30⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7210431442 9663676416 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 6259086 (mod 8388608): B = 7210467154 (mod 9663676416), clock 30, endpoint 23414701610 + 31381059609 z. -/
def route692 : Chain :=
  ⟨⟨7210467154, 9663676416⟩, 30, [], 30⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7210467154 9663676416 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 6259173 (mod 8388608): B = 7210567378 (mod 9663676416), clock 30, endpoint 867223226 + 1162261467 z. -/
def route693 : Chain :=
  ⟨⟨7210567378, 9663676416⟩, 30, [], 30⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7210567378 9663676416 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 6259202 (mod 8388608): B = 7210600786 (mod 9663676416), clock 30, endpoint 96358583 + 129140163 z. -/
def route694 : Chain :=
  ⟨⟨7210600786, 9663676416⟩, 30, [], 30⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7210600786 9663676416 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 6259544 (mod 8388608): B = 7210994770 (mod 9663676416), clock 30, endpoint 96363848 + 129140163 z. -/
def route695 : Chain :=
  ⟨⟨7210994770, 9663676416⟩, 30, [], 30⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7210994770 9663676416 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 6259751 (mod 8388608): B = 7211233234 (mod 9663676416), clock 30, endpoint 7805729774 + 10460353203 z. -/
def route696 : Chain :=
  ⟨⟨7211233234, 9663676416⟩, 30, [], 30⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7211233234 9663676416 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 6259794 (mod 8388608): B = 7211282770 (mod 9663676416), clock 30, endpoint 867309266 + 1162261467 z. -/
def route697 : Chain :=
  ⟨⟨7211282770, 9663676416⟩, 30, [], 30⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7211282770 9663676416 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 6260985 (mod 8388608): B = 7212654802 (mod 9663676416), clock 30, endpoint 289158095 + 387420489 z. -/
def route698 : Chain :=
  ⟨⟨7212654802, 9663676416⟩, 30, [], 30⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7212654802 9663676416 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 6261364 (mod 8388608): B = 7213091410 (mod 9663676416), clock 30, endpoint 867526793 + 1162261467 z. -/
def route699 : Chain :=
  ⟨⟨7213091410, 9663676416⟩, 30, [], 30⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7213091410 9663676416 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 6261898 (mod 8388608): B = 7213706578 (mod 9663676416), clock 30, endpoint 2602802342 + 3486784401 z. -/
def route700 : Chain :=
  ⟨⟨7213706578, 9663676416⟩, 30, [], 30⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7213706578 9663676416 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 6262355 (mod 8388608): B = 7214233042 (mod 9663676416), clock 30, endpoint 32135708 + 43046721 z. -/
def route701 : Chain :=
  ⟨⟨7214233042, 9663676416⟩, 30, [], 30⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7214233042 9663676416 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 6262392 (mod 8388608): B = 7214275666 (mod 9663676416), clock 30, endpoint 2603007677 + 3486784401 z. -/
def route702 : Chain :=
  ⟨⟨7214275666, 9663676416⟩, 30, [], 30⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7214275666 9663676416 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 6262520 (mod 8388608): B = 7214423122 (mod 9663676416), clock 30, endpoint 289228988 + 387420489 z. -/
def route703 : Chain :=
  ⟨⟨7214423122, 9663676416⟩, 30, [], 30⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7214423122 9663676416 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 6263823 (mod 8388608): B = 7215924178 (mod 9663676416), clock 30, endpoint 32143241 + 43046721 z. -/
def route704 : Chain :=
  ⟨⟨7215924178, 9663676416⟩, 30, [], 30⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7215924178 9663676416 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 6263843 (mod 8388608): B = 7215947218 (mod 9663676416), clock 30, endpoint 289290089 + 387420489 z. -/
def route705 : Chain :=
  ⟨⟨7215947218, 9663676416⟩, 30, [], 30⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7215947218 9663676416 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 6263855 (mod 8388608): B = 7215961042 (mod 9663676416), clock 30, endpoint 867871928 + 1162261467 z. -/
def route706 : Chain :=
  ⟨⟨7215961042, 9663676416⟩, 30, [], 30⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7215961042 9663676416 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 6264106 (mod 8388608): B = 7216250194 (mod 9663676416), clock 30, endpoint 867906704 + 1162261467 z. -/
def route707 : Chain :=
  ⟨⟨7216250194, 9663676416⟩, 30, [], 30⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7216250194 9663676416 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 6264421 (mod 8388608): B = 7216613074 (mod 9663676416), clock 30, endpoint 289316783 + 387420489 z. -/
def route708 : Chain :=
  ⟨⟨7216613074, 9663676416⟩, 30, [], 30⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7216613074 9663676416 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 6264628 (mod 8388608): B = 7216851538 (mod 9663676416), clock 30, endpoint 32147372 + 43046721 z. -/
def route709 : Chain :=
  ⟨⟨7216851538, 9663676416⟩, 30, [], 30⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7216851538 9663676416 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 6264714 (mod 8388608): B = 7216950610 (mod 9663676416), clock 30, endpoint 867990944 + 1162261467 z. -/
def route710 : Chain :=
  ⟨⟨7216950610, 9663676416⟩, 30, [], 30⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7216950610 9663676416 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 6264790 (mod 8388608): B = 7217038162 (mod 9663676416), clock 30, endpoint 868001474 + 1162261467 z. -/
def route711 : Chain :=
  ⟨⟨7217038162, 9663676416⟩, 30, [], 30⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7217038162 9663676416 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 6264839 (mod 8388608): B = 7217094610 (mod 9663676416), clock 30, endpoint 289336088 + 387420489 z. -/
def route712 : Chain :=
  ⟨⟨7217094610, 9663676416⟩, 30, [], 30⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7217094610 9663676416 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 6264902 (mod 8388608): B = 7217167186 (mod 9663676416), clock 30, endpoint 96446333 + 129140163 z. -/
def route713 : Chain :=
  ⟨⟨7217167186, 9663676416⟩, 30, [], 30⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7217167186 9663676416 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 6264983 (mod 8388608): B = 7217260498 (mod 9663676416), clock 30, endpoint 289342739 + 387420489 z. -/
def route714 : Chain :=
  ⟨⟨7217260498, 9663676416⟩, 30, [], 30⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7217260498 9663676416 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 6264984 (mod 8388608): B = 7217261650 (mod 9663676416), clock 30, endpoint 2604085058 + 3486784401 z. -/
def route715 : Chain :=
  ⟨⟨7217261650, 9663676416⟩, 30, [], 30⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7217261650 9663676416 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 6265427 (mod 8388608): B = 7217771986 (mod 9663676416), clock 30, endpoint 868089737 + 1162261467 z. -/
def route716 : Chain :=
  ⟨⟨7217771986, 9663676416⟩, 30, [], 30⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7217771986 9663676416 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 6266567 (mod 8388608): B = 7219085266 (mod 9663676416), clock 30, endpoint 96471965 + 129140163 z. -/
def route717 : Chain :=
  ⟨⟨7219085266, 9663676416⟩, 30, [], 30⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7219085266 9663676416 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 6267607 (mod 8388608): B = 7220283346 (mod 9663676416), clock 30, endpoint 96487976 + 129140163 z. -/
def route718 : Chain :=
  ⟨⟨7220283346, 9663676416⟩, 30, [], 30⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7220283346 9663676416 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 6267648 (mod 8388608): B = 7220330578 (mod 9663676416), clock 30, endpoint 7815577106 + 10460353203 z. -/
def route719 : Chain :=
  ⟨⟨7220330578, 9663676416⟩, 30, [], 30⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7220330578 9663676416 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 6267793 (mod 8388608): B = 7220497618 (mod 9663676416), clock 30, endpoint 289472516 + 387420489 z. -/
def route720 : Chain :=
  ⟨⟨7220497618, 9663676416⟩, 30, [], 30⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7220497618 9663676416 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 6267949 (mod 8388608): B = 7220677330 (mod 9663676416), clock 30, endpoint 96493241 + 129140163 z. -/
def route721 : Chain :=
  ⟨⟨7220677330, 9663676416⟩, 30, [], 30⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7220677330 9663676416 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 6268122 (mod 8388608): B = 7220876626 (mod 9663676416), clock 30, endpoint 2605389389 + 3486784401 z. -/
def route722 : Chain :=
  ⟨⟨7220876626, 9663676416⟩, 30, [], 30⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7220876626 9663676416 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 6268263 (mod 8388608): B = 7221039058 (mod 9663676416), clock 30, endpoint 868482668 + 1162261467 z. -/
def route723 : Chain :=
  ⟨⟨7221039058, 9663676416⟩, 30, [], 30⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7221039058 9663676416 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 6269075 (mod 8388608): B = 7221974482 (mod 9663676416), clock 30, endpoint 96510575 + 129140163 z. -/
def route724 : Chain :=
  ⟨⟨7221974482, 9663676416⟩, 30, [], 30⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7221974482 9663676416 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 6269317 (mod 8388608): B = 7222253266 (mod 9663676416), clock 30, endpoint 96514301 + 129140163 z. -/
def route725 : Chain :=
  ⟨⟨7222253266, 9663676416⟩, 30, [], 30⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7222253266 9663676416 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 6269510 (mod 8388608): B = 7222475602 (mod 9663676416), clock 30, endpoint 7817898971 + 10460353203 z. -/
def route726 : Chain :=
  ⟨⟨7222475602, 9663676416⟩, 30, [], 30⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7222475602 9663676416 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 6269586 (mod 8388608): B = 7222563154 (mod 9663676416), clock 30, endpoint 868665971 + 1162261467 z. -/
def route727 : Chain :=
  ⟨⟨7222563154, 9663676416⟩, 30, [], 30⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7222563154 9663676416 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 6269878 (mod 8388608): B = 7222899538 (mod 9663676416), clock 30, endpoint 289568810 + 387420489 z. -/
def route728 : Chain :=
  ⟨⟨7222899538, 9663676416⟩, 30, [], 30⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7222899538 9663676416 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 6270044 (mod 8388608): B = 7223090770 (mod 9663676416), clock 30, endpoint 289576478 + 387420489 z. -/
def route729 : Chain :=
  ⟨⟨7223090770, 9663676416⟩, 30, [], 30⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7223090770 9663676416 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 6270168 (mod 8388608): B = 7223233618 (mod 9663676416), clock 30, endpoint 868746608 + 1162261467 z. -/
def route730 : Chain :=
  ⟨⟨7223233618, 9663676416⟩, 30, [], 30⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7223233618 9663676416 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 6270194 (mod 8388608): B = 7223263570 (mod 9663676416), clock 30, endpoint 7818751901 + 10460353203 z. -/
def route731 : Chain :=
  ⟨⟨7223263570, 9663676416⟩, 30, [], 30⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7223263570 9663676416 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 6270531 (mod 8388608): B = 7223651794 (mod 9663676416), clock 30, endpoint 868796903 + 1162261467 z. -/
def route732 : Chain :=
  ⟨⟨7223651794, 9663676416⟩, 30, [], 30⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7223651794 9663676416 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 6270574 (mod 8388608): B = 7223701330 (mod 9663676416), clock 30, endpoint 868802861 + 1162261467 z. -/
def route733 : Chain :=
  ⟨⟨7223701330, 9663676416⟩, 30, [], 30⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7223701330 9663676416 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 6270949 (mod 8388608): B = 7224133330 (mod 9663676416), clock 30, endpoint 289618274 + 387420489 z. -/
def route734 : Chain :=
  ⟨⟨7224133330, 9663676416⟩, 30, [], 30⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7224133330 9663676416 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 6271080 (mod 8388608): B = 7224284242 (mod 9663676416), clock 30, endpoint 868872968 + 1162261467 z. -/
def route735 : Chain :=
  ⟨⟨7224284242, 9663676416⟩, 30, [], 30⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7224284242 9663676416 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 6271422 (mod 8388608): B = 7224678226 (mod 9663676416), clock 30, endpoint 868920353 + 1162261467 z. -/
def route736 : Chain :=
  ⟨⟨7224678226, 9663676416⟩, 30, [], 30⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7224678226 9663676416 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 6271520 (mod 8388608): B = 7224791122 (mod 9663676416), clock 30, endpoint 289644644 + 387420489 z. -/
def route737 : Chain :=
  ⟨⟨7224791122, 9663676416⟩, 30, [], 30⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7224791122 9663676416 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 6271672 (mod 8388608): B = 7224966226 (mod 9663676416), clock 30, endpoint 289651664 + 387420489 z. -/
def route738 : Chain :=
  ⟨⟨7224966226, 9663676416⟩, 30, [], 30⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7224966226 9663676416 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 6271828 (mod 8388608): B = 7225145938 (mod 9663676416), clock 30, endpoint 868976606 + 1162261467 z. -/
def route739 : Chain :=
  ⟨⟨7225145938, 9663676416⟩, 30, [], 30⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7225145938 9663676416 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 6272166 (mod 8388608): B = 7225535314 (mod 9663676416), clock 30, endpoint 289674479 + 387420489 z. -/
def route740 : Chain :=
  ⟨⟨7225535314, 9663676416⟩, 30, [], 30⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7225535314 9663676416 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 6272307 (mod 8388608): B = 7225697746 (mod 9663676416), clock 30, endpoint 869042972 + 1162261467 z. -/
def route741 : Chain :=
  ⟨⟨7225697746, 9663676416⟩, 30, [], 30⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7225697746 9663676416 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 6272367 (mod 8388608): B = 7225766866 (mod 9663676416), clock 30, endpoint 869051288 + 1162261467 z. -/
def route742 : Chain :=
  ⟨⟨7225766866, 9663676416⟩, 30, [], 30⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7225766866 9663676416 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 6272419 (mod 8388608): B = 7225826770 (mod 9663676416), clock 30, endpoint 96562055 + 129140163 z. -/
def route743 : Chain :=
  ⟨⟨7225826770, 9663676416⟩, 30, [], 30⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7225826770 9663676416 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 6272622 (mod 8388608): B = 7226060626 (mod 9663676416), clock 30, endpoint 289695539 + 387420489 z. -/
def route744 : Chain :=
  ⟨⟨7226060626, 9663676416⟩, 30, [], 30⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7226060626 9663676416 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 6272938 (mod 8388608): B = 7226424658 (mod 9663676416), clock 30, endpoint 869130398 + 1162261467 z. -/
def route745 : Chain :=
  ⟨⟨7226424658, 9663676416⟩, 30, [], 30⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7226424658 9663676416 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 6273078 (mod 8388608): B = 7226585938 (mod 9663676416), clock 30, endpoint 289716599 + 387420489 z. -/
def route746 : Chain :=
  ⟨⟨7226585938, 9663676416⟩, 30, [], 30⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7226585938 9663676416 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 6273445 (mod 8388608): B = 7227008722 (mod 9663676416), clock 30, endpoint 96577850 + 129140163 z. -/
def route747 : Chain :=
  ⟨⟨7227008722, 9663676416⟩, 30, [], 30⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7227008722 9663676416 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 6273863 (mod 8388608): B = 7227490258 (mod 9663676416), clock 30, endpoint 96584285 + 129140163 z. -/
def route748 : Chain :=
  ⟨⟨7227490258, 9663676416⟩, 30, [], 30⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7227490258 9663676416 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 6274231 (mod 8388608): B = 7227914194 (mod 9663676416), clock 30, endpoint 7823785916 + 10460353203 z. -/
def route749 : Chain :=
  ⟨⟨7227914194, 9663676416⟩, 30, [], 30⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7227914194 9663676416 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 6274782 (mod 8388608): B = 7228548946 (mod 9663676416), clock 30, endpoint 96598433 + 129140163 z. -/
def route750 : Chain :=
  ⟨⟨7228548946, 9663676416⟩, 30, [], 30⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7228548946 9663676416 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 6274996 (mod 8388608): B = 7228795474 (mod 9663676416), clock 30, endpoint 96601727 + 129140163 z. -/
def route751 : Chain :=
  ⟨⟨7228795474, 9663676416⟩, 30, [], 30⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7228795474 9663676416 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 6275210 (mod 8388608): B = 7229042002 (mod 9663676416), clock 30, endpoint 869445191 + 1162261467 z. -/
def route752 : Chain :=
  ⟨⟨7229042002, 9663676416⟩, 30, [], 30⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7229042002 9663676416 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 6275262 (mod 8388608): B = 7229101906 (mod 9663676416), clock 30, endpoint 96605822 + 129140163 z. -/
def route753 : Chain :=
  ⟨⟨7229101906, 9663676416⟩, 30, [], 30⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7229101906 9663676416 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 6275626 (mod 8388608): B = 7229521234 (mod 9663676416), clock 30, endpoint 869502827 + 1162261467 z. -/
def route754 : Chain :=
  ⟨⟨7229521234, 9663676416⟩, 30, [], 30⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7229521234 9663676416 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 6275648 (mod 8388608): B = 7229546578 (mod 9663676416), clock 30, endpoint 869505875 + 1162261467 z. -/
def route755 : Chain :=
  ⟨⟨7229546578, 9663676416⟩, 30, [], 30⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7229546578 9663676416 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 6275951 (mod 8388608): B = 7229895634 (mod 9663676416), clock 30, endpoint 289849286 + 387420489 z. -/
def route756 : Chain :=
  ⟨⟨7229895634, 9663676416⟩, 30, [], 30⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7229895634 9663676416 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 6277492 (mod 8388608): B = 7231670866 (mod 9663676416), clock 30, endpoint 2609284097 + 3486784401 z. -/
def route757 : Chain :=
  ⟨⟨7231670866, 9663676416⟩, 30, [], 30⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7231670866 9663676416 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 6277650 (mod 8388608): B = 7231852882 (mod 9663676416), clock 30, endpoint 2609349770 + 3486784401 z. -/
def route758 : Chain :=
  ⟨⟨7231852882, 9663676416⟩, 30, [], 30⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7231852882 9663676416 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 6278003 (mod 8388608): B = 7232259538 (mod 9663676416), clock 30, endpoint 289944056 + 387420489 z. -/
def route759 : Chain :=
  ⟨⟨7232259538, 9663676416⟩, 30, [], 30⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7232259538 9663676416 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 6278079 (mod 8388608): B = 7232347090 (mod 9663676416), clock 30, endpoint 289947566 + 387420489 z. -/
def route760 : Chain :=
  ⟨⟨7232347090, 9663676416⟩, 30, [], 30⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7232347090 9663676416 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 6278546 (mod 8388608): B = 7232885074 (mod 9663676416), clock 30, endpoint 2609722199 + 3486784401 z. -/
def route761 : Chain :=
  ⟨⟨7232885074, 9663676416⟩, 30, [], 30⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7232885074 9663676416 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 6278787 (mod 8388608): B = 7233162706 (mod 9663676416), clock 30, endpoint 869940791 + 1162261467 z. -/
def route762 : Chain :=
  ⟨⟨7233162706, 9663676416⟩, 30, [], 30⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7233162706 9663676416 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 6279221 (mod 8388608): B = 7233662674 (mod 9663676416), clock 30, endpoint 96666770 + 129140163 z. -/
def route763 : Chain :=
  ⟨⟨7233662674, 9663676416⟩, 30, [], 30⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7233662674 9663676416 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 6279447 (mod 8388608): B = 7233923026 (mod 9663676416), clock 30, endpoint 290010746 + 387420489 z. -/
def route764 : Chain :=
  ⟨⟨7233923026, 9663676416⟩, 30, [], 30⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7233923026 9663676416 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 6279541 (mod 8388608): B = 7234031314 (mod 9663676416), clock 30, endpoint 32223899 + 43046721 z. -/
def route765 : Chain :=
  ⟨⟨7234031314, 9663676416⟩, 30, [], 30⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7234031314 9663676416 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 6279687 (mod 8388608): B = 7234199506 (mod 9663676416), clock 30, endpoint 870065489 + 1162261467 z. -/
def route766 : Chain :=
  ⟨⟨7234199506, 9663676416⟩, 30, [], 30⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7234199506 9663676416 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 6280101 (mod 8388608): B = 7234676434 (mod 9663676416), clock 30, endpoint 290040950 + 387420489 z. -/
def route767 : Chain :=
  ⟨⟨7234676434, 9663676416⟩, 30, [], 30⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7234676434 9663676416 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 6280133 (mod 8388608): B = 7234713298 (mod 9663676416), clock 30, endpoint 96680810 + 129140163 z. -/
def route768 : Chain :=
  ⟨⟨7234713298, 9663676416⟩, 30, [], 30⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7234713298 9663676416 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 6280215 (mod 8388608): B = 7234807762 (mod 9663676416), clock 30, endpoint 290046215 + 387420489 z. -/
def route769 : Chain :=
  ⟨⟨7234807762, 9663676416⟩, 30, [], 30⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7234807762 9663676416 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 6280242 (mod 8388608): B = 7234838866 (mod 9663676416), clock 30, endpoint 870142385 + 1162261467 z. -/
def route770 : Chain :=
  ⟨⟨7234838866, 9663676416⟩, 30, [], 30⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7234838866 9663676416 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 6280280 (mod 8388608): B = 7234882642 (mod 9663676416), clock 30, endpoint 870147650 + 1162261467 z. -/
def route771 : Chain :=
  ⟨⟨7234882642, 9663676416⟩, 30, [], 30⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7234882642 9663676416 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 6280519 (mod 8388608): B = 7235157970 (mod 9663676416), clock 30, endpoint 290060255 + 387420489 z. -/
def route772 : Chain :=
  ⟨⟨7235157970, 9663676416⟩, 30, [], 30⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7235157970 9663676416 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 6280846 (mod 8388608): B = 7235534674 (mod 9663676416), clock 30, endpoint 2610678215 + 3486784401 z. -/
def route773 : Chain :=
  ⟨⟨7235534674, 9663676416⟩, 30, [], 30⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7235534674 9663676416 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 6280937 (mod 8388608): B = 7235639506 (mod 9663676416), clock 30, endpoint 290079560 + 387420489 z. -/
def route774 : Chain :=
  ⟨⟨7235639506, 9663676416⟩, 30, [], 30⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7235639506 9663676416 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 6281043 (mod 8388608): B = 7235761618 (mod 9663676416), clock 30, endpoint 290084456 + 387420489 z. -/
def route775 : Chain :=
  ⟨⟨7235761618, 9663676416⟩, 30, [], 30⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7235761618 9663676416 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 6281534 (mod 8388608): B = 7236327250 (mod 9663676416), clock 30, endpoint 870321395 + 1162261467 z. -/
def route776 : Chain :=
  ⟨⟨7236327250, 9663676416⟩, 30, [], 30⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7236327250 9663676416 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 6281635 (mod 8388608): B = 7236443602 (mod 9663676416), clock 30, endpoint 32234645 + 43046721 z. -/
def route777 : Chain :=
  ⟨⟨7236443602, 9663676416⟩, 30, [], 30⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7236443602 9663676416 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 6281946 (mod 8388608): B = 7236801874 (mod 9663676416), clock 30, endpoint 2611135433 + 3486784401 z. -/
def route778 : Chain :=
  ⟨⟨7236801874, 9663676416⟩, 30, [], 30⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7236801874 9663676416 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 6282191 (mod 8388608): B = 7237084114 (mod 9663676416), clock 30, endpoint 290137475 + 387420489 z. -/
def route779 : Chain :=
  ⟨⟨7237084114, 9663676416⟩, 30, [], 30⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7237084114 9663676416 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 6282271 (mod 8388608): B = 7237176274 (mod 9663676416), clock 30, endpoint 870423509 + 1162261467 z. -/
def route780 : Chain :=
  ⟨⟨7237176274, 9663676416⟩, 30, [], 30⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7237176274 9663676416 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 6282294 (mod 8388608): B = 7237202770 (mod 9663676416), clock 30, endpoint 870426695 + 1162261467 z. -/
def route781 : Chain :=
  ⟨⟨7237202770, 9663676416⟩, 30, [], 30⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7237202770 9663676416 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 6282366 (mod 8388608): B = 7237285714 (mod 9663676416), clock 30, endpoint 290145557 + 387420489 z. -/
def route782 : Chain :=
  ⟨⟨7237285714, 9663676416⟩, 30, [], 30⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7237285714 9663676416 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 6282619 (mod 8388608): B = 7237577170 (mod 9663676416), clock 30, endpoint 32239694 + 43046721 z. -/
def route783 : Chain :=
  ⟨⟨7237577170, 9663676416⟩, 30, [], 30⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7237577170 9663676416 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 6282898 (mod 8388608): B = 7237898578 (mod 9663676416), clock 30, endpoint 290170127 + 387420489 z. -/
def route784 : Chain :=
  ⟨⟨7237898578, 9663676416⟩, 30, [], 30⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7237898578 9663676416 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 6283411 (mod 8388608): B = 7238489554 (mod 9663676416), clock 30, endpoint 870581459 + 1162261467 z. -/
def route785 : Chain :=
  ⟨⟨7238489554, 9663676416⟩, 30, [], 30⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7238489554 9663676416 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 6284323 (mod 8388608): B = 7239540178 (mod 9663676416), clock 30, endpoint 870707819 + 1162261467 z. -/
def route786 : Chain :=
  ⟨⟨7239540178, 9663676416⟩, 30, [], 30⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7239540178 9663676416 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 6284565 (mod 8388608): B = 7239818962 (mod 9663676416), clock 30, endpoint 96749039 + 129140163 z. -/
def route787 : Chain :=
  ⟨⟨7239818962, 9663676416⟩, 30, [], 30⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7239818962 9663676416 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 6285444 (mod 8388608): B = 7240831570 (mod 9663676416), clock 30, endpoint 290287712 + 387420489 z. -/
def route788 : Chain :=
  ⟨⟨7240831570, 9663676416⟩, 30, [], 30⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7240831570 9663676416 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 6286083 (mod 8388608): B = 7241567698 (mod 9663676416), clock 30, endpoint 2612855009 + 3486784401 z. -/
def route789 : Chain :=
  ⟨⟨7241567698, 9663676416⟩, 30, [], 30⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7241567698 9663676416 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 6286275 (mod 8388608): B = 7241788882 (mod 9663676416), clock 30, endpoint 96775364 + 129140163 z. -/
def route790 : Chain :=
  ⟨⟨7241788882, 9663676416⟩, 30, [], 30⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7241788882 9663676416 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 6286634 (mod 8388608): B = 7242202450 (mod 9663676416), clock 30, endpoint 871028012 + 1162261467 z. -/
def route791 : Chain :=
  ⟨⟨7242202450, 9663676416⟩, 30, [], 30⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7242202450 9663676416 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 6286850 (mod 8388608): B = 7242451282 (mod 9663676416), clock 30, endpoint 290352647 + 387420489 z. -/
def route792 : Chain :=
  ⟨⟨7242451282, 9663676416⟩, 30, [], 30⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7242451282 9663676416 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 6286988 (mod 8388608): B = 7242610258 (mod 9663676416), clock 30, endpoint 871077059 + 1162261467 z. -/
def route793 : Chain :=
  ⟨⟨7242610258, 9663676416⟩, 30, [], 30⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7242610258 9663676416 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 6287090 (mod 8388608): B = 7242727762 (mod 9663676416), clock 30, endpoint 871091192 + 1162261467 z. -/
def route794 : Chain :=
  ⟨⟨7242727762, 9663676416⟩, 30, [], 30⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7242727762 9663676416 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 6287192 (mod 8388608): B = 7242845266 (mod 9663676416), clock 30, endpoint 290368442 + 387420489 z. -/
def route795 : Chain :=
  ⟨⟨7242845266, 9663676416⟩, 30, [], 30⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7242845266 9663676416 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 6287318 (mod 8388608): B = 7242990418 (mod 9663676416), clock 30, endpoint 871122782 + 1162261467 z. -/
def route796 : Chain :=
  ⟨⟨7242990418, 9663676416⟩, 30, [], 30⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7242990418 9663676416 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 6287504 (mod 8388608): B = 7243204690 (mod 9663676416), clock 30, endpoint 290382851 + 387420489 z. -/
def route797 : Chain :=
  ⟨⟨7243204690, 9663676416⟩, 30, [], 30⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7243204690 9663676416 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 6287618 (mod 8388608): B = 7243336018 (mod 9663676416), clock 30, endpoint 290388116 + 387420489 z. -/
def route798 : Chain :=
  ⟨⟨7243336018, 9663676416⟩, 30, [], 30⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7243336018 9663676416 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 6287656 (mod 8388608): B = 7243379794 (mod 9663676416), clock 30, endpoint 290389871 + 387420489 z. -/
def route799 : Chain :=
  ⟨⟨7243379794, 9663676416⟩, 30, [], 30⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7243379794 9663676416 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 6287765 (mod 8388608): B = 7243505362 (mod 9663676416), clock 30, endpoint 96798302 + 129140163 z. -/
def route800 : Chain :=
  ⟨⟨7243505362, 9663676416⟩, 30, [], 30⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7243505362 9663676416 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 6287907 (mod 8388608): B = 7243668946 (mod 9663676416), clock 30, endpoint 2613613169 + 3486784401 z. -/
def route801 : Chain :=
  ⟨⟨7243668946, 9663676416⟩, 30, [], 30⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7243668946 9663676416 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 6288238 (mod 8388608): B = 7244050258 (mod 9663676416), clock 30, endpoint 7841252243 + 10460353203 z. -/
def route802 : Chain :=
  ⟨⟨7244050258, 9663676416⟩, 30, [], 30⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7244050258 9663676416 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 6288340 (mod 8388608): B = 7244167762 (mod 9663676416), clock 30, endpoint 290421461 + 387420489 z. -/
def route803 : Chain :=
  ⟨⟨7244167762, 9663676416⟩, 30, [], 30⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7244167762 9663676416 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 6288910 (mod 8388608): B = 7244824402 (mod 9663676416), clock 30, endpoint 290447786 + 387420489 z. -/
def route804 : Chain :=
  ⟨⟨7244824402, 9663676416⟩, 30, [], 30⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7244824402 9663676416 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 6288990 (mod 8388608): B = 7244916562 (mod 9663676416), clock 30, endpoint 871354442 + 1162261467 z. -/
def route805 : Chain :=
  ⟨⟨7244916562, 9663676416⟩, 30, [], 30⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7244916562 9663676416 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 6289391 (mod 8388608): B = 7245378514 (mod 9663676416), clock 30, endpoint 96823334 + 129140163 z. -/
def route806 : Chain :=
  ⟨⟨7245378514, 9663676416⟩, 30, [], 30⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7245378514 9663676416 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 6289431 (mod 8388608): B = 7245424594 (mod 9663676416), clock 30, endpoint 871415543 + 1162261467 z. -/
def route807 : Chain :=
  ⟨⟨7245424594, 9663676416⟩, 30, [], 30⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7245424594 9663676416 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 6289619 (mod 8388608): B = 7245641170 (mod 9663676416), clock 30, endpoint 96826844 + 129140163 z. -/
def route808 : Chain :=
  ⟨⟨7245641170, 9663676416⟩, 30, [], 30⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7245641170 9663676416 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 6290035 (mod 8388608): B = 7246120402 (mod 9663676416), clock 30, endpoint 290499743 + 387420489 z. -/
def route809 : Chain :=
  ⟨⟨7246120402, 9663676416⟩, 30, [], 30⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7246120402 9663676416 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 6290645 (mod 8388608): B = 7246823122 (mod 9663676416), clock 30, endpoint 96842639 + 129140163 z. -/
def route810 : Chain :=
  ⟨⟨7246823122, 9663676416⟩, 30, [], 30⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7246823122 9663676416 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 6291415 (mod 8388608): B = 7247710162 (mod 9663676416), clock 30, endpoint 7845213872 + 10460353203 z. -/
def route811 : Chain :=
  ⟨⟨7247710162, 9663676416⟩, 30, [], 30⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7247710162 9663676416 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 6291441 (mod 8388608): B = 7247740114 (mod 9663676416), clock 30, endpoint 290564678 + 387420489 z. -/
def route812 : Chain :=
  ⟨⟨7247740114, 9663676416⟩, 30, [], 30⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7247740114 9663676416 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 6291631 (mod 8388608): B = 7247958994 (mod 9663676416), clock 30, endpoint 290573453 + 387420489 z. -/
def route813 : Chain :=
  ⟨⟨7247958994, 9663676416⟩, 30, [], 30⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7247958994 9663676416 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 6292038 (mod 8388608): B = 7248427858 (mod 9663676416), clock 30, endpoint 871776749 + 1162261467 z. -/
def route814 : Chain :=
  ⟨⟨7248427858, 9663676416⟩, 30, [], 30⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7248427858 9663676416 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 6292536 (mod 8388608): B = 7249001554 (mod 9663676416), clock 30, endpoint 2615537243 + 3486784401 z. -/
def route815 : Chain :=
  ⟨⟨7249001554, 9663676416⟩, 30, [], 30⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7249001554 9663676416 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 6293336 (mod 8388608): B = 7249923154 (mod 9663676416), clock 30, endpoint 96884066 + 129140163 z. -/
def route816 : Chain :=
  ⟨⟨7249923154, 9663676416⟩, 30, [], 30⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7249923154 9663676416 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 6293677 (mod 8388608): B = 7250315986 (mod 9663676416), clock 30, endpoint 32296439 + 43046721 z. -/
def route817 : Chain :=
  ⟨⟨7250315986, 9663676416⟩, 30, [], 30⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7250315986 9663676416 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 6293790 (mod 8388608): B = 7250446162 (mod 9663676416), clock 30, endpoint 2616058478 + 3486784401 z. -/
def route818 : Chain :=
  ⟨⟨7250446162, 9663676416⟩, 30, [], 30⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7250446162 9663676416 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 6294835 (mod 8388608): B = 7251650002 (mod 9663676416), clock 30, endpoint 872164280 + 1162261467 z. -/
def route819 : Chain :=
  ⟨⟨7251650002, 9663676416⟩, 30, [], 30⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7251650002 9663676416 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 6295211 (mod 8388608): B = 7252083154 (mod 9663676416), clock 30, endpoint 290738792 + 387420489 z. -/
def route820 : Chain :=
  ⟨⟨7252083154, 9663676416⟩, 30, [], 30⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7252083154 9663676416 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 6295652 (mod 8388608): B = 7252591186 (mod 9663676416), clock 30, endpoint 2616832433 + 3486784401 z. -/
def route821 : Chain :=
  ⟨⟨7252591186, 9663676416⟩, 30, [], 30⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7252591186 9663676416 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 6295960 (mod 8388608): B = 7252946002 (mod 9663676416), clock 30, endpoint 872320151 + 1162261467 z. -/
def route822 : Chain :=
  ⟨⟨7252946002, 9663676416⟩, 30, [], 30⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7252946002 9663676416 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 6296077 (mod 8388608): B = 7253080786 (mod 9663676416), clock 30, endpoint 290778788 + 387420489 z. -/
def route823 : Chain :=
  ⟨⟨7253080786, 9663676416⟩, 30, [], 30⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7253080786 9663676416 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 6296171 (mod 8388608): B = 7253189074 (mod 9663676416), clock 30, endpoint 32309237 + 43046721 z. -/
def route824 : Chain :=
  ⟨⟨7253189074, 9663676416⟩, 30, [], 30⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7253189074 9663676416 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 6296191 (mod 8388608): B = 7253212114 (mod 9663676416), clock 30, endpoint 290784053 + 387420489 z. -/
def route825 : Chain :=
  ⟨⟨7253212114, 9663676416⟩, 30, [], 30⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7253212114 9663676416 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 6296302 (mod 8388608): B = 7253339986 (mod 9663676416), clock 30, endpoint 872367536 + 1162261467 z. -/
def route826 : Chain :=
  ⟨⟨7253339986, 9663676416⟩, 30, [], 30⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7253339986 9663676416 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 6296305 (mod 8388608): B = 7253343442 (mod 9663676416), clock 30, endpoint 290789318 + 387420489 z. -/
def route827 : Chain :=
  ⟨⟨7253343442, 9663676416⟩, 30, [], 30⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7253343442 9663676416 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 6296399 (mod 8388608): B = 7253451730 (mod 9663676416), clock 30, endpoint 32310407 + 43046721 z. -/
def route828 : Chain :=
  ⟨⟨7253451730, 9663676416⟩, 30, [], 30⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7253451730 9663676416 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 6296579 (mod 8388608): B = 7253659090 (mod 9663676416), clock 30, endpoint 290801972 + 387420489 z. -/
def route829 : Chain :=
  ⟨⟨7253659090, 9663676416⟩, 30, [], 30⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7253659090 9663676416 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 6296721 (mod 8388608): B = 7253822674 (mod 9663676416), clock 30, endpoint 290808530 + 387420489 z. -/
def route830 : Chain :=
  ⟨⟨7253822674, 9663676416⟩, 30, [], 30⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7253822674 9663676416 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 6296769 (mod 8388608): B = 7253877970 (mod 9663676416), clock 30, endpoint 290810747 + 387420489 z. -/
def route831 : Chain :=
  ⟨⟨7253877970, 9663676416⟩, 30, [], 30⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7253877970 9663676416 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 6296834 (mod 8388608): B = 7253952850 (mod 9663676416), clock 30, endpoint 872441246 + 1162261467 z. -/
def route832 : Chain :=
  ⟨⟨7253952850, 9663676416⟩, 30, [], 30⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7253952850 9663676416 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 6296867 (mod 8388608): B = 7253990866 (mod 9663676416), clock 30, endpoint 872445818 + 1162261467 z. -/
def route833 : Chain :=
  ⟨⟨7253990866, 9663676416⟩, 30, [], 30⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7253990866 9663676416 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 6296990 (mod 8388608): B = 7254132562 (mod 9663676416), clock 30, endpoint 2617388579 + 3486784401 z. -/
def route834 : Chain :=
  ⟨⟨7254132562, 9663676416⟩, 30, [], 30⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7254132562 9663676416 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 6297218 (mod 8388608): B = 7254395218 (mod 9663676416), clock 30, endpoint 2617483349 + 3486784401 z. -/
def route835 : Chain :=
  ⟨⟨7254395218, 9663676416⟩, 30, [], 30⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7254395218 9663676416 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 6298225 (mod 8388608): B = 7255555282 (mod 9663676416), clock 30, endpoint 872633972 + 1162261467 z. -/
def route836 : Chain :=
  ⟨⟨7255555282, 9663676416⟩, 30, [], 30⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7255555282 9663676416 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 6298245 (mod 8388608): B = 7255578322 (mod 9663676416), clock 30, endpoint 96959639 + 129140163 z. -/
def route837 : Chain :=
  ⟨⟨7255578322, 9663676416⟩, 30, [], 30⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7255578322 9663676416 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 6298985 (mod 8388608): B = 7256430802 (mod 9663676416), clock 30, endpoint 872739272 + 1162261467 z. -/
def route838 : Chain :=
  ⟨⟨7256430802, 9663676416⟩, 30, [], 30⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7256430802 9663676416 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 6299295 (mod 8388608): B = 7256787922 (mod 9663676416), clock 30, endpoint 96975803 + 129140163 z. -/
def route839 : Chain :=
  ⟨⟨7256787922, 9663676416⟩, 30, [], 30⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7256787922 9663676416 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 6299471 (mod 8388608): B = 7256990674 (mod 9663676416), clock 30, endpoint 872806610 + 1162261467 z. -/
def route840 : Chain :=
  ⟨⟨7256990674, 9663676416⟩, 30, [], 30⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7256990674 9663676416 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 6299599 (mod 8388608): B = 7257138130 (mod 9663676416), clock 30, endpoint 96980483 + 129140163 z. -/
def route841 : Chain :=
  ⟨⟨7257138130, 9663676416⟩, 30, [], 30⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7257138130 9663676416 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 6299783 (mod 8388608): B = 7257350098 (mod 9663676416), clock 30, endpoint 872849837 + 1162261467 z. -/
def route842 : Chain :=
  ⟨⟨7257350098, 9663676416⟩, 30, [], 30⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7257350098 9663676416 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 6299871 (mod 8388608): B = 7257451474 (mod 9663676416), clock 30, endpoint 872862029 + 1162261467 z. -/
def route843 : Chain :=
  ⟨⟨7257451474, 9663676416⟩, 30, [], 30⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7257451474 9663676416 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 6300069 (mod 8388608): B = 7257679570 (mod 9663676416), clock 30, endpoint 96987719 + 129140163 z. -/
def route844 : Chain :=
  ⟨⟨7257679570, 9663676416⟩, 30, [], 30⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7257679570 9663676416 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 6300115 (mod 8388608): B = 7257732562 (mod 9663676416), clock 30, endpoint 872895836 + 1162261467 z. -/
def route845 : Chain :=
  ⟨⟨7257732562, 9663676416⟩, 30, [], 30⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7257732562 9663676416 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 6300159 (mod 8388608): B = 7257783250 (mod 9663676416), clock 30, endpoint 290967311 + 387420489 z. -/
def route846 : Chain :=
  ⟨⟨7257783250, 9663676416⟩, 30, [], 30⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7257783250 9663676416 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 6300207 (mod 8388608): B = 7257838546 (mod 9663676416), clock 30, endpoint 96989843 + 129140163 z. -/
def route847 : Chain :=
  ⟨⟨7257838546, 9663676416⟩, 30, [], 30⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7257838546 9663676416 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 6300663 (mod 8388608): B = 7258363858 (mod 9663676416), clock 30, endpoint 96996863 + 129140163 z. -/
def route848 : Chain :=
  ⟨⟨7258363858, 9663676416⟩, 30, [], 30⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7258363858 9663676416 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 6300851 (mod 8388608): B = 7258580434 (mod 9663676416), clock 30, endpoint 2618993432 + 3486784401 z. -/
def route849 : Chain :=
  ⟨⟨7258580434, 9663676416⟩, 30, [], 30⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7258580434 9663676416 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 6301461 (mod 8388608): B = 7259283154 (mod 9663676416), clock 30, endpoint 97009148 + 129140163 z. -/
def route850 : Chain :=
  ⟨⟨7259283154, 9663676416⟩, 30, [], 30⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7259283154 9663676416 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 6301739 (mod 8388608): B = 7259603410 (mod 9663676416), clock 30, endpoint 873120845 + 1162261467 z. -/
def route851 : Chain :=
  ⟨⟨7259603410, 9663676416⟩, 30, [], 30⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7259603410 9663676416 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 6301946 (mod 8388608): B = 7259841874 (mod 9663676416), clock 30, endpoint 873149525 + 1162261467 z. -/
def route852 : Chain :=
  ⟨⟨7259841874, 9663676416⟩, 30, [], 30⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7259841874 9663676416 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 6302009 (mod 8388608): B = 7259914450 (mod 9663676416), clock 30, endpoint 873158255 + 1162261467 z. -/
def route853 : Chain :=
  ⟨⟨7259914450, 9663676416⟩, 30, [], 30⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7259914450 9663676416 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 6302166 (mod 8388608): B = 7260095314 (mod 9663676416), clock 30, endpoint 2619540020 + 3486784401 z. -/
def route854 : Chain :=
  ⟨⟨7260095314, 9663676416⟩, 30, [], 30⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7260095314 9663676416 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 6302356 (mod 8388608): B = 7260314194 (mod 9663676416), clock 30, endpoint 2619618995 + 3486784401 z. -/
def route855 : Chain :=
  ⟨⟨7260314194, 9663676416⟩, 30, [], 30⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7260314194 9663676416 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 6302448 (mod 8388608): B = 7260420178 (mod 9663676416), clock 30, endpoint 32341448 + 43046721 z. -/
def route856 : Chain :=
  ⟨⟨7260420178, 9663676416⟩, 30, [], 30⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7260420178 9663676416 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 6302614 (mod 8388608): B = 7260611410 (mod 9663676416), clock 30, endpoint 291080693 + 387420489 z. -/
def route857 : Chain :=
  ⟨⟨7260611410, 9663676416⟩, 30, [], 30⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7260611410 9663676416 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 6302715 (mod 8388608): B = 7260727762 (mod 9663676416), clock 30, endpoint 97028453 + 129140163 z. -/
def route858 : Chain :=
  ⟨⟨7260727762, 9663676416⟩, 30, [], 30⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7260727762 9663676416 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 6303033 (mod 8388608): B = 7261094098 (mod 9663676416), clock 30, endpoint 97033349 + 129140163 z. -/
def route859 : Chain :=
  ⟨⟨7261094098, 9663676416⟩, 30, [], 30⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7261094098 9663676416 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 6303108 (mod 8388608): B = 7261180498 (mod 9663676416), clock 30, endpoint 291103508 + 387420489 z. -/
def route860 : Chain :=
  ⟨⟨7261180498, 9663676416⟩, 30, [], 30⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7261180498 9663676416 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 6303678 (mod 8388608): B = 7261837138 (mod 9663676416), clock 30, endpoint 291129833 + 387420489 z. -/
def route861 : Chain :=
  ⟨⟨7261837138, 9663676416⟩, 30, [], 30⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7261837138 9663676416 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 6303857 (mod 8388608): B = 7262043346 (mod 9663676416), clock 30, endpoint 873414299 + 1162261467 z. -/
def route862 : Chain :=
  ⟨⟨7262043346, 9663676416⟩, 30, [], 30⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7262043346 9663676416 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 6304062 (mod 8388608): B = 7262279506 (mod 9663676416), clock 30, endpoint 873442703 + 1162261467 z. -/
def route863 : Chain :=
  ⟨⟨7262279506, 9663676416⟩, 30, [], 30⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7262279506 9663676416 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 6304083 (mod 8388608): B = 7262303698 (mod 9663676416), clock 30, endpoint 97049513 + 129140163 z. -/
def route864 : Chain :=
  ⟨⟨7262303698, 9663676416⟩, 30, [], 30⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7262303698 9663676416 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 6304199 (mod 8388608): B = 7262437330 (mod 9663676416), clock 30, endpoint 873461684 + 1162261467 z. -/
def route865 : Chain :=
  ⟨⟨7262437330, 9663676416⟩, 30, [], 30⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7262437330 9663676416 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 6304379 (mod 8388608): B = 7262644690 (mod 9663676416), clock 30, endpoint 32351357 + 43046721 z. -/
def route866 : Chain :=
  ⟨⟨7262644690, 9663676416⟩, 30, [], 30⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7262644690 9663676416 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 6304883 (mod 8388608): B = 7263225298 (mod 9663676416), clock 30, endpoint 873556454 + 1162261467 z. -/
def route867 : Chain :=
  ⟨⟨7263225298, 9663676416⟩, 30, [], 30⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7263225298 9663676416 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 6305107 (mod 8388608): B = 7263483346 (mod 9663676416), clock 30, endpoint 2620762472 + 3486784401 z. -/
def route868 : Chain :=
  ⟨⟨7263483346, 9663676416⟩, 30, [], 30⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7263483346 9663676416 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 6305502 (mod 8388608): B = 7263938386 (mod 9663676416), clock 30, endpoint 291214073 + 387420489 z. -/
def route869 : Chain :=
  ⟨⟨7263938386, 9663676416⟩, 30, [], 30⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7263938386 9663676416 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 6305958 (mod 8388608): B = 7264463698 (mod 9663676416), clock 30, endpoint 291235133 + 387420489 z. -/
def route870 : Chain :=
  ⟨⟨7264463698, 9663676416⟩, 30, [], 30⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7264463698 9663676416 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 6306117 (mod 8388608): B = 7264646866 (mod 9663676416), clock 30, endpoint 32360276 + 43046721 z. -/
def route871 : Chain :=
  ⟨⟨7264646866, 9663676416⟩, 30, [], 30⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7264646866 9663676416 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 6306136 (mod 8388608): B = 7264668754 (mod 9663676416), clock 30, endpoint 2621190179 + 3486784401 z. -/
def route872 : Chain :=
  ⟨⟨7264668754, 9663676416⟩, 30, [], 30⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7264668754 9663676416 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 6306137 (mod 8388608): B = 7264669906 (mod 9663676416), clock 30, endpoint 873730199 + 1162261467 z. -/
def route873 : Chain :=
  ⟨⟨7264669906, 9663676416⟩, 30, [], 30⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7264669906 9663676416 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 6307214 (mod 8388608): B = 7265910610 (mod 9663676416), clock 30, endpoint 873879419 + 1162261467 z. -/
def route874 : Chain :=
  ⟨⟨7265910610, 9663676416⟩, 30, [], 30⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7265910610 9663676416 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 6307426 (mod 8388608): B = 7266154834 (mod 9663676416), clock 30, endpoint 873908792 + 1162261467 z. -/
def route875 : Chain :=
  ⟨⟨7266154834, 9663676416⟩, 30, [], 30⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7266154834 9663676416 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 6307463 (mod 8388608): B = 7266197458 (mod 9663676416), clock 30, endpoint 291304640 + 387420489 z. -/
def route876 : Chain :=
  ⟨⟨7266197458, 9663676416⟩, 30, [], 30⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7266197458 9663676416 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 6307503 (mod 8388608): B = 7266243538 (mod 9663676416), clock 30, endpoint 97102163 + 129140163 z. -/
def route877 : Chain :=
  ⟨⟨7266243538, 9663676416⟩, 30, [], 30⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7266243538 9663676416 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 6308088 (mod 8388608): B = 7266917458 (mod 9663676416), clock 30, endpoint 874000514 + 1162261467 z. -/
def route878 : Chain :=
  ⟨⟨7266917458, 9663676416⟩, 30, [], 30⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7266917458 9663676416 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 6308482 (mod 8388608): B = 7267371346 (mod 9663676416), clock 30, endpoint 2622165311 + 3486784401 z. -/
def route879 : Chain :=
  ⟨⟨7267371346, 9663676416⟩, 30, [], 30⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7267371346 9663676416 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 6308686 (mod 8388608): B = 7267606354 (mod 9663676416), clock 30, endpoint 874083368 + 1162261467 z. -/
def route880 : Chain :=
  ⟨⟨7267606354, 9663676416⟩, 30, [], 30⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7267606354 9663676416 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 6308990 (mod 8388608): B = 7267956562 (mod 9663676416), clock 30, endpoint 291375164 + 387420489 z. -/
def route881 : Chain :=
  ⟨⟨7267956562, 9663676416⟩, 30, [], 30⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7267956562 9663676416 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 6309466 (mod 8388608): B = 7268504914 (mod 9663676416), clock 30, endpoint 2622574316 + 3486784401 z. -/
def route882 : Chain :=
  ⟨⟨7268504914, 9663676416⟩, 30, [], 30⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7268504914 9663676416 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 6309940 (mod 8388608): B = 7269050962 (mod 9663676416), clock 30, endpoint 874257113 + 1162261467 z. -/
def route883 : Chain :=
  ⟨⟨7269050962, 9663676416⟩, 30, [], 30⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7269050962 9663676416 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 6310624 (mod 8388608): B = 7269838930 (mod 9663676416), clock 30, endpoint 874351883 + 1162261467 z. -/
def route884 : Chain :=
  ⟨⟨7269838930, 9663676416⟩, 30, [], 30⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7269838930 9663676416 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 6310898 (mod 8388608): B = 7270154578 (mod 9663676416), clock 30, endpoint 2623169537 + 3486784401 z. -/
def route885 : Chain :=
  ⟨⟨7270154578, 9663676416⟩, 30, [], 30⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7270154578 9663676416 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 6311043 (mod 8388608): B = 7270321618 (mod 9663676416), clock 30, endpoint 291469979 + 387420489 z. -/
def route886 : Chain :=
  ⟨⟨7270321618, 9663676416⟩, 30, [], 30⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7270321618 9663676416 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 6311493 (mod 8388608): B = 7270840018 (mod 9663676416), clock 30, endpoint 97163588 + 129140163 z. -/
def route887 : Chain :=
  ⟨⟨7270840018, 9663676416⟩, 30, [], 30⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7270840018 9663676416 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 6311547 (mod 8388608): B = 7270902226 (mod 9663676416), clock 30, endpoint 32388140 + 43046721 z. -/
def route888 : Chain :=
  ⟨⟨7270902226, 9663676416⟩, 30, [], 30⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7270902226 9663676416 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 6311879 (mod 8388608): B = 7271284690 (mod 9663676416), clock 30, endpoint 291508589 + 387420489 z. -/
def route889 : Chain :=
  ⟨⟨7271284690, 9663676416⟩, 30, [], 30⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7271284690 9663676416 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 6312487 (mod 8388608): B = 7271985106 (mod 9663676416), clock 30, endpoint 291536669 + 387420489 z. -/
def route890 : Chain :=
  ⟨⟨7271985106, 9663676416⟩, 30, [], 30⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7271985106 9663676416 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 6312594 (mod 8388608): B = 7272108370 (mod 9663676416), clock 30, endpoint 2623874492 + 3486784401 z. -/
def route891 : Chain :=
  ⟨⟨7272108370, 9663676416⟩, 30, [], 30⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7272108370 9663676416 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 6313018 (mod 8388608): B = 7272596818 (mod 9663676416), clock 30, endpoint 2624050730 + 3486784401 z. -/
def route892 : Chain :=
  ⟨⟨7272596818, 9663676416⟩, 30, [], 30⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7272596818 9663676416 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 6313399 (mod 8388608): B = 7273035730 (mod 9663676416), clock 30, endpoint 291578789 + 387420489 z. -/
def route893 : Chain :=
  ⟨⟨7273035730, 9663676416⟩, 30, [], 30⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7273035730 9663676416 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 6313573 (mod 8388608): B = 7273236178 (mod 9663676416), clock 30, endpoint 874760474 + 1162261467 z. -/
def route894 : Chain :=
  ⟨⟨7273236178, 9663676416⟩, 30, [], 30⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7273236178 9663676416 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 6313599 (mod 8388608): B = 7273266130 (mod 9663676416), clock 30, endpoint 32398670 + 43046721 z. -/
def route895 : Chain :=
  ⟨⟨7273266130, 9663676416⟩, 30, [], 30⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7273266130 9663676416 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 6313735 (mod 8388608): B = 7273422802 (mod 9663676416), clock 30, endpoint 97198103 + 129140163 z. -/
def route896 : Chain :=
  ⟨⟨7273422802, 9663676416⟩, 30, [], 30⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7273422802 9663676416 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 6313987 (mod 8388608): B = 7273713106 (mod 9663676416), clock 30, endpoint 97201982 + 129140163 z. -/
def route897 : Chain :=
  ⟨⟨7273713106, 9663676416⟩, 30, [], 30⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7273713106 9663676416 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 6314087 (mod 8388608): B = 7273828306 (mod 9663676416), clock 30, endpoint 874831691 + 1162261467 z. -/
def route898 : Chain :=
  ⟨⟨7273828306, 9663676416⟩, 30, [], 30⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7273828306 9663676416 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 6314767 (mod 8388608): B = 7274611666 (mod 9663676416), clock 30, endpoint 32404664 + 43046721 z. -/
def route899 : Chain :=
  ⟨⟨7274611666, 9663676416⟩, 30, [], 30⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7274611666 9663676416 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 6315765 (mod 8388608): B = 7275761362 (mod 9663676416), clock 30, endpoint 32409785 + 43046721 z. -/
def route900 : Chain :=
  ⟨⟨7275761362, 9663676416⟩, 30, [], 30⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7275761362 9663676416 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 6315887 (mod 8388608): B = 7275901906 (mod 9663676416), clock 30, endpoint 97231232 + 129140163 z. -/
def route901 : Chain :=
  ⟨⟨7275901906, 9663676416⟩, 30, [], 30⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7275901906 9663676416 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 6315987 (mod 8388608): B = 7276017106 (mod 9663676416), clock 30, endpoint 875094941 + 1162261467 z. -/
def route902 : Chain :=
  ⟨⟨7276017106, 9663676416⟩, 30, [], 30⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7276017106 9663676416 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 6316075 (mod 8388608): B = 7276118482 (mod 9663676416), clock 30, endpoint 2625321395 + 3486784401 z. -/
def route903 : Chain :=
  ⟨⟨7276118482, 9663676416⟩, 30, [], 30⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7276118482 9663676416 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 6316455 (mod 8388608): B = 7276556242 (mod 9663676416), clock 30, endpoint 2625479345 + 3486784401 z. -/
def route904 : Chain :=
  ⟨⟨7276556242, 9663676416⟩, 30, [], 30⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7276556242 9663676416 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 6316819 (mod 8388608): B = 7276975570 (mod 9663676416), clock 30, endpoint 32415194 + 43046721 z. -/
def route905 : Chain :=
  ⟨⟨7276975570, 9663676416⟩, 30, [], 30⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7276975570 9663676416 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 6316911 (mod 8388608): B = 7277081554 (mod 9663676416), clock 30, endpoint 2625668885 + 3486784401 z. -/
def route906 : Chain :=
  ⟨⟨7277081554, 9663676416⟩, 30, [], 30⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7277081554 9663676416 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 6317626 (mod 8388608): B = 7277905234 (mod 9663676416), clock 30, endpoint 875322026 + 1162261467 z. -/
def route907 : Chain :=
  ⟨⟨7277905234, 9663676416⟩, 30, [], 30⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7277905234 9663676416 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 6318478 (mod 8388608): B = 7278886738 (mod 9663676416), clock 30, endpoint 875440073 + 1162261467 z. -/
def route908 : Chain :=
  ⟨⟨7278886738, 9663676416⟩, 30, [], 30⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7278886738 9663676416 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 6318856 (mod 8388608): B = 7279322194 (mod 9663676416), clock 30, endpoint 291830816 + 387420489 z. -/
def route909 : Chain :=
  ⟨⟨7279322194, 9663676416⟩, 30, [], 30⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7279322194 9663676416 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 6318957 (mod 8388608): B = 7279438546 (mod 9663676416), clock 30, endpoint 32426165 + 43046721 z. -/
def route910 : Chain :=
  ⟨⟨7279438546, 9663676416⟩, 30, [], 30⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7279438546 9663676416 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 6319090 (mod 8388608): B = 7279591762 (mod 9663676416), clock 30, endpoint 2626574600 + 3486784401 z. -/
def route911 : Chain :=
  ⟨⟨7279591762, 9663676416⟩, 30, [], 30⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7279591762 9663676416 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 6319471 (mod 8388608): B = 7280030674 (mod 9663676416), clock 30, endpoint 291859220 + 387420489 z. -/
def route912 : Chain :=
  ⟨⟨7280030674, 9663676416⟩, 30, [], 30⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7280030674 9663676416 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 6319510 (mod 8388608): B = 7280075602 (mod 9663676416), clock 30, endpoint 291861020 + 387420489 z. -/
def route913 : Chain :=
  ⟨⟨7280075602, 9663676416⟩, 30, [], 30⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7280075602 9663676416 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 6319624 (mod 8388608): B = 7280206930 (mod 9663676416), clock 30, endpoint 291866285 + 387420489 z. -/
def route914 : Chain :=
  ⟨⟨7280206930, 9663676416⟩, 30, [], 30⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7280206930 9663676416 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 6319826 (mod 8388608): B = 7280439634 (mod 9663676416), clock 30, endpoint 7880641571 + 10460353203 z. -/
def route915 : Chain :=
  ⟨⟨7280439634, 9663676416⟩, 30, [], 30⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7280439634 9663676416 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 6320112 (mod 8388608): B = 7280769106 (mod 9663676416), clock 30, endpoint 97296275 + 129140163 z. -/
def route916 : Chain :=
  ⟨⟨7280769106, 9663676416⟩, 30, [], 30⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7280769106 9663676416 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 6320211 (mod 8388608): B = 7280883154 (mod 9663676416), clock 30, endpoint 32432600 + 43046721 z. -/
def route917 : Chain :=
  ⟨⟨7280883154, 9663676416⟩, 30, [], 30⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7280883154 9663676416 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 6320269 (mod 8388608): B = 7280949970 (mod 9663676416), clock 30, endpoint 291896075 + 387420489 z. -/
def route918 : Chain :=
  ⟨⟨7280949970, 9663676416⟩, 30, [], 30⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7280949970 9663676416 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 6320426 (mod 8388608): B = 7281130834 (mod 9663676416), clock 30, endpoint 875709974 + 1162261467 z. -/
def route919 : Chain :=
  ⟨⟨7281130834, 9663676416⟩, 30, [], 30⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7281130834 9663676416 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 6320498 (mod 8388608): B = 7281213778 (mod 9663676416), clock 30, endpoint 291906650 + 387420489 z. -/
def route920 : Chain :=
  ⟨⟨7281213778, 9663676416⟩, 30, [], 30⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7281213778 9663676416 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 6320574 (mod 8388608): B = 7281301330 (mod 9663676416), clock 30, endpoint 291910160 + 387420489 z. -/
def route921 : Chain :=
  ⟨⟨7281301330, 9663676416⟩, 30, [], 30⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7281301330 9663676416 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 6320597 (mod 8388608): B = 7281327826 (mod 9663676416), clock 30, endpoint 2627201000 + 3486784401 z. -/
def route922 : Chain :=
  ⟨⟨7281327826, 9663676416⟩, 30, [], 30⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7281327826 9663676416 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 6320953 (mod 8388608): B = 7281737938 (mod 9663676416), clock 30, endpoint 291927665 + 387420489 z. -/
def route923 : Chain :=
  ⟨⟨7281737938, 9663676416⟩, 30, [], 30⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7281737938 9663676416 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 6321368 (mod 8388608): B = 7282216018 (mod 9663676416), clock 30, endpoint 875840489 + 1162261467 z. -/
def route924 : Chain :=
  ⟨⟨7282216018, 9663676416⟩, 30, [], 30⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7282216018 9663676416 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 6321395 (mod 8388608): B = 7282247122 (mod 9663676416), clock 30, endpoint 291948077 + 387420489 z. -/
def route925 : Chain :=
  ⟨⟨7282247122, 9663676416⟩, 30, [], 30⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7282247122 9663676416 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 6321846 (mod 8388608): B = 7282766674 (mod 9663676416), clock 30, endpoint 97322969 + 129140163 z. -/
def route926 : Chain :=
  ⟨⟨7282766674, 9663676416⟩, 30, [], 30⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7282766674 9663676416 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 6321967 (mod 8388608): B = 7282906066 (mod 9663676416), clock 30, endpoint 97324832 + 129140163 z. -/
def route927 : Chain :=
  ⟨⟨7282906066, 9663676416⟩, 30, [], 30⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7282906066 9663676416 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 6322818 (mod 8388608): B = 7283886418 (mod 9663676416), clock 30, endpoint 876041390 + 1162261467 z. -/
def route928 : Chain :=
  ⟨⟨7283886418, 9663676416⟩, 30, [], 30⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7283886418 9663676416 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 6322970 (mod 8388608): B = 7284061522 (mod 9663676416), clock 30, endpoint 876062450 + 1162261467 z. -/
def route929 : Chain :=
  ⟨⟨7284061522, 9663676416⟩, 30, [], 30⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7284061522 9663676416 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 6322981 (mod 8388608): B = 7284074194 (mod 9663676416), clock 30, endpoint 292021325 + 387420489 z. -/
def route930 : Chain :=
  ⟨⟨7284074194, 9663676416⟩, 30, [], 30⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7284074194 9663676416 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 6323122 (mod 8388608): B = 7284236626 (mod 9663676416), clock 30, endpoint 876083510 + 1162261467 z. -/
def route931 : Chain :=
  ⟨⟨7284236626, 9663676416⟩, 30, [], 30⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7284236626 9663676416 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 6323442 (mod 8388608): B = 7284605266 (mod 9663676416), clock 30, endpoint 97347539 + 129140163 z. -/
def route932 : Chain :=
  ⟨⟨7284605266, 9663676416⟩, 30, [], 30⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7284605266 9663676416 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 6323464 (mod 8388608): B = 7284630610 (mod 9663676416), clock 30, endpoint 876130895 + 1162261467 z. -/
def route933 : Chain :=
  ⟨⟨7284630610, 9663676416⟩, 30, [], 30⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7284630610 9663676416 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 6323518 (mod 8388608): B = 7284692818 (mod 9663676416), clock 30, endpoint 97348709 + 129140163 z. -/
def route934 : Chain :=
  ⟨⟨7284692818, 9663676416⟩, 30, [], 30⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7284692818 9663676416 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 6323864 (mod 8388608): B = 7285091410 (mod 9663676416), clock 30, endpoint 2628558947 + 3486784401 z. -/
def route935 : Chain :=
  ⟨⟨7285091410, 9663676416⟩, 30, [], 30⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7285091410 9663676416 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 6324010 (mod 8388608): B = 7285259602 (mod 9663676416), clock 30, endpoint 2628619634 + 3486784401 z. -/
def route936 : Chain :=
  ⟨⟨7285259602, 9663676416⟩, 30, [], 30⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7285259602 9663676416 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 6324126 (mod 8388608): B = 7285393234 (mod 9663676416), clock 30, endpoint 97358069 + 129140163 z. -/
def route937 : Chain :=
  ⟨⟨7285393234, 9663676416⟩, 30, [], 30⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7285393234 9663676416 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 6324262 (mod 8388608): B = 7285549906 (mod 9663676416), clock 30, endpoint 876241460 + 1162261467 z. -/
def route938 : Chain :=
  ⟨⟨7285549906, 9663676416⟩, 30, [], 30⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7285549906 9663676416 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 6325000 (mod 8388608): B = 7286400082 (mod 9663676416), clock 30, endpoint 97371524 + 129140163 z. -/
def route939 : Chain :=
  ⟨⟨7286400082, 9663676416⟩, 30, [], 30⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7286400082 9663676416 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 6325608 (mod 8388608): B = 7287100498 (mod 9663676416), clock 30, endpoint 97380884 + 129140163 z. -/
def route940 : Chain :=
  ⟨⟨7287100498, 9663676416⟩, 30, [], 30⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7287100498 9663676416 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 6326639 (mod 8388608): B = 7288288210 (mod 9663676416), clock 30, endpoint 292190267 + 387420489 z. -/
def route941 : Chain :=
  ⟨⟨7288288210, 9663676416⟩, 30, [], 30⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7288288210 9663676416 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 6326674 (mod 8388608): B = 7288328530 (mod 9663676416), clock 30, endpoint 876575648 + 1162261467 z. -/
def route942 : Chain :=
  ⟨⟨7288328530, 9663676416⟩, 30, [], 30⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7288328530 9663676416 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 6326730 (mod 8388608): B = 7288393042 (mod 9663676416), clock 30, endpoint 2629750220 + 3486784401 z. -/
def route943 : Chain :=
  ⟨⟨7288393042, 9663676416⟩, 30, [], 30⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7288393042 9663676416 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 6326809 (mod 8388608): B = 7288484050 (mod 9663676416), clock 30, endpoint 32466458 + 43046721 z. -/
def route944 : Chain :=
  ⟨⟨7288484050, 9663676416⟩, 30, [], 30⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7288484050 9663676416 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 6326943 (mod 8388608): B = 7288638418 (mod 9663676416), clock 30, endpoint 292204307 + 387420489 z. -/
def route945 : Chain :=
  ⟨⟨7288638418, 9663676416⟩, 30, [], 30⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7288638418 9663676416 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 6327411 (mod 8388608): B = 7289177554 (mod 9663676416), clock 30, endpoint 876677762 + 1162261467 z. -/
def route946 : Chain :=
  ⟨⟨7289177554, 9663676416⟩, 30, [], 30⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7289177554 9663676416 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 6327711 (mod 8388608): B = 7289523154 (mod 9663676416), clock 30, endpoint 292239776 + 387420489 z. -/
def route947 : Chain :=
  ⟨⟨7289523154, 9663676416⟩, 30, [], 30⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7289523154 9663676416 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 6327971 (mod 8388608): B = 7289822674 (mod 9663676416), clock 30, endpoint 97417262 + 129140163 z. -/
def route948 : Chain :=
  ⟨⟨7289822674, 9663676416⟩, 30, [], 30⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7289822674 9663676416 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 6328129 (mod 8388608): B = 7290004690 (mod 9663676416), clock 30, endpoint 292259081 + 387420489 z. -/
def route949 : Chain :=
  ⟨⟨7290004690, 9663676416⟩, 30, [], 30⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7290004690 9663676416 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 6328654 (mod 8388608): B = 7290609490 (mod 9663676416), clock 30, endpoint 2630549945 + 3486784401 z. -/
def route950 : Chain :=
  ⟨⟨7290609490, 9663676416⟩, 30, [], 30⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7290609490 9663676416 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 6328665 (mod 8388608): B = 7290622162 (mod 9663676416), clock 30, endpoint 876851507 + 1162261467 z. -/
def route951 : Chain :=
  ⟨⟨7290622162, 9663676416⟩, 30, [], 30⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7290622162 9663676416 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 6329109 (mod 8388608): B = 7291133650 (mod 9663676416), clock 30, endpoint 292304342 + 387420489 z. -/
def route952 : Chain :=
  ⟨⟨7291133650, 9663676416⟩, 30, [], 30⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7291133650 9663676416 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 6329254 (mod 8388608): B = 7291300690 (mod 9663676416), clock 30, endpoint 292311038 + 387420489 z. -/
def route953 : Chain :=
  ⟨⟨7291300690, 9663676416⟩, 30, [], 30⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7291300690 9663676416 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 6329349 (mod 8388608): B = 7291410130 (mod 9663676416), clock 30, endpoint 876946277 + 1162261467 z. -/
def route954 : Chain :=
  ⟨⟨7291410130, 9663676416⟩, 30, [], 30⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7291410130 9663676416 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 6329746 (mod 8388608): B = 7291867474 (mod 9663676416), clock 30, endpoint 2631003842 + 3486784401 z. -/
def route955 : Chain :=
  ⟨⟨7291867474, 9663676416⟩, 30, [], 30⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7291867474 9663676416 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 6330233 (mod 8388608): B = 7292428498 (mod 9663676416), clock 30, endpoint 10828010 + 14348907 z. -/
def route956 : Chain :=
  ⟨⟨7292428498, 9663676416⟩, 30, [], 30⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7292428498 9663676416 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 6330926 (mod 8388608): B = 7293226834 (mod 9663676416), clock 30, endpoint 292388258 + 387420489 z. -/
def route957 : Chain :=
  ⟨⟨7293226834, 9663676416⟩, 30, [], 30⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7293226834 9663676416 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 6331377 (mod 8388608): B = 7293746386 (mod 9663676416), clock 30, endpoint 97469696 + 129140163 z. -/
def route958 : Chain :=
  ⟨⟨7293746386, 9663676416⟩, 30, [], 30⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7293746386 9663676416 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 6331496 (mod 8388608): B = 7293883474 (mod 9663676416), clock 30, endpoint 292414583 + 387420489 z. -/
def route959 : Chain :=
  ⟨⟨7293883474, 9663676416⟩, 30, [], 30⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7293883474 9663676416 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 6331551 (mod 8388608): B = 7293946834 (mod 9663676416), clock 30, endpoint 877251368 + 1162261467 z. -/
def route960 : Chain :=
  ⟨⟨7293946834, 9663676416⟩, 30, [], 30⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7293946834 9663676416 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 6331595 (mod 8388608): B = 7293997522 (mod 9663676416), clock 30, endpoint 292419155 + 387420489 z. -/
def route961 : Chain :=
  ⟨⟨7293997522, 9663676416⟩, 30, [], 30⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7293997522 9663676416 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 6332401 (mod 8388608): B = 7294926034 (mod 9663676416), clock 30, endpoint 2632107413 + 3486784401 z. -/
def route962 : Chain :=
  ⟨⟨7294926034, 9663676416⟩, 30, [], 30⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7294926034 9663676416 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 6332759 (mod 8388608): B = 7295338450 (mod 9663676416), clock 30, endpoint 97490972 + 129140163 z. -/
def route963 : Chain :=
  ⟨⟨7295338450, 9663676416⟩, 30, [], 30⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7295338450 9663676416 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 6332919 (mod 8388608): B = 7295522770 (mod 9663676416), clock 30, endpoint 877440908 + 1162261467 z. -/
def route964 : Chain :=
  ⟨⟨7295522770, 9663676416⟩, 30, [], 30⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7295522770 9663676416 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 6332963 (mod 8388608): B = 7295573458 (mod 9663676416), clock 30, endpoint 292482335 + 387420489 z. -/
def route965 : Chain :=
  ⟨⟨7295573458, 9663676416⟩, 30, [], 30⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7295573458 9663676416 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 6333087 (mod 8388608): B = 7295716306 (mod 9663676416), clock 30, endpoint 97496021 + 129140163 z. -/
def route966 : Chain :=
  ⟨⟨7295716306, 9663676416⟩, 30, [], 30⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7295716306 9663676416 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 6333432 (mod 8388608): B = 7296113746 (mod 9663676416), clock 30, endpoint 2632535954 + 3486784401 z. -/
def route967 : Chain :=
  ⟨⟨7296113746, 9663676416⟩, 30, [], 30⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7296113746 9663676416 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 6333655 (mod 8388608): B = 7296370642 (mod 9663676416), clock 30, endpoint 2632628648 + 3486784401 z. -/
def route968 : Chain :=
  ⟨⟨7296370642, 9663676416⟩, 30, [], 30⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7296370642 9663676416 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 6334125 (mod 8388608): B = 7296912082 (mod 9663676416), clock 30, endpoint 292536002 + 387420489 z. -/
def route969 : Chain :=
  ⟨⟨7296912082, 9663676416⟩, 30, [], 30⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7296912082 9663676416 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 6334265 (mod 8388608): B = 7297073362 (mod 9663676416), clock 30, endpoint 97514156 + 129140163 z. -/
def route970 : Chain :=
  ⟨⟨7297073362, 9663676416⟩, 30, [], 30⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7297073362 9663676416 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 6334696 (mod 8388608): B = 7297569874 (mod 9663676416), clock 30, endpoint 292562372 + 387420489 z. -/
def route971 : Chain :=
  ⟨⟨7297569874, 9663676416⟩, 30, [], 30⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7297569874 9663676416 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 6334922 (mod 8388608): B = 7297830226 (mod 9663676416), clock 30, endpoint 2633155283 + 3486784401 z. -/
def route972 : Chain :=
  ⟨⟨7297830226, 9663676416⟩, 30, [], 30⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7297830226 9663676416 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 6335030 (mod 8388608): B = 7297954642 (mod 9663676416), clock 30, endpoint 292577798 + 387420489 z. -/
def route973 : Chain :=
  ⟨⟨7297954642, 9663676416⟩, 30, [], 30⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7297954642 9663676416 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 6335114 (mod 8388608): B = 7298051410 (mod 9663676416), clock 30, endpoint 292581677 + 387420489 z. -/
def route974 : Chain :=
  ⟨⟨7298051410, 9663676416⟩, 30, [], 30⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7298051410 9663676416 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 6335342 (mod 8388608): B = 7298314066 (mod 9663676416), clock 30, endpoint 292592207 + 387420489 z. -/
def route975 : Chain :=
  ⟨⟨7298314066, 9663676416⟩, 30, [], 30⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7298314066 9663676416 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 6335580 (mod 8388608): B = 7298588242 (mod 9663676416), clock 30, endpoint 32511467 + 43046721 z. -/
def route976 : Chain :=
  ⟨⟨7298588242, 9663676416⟩, 30, [], 30⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7298588242 9663676416 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 6335798 (mod 8388608): B = 7298839378 (mod 9663676416), clock 30, endpoint 292613267 + 387420489 z. -/
def route977 : Chain :=
  ⟨⟨7298839378, 9663676416⟩, 30, [], 30⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7298839378 9663676416 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 6335954 (mod 8388608): B = 7299019090 (mod 9663676416), clock 30, endpoint 877861415 + 1162261467 z. -/
def route978 : Chain :=
  ⟨⟨7299019090, 9663676416⟩, 30, [], 30⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7299019090 9663676416 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 6336167 (mod 8388608): B = 7299264466 (mod 9663676416), clock 30, endpoint 877890926 + 1162261467 z. -/
def route979 : Chain :=
  ⟨⟨7299264466, 9663676416⟩, 30, [], 30⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7299264466 9663676416 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 6336254 (mod 8388608): B = 7299364690 (mod 9663676416), clock 30, endpoint 292634327 + 387420489 z. -/
def route980 : Chain :=
  ⟨⟨7299364690, 9663676416⟩, 30, [], 30⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7299364690 9663676416 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 6336638 (mod 8388608): B = 7299807058 (mod 9663676416), clock 30, endpoint 877956185 + 1162261467 z. -/
def route981 : Chain :=
  ⟨⟨7299807058, 9663676416⟩, 30, [], 30⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7299807058 9663676416 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 6336808 (mod 8388608): B = 7300002898 (mod 9663676416), clock 30, endpoint 877979738 + 1162261467 z. -/
def route982 : Chain :=
  ⟨⟨7300002898, 9663676416⟩, 30, [], 30⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7300002898 9663676416 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 6336887 (mod 8388608): B = 7300093906 (mod 9663676416), clock 30, endpoint 97554521 + 129140163 z. -/
def route983 : Chain :=
  ⟨⟨7300093906, 9663676416⟩, 30, [], 30⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7300093906 9663676416 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 6336931 (mod 8388608): B = 7300144594 (mod 9663676416), clock 30, endpoint 10839467 + 14348907 z. -/
def route984 : Chain :=
  ⟨⟨7300144594, 9663676416⟩, 30, [], 30⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7300144594 9663676416 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 6337115 (mod 8388608): B = 7300356562 (mod 9663676416), clock 30, endpoint 97558031 + 129140163 z. -/
def route985 : Chain :=
  ⟨⟨7300356562, 9663676416⟩, 30, [], 30⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7300356562 9663676416 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 6337234 (mod 8388608): B = 7300493650 (mod 9663676416), clock 30, endpoint 2634116282 + 3486784401 z. -/
def route986 : Chain :=
  ⟨⟨7300493650, 9663676416⟩, 30, [], 30⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7300493650 9663676416 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 6337811 (mod 8388608): B = 7301158354 (mod 9663676416), clock 30, endpoint 292706237 + 387420489 z. -/
def route987 : Chain :=
  ⟨⟨7301158354, 9663676416⟩, 30, [], 30⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7301158354 9663676416 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 6337943 (mod 8388608): B = 7301310418 (mod 9663676416), clock 30, endpoint 878136995 + 1162261467 z. -/
def route988 : Chain :=
  ⟨⟨7301310418, 9663676416⟩, 30, [], 30⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7301310418 9663676416 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 6338181 (mod 8388608): B = 7301584594 (mod 9663676416), clock 30, endpoint 878169971 + 1162261467 z. -/
def route989 : Chain :=
  ⟨⟨7301584594, 9663676416⟩, 30, [], 30⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7301584594 9663676416 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 6338299 (mod 8388608): B = 7301720530 (mod 9663676416), clock 30, endpoint 10841807 + 14348907 z. -/
def route990 : Chain :=
  ⟨⟨7301720530, 9663676416⟩, 30, [], 30⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7301720530 9663676416 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 6338344 (mod 8388608): B = 7301772370 (mod 9663676416), clock 30, endpoint 32525651 + 43046721 z. -/
def route991 : Chain :=
  ⟨⟨7301772370, 9663676416⟩, 30, [], 30⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7301772370 9663676416 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 6338650 (mod 8388608): B = 7302124882 (mod 9663676416), clock 30, endpoint 878234951 + 1162261467 z. -/
def route992 : Chain :=
  ⟨⟨7302124882, 9663676416⟩, 30, [], 30⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7302124882 9663676416 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 6339258 (mod 8388608): B = 7302825298 (mod 9663676416), clock 30, endpoint 878319191 + 1162261467 z. -/
def route993 : Chain :=
  ⟨⟨7302825298, 9663676416⟩, 30, [], 30⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7302825298 9663676416 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 6339622 (mod 8388608): B = 7303244626 (mod 9663676416), clock 30, endpoint 878369624 + 1162261467 z. -/
def route994 : Chain :=
  ⟨⟨7303244626, 9663676416⟩, 30, [], 30⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7303244626 9663676416 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 6339848 (mod 8388608): B = 7303504978 (mod 9663676416), clock 30, endpoint 2635202810 + 3486784401 z. -/
def route995 : Chain :=
  ⟨⟨7303504978, 9663676416⟩, 30, [], 30⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7303504978 9663676416 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 6339886 (mod 8388608): B = 7303548754 (mod 9663676416), clock 30, endpoint 2635218605 + 3486784401 z. -/
def route996 : Chain :=
  ⟨⟨7303548754, 9663676416⟩, 30, [], 30⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7303548754 9663676416 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 6340267 (mod 8388608): B = 7303987666 (mod 9663676416), clock 30, endpoint 292819664 + 387420489 z. -/
def route997 : Chain :=
  ⟨⟨7303987666, 9663676416⟩, 30, [], 30⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7303987666 9663676416 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 6340426 (mod 8388608): B = 7304170834 (mod 9663676416), clock 30, endpoint 878481020 + 1162261467 z. -/
def route998 : Chain :=
  ⟨⟨7304170834, 9663676416⟩, 30, [], 30⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7304170834 9663676416 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 6340589 (mod 8388608): B = 7304358610 (mod 9663676416), clock 30, endpoint 32537171 + 43046721 z. -/
def route999 : Chain :=
  ⟨⟨7304358610, 9663676416⟩, 30, [], 30⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7304358610 9663676416 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 6340708 (mod 8388608): B = 7304495698 (mod 9663676416), clock 30, endpoint 292840031 + 387420489 z. -/
def route1000 : Chain :=
  ⟨⟨7304495698, 9663676416⟩, 30, [], 30⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7304495698 9663676416 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 6341267 (mod 8388608): B = 7305139666 (mod 9663676416), clock 30, endpoint 7907377889 + 10460353203 z. -/
def route1001 : Chain :=
  ⟨⟨7305139666, 9663676416⟩, 30, [], 30⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7305139666 9663676416 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 6341440 (mod 8388608): B = 7305338962 (mod 9663676416), clock 30, endpoint 97624613 + 129140163 z. -/
def route1002 : Chain :=
  ⟨⟨7305338962, 9663676416⟩, 30, [], 30⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7305338962 9663676416 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 6341624 (mod 8388608): B = 7305550930 (mod 9663676416), clock 30, endpoint 2635941017 + 3486784401 z. -/
def route1003 : Chain :=
  ⟨⟨7305550930, 9663676416⟩, 30, [], 30⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7305550930 9663676416 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 6341794 (mod 8388608): B = 7305746770 (mod 9663676416), clock 30, endpoint 292890188 + 387420489 z. -/
def route1004 : Chain :=
  ⟨⟨7305746770, 9663676416⟩, 30, [], 30⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7305746770 9663676416 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 6342471 (mod 8388608): B = 7306526674 (mod 9663676416), clock 30, endpoint 292921454 + 387420489 z. -/
def route1005 : Chain :=
  ⟨⟨7306526674, 9663676416⟩, 30, [], 30⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7306526674 9663676416 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 6342723 (mod 8388608): B = 7306816978 (mod 9663676416), clock 30, endpoint 878799275 + 1162261467 z. -/
def route1006 : Chain :=
  ⟨⟨7306816978, 9663676416⟩, 30, [], 30⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7306816978 9663676416 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 6342889 (mod 8388608): B = 7307008210 (mod 9663676416), clock 30, endpoint 292940759 + 387420489 z. -/
def route1007 : Chain :=
  ⟨⟨7307008210, 9663676416⟩, 30, [], 30⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7307008210 9663676416 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 6343058 (mod 8388608): B = 7307202898 (mod 9663676416), clock 30, endpoint 2636537069 + 3486784401 z. -/
def route1008 : Chain :=
  ⟨⟨7307202898, 9663676416⟩, 30, [], 30⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7307202898 9663676416 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 6343490 (mod 8388608): B = 7307700562 (mod 9663676416), clock 30, endpoint 2636716637 + 3486784401 z. -/
def route1009 : Chain :=
  ⟨⟨7307700562, 9663676416⟩, 30, [], 30⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7307700562 9663676416 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 6343589 (mod 8388608): B = 7307814610 (mod 9663676416), clock 30, endpoint 2636757785 + 3486784401 z. -/
def route1010 : Chain :=
  ⟨⟨7307814610, 9663676416⟩, 30, [], 30⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7307814610 9663676416 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 6343813 (mod 8388608): B = 7308072658 (mod 9663676416), clock 30, endpoint 878950298 + 1162261467 z. -/
def route1011 : Chain :=
  ⟨⟨7308072658, 9663676416⟩, 30, [], 30⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7308072658 9663676416 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 6343923 (mod 8388608): B = 7308199378 (mod 9663676416), clock 30, endpoint 292988513 + 387420489 z. -/
def route1012 : Chain :=
  ⟨⟨7308199378, 9663676416⟩, 30, [], 30⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7308199378 9663676416 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 6344151 (mod 8388608): B = 7308462034 (mod 9663676416), clock 30, endpoint 292999043 + 387420489 z. -/
def route1013 : Chain :=
  ⟨⟨7308462034, 9663676416⟩, 30, [], 30⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7308462034 9663676416 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 6345014 (mod 8388608): B = 7309456210 (mod 9663676416), clock 30, endpoint 879116699 + 1162261467 z. -/
def route1014 : Chain :=
  ⟨⟨7309456210, 9663676416⟩, 30, [], 30⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7309456210 9663676416 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 6345063 (mod 8388608): B = 7309512658 (mod 9663676416), clock 30, endpoint 293041163 + 387420489 z. -/
def route1015 : Chain :=
  ⟨⟨7309512658, 9663676416⟩, 30, [], 30⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7309512658 9663676416 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 6345139 (mod 8388608): B = 7309600210 (mod 9663676416), clock 30, endpoint 293044673 + 387420489 z. -/
def route1016 : Chain :=
  ⟨⟨7309600210, 9663676416⟩, 30, [], 30⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7309600210 9663676416 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 6345688 (mod 8388608): B = 7310232658 (mod 9663676416), clock 30, endpoint 879210083 + 1162261467 z. -/
def route1017 : Chain :=
  ⟨⟨7310232658, 9663676416⟩, 30, [], 30⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7310232658 9663676416 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 6345726 (mod 8388608): B = 7310276434 (mod 9663676416), clock 30, endpoint 879215348 + 1162261467 z. -/
def route1018 : Chain :=
  ⟨⟨7310276434, 9663676416⟩, 30, [], 30⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7310276434 9663676416 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 6345960 (mod 8388608): B = 7310546002 (mod 9663676416), clock 30, endpoint 293082590 + 387420489 z. -/
def route1019 : Chain :=
  ⟨⟨7310546002, 9663676416⟩, 30, [], 30⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7310546002 9663676416 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 6346443 (mod 8388608): B = 7311102418 (mod 9663676416), clock 30, endpoint 879314690 + 1162261467 z. -/
def route1020 : Chain :=
  ⟨⟨7311102418, 9663676416⟩, 30, [], 30⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7311102418 9663676416 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 6346767 (mod 8388608): B = 7311475666 (mod 9663676416), clock 30, endpoint 97706621 + 129140163 z. -/
def route1021 : Chain :=
  ⟨⟨7311475666, 9663676416⟩, 30, [], 30⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7311475666 9663676416 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 6347230 (mod 8388608): B = 7312009042 (mod 9663676416), clock 30, endpoint 97713749 + 129140163 z. -/
def route1022 : Chain :=
  ⟨⟨7312009042, 9663676416⟩, 30, [], 30⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7312009042 9663676416 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 6347241 (mod 8388608): B = 7312021714 (mod 9663676416), clock 30, endpoint 879425255 + 1162261467 z. -/
def route1023 : Chain :=
  ⟨⟨7312021714, 9663676416⟩, 30, [], 30⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7312021714 9663676416 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 6348591 (mod 8388608): B = 7313576914 (mod 9663676416), clock 30, endpoint 97734701 + 129140163 z. -/
def route1024 : Chain :=
  ⟨⟨7313576914, 9663676416⟩, 30, [], 30⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7313576914 9663676416 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 6348667 (mod 8388608): B = 7313664466 (mod 9663676416), clock 30, endpoint 32578625 + 43046721 z. -/
def route1025 : Chain :=
  ⟨⟨7313664466, 9663676416⟩, 30, [], 30⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7313664466 9663676416 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 6348741 (mod 8388608): B = 7313749714 (mod 9663676416), clock 30, endpoint 293211029 + 387420489 z. -/
def route1026 : Chain :=
  ⟨⟨7313749714, 9663676416⟩, 30, [], 30⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7313749714 9663676416 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 6348924 (mod 8388608): B = 7313960530 (mod 9663676416), clock 30, endpoint 293219480 + 387420489 z. -/
def route1027 : Chain :=
  ⟨⟨7313960530, 9663676416⟩, 30, [], 30⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7313960530 9663676416 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 6348957 (mod 8388608): B = 7313998546 (mod 9663676416), clock 30, endpoint 97740335 + 129140163 z. -/
def route1028 : Chain :=
  ⟨⟨7313998546, 9663676416⟩, 30, [], 30⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7313998546 9663676416 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 6349413 (mod 8388608): B = 7314523858 (mod 9663676416), clock 30, endpoint 97747355 + 129140163 z. -/
def route1029 : Chain :=
  ⟨⟨7314523858, 9663676416⟩, 30, [], 30⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7314523858 9663676416 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 6349881 (mod 8388608): B = 7315062994 (mod 9663676416), clock 30, endpoint 293263679 + 387420489 z. -/
def route1030 : Chain :=
  ⟨⟨7315062994, 9663676416⟩, 30, [], 30⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7315062994 9663676416 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 6349990 (mod 8388608): B = 7315188562 (mod 9663676416), clock 30, endpoint 879806135 + 1162261467 z. -/
def route1031 : Chain :=
  ⟨⟨7315188562, 9663676416⟩, 30, [], 30⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7315188562 9663676416 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 6350446 (mod 8388608): B = 7315713874 (mod 9663676416), clock 30, endpoint 879869315 + 1162261467 z. -/
def route1032 : Chain :=
  ⟨⟨7315713874, 9663676416⟩, 30, [], 30⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7315713874 9663676416 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 6350646 (mod 8388608): B = 7315944274 (mod 9663676416), clock 30, endpoint 879897026 + 1162261467 z. -/
def route1033 : Chain :=
  ⟨⟨7315944274, 9663676416⟩, 30, [], 30⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7315944274 9663676416 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 6350722 (mod 8388608): B = 7316031826 (mod 9663676416), clock 30, endpoint 879907556 + 1162261467 z. -/
def route1034 : Chain :=
  ⟨⟨7316031826, 9663676416⟩, 30, [], 30⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7316031826 9663676416 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 6350750 (mod 8388608): B = 7316064082 (mod 9663676416), clock 30, endpoint 97767938 + 129140163 z. -/
def route1035 : Chain :=
  ⟨⟨7316064082, 9663676416⟩, 30, [], 30⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7316064082 9663676416 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 6350843 (mod 8388608): B = 7316171218 (mod 9663676416), clock 30, endpoint 879924323 + 1162261467 z. -/
def route1036 : Chain :=
  ⟨⟨7316171218, 9663676416⟩, 30, [], 30⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7316171218 9663676416 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 6351098 (mod 8388608): B = 7316464978 (mod 9663676416), clock 30, endpoint 293319884 + 387420489 z. -/
def route1037 : Chain :=
  ⟨⟨7316464978, 9663676416⟩, 30, [], 30⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7316464978 9663676416 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 6351136 (mod 8388608): B = 7316508754 (mod 9663676416), clock 30, endpoint 293321639 + 387420489 z. -/
def route1038 : Chain :=
  ⟨⟨7316508754, 9663676416⟩, 30, [], 30⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7316508754 9663676416 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 6351288 (mod 8388608): B = 7316683858 (mod 9663676416), clock 30, endpoint 293328659 + 387420489 z. -/
def route1039 : Chain :=
  ⟨⟨7316683858, 9663676416⟩, 30, [], 30⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7316683858 9663676416 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 6351543 (mod 8388608): B = 7316977618 (mod 9663676416), clock 30, endpoint 880021307 + 1162261467 z. -/
def route1040 : Chain :=
  ⟨⟨7316977618, 9663676416⟩, 30, [], 30⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7316977618 9663676416 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 6352113 (mod 8388608): B = 7317634258 (mod 9663676416), clock 30, endpoint 880100282 + 1162261467 z. -/
def route1041 : Chain :=
  ⟨⟨7317634258, 9663676416⟩, 30, [], 30⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7317634258 9663676416 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 6352222 (mod 8388608): B = 7317759826 (mod 9663676416), clock 30, endpoint 880115384 + 1162261467 z. -/
def route1042 : Chain :=
  ⟨⟨7317759826, 9663676416⟩, 30, [], 30⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7317759826 9663676416 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 6352238 (mod 8388608): B = 7317778258 (mod 9663676416), clock 30, endpoint 293372534 + 387420489 z. -/
def route1043 : Chain :=
  ⟨⟨7317778258, 9663676416⟩, 30, [], 30⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7317778258 9663676416 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 6352275 (mod 8388608): B = 7317820882 (mod 9663676416), clock 30, endpoint 293374244 + 387420489 z. -/
def route1044 : Chain :=
  ⟨⟨7317820882, 9663676416⟩, 30, [], 30⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7317820882 9663676416 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 6352554 (mod 8388608): B = 7318142290 (mod 9663676416), clock 30, endpoint 880161383 + 1162261467 z. -/
def route1045 : Chain :=
  ⟨⟨7318142290, 9663676416⟩, 30, [], 30⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7318142290 9663676416 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 6352838 (mod 8388608): B = 7318469458 (mod 9663676416), clock 30, endpoint 293400245 + 387420489 z. -/
def route1046 : Chain :=
  ⟨⟨7318469458, 9663676416⟩, 30, [], 30⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7318469458 9663676416 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 6353279 (mod 8388608): B = 7318977490 (mod 9663676416), clock 30, endpoint 97806872 + 129140163 z. -/
def route1047 : Chain :=
  ⟨⟨7318977490, 9663676416⟩, 30, [], 30⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7318977490 9663676416 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 6353367 (mod 8388608): B = 7319078866 (mod 9663676416), clock 30, endpoint 880274027 + 1162261467 z. -/
def route1048 : Chain :=
  ⟨⟨7319078866, 9663676416⟩, 30, [], 30⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7319078866 9663676416 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 6353751 (mod 8388608): B = 7319521234 (mod 9663676416), clock 30, endpoint 2640981692 + 3486784401 z. -/
def route1049 : Chain :=
  ⟨⟨7319521234, 9663676416⟩, 30, [], 30⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7319521234 9663676416 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 6353927 (mod 8388608): B = 7319723986 (mod 9663676416), clock 30, endpoint 880351616 + 1162261467 z. -/
def route1050 : Chain :=
  ⟨⟨7319723986, 9663676416⟩, 30, [], 30⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7319723986 9663676416 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 6354605 (mod 8388608): B = 7320505042 (mod 9663676416), clock 30, endpoint 880445558 + 1162261467 z. -/
def route1051 : Chain :=
  ⟨⟨7320505042, 9663676416⟩, 30, [], 30⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7320505042 9663676416 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 6354824 (mod 8388608): B = 7320757330 (mod 9663676416), clock 30, endpoint 880475897 + 1162261467 z. -/
def route1052 : Chain :=
  ⟨⟨7320757330, 9663676416⟩, 30, [], 30⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7320757330 9663676416 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 6354878 (mod 8388608): B = 7320819538 (mod 9663676416), clock 30, endpoint 97831487 + 129140163 z. -/
def route1053 : Chain :=
  ⟨⟨7320819538, 9663676416⟩, 30, [], 30⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7320819538 9663676416 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 6355128 (mod 8388608): B = 7321107538 (mod 9663676416), clock 30, endpoint 880518017 + 1162261467 z. -/
def route1054 : Chain :=
  ⟨⟨7321107538, 9663676416⟩, 30, [], 30⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7321107538 9663676416 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 6355150 (mod 8388608): B = 7321132882 (mod 9663676416), clock 30, endpoint 880521065 + 1162261467 z. -/
def route1055 : Chain :=
  ⟨⟨7321132882, 9663676416⟩, 30, [], 30⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7321132882 9663676416 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 6355400 (mod 8388608): B = 7321420882 (mod 9663676416), clock 30, endpoint 293518568 + 387420489 z. -/
def route1056 : Chain :=
  ⟨⟨7321420882, 9663676416⟩, 30, [], 30⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7321420882 9663676416 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 6355454 (mod 8388608): B = 7321483090 (mod 9663676416), clock 30, endpoint 880563185 + 1162261467 z. -/
def route1057 : Chain :=
  ⟨⟨7321483090, 9663676416⟩, 30, [], 30⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7321483090 9663676416 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 6355642 (mod 8388608): B = 7321699666 (mod 9663676416), clock 30, endpoint 2641767698 + 3486784401 z. -/
def route1058 : Chain :=
  ⟨⟨7321699666, 9663676416⟩, 30, [], 30⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7321699666 9663676416 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 6355864 (mod 8388608): B = 7321955410 (mod 9663676416), clock 30, endpoint 2641859975 + 3486784401 z. -/
def route1059 : Chain :=
  ⟨⟨7321955410, 9663676416⟩, 30, [], 30⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7321955410 9663676416 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 6355880 (mod 8388608): B = 7321973842 (mod 9663676416), clock 30, endpoint 97846913 + 129140163 z. -/
def route1060 : Chain :=
  ⟨⟨7321973842, 9663676416⟩, 30, [], 30⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7321973842 9663676416 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 6356415 (mod 8388608): B = 7322590162 (mod 9663676416), clock 30, endpoint 7926267008 + 10460353203 z. -/
def route1061 : Chain :=
  ⟨⟨7322590162, 9663676416⟩, 30, [], 30⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7322590162 9663676416 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 6356434 (mod 8388608): B = 7322612050 (mod 9663676416), clock 30, endpoint 2642096900 + 3486784401 z. -/
def route1062 : Chain :=
  ⟨⟨7322612050, 9663676416⟩, 30, [], 30⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7322612050 9663676416 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 6356549 (mod 8388608): B = 7322744530 (mod 9663676416), clock 30, endpoint 32619071 + 43046721 z. -/
def route1063 : Chain :=
  ⟨⟨7322744530, 9663676416⟩, 30, [], 30⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7322744530 9663676416 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 6356550 (mod 8388608): B = 7322745682 (mod 9663676416), clock 30, endpoint 97857227 + 129140163 z. -/
def route1064 : Chain :=
  ⟨⟨7322745682, 9663676416⟩, 30, [], 30⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7322745682 9663676416 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 6357125 (mod 8388608): B = 7323408082 (mod 9663676416), clock 30, endpoint 293598236 + 387420489 z. -/
def route1065 : Chain :=
  ⟨⟨7323408082, 9663676416⟩, 30, [], 30⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7323408082 9663676416 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 6357617 (mod 8388608): B = 7323974866 (mod 9663676416), clock 30, endpoint 2642588621 + 3486784401 z. -/
def route1066 : Chain :=
  ⟨⟨7323974866, 9663676416⟩, 30, [], 30⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7323974866 9663676416 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 6357842 (mod 8388608): B = 7324234066 (mod 9663676416), clock 30, endpoint 97877117 + 129140163 z. -/
def route1067 : Chain :=
  ⟨⟨7324234066, 9663676416⟩, 30, [], 30⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7324234066 9663676416 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 6358403 (mod 8388608): B = 7324880338 (mod 9663676416), clock 30, endpoint 880971776 + 1162261467 z. -/
def route1068 : Chain :=
  ⟨⟨7324880338, 9663676416⟩, 30, [], 30⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7324880338 9663676416 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 6358847 (mod 8388608): B = 7325391826 (mod 9663676416), clock 30, endpoint 881033294 + 1162261467 z. -/
def route1069 : Chain :=
  ⟨⟨7325391826, 9663676416⟩, 30, [], 30⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7325391826 9663676416 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 6358982 (mod 8388608): B = 7325547346 (mod 9663676416), clock 30, endpoint 97894667 + 129140163 z. -/
def route1070 : Chain :=
  ⟨⟨7325547346, 9663676416⟩, 30, [], 30⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7325547346 9663676416 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 6359375 (mod 8388608): B = 7326000082 (mod 9663676416), clock 30, endpoint 293702150 + 387420489 z. -/
def route1071 : Chain :=
  ⟨⟨7326000082, 9663676416⟩, 30, [], 30⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7326000082 9663676416 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 6359678 (mod 8388608): B = 7326349138 (mod 9663676416), clock 30, endpoint 293716145 + 387420489 z. -/
def route1072 : Chain :=
  ⟨⟨7326349138, 9663676416⟩, 30, [], 30⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7326349138 9663676416 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 6360006 (mod 8388608): B = 7326726994 (mod 9663676416), clock 30, endpoint 2643581630 + 3486784401 z. -/
def route1073 : Chain :=
  ⟨⟨7326726994, 9663676416⟩, 30, [], 30⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7326726994 9663676416 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 6360211 (mod 8388608): B = 7326963154 (mod 9663676416), clock 30, endpoint 293740760 + 387420489 z. -/
def route1074 : Chain :=
  ⟨⟨7326963154, 9663676416⟩, 30, [], 30⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7326963154 9663676416 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 6360419 (mod 8388608): B = 7327202770 (mod 9663676416), clock 30, endpoint 881251103 + 1162261467 z. -/
def route1075 : Chain :=
  ⟨⟨7327202770, 9663676416⟩, 30, [], 30⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7327202770 9663676416 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 6360504 (mod 8388608): B = 7327300690 (mod 9663676416), clock 30, endpoint 881262875 + 1162261467 z. -/
def route1076 : Chain :=
  ⟨⟨7327300690, 9663676416⟩, 30, [], 30⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7327300690 9663676416 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 6360933 (mod 8388608): B = 7327794898 (mod 9663676416), clock 30, endpoint 293774105 + 387420489 z. -/
def route1077 : Chain :=
  ⟨⟨7327794898, 9663676416⟩, 30, [], 30⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7327794898 9663676416 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 6361127 (mod 8388608): B = 7328018386 (mod 9663676416), clock 30, endpoint 881349194 + 1162261467 z. -/
def route1078 : Chain :=
  ⟨⟨7328018386, 9663676416⟩, 30, [], 30⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7328018386 9663676416 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 6361258 (mod 8388608): B = 7328169298 (mod 9663676416), clock 30, endpoint 2644102028 + 3486784401 z. -/
def route1079 : Chain :=
  ⟨⟨7328169298, 9663676416⟩, 30, [], 30⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7328169298 9663676416 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 6361526 (mod 8388608): B = 7328478034 (mod 9663676416), clock 30, endpoint 293801492 + 387420489 z. -/
def route1080 : Chain :=
  ⟨⟨7328478034, 9663676416⟩, 30, [], 30⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7328478034 9663676416 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 6361913 (mod 8388608): B = 7328923858 (mod 9663676416), clock 30, endpoint 293819366 + 387420489 z. -/
def route1081 : Chain :=
  ⟨⟨7328923858, 9663676416⟩, 30, [], 30⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7328923858 9663676416 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 6362115 (mod 8388608): B = 7329156562 (mod 9663676416), clock 30, endpoint 881486084 + 1162261467 z. -/
def route1082 : Chain :=
  ⟨⟨7329156562, 9663676416⟩, 30, [], 30⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7329156562 9663676416 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 6362457 (mod 8388608): B = 7329550546 (mod 9663676416), clock 30, endpoint 881533469 + 1162261467 z. -/
def route1083 : Chain :=
  ⟨⟨7329550546, 9663676416⟩, 30, [], 30⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7329550546 9663676416 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 6362597 (mod 8388608): B = 7329711826 (mod 9663676416), clock 30, endpoint 293850956 + 387420489 z. -/
def route1084 : Chain :=
  ⟨⟨7329711826, 9663676416⟩, 30, [], 30⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7329711826 9663676416 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 6362754 (mod 8388608): B = 7329892690 (mod 9663676416), clock 30, endpoint 7934171555 + 10460353203 z. -/
def route1085 : Chain :=
  ⟨⟨7329892690, 9663676416⟩, 30, [], 30⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7329892690 9663676416 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 6362965 (mod 8388608): B = 7330135762 (mod 9663676416), clock 30, endpoint 97955984 + 129140163 z. -/
def route1086 : Chain :=
  ⟨⟨7330135762, 9663676416⟩, 30, [], 30⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7330135762 9663676416 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 6364785 (mod 8388608): B = 7332232402 (mod 9663676416), clock 30, endpoint 881856017 + 1162261467 z. -/
def route1087 : Chain :=
  ⟨⟨7332232402, 9663676416⟩, 30, [], 30⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7332232402 9663676416 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 6364851 (mod 8388608): B = 7332308434 (mod 9663676416), clock 30, endpoint 881865164 + 1162261467 z. -/
def route1088 : Chain :=
  ⟨⟨7332308434, 9663676416⟩, 30, [], 30⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7332308434 9663676416 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 6364882 (mod 8388608): B = 7332344146 (mod 9663676416), clock 30, endpoint 881869457 + 1162261467 z. -/
def route1089 : Chain :=
  ⟨⟨7332344146, 9663676416⟩, 30, [], 30⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7332344146 9663676416 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 6365138 (mod 8388608): B = 7332639058 (mod 9663676416), clock 30, endpoint 881904926 + 1162261467 z. -/
def route1090 : Chain :=
  ⟨⟨7332639058, 9663676416⟩, 30, [], 30⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7332639058 9663676416 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 6365587 (mod 8388608): B = 7333156306 (mod 9663676416), clock 30, endpoint 97996349 + 129140163 z. -/
def route1091 : Chain :=
  ⟨⟨7333156306, 9663676416⟩, 30, [], 30⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7333156306 9663676416 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 6365646 (mod 8388608): B = 7333224274 (mod 9663676416), clock 30, endpoint 2645925932 + 3486784401 z. -/
def route1092 : Chain :=
  ⟨⟨7333224274, 9663676416⟩, 30, [], 30⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7333224274 9663676416 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 6365651 (mod 8388608): B = 7333230034 (mod 9663676416), clock 30, endpoint 2645928011 + 3486784401 z. -/
def route1093 : Chain :=
  ⟨⟨7333230034, 9663676416⟩, 30, [], 30⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7333230034 9663676416 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 6365653 (mod 8388608): B = 7333232338 (mod 9663676416), clock 30, endpoint 293992094 + 387420489 z. -/
def route1094 : Chain :=
  ⟨⟨7333232338, 9663676416⟩, 30, [], 30⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7333232338 9663676416 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 6365997 (mod 8388608): B = 7333628626 (mod 9663676416), clock 30, endpoint 32667554 + 43046721 z. -/
def route1095 : Chain :=
  ⟨⟨7333628626, 9663676416⟩, 30, [], 30⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7333628626 9663676416 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 6366414 (mod 8388608): B = 7334109010 (mod 9663676416), clock 30, endpoint 882081719 + 1162261467 z. -/
def route1096 : Chain :=
  ⟨⟨7334109010, 9663676416⟩, 30, [], 30⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7334109010 9663676416 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 6366890 (mod 8388608): B = 7334657362 (mod 9663676416), clock 30, endpoint 2646443009 + 3486784401 z. -/
def route1097 : Chain :=
  ⟨⟨7334657362, 9663676416⟩, 30, [], 30⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7334657362 9663676416 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 6367120 (mod 8388608): B = 7334922322 (mod 9663676416), clock 30, endpoint 294059846 + 387420489 z. -/
def route1098 : Chain :=
  ⟨⟨7334922322, 9663676416⟩, 30, [], 30⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7334922322 9663676416 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 6367352 (mod 8388608): B = 7335189586 (mod 9663676416), clock 30, endpoint 882211682 + 1162261467 z. -/
def route1099 : Chain :=
  ⟨⟨7335189586, 9663676416⟩, 30, [], 30⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7335189586 9663676416 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 6368515 (mod 8388608): B = 7336529362 (mod 9663676416), clock 30, endpoint 882372818 + 1162261467 z. -/
def route1100 : Chain :=
  ⟨⟨7336529362, 9663676416⟩, 30, [], 30⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7336529362 9663676416 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 6371026 (mod 8388608): B = 7339422034 (mod 9663676416), clock 30, endpoint 7944486500 + 10460353203 z. -/
def route1101 : Chain :=
  ⟨⟨7339422034, 9663676416⟩, 30, [], 30⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7339422034 9663676416 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 6371074 (mod 8388608): B = 7339477330 (mod 9663676416), clock 30, endpoint 882727373 + 1162261467 z. -/
def route1102 : Chain :=
  ⟨⟨7339477330, 9663676416⟩, 30, [], 30⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7339477330 9663676416 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 6371286 (mod 8388608): B = 7339721554 (mod 9663676416), clock 30, endpoint 882756746 + 1162261467 z. -/
def route1103 : Chain :=
  ⟨⟨7339721554, 9663676416⟩, 30, [], 30⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7339721554 9663676416 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 6371335 (mod 8388608): B = 7339778002 (mod 9663676416), clock 30, endpoint 7944871817 + 10460353203 z. -/
def route1104 : Chain :=
  ⟨⟨7339778002, 9663676416⟩, 30, [], 30⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7339778002 9663676416 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 6371512 (mod 8388608): B = 7339981906 (mod 9663676416), clock 30, endpoint 2648364176 + 3486784401 z. -/
def route1105 : Chain :=
  ⟨⟨7339981906, 9663676416⟩, 30, [], 30⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7339981906 9663676416 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 6372152 (mod 8388608): B = 7340719186 (mod 9663676416), clock 30, endpoint 2648630198 + 3486784401 z. -/
def route1106 : Chain :=
  ⟨⟨7340719186, 9663676416⟩, 30, [], 30⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7340719186 9663676416 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 6373179 (mod 8388608): B = 7341902290 (mod 9663676416), clock 30, endpoint 32704409 + 43046721 z. -/
def route1107 : Chain :=
  ⟨⟨7341902290, 9663676416⟩, 30, [], 30⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7341902290 9663676416 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 6373686 (mod 8388608): B = 7342486354 (mod 9663676416), clock 30, endpoint 294363092 + 387420489 z. -/
def route1108 : Chain :=
  ⟨⟨7342486354, 9663676416⟩, 30, [], 30⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7342486354 9663676416 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 6373892 (mod 8388608): B = 7342723666 (mod 9663676416), clock 30, endpoint 294372605 + 387420489 z. -/
def route1109 : Chain :=
  ⟨⟨7342723666, 9663676416⟩, 30, [], 30⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7342723666 9663676416 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 6375123 (mod 8388608): B = 7344141778 (mod 9663676416), clock 30, endpoint 294429458 + 387420489 z. -/
def route1110 : Chain :=
  ⟨⟨7344141778, 9663676416⟩, 30, [], 30⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7344141778 9663676416 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 6375125 (mod 8388608): B = 7344144082 (mod 9663676416), clock 30, endpoint 98143184 + 129140163 z. -/
def route1111 : Chain :=
  ⟨⟨7344144082, 9663676416⟩, 30, [], 30⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7344144082 9663676416 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 6375135 (mod 8388608): B = 7344155602 (mod 9663676416), clock 30, endpoint 883290035 + 1162261467 z. -/
def route1112 : Chain :=
  ⟨⟨7344155602, 9663676416⟩, 30, [], 30⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7344155602 9663676416 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 6375401 (mod 8388608): B = 7344462034 (mod 9663676416), clock 30, endpoint 883326890 + 1162261467 z. -/
def route1113 : Chain :=
  ⟨⟨7344462034, 9663676416⟩, 30, [], 30⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7344462034 9663676416 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 6376037 (mod 8388608): B = 7345194706 (mod 9663676416), clock 30, endpoint 98157224 + 129140163 z. -/
def route1114 : Chain :=
  ⟨⟨7345194706, 9663676416⟩, 30, [], 30⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7345194706 9663676416 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 6376499 (mod 8388608): B = 7345726930 (mod 9663676416), clock 30, endpoint 294493007 + 387420489 z. -/
def route1115 : Chain :=
  ⟨⟨7345726930, 9663676416⟩, 30, [], 30⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7345726930 9663676416 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 6376792 (mod 8388608): B = 7346064466 (mod 9663676416), clock 30, endpoint 883519616 + 1162261467 z. -/
def route1116 : Chain :=
  ⟨⟨7346064466, 9663676416⟩, 30, [], 30⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7346064466 9663676416 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 6377715 (mod 8388608): B = 7347127762 (mod 9663676416), clock 30, endpoint 294549167 + 387420489 z. -/
def route1117 : Chain :=
  ⟨⟨7347127762, 9663676416⟩, 30, [], 30⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7347127762 9663676416 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 6378531 (mod 8388608): B = 7348067794 (mod 9663676416), clock 30, endpoint 98195618 + 129140163 z. -/
def route1118 : Chain :=
  ⟨⟨7348067794, 9663676416⟩, 30, [], 30⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7348067794 9663676416 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 6378885 (mod 8388608): B = 7348475602 (mod 9663676416), clock 30, endpoint 294603203 + 387420489 z. -/
def route1119 : Chain :=
  ⟨⟨7348475602, 9663676416⟩, 30, [], 30⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7348475602 9663676416 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 6378943 (mod 8388608): B = 7348542418 (mod 9663676416), clock 30, endpoint 883817642 + 1162261467 z. -/
def route1120 : Chain :=
  ⟨⟨7348542418, 9663676416⟩, 30, [], 30⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7348542418 9663676416 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 6379087 (mod 8388608): B = 7348708306 (mod 9663676416), clock 30, endpoint 883837595 + 1162261467 z. -/
def route1121 : Chain :=
  ⟨⟨7348708306, 9663676416⟩, 30, [], 30⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7348708306 9663676416 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 6379563 (mod 8388608): B = 7349256658 (mod 9663676416), clock 30, endpoint 883903544 + 1162261467 z. -/
def route1122 : Chain :=
  ⟨⟨7349256658, 9663676416⟩, 30, [], 30⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7349256658 9663676416 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 6379643 (mod 8388608): B = 7349348818 (mod 9663676416), clock 30, endpoint 294638210 + 387420489 z. -/
def route1123 : Chain :=
  ⟨⟨7349348818, 9663676416⟩, 30, [], 30⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7349348818 9663676416 :=
  path (face J) hinv route1123 (by decide +kernel)

/-- n = 6380695 (mod 8388608): B = 7350560722 (mod 9663676416), clock 30, endpoint 2652181157 + 3486784401 z. -/
def route1124 : Chain :=
  ⟨⟨7350560722, 9663676416⟩, 30, [], 30⟩

theorem line1124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7350560722 9663676416 :=
  path (face J) hinv route1124 (by decide +kernel)

/-- n = 6380714 (mod 8388608): B = 7350582610 (mod 9663676416), clock 30, endpoint 884063018 + 1162261467 z. -/
def route1125 : Chain :=
  ⟨⟨7350582610, 9663676416⟩, 30, [], 30⟩

theorem line1125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7350582610 9663676416 :=
  path (face J) hinv route1125 (by decide +kernel)

/-- n = 6380816 (mod 8388608): B = 7350700114 (mod 9663676416), clock 30, endpoint 294692384 + 387420489 z. -/
def route1126 : Chain :=
  ⟨⟨7350700114, 9663676416⟩, 30, [], 30⟩

theorem line1126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7350700114 9663676416 :=
  path (face J) hinv route1126 (by decide +kernel)

/-- n = 6380913 (mod 8388608): B = 7350811858 (mod 9663676416), clock 30, endpoint 2652271769 + 3486784401 z. -/
def route1127 : Chain :=
  ⟨⟨7350811858, 9663676416⟩, 30, [], 30⟩

theorem line1127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7350811858 9663676416 :=
  path (face J) hinv route1127 (by decide +kernel)

/-- n = 6381031 (mod 8388608): B = 7350947794 (mod 9663676416), clock 30, endpoint 32744702 + 43046721 z. -/
def route1128 : Chain :=
  ⟨⟨7350947794, 9663676416⟩, 30, [], 30⟩

theorem line1128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7350947794 9663676416 :=
  path (face J) hinv route1128 (by decide +kernel)

/-- n = 6381355 (mod 8388608): B = 7351321042 (mod 9663676416), clock 30, endpoint 884151830 + 1162261467 z. -/
def route1129 : Chain :=
  ⟨⟨7351321042, 9663676416⟩, 30, [], 30⟩

theorem line1129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7351321042 9663676416 :=
  path (face J) hinv route1129 (by decide +kernel)

/-- n = 6381419 (mod 8388608): B = 7351394770 (mod 9663676416), clock 30, endpoint 98240078 + 129140163 z. -/
def route1130 : Chain :=
  ⟨⟨7351394770, 9663676416⟩, 30, [], 30⟩

theorem line1130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7351394770 9663676416 :=
  path (face J) hinv route1130 (by decide +kernel)

/-- n = 6381880 (mod 8388608): B = 7351925842 (mod 9663676416), clock 30, endpoint 294741524 + 387420489 z. -/
def route1131 : Chain :=
  ⟨⟨7351925842, 9663676416⟩, 30, [], 30⟩

theorem line1131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7351925842 9663676416 :=
  path (face J) hinv route1131 (by decide +kernel)

/-- n = 6381956 (mod 8388608): B = 7352013394 (mod 9663676416), clock 30, endpoint 294745034 + 387420489 z. -/
def route1132 : Chain :=
  ⟨⟨7352013394, 9663676416⟩, 30, [], 30⟩

theorem line1132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7352013394 9663676416 :=
  path (face J) hinv route1132 (by decide +kernel)

/-- n = 6382034 (mod 8388608): B = 7352103250 (mod 9663676416), clock 30, endpoint 884245907 + 1162261467 z. -/
def route1133 : Chain :=
  ⟨⟨7352103250, 9663676416⟩, 30, [], 30⟩

theorem line1133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7352103250 9663676416 :=
  path (face J) hinv route1133 (by decide +kernel)

/-- n = 6382914 (mod 8388608): B = 7353117010 (mod 9663676416), clock 30, endpoint 294789278 + 387420489 z. -/
def route1134 : Chain :=
  ⟨⟨7353117010, 9663676416⟩, 30, [], 30⟩

theorem line1134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7353117010 9663676416 :=
  path (face J) hinv route1134 (by decide +kernel)

/-- n = 6382952 (mod 8388608): B = 7353160786 (mod 9663676416), clock 30, endpoint 294791033 + 387420489 z. -/
def route1135 : Chain :=
  ⟨⟨7353160786, 9663676416⟩, 30, [], 30⟩

theorem line1135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7353160786 9663676416 :=
  path (face J) hinv route1135 (by decide +kernel)

/-- n = 6382962 (mod 8388608): B = 7353172306 (mod 9663676416), clock 30, endpoint 32754611 + 43046721 z. -/
def route1136 : Chain :=
  ⟨⟨7353172306, 9663676416⟩, 30, [], 30⟩

theorem line1136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7353172306 9663676416 :=
  path (face J) hinv route1136 (by decide +kernel)

/-- n = 6383134 (mod 8388608): B = 7353370450 (mod 9663676416), clock 30, endpoint 294799439 + 387420489 z. -/
def route1137 : Chain :=
  ⟨⟨7353370450, 9663676416⟩, 30, [], 30⟩

theorem line1137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7353370450 9663676416 :=
  path (face J) hinv route1137 (by decide +kernel)

/-- n = 6383202 (mod 8388608): B = 7353448786 (mod 9663676416), clock 30, endpoint 884407736 + 1162261467 z. -/
def route1138 : Chain :=
  ⟨⟨7353448786, 9663676416⟩, 30, [], 30⟩

theorem line1138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7353448786 9663676416 :=
  path (face J) hinv route1138 (by decide +kernel)

/-- n = 6383336 (mod 8388608): B = 7353603154 (mod 9663676416), clock 30, endpoint 884426303 + 1162261467 z. -/
def route1139 : Chain :=
  ⟨⟨7353603154, 9663676416⟩, 30, [], 30⟩

theorem line1139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7353603154 9663676416 :=
  path (face J) hinv route1139 (by decide +kernel)

/-- n = 6383471 (mod 8388608): B = 7353758674 (mod 9663676416), clock 30, endpoint 98271668 + 129140163 z. -/
def route1140 : Chain :=
  ⟨⟨7353758674, 9663676416⟩, 30, [], 30⟩

theorem line1140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7353758674 9663676416 :=
  path (face J) hinv route1140 (by decide +kernel)

/-- n = 6383473 (mod 8388608): B = 7353760978 (mod 9663676416), clock 30, endpoint 884445284 + 1162261467 z. -/
def route1141 : Chain :=
  ⟨⟨7353760978, 9663676416⟩, 30, [], 30⟩

theorem line1141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7353760978 9663676416 :=
  path (face J) hinv route1141 (by decide +kernel)

/-- n = 6383902 (mod 8388608): B = 7354255186 (mod 9663676416), clock 30, endpoint 294834908 + 387420489 z. -/
def route1142 : Chain :=
  ⟨⟨7354255186, 9663676416⟩, 30, [], 30⟩

theorem line1142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7354255186 9663676416 :=
  path (face J) hinv route1142 (by decide +kernel)

/-- n = 6383967 (mod 8388608): B = 7354330066 (mod 9663676416), clock 30, endpoint 884513729 + 1162261467 z. -/
def route1143 : Chain :=
  ⟨⟨7354330066, 9663676416⟩, 30, [], 30⟩

theorem line1143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7354330066 9663676416 :=
  path (face J) hinv route1143 (by decide +kernel)

/-- n = 6384223 (mod 8388608): B = 7354624978 (mod 9663676416), clock 30, endpoint 884549198 + 1162261467 z. -/
def route1144 : Chain :=
  ⟨⟨7354624978, 9663676416⟩, 30, [], 30⟩

theorem line1144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7354624978 9663676416 :=
  path (face J) hinv route1144 (by decide +kernel)

/-- n = 6384358 (mod 8388608): B = 7354780498 (mod 9663676416), clock 30, endpoint 294855968 + 387420489 z. -/
def route1145 : Chain :=
  ⟨⟨7354780498, 9663676416⟩, 30, [], 30⟩

theorem line1145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7354780498 9663676416 :=
  path (face J) hinv route1145 (by decide +kernel)

/-- n = 6384408 (mod 8388608): B = 7354838098 (mod 9663676416), clock 30, endpoint 884574830 + 1162261467 z. -/
def route1146 : Chain :=
  ⟨⟨7354838098, 9663676416⟩, 30, [], 30⟩

theorem line1146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7354838098 9663676416 :=
  path (face J) hinv route1146 (by decide +kernel)

/-- n = 6384438 (mod 8388608): B = 7354872658 (mod 9663676416), clock 30, endpoint 884578988 + 1162261467 z. -/
def route1147 : Chain :=
  ⟨⟨7354872658, 9663676416⟩, 30, [], 30⟩

theorem line1147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7354872658 9663676416 :=
  path (face J) hinv route1147 (by decide +kernel)

/-- n = 6384499 (mod 8388608): B = 7354942930 (mod 9663676416), clock 30, endpoint 884587439 + 1162261467 z. -/
def route1148 : Chain :=
  ⟨⟨7354942930, 9663676416⟩, 30, [], 30⟩

theorem line1148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7354942930 9663676416 :=
  path (face J) hinv route1148 (by decide +kernel)

/-- n = 6384807 (mod 8388608): B = 7355297746 (mod 9663676416), clock 30, endpoint 2653890338 + 3486784401 z. -/
def route1149 : Chain :=
  ⟨⟨7355297746, 9663676416⟩, 30, [], 30⟩

theorem line1149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7355297746 9663676416 :=
  path (face J) hinv route1149 (by decide +kernel)

/-- n = 6385107 (mod 8388608): B = 7355643346 (mod 9663676416), clock 30, endpoint 884671679 + 1162261467 z. -/
def route1150 : Chain :=
  ⟨⟨7355643346, 9663676416⟩, 30, [], 30⟩

theorem line1150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7355643346 9663676416 :=
  path (face J) hinv route1150 (by decide +kernel)

/-- n = 6386034 (mod 8388608): B = 7356711250 (mod 9663676416), clock 30, endpoint 884800118 + 1162261467 z. -/
def route1151 : Chain :=
  ⟨⟨7356711250, 9663676416⟩, 30, [], 30⟩

theorem line1151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7356711250 9663676416 :=
  path (face J) hinv route1151 (by decide +kernel)

/-- n = 6387096 (mod 8388608): B = 7357934674 (mod 9663676416), clock 30, endpoint 884947259 + 1162261467 z. -/
def route1152 : Chain :=
  ⟨⟨7357934674, 9663676416⟩, 30, [], 30⟩

theorem line1152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7357934674 9663676416 :=
  path (face J) hinv route1152 (by decide +kernel)

/-- n = 6387454 (mod 8388608): B = 7358347090 (mod 9663676416), clock 30, endpoint 98332985 + 129140163 z. -/
def route1153 : Chain :=
  ⟨⟨7358347090, 9663676416⟩, 30, [], 30⟩

theorem line1153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7358347090 9663676416 :=
  path (face J) hinv route1153 (by decide +kernel)

/-- n = 6388354 (mod 8388608): B = 7359383890 (mod 9663676416), clock 30, endpoint 2655364673 + 3486784401 z. -/
def route1154 : Chain :=
  ⟨⟨7359383890, 9663676416⟩, 30, [], 30⟩

theorem line1154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7359383890 9663676416 :=
  path (face J) hinv route1154 (by decide +kernel)

/-- n = 6388658 (mod 8388608): B = 7359734098 (mod 9663676416), clock 30, endpoint 2655491033 + 3486784401 z. -/
def route1155 : Chain :=
  ⟨⟨7359734098, 9663676416⟩, 30, [], 30⟩

theorem line1155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7359734098 9663676416 :=
  path (face J) hinv route1155 (by decide +kernel)

/-- n = 6389361 (mod 8388608): B = 7360543954 (mod 9663676416), clock 30, endpoint 885261080 + 1162261467 z. -/
def route1156 : Chain :=
  ⟨⟨7360543954, 9663676416⟩, 30, [], 30⟩

theorem line1156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7360543954 9663676416 :=
  path (face J) hinv route1156 (by decide +kernel)

/-- n = 6389387 (mod 8388608): B = 7360573906 (mod 9663676416), clock 30, endpoint 295088228 + 387420489 z. -/
def route1157 : Chain :=
  ⟨⟨7360573906, 9663676416⟩, 30, [], 30⟩

theorem line1157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7360573906 9663676416 :=
  path (face J) hinv route1157 (by decide +kernel)

/-- n = 6389390 (mod 8388608): B = 7360577362 (mod 9663676416), clock 30, endpoint 2655795296 + 3486784401 z. -/
def route1158 : Chain :=
  ⟨⟨7360577362, 9663676416⟩, 30, [], 30⟩

theorem line1158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7360577362 9663676416 :=
  path (face J) hinv route1158 (by decide +kernel)

/-- n = 6390545 (mod 8388608): B = 7361907922 (mod 9663676416), clock 30, endpoint 295141709 + 387420489 z. -/
def route1159 : Chain :=
  ⟨⟨7361907922, 9663676416⟩, 30, [], 30⟩

theorem line1159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7361907922 9663676416 :=
  path (face J) hinv route1159 (by decide +kernel)

/-- n = 6391342 (mod 8388608): B = 7362826066 (mod 9663676416), clock 30, endpoint 295178519 + 387420489 z. -/
def route1160 : Chain :=
  ⟨⟨7362826066, 9663676416⟩, 30, [], 30⟩

theorem line1160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7362826066 9663676416 :=
  path (face J) hinv route1160 (by decide +kernel)

/-- n = 6391525 (mod 8388608): B = 7363036882 (mod 9663676416), clock 30, endpoint 295186970 + 387420489 z. -/
def route1161 : Chain :=
  ⟨⟨7363036882, 9663676416⟩, 30, [], 30⟩

theorem line1161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7363036882 9663676416 :=
  path (face J) hinv route1161 (by decide +kernel)

/-- n = 6392358 (mod 8388608): B = 7363996498 (mod 9663676416), clock 30, endpoint 885676322 + 1162261467 z. -/
def route1162 : Chain :=
  ⟨⟨7363996498, 9663676416⟩, 30, [], 30⟩

theorem line1162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7363996498 9663676416 :=
  path (face J) hinv route1162 (by decide +kernel)

/-- n = 6392646 (mod 8388608): B = 7364328274 (mod 9663676416), clock 30, endpoint 885716228 + 1162261467 z. -/
def route1163 : Chain :=
  ⟨⟨7364328274, 9663676416⟩, 30, [], 30⟩

theorem line1163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7364328274 9663676416 :=
  path (face J) hinv route1163 (by decide +kernel)

/-- n = 6392791 (mod 8388608): B = 7364495314 (mod 9663676416), clock 30, endpoint 885736316 + 1162261467 z. -/
def route1164 : Chain :=
  ⟨⟨7364495314, 9663676416⟩, 30, [], 30⟩

theorem line1164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7364495314 9663676416 :=
  path (face J) hinv route1164 (by decide +kernel)

/-- n = 6392962 (mod 8388608): B = 7364692306 (mod 9663676416), clock 30, endpoint 295253336 + 387420489 z. -/
def route1165 : Chain :=
  ⟨⟨7364692306, 9663676416⟩, 30, [], 30⟩

theorem line1165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7364692306 9663676416 :=
  path (face J) hinv route1165 (by decide +kernel)

/-- n = 6393059 (mod 8388608): B = 7364804050 (mod 9663676416), clock 30, endpoint 295257818 + 387420489 z. -/
def route1166 : Chain :=
  ⟨⟨7364804050, 9663676416⟩, 30, [], 30⟩

theorem line1166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7364804050 9663676416 :=
  path (face J) hinv route1166 (by decide +kernel)

/-- n = 6393215 (mod 8388608): B = 7364983762 (mod 9663676416), clock 30, endpoint 32807225 + 43046721 z. -/
def route1167 : Chain :=
  ⟨⟨7364983762, 9663676416⟩, 30, [], 30⟩

theorem line1167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7364983762 9663676416 :=
  path (face J) hinv route1167 (by decide +kernel)

/-- n = 6393336 (mod 8388608): B = 7365123154 (mod 9663676416), clock 30, endpoint 885811826 + 1162261467 z. -/
def route1168 : Chain :=
  ⟨⟨7365123154, 9663676416⟩, 30, [], 30⟩

theorem line1168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7365123154 9663676416 :=
  path (face J) hinv route1168 (by decide +kernel)

/-- n = 6393342 (mod 8388608): B = 7365130066 (mod 9663676416), clock 30, endpoint 295270886 + 387420489 z. -/
def route1169 : Chain :=
  ⟨⟨7365130066, 9663676416⟩, 30, [], 30⟩

theorem line1169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7365130066 9663676416 :=
  path (face J) hinv route1169 (by decide +kernel)

/-- n = 6393603 (mod 8388608): B = 7365430738 (mod 9663676416), clock 30, endpoint 98427647 + 129140163 z. -/
def route1170 : Chain :=
  ⟨⟨7365430738, 9663676416⟩, 30, [], 30⟩

theorem line1170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7365430738 9663676416 :=
  path (face J) hinv route1170 (by decide +kernel)

/-- n = 6393665 (mod 8388608): B = 7365502162 (mod 9663676416), clock 30, endpoint 885857411 + 1162261467 z. -/
def route1171 : Chain :=
  ⟨⟨7365502162, 9663676416⟩, 30, [], 30⟩

theorem line1171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7365502162 9663676416 :=
  path (face J) hinv route1171 (by decide +kernel)

/-- n = 6395265 (mod 8388608): B = 7367345362 (mod 9663676416), clock 30, endpoint 295359698 + 387420489 z. -/
def route1172 : Chain :=
  ⟨⟨7367345362, 9663676416⟩, 30, [], 30⟩

theorem line1172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7367345362 9663676416 :=
  path (face J) hinv route1172 (by decide +kernel)

/-- n = 6395753 (mod 8388608): B = 7367907538 (mod 9663676416), clock 30, endpoint 886146707 + 1162261467 z. -/
def route1173 : Chain :=
  ⟨⟨7367907538, 9663676416⟩, 30, [], 30⟩

theorem line1173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7367907538 9663676416 :=
  path (face J) hinv route1173 (by decide +kernel)

/-- n = 6396111 (mod 8388608): B = 7368319954 (mod 9663676416), clock 30, endpoint 98466257 + 129140163 z. -/
def route1174 : Chain :=
  ⟨⟨7368319954, 9663676416⟩, 30, [], 30⟩

theorem line1174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7368319954 9663676416 :=
  path (face J) hinv route1174 (by decide +kernel)

/-- n = 6396133 (mod 8388608): B = 7368345298 (mod 9663676416), clock 30, endpoint 886199357 + 1162261467 z. -/
def route1175 : Chain :=
  ⟨⟨7368345298, 9663676416⟩, 30, [], 30⟩

theorem line1175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7368345298 9663676416 :=
  path (face J) hinv route1175 (by decide +kernel)

/-- n = 6396225 (mod 8388608): B = 7368451282 (mod 9663676416), clock 30, endpoint 98468012 + 129140163 z. -/
def route1176 : Chain :=
  ⟨⟨7368451282, 9663676416⟩, 30, [], 30⟩

theorem line1176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7368451282 9663676416 :=
  path (face J) hinv route1176 (by decide +kernel)

/-- n = 6396339 (mod 8388608): B = 7368582610 (mod 9663676416), clock 30, endpoint 98469767 + 129140163 z. -/
def route1177 : Chain :=
  ⟨⟨7368582610, 9663676416⟩, 30, [], 30⟩

theorem line1177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7368582610 9663676416 :=
  path (face J) hinv route1177 (by decide +kernel)

/-- n = 6396567 (mod 8388608): B = 7368845266 (mod 9663676416), clock 30, endpoint 98473277 + 129140163 z. -/
def route1178 : Chain :=
  ⟨⟨7368845266, 9663676416⟩, 30, [], 30⟩

theorem line1178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7368845266 9663676416 :=
  path (face J) hinv route1178 (by decide +kernel)

/-- n = 6396693 (mod 8388608): B = 7368990418 (mod 9663676416), clock 30, endpoint 295425650 + 387420489 z. -/
def route1179 : Chain :=
  ⟨⟨7368990418, 9663676416⟩, 30, [], 30⟩

theorem line1179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7368990418 9663676416 :=
  path (face J) hinv route1179 (by decide +kernel)

/-- n = 6396983 (mod 8388608): B = 7369324498 (mod 9663676416), clock 30, endpoint 2658951380 + 3486784401 z. -/
def route1180 : Chain :=
  ⟨⟨7369324498, 9663676416⟩, 30, [], 30⟩

theorem line1180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7369324498 9663676416 :=
  path (face J) hinv route1180 (by decide +kernel)

/-- n = 6397087 (mod 8388608): B = 7369444306 (mod 9663676416), clock 30, endpoint 2658994607 + 3486784401 z. -/
def route1181 : Chain :=
  ⟨⟨7369444306, 9663676416⟩, 30, [], 30⟩

theorem line1181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7369444306 9663676416 :=
  path (face J) hinv route1181 (by decide +kernel)

/-- n = 6397104 (mod 8388608): B = 7369463890 (mod 9663676416), clock 30, endpoint 295444631 + 387420489 z. -/
def route1182 : Chain :=
  ⟨⟨7369463890, 9663676416⟩, 30, [], 30⟩

theorem line1182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7369463890 9663676416 :=
  path (face J) hinv route1182 (by decide +kernel)

/-- n = 6397144 (mod 8388608): B = 7369509970 (mod 9663676416), clock 30, endpoint 886339433 + 1162261467 z. -/
def route1183 : Chain :=
  ⟨⟨7369509970, 9663676416⟩, 30, [], 30⟩

theorem line1183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7369509970 9663676416 :=
  path (face J) hinv route1183 (by decide +kernel)

/-- n = 6397334 (mod 8388608): B = 7369728850 (mod 9663676416), clock 30, endpoint 886365758 + 1162261467 z. -/
def route1184 : Chain :=
  ⟨⟨7369728850, 9663676416⟩, 30, [], 30⟩

theorem line1184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7369728850 9663676416 :=
  path (face J) hinv route1184 (by decide +kernel)

/-- n = 6397593 (mod 8388608): B = 7370027218 (mod 9663676416), clock 30, endpoint 98489072 + 129140163 z. -/
def route1185 : Chain :=
  ⟨⟨7370027218, 9663676416⟩, 30, [], 30⟩

theorem line1185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7370027218 9663676416 :=
  path (face J) hinv route1185 (by decide +kernel)

/-- n = 6397674 (mod 8388608): B = 7370120530 (mod 9663676416), clock 30, endpoint 295470956 + 387420489 z. -/
def route1186 : Chain :=
  ⟨⟨7370120530, 9663676416⟩, 30, [], 30⟩

theorem line1186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7370120530 9663676416 :=
  path (face J) hinv route1186 (by decide +kernel)

/-- n = 6397698 (mod 8388608): B = 7370148178 (mod 9663676416), clock 30, endpoint 886416191 + 1162261467 z. -/
def route1187 : Chain :=
  ⟨⟨7370148178, 9663676416⟩, 30, [], 30⟩

theorem line1187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7370148178 9663676416 :=
  path (face J) hinv route1187 (by decide +kernel)

/-- n = 6397719 (mod 8388608): B = 7370172370 (mod 9663676416), clock 30, endpoint 295473035 + 387420489 z. -/
def route1188 : Chain :=
  ⟨⟨7370172370, 9663676416⟩, 30, [], 30⟩

theorem line1188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7370172370 9663676416 :=
  path (face J) hinv route1188 (by decide +kernel)

/-- n = 6398184 (mod 8388608): B = 7370708050 (mod 9663676416), clock 30, endpoint 2659450583 + 3486784401 z. -/
def route1189 : Chain :=
  ⟨⟨7370708050, 9663676416⟩, 30, [], 30⟩

theorem line1189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7370708050 9663676416 :=
  path (face J) hinv route1189 (by decide +kernel)

/-- n = 6398246 (mod 8388608): B = 7370779474 (mod 9663676416), clock 30, endpoint 98499125 + 129140163 z. -/
def route1190 : Chain :=
  ⟨⟨7370779474, 9663676416⟩, 30, [], 30⟩

theorem line1190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7370779474 9663676416 :=
  path (face J) hinv route1190 (by decide +kernel)

/-- n = 6398343 (mod 8388608): B = 7370891218 (mod 9663676416), clock 30, endpoint 295501853 + 387420489 z. -/
def route1191 : Chain :=
  ⟨⟨7370891218, 9663676416⟩, 30, [], 30⟩

theorem line1191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7370891218 9663676416 :=
  path (face J) hinv route1191 (by decide +kernel)

/-- n = 6398744 (mod 8388608): B = 7371353170 (mod 9663676416), clock 30, endpoint 2659683350 + 3486784401 z. -/
def route1192 : Chain :=
  ⟨⟨7371353170, 9663676416⟩, 30, [], 30⟩

theorem line1192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7371353170 9663676416 :=
  path (face J) hinv route1192 (by decide +kernel)

/-- n = 6398784 (mod 8388608): B = 7371399250 (mod 9663676416), clock 30, endpoint 295522220 + 387420489 z. -/
def route1193 : Chain :=
  ⟨⟨7371399250, 9663676416⟩, 30, [], 30⟩

theorem line1193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7371399250 9663676416 :=
  path (face J) hinv route1193 (by decide +kernel)

/-- n = 6398961 (mod 8388608): B = 7371603154 (mod 9663676416), clock 30, endpoint 98510132 + 129140163 z. -/
def route1194 : Chain :=
  ⟨⟨7371603154, 9663676416⟩, 30, [], 30⟩

theorem line1194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7371603154 9663676416 :=
  path (face J) hinv route1194 (by decide +kernel)

/-- n = 6399303 (mod 8388608): B = 7371997138 (mod 9663676416), clock 30, endpoint 98515397 + 129140163 z. -/
def route1195 : Chain :=
  ⟨⟨7371997138, 9663676416⟩, 30, [], 30⟩

theorem line1195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7371997138 9663676416 :=
  path (face J) hinv route1195 (by decide +kernel)

/-- n = 6399728 (mod 8388608): B = 7372486738 (mod 9663676416), clock 30, endpoint 98521940 + 129140163 z. -/
def route1196 : Chain :=
  ⟨⟨7372486738, 9663676416⟩, 30, [], 30⟩

theorem line1196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7372486738 9663676416 :=
  path (face J) hinv route1196 (by decide +kernel)

/-- n = 6399746 (mod 8388608): B = 7372507474 (mod 9663676416), clock 30, endpoint 7980299516 + 10460353203 z. -/
def route1197 : Chain :=
  ⟨⟨7372507474, 9663676416⟩, 30, [], 30⟩

theorem line1197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7372507474 9663676416 :=
  path (face J) hinv route1197 (by decide +kernel)

/-- n = 6399848 (mod 8388608): B = 7372624978 (mod 9663676416), clock 30, endpoint 295571360 + 387420489 z. -/
def route1198 : Chain :=
  ⟨⟨7372624978, 9663676416⟩, 30, [], 30⟩

theorem line1198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7372624978 9663676416 :=
  path (face J) hinv route1198 (by decide +kernel)

/-- n = 6400308 (mod 8388608): B = 7373154898 (mod 9663676416), clock 30, endpoint 886777814 + 1162261467 z. -/
def route1199 : Chain :=
  ⟨⟨7373154898, 9663676416⟩, 30, [], 30⟩

theorem line1199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7373154898 9663676416 :=
  path (face J) hinv route1199 (by decide +kernel)

/-- n = 6400638 (mod 8388608): B = 7373535058 (mod 9663676416), clock 30, endpoint 295607846 + 387420489 z. -/
def route1200 : Chain :=
  ⟨⟨7373535058, 9663676416⟩, 30, [], 30⟩

theorem line1200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7373535058 9663676416 :=
  path (face J) hinv route1200 (by decide +kernel)

/-- n = 6401094 (mod 8388608): B = 7374060370 (mod 9663676416), clock 30, endpoint 295628906 + 387420489 z. -/
def route1201 : Chain :=
  ⟨⟨7374060370, 9663676416⟩, 30, [], 30⟩

theorem line1201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7374060370 9663676416 :=
  path (face J) hinv route1201 (by decide +kernel)

/-- n = 6401103 (mod 8388608): B = 7374070738 (mod 9663676416), clock 30, endpoint 98543108 + 129140163 z. -/
def route1202 : Chain :=
  ⟨⟨7374070738, 9663676416⟩, 30, [], 30⟩

theorem line1202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7374070738 9663676416 :=
  path (face J) hinv route1202 (by decide +kernel)

/-- n = 6401319 (mod 8388608): B = 7374319570 (mod 9663676416), clock 30, endpoint 886917890 + 1162261467 z. -/
def route1203 : Chain :=
  ⟨⟨7374319570, 9663676416⟩, 30, [], 30⟩

theorem line1203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7374319570 9663676416 :=
  path (face J) hinv route1203 (by decide +kernel)

/-- n = 6401651 (mod 8388608): B = 7374702034 (mod 9663676416), clock 30, endpoint 886963889 + 1162261467 z. -/
def route1204 : Chain :=
  ⟨⟨7374702034, 9663676416⟩, 30, [], 30⟩

theorem line1204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7374702034 9663676416 :=
  path (face J) hinv route1204 (by decide +kernel)

/-- n = 6402292 (mod 8388608): B = 7375440466 (mod 9663676416), clock 30, endpoint 887052701 + 1162261467 z. -/
def route1205 : Chain :=
  ⟨⟨7375440466, 9663676416⟩, 30, [], 30⟩

theorem line1205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7375440466 9663676416 :=
  path (face J) hinv route1205 (by decide +kernel)

/-- n = 6402434 (mod 8388608): B = 7375604050 (mod 9663676416), clock 30, endpoint 887072375 + 1162261467 z. -/
def route1206 : Chain :=
  ⟨⟨7375604050, 9663676416⟩, 30, [], 30⟩

theorem line1206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7375604050 9663676416 :=
  path (face J) hinv route1206 (by decide +kernel)

/-- n = 6402455 (mod 8388608): B = 7375628242 (mod 9663676416), clock 30, endpoint 295691762 + 387420489 z. -/
def route1207 : Chain :=
  ⟨⟨7375628242, 9663676416⟩, 30, [], 30⟩

theorem line1207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7375628242 9663676416 :=
  path (face J) hinv route1207 (by decide +kernel)

/-- n = 6402966 (mod 8388608): B = 7376216914 (mod 9663676416), clock 30, endpoint 887146085 + 1162261467 z. -/
def route1208 : Chain :=
  ⟨⟨7376216914, 9663676416⟩, 30, [], 30⟩

theorem line1208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7376216914 9663676416 :=
  path (face J) hinv route1208 (by decide +kernel)

/-- n = 6403078 (mod 8388608): B = 7376345938 (mod 9663676416), clock 30, endpoint 295720535 + 387420489 z. -/
def route1209 : Chain :=
  ⟨⟨7376345938, 9663676416⟩, 30, [], 30⟩

theorem line1209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7376345938 9663676416 :=
  path (face J) hinv route1209 (by decide +kernel)

/-- n = 6403118 (mod 8388608): B = 7376392018 (mod 9663676416), clock 30, endpoint 887167145 + 1162261467 z. -/
def route1210 : Chain :=
  ⟨⟨7376392018, 9663676416⟩, 30, [], 30⟩

theorem line1210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7376392018 9663676416 :=
  path (face J) hinv route1210 (by decide +kernel)

/-- n = 6403384 (mod 8388608): B = 7376698450 (mod 9663676416), clock 30, endpoint 887204000 + 1162261467 z. -/
def route1211 : Chain :=
  ⟨⟨7376698450, 9663676416⟩, 30, [], 30⟩

theorem line1211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7376698450 9663676416 :=
  path (face J) hinv route1211 (by decide +kernel)

/-- n = 6403480 (mod 8388608): B = 7376809042 (mod 9663676416), clock 30, endpoint 2661651902 + 3486784401 z. -/
def route1212 : Chain :=
  ⟨⟨7376809042, 9663676416⟩, 30, [], 30⟩

theorem line1212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7376809042 9663676416 :=
  path (face J) hinv route1212 (by decide +kernel)

/-- n = 6403718 (mod 8388608): B = 7377083218 (mod 9663676416), clock 30, endpoint 98583365 + 129140163 z. -/
def route1213 : Chain :=
  ⟨⟨7377083218, 9663676416⟩, 30, [], 30⟩

theorem line1213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7377083218 9663676416 :=
  path (face J) hinv route1213 (by decide +kernel)

/-- n = 6404502 (mod 8388608): B = 7377986386 (mod 9663676416), clock 30, endpoint 98595434 + 129140163 z. -/
def route1214 : Chain :=
  ⟨⟨7377986386, 9663676416⟩, 30, [], 30⟩

theorem line1214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7377986386 9663676416 :=
  path (face J) hinv route1214 (by decide +kernel)

/-- n = 6404626 (mod 8388608): B = 7378129234 (mod 9663676416), clock 30, endpoint 2662128245 + 3486784401 z. -/
def route1215 : Chain :=
  ⟨⟨7378129234, 9663676416⟩, 30, [], 30⟩

theorem line1215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7378129234 9663676416 :=
  path (face J) hinv route1215 (by decide +kernel)

/-- n = 6404880 (mod 8388608): B = 7378421842 (mod 9663676416), clock 30, endpoint 2662233824 + 3486784401 z. -/
def route1216 : Chain :=
  ⟨⟨7378421842, 9663676416⟩, 30, [], 30⟩

theorem line1216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7378421842 9663676416 :=
  path (face J) hinv route1216 (by decide +kernel)

/-- n = 6405062 (mod 8388608): B = 7378631506 (mod 9663676416), clock 30, endpoint 295812164 + 387420489 z. -/
def route1217 : Chain :=
  ⟨⟨7378631506, 9663676416⟩, 30, [], 30⟩

theorem line1217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7378631506 9663676416 :=
  path (face J) hinv route1217 (by decide +kernel)

/-- n = 6405160 (mod 8388608): B = 7378744402 (mod 9663676416), clock 30, endpoint 887450069 + 1162261467 z. -/
def route1218 : Chain :=
  ⟨⟨7378744402, 9663676416⟩, 30, [], 30⟩

theorem line1218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7378744402 9663676416 :=
  path (face J) hinv route1218 (by decide +kernel)

/-- n = 6405989 (mod 8388608): B = 7379699410 (mod 9663676416), clock 30, endpoint 295854977 + 387420489 z. -/
def route1219 : Chain :=
  ⟨⟨7379699410, 9663676416⟩, 30, [], 30⟩

theorem line1219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7379699410 9663676416 :=
  path (face J) hinv route1219 (by decide +kernel)

/-- n = 6406187 (mod 8388608): B = 7379927506 (mod 9663676416), clock 30, endpoint 295864121 + 387420489 z. -/
def route1220 : Chain :=
  ⟨⟨7379927506, 9663676416⟩, 30, [], 30⟩

theorem line1220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7379927506 9663676416 :=
  path (face J) hinv route1220 (by decide +kernel)

/-- n = 6406295 (mod 8388608): B = 7380051922 (mod 9663676416), clock 30, endpoint 887607326 + 1162261467 z. -/
def route1221 : Chain :=
  ⟨⟨7380051922, 9663676416⟩, 30, [], 30⟩

theorem line1221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7380051922 9663676416 :=
  path (face J) hinv route1221 (by decide +kernel)

/-- n = 6407027 (mod 8388608): B = 7380895186 (mod 9663676416), clock 30, endpoint 887708747 + 1162261467 z. -/
def route1222 : Chain :=
  ⟨⟨7380895186, 9663676416⟩, 30, [], 30⟩

theorem line1222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7380895186 9663676416 :=
  path (face J) hinv route1222 (by decide +kernel)

/-- n = 6407110 (mod 8388608): B = 7380990802 (mod 9663676416), clock 30, endpoint 887720249 + 1162261467 z. -/
def route1223 : Chain :=
  ⟨⟨7380990802, 9663676416⟩, 30, [], 30⟩

theorem line1223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7380990802 9663676416 :=
  path (face J) hinv route1223 (by decide +kernel)

/-- n = 6408457 (mod 8388608): B = 7382542546 (mod 9663676416), clock 30, endpoint 295968959 + 387420489 z. -/
def route1224 : Chain :=
  ⟨⟨7382542546, 9663676416⟩, 30, [], 30⟩

theorem line1224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7382542546 9663676416 :=
  path (face J) hinv route1224 (by decide +kernel)

/-- n = 6408505 (mod 8388608): B = 7382597842 (mod 9663676416), clock 30, endpoint 295971176 + 387420489 z. -/
def route1225 : Chain :=
  ⟨⟨7382597842, 9663676416⟩, 30, [], 30⟩

theorem line1225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7382597842 9663676416 :=
  path (face J) hinv route1225 (by decide +kernel)

/-- n = 6408695 (mod 8388608): B = 7382816722 (mod 9663676416), clock 30, endpoint 295979951 + 387420489 z. -/
def route1226 : Chain :=
  ⟨⟨7382816722, 9663676416⟩, 30, [], 30⟩

theorem line1226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7382816722 9663676416 :=
  path (face J) hinv route1226 (by decide +kernel)

/-- n = 6408798 (mod 8388608): B = 7382935378 (mod 9663676416), clock 30, endpoint 887954123 + 1162261467 z. -/
def route1227 : Chain :=
  ⟨⟨7382935378, 9663676416⟩, 30, [], 30⟩

theorem line1227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7382935378 9663676416 :=
  path (face J) hinv route1227 (by decide +kernel)

/-- n = 6408907 (mod 8388608): B = 7383060946 (mod 9663676416), clock 30, endpoint 887969225 + 1162261467 z. -/
def route1228 : Chain :=
  ⟨⟨7383060946, 9663676416⟩, 30, [], 30⟩

theorem line1228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7383060946 9663676416 :=
  path (face J) hinv route1228 (by decide +kernel)

/-- n = 6409189 (mod 8388608): B = 7383385810 (mod 9663676416), clock 30, endpoint 296002766 + 387420489 z. -/
def route1229 : Chain :=
  ⟨⟨7383385810, 9663676416⟩, 30, [], 30⟩

theorem line1229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7383385810 9663676416 :=
  path (face J) hinv route1229 (by decide +kernel)

/-- n = 6410081 (mod 8388608): B = 7384413394 (mod 9663676416), clock 30, endpoint 98681321 + 129140163 z. -/
def route1230 : Chain :=
  ⟨⟨7384413394, 9663676416⟩, 30, [], 30⟩

theorem line1230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7384413394 9663676416 :=
  path (face J) hinv route1230 (by decide +kernel)

/-- n = 6410200 (mod 8388608): B = 7384550482 (mod 9663676416), clock 30, endpoint 296049458 + 387420489 z. -/
def route1231 : Chain :=
  ⟨⟨7384550482, 9663676416⟩, 30, [], 30⟩

theorem line1231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7384550482 9663676416 :=
  path (face J) hinv route1231 (by decide +kernel)

/-- n = 6410765 (mod 8388608): B = 7385201362 (mod 9663676416), clock 30, endpoint 98691851 + 129140163 z. -/
def route1232 : Chain :=
  ⟨⟨7385201362, 9663676416⟩, 30, [], 30⟩

theorem line1232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7385201362 9663676416 :=
  path (face J) hinv route1232 (by decide +kernel)

/-- n = 6410879 (mod 8388608): B = 7385332690 (mod 9663676416), clock 30, endpoint 98693606 + 129140163 z. -/
def route1233 : Chain :=
  ⟨⟨7385332690, 9663676416⟩, 30, [], 30⟩

theorem line1233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7385332690 9663676416 :=
  path (face J) hinv route1233 (by decide +kernel)

/-- n = 6410901 (mod 8388608): B = 7385358034 (mod 9663676416), clock 30, endpoint 98693945 + 129140163 z. -/
def route1234 : Chain :=
  ⟨⟨7385358034, 9663676416⟩, 30, [], 30⟩

theorem line1234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7385358034 9663676416 :=
  path (face J) hinv route1234 (by decide +kernel)

/-- n = 6411135 (mod 8388608): B = 7385627602 (mod 9663676416), clock 30, endpoint 98697548 + 129140163 z. -/
def route1235 : Chain :=
  ⟨⟨7385627602, 9663676416⟩, 30, [], 30⟩

theorem line1235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7385627602 9663676416 :=
  path (face J) hinv route1235 (by decide +kernel)

/-- n = 6411379 (mod 8388608): B = 7385908690 (mod 9663676416), clock 30, endpoint 888311726 + 1162261467 z. -/
def route1236 : Chain :=
  ⟨⟨7385908690, 9663676416⟩, 30, [], 30⟩

theorem line1236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7385908690 9663676416 :=
  path (face J) hinv route1236 (by decide +kernel)

/-- n = 6412005 (mod 8388608): B = 7386629842 (mod 9663676416), clock 30, endpoint 888398462 + 1162261467 z. -/
def route1237 : Chain :=
  ⟨⟨7386629842, 9663676416⟩, 30, [], 30⟩

theorem line1237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7386629842 9663676416 :=
  path (face J) hinv route1237 (by decide +kernel)

/-- n = 6412777 (mod 8388608): B = 7387519186 (mod 9663676416), clock 30, endpoint 2665516268 + 3486784401 z. -/
def route1238 : Chain :=
  ⟨⟨7387519186, 9663676416⟩, 30, [], 30⟩

theorem line1238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7387519186 9663676416 :=
  path (face J) hinv route1238 (by decide +kernel)

/-- n = 6412967 (mod 8388608): B = 7387738066 (mod 9663676416), clock 30, endpoint 2665595243 + 3486784401 z. -/
def route1239 : Chain :=
  ⟨⟨7387738066, 9663676416⟩, 30, [], 30⟩

theorem line1239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7387738066 9663676416 :=
  path (face J) hinv route1239 (by decide +kernel)

/-- n = 6413031 (mod 8388608): B = 7387811794 (mod 9663676416), clock 30, endpoint 888540617 + 1162261467 z. -/
def route1240 : Chain :=
  ⟨⟨7387811794, 9663676416⟩, 30, [], 30⟩

theorem line1240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7387811794 9663676416 :=
  path (face J) hinv route1240 (by decide +kernel)

/-- n = 6413204 (mod 8388608): B = 7388011090 (mod 9663676416), clock 30, endpoint 888564584 + 1162261467 z. -/
def route1241 : Chain :=
  ⟨⟨7388011090, 9663676416⟩, 30, [], 30⟩

theorem line1241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7388011090 9663676416 :=
  path (face J) hinv route1241 (by decide +kernel)

/-- n = 6413349 (mod 8388608): B = 7388178130 (mod 9663676416), clock 30, endpoint 98731631 + 129140163 z. -/
def route1242 : Chain :=
  ⟨⟨7388178130, 9663676416⟩, 30, [], 30⟩

theorem line1242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7388178130 9663676416 :=
  path (face J) hinv route1242 (by decide +kernel)

/-- n = 6413361 (mod 8388608): B = 7388191954 (mod 9663676416), clock 30, endpoint 888586337 + 1162261467 z. -/
def route1243 : Chain :=
  ⟨⟨7388191954, 9663676416⟩, 30, [], 30⟩

theorem line1243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7388191954 9663676416 :=
  path (face J) hinv route1243 (by decide +kernel)

/-- n = 6413544 (mod 8388608): B = 7388402770 (mod 9663676416), clock 30, endpoint 296203898 + 387420489 z. -/
def route1244 : Chain :=
  ⟨⟨7388402770, 9663676416⟩, 30, [], 30⟩

theorem line1244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7388402770 9663676416 :=
  path (face J) hinv route1244 (by decide +kernel)

/-- n = 6413551 (mod 8388608): B = 7388410834 (mod 9663676416), clock 30, endpoint 296204222 + 387420489 z. -/
def route1245 : Chain :=
  ⟨⟨7388410834, 9663676416⟩, 30, [], 30⟩

theorem line1245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7388410834 9663676416 :=
  path (face J) hinv route1245 (by decide +kernel)

/-- n = 6413779 (mod 8388608): B = 7388673490 (mod 9663676416), clock 30, endpoint 296214752 + 387420489 z. -/
def route1246 : Chain :=
  ⟨⟨7388673490, 9663676416⟩, 30, [], 30⟩

theorem line1246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7388673490 9663676416 :=
  path (face J) hinv route1246 (by decide +kernel)

/-- n = 6413786 (mod 8388608): B = 7388681554 (mod 9663676416), clock 30, endpoint 7997806991 + 10460353203 z. -/
def route1247 : Chain :=
  ⟨⟨7388681554, 9663676416⟩, 30, [], 30⟩

theorem line1247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7388681554 9663676416 :=
  path (face J) hinv route1247 (by decide +kernel)

/-- n = 6413957 (mod 8388608): B = 7388878546 (mod 9663676416), clock 30, endpoint 98740991 + 129140163 z. -/
def route1248 : Chain :=
  ⟨⟨7388878546, 9663676416⟩, 30, [], 30⟩

theorem line1248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7388878546 9663676416 :=
  path (face J) hinv route1248 (by decide +kernel)

/-- n = 6414024 (mod 8388608): B = 7388955730 (mod 9663676416), clock 30, endpoint 888678197 + 1162261467 z. -/
def route1249 : Chain :=
  ⟨⟨7388955730, 9663676416⟩, 30, [], 30⟩

theorem line1249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7388955730 9663676416 :=
  path (face J) hinv route1249 (by decide +kernel)

/-- n = 6414088 (mod 8388608): B = 7389029458 (mod 9663676416), clock 30, endpoint 888687065 + 1162261467 z. -/
def route1250 : Chain :=
  ⟨⟨7389029458, 9663676416⟩, 30, [], 30⟩

theorem line1250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7389029458 9663676416 :=
  path (face J) hinv route1250 (by decide +kernel)

/-- n = 6414190 (mod 8388608): B = 7389146962 (mod 9663676416), clock 30, endpoint 296233733 + 387420489 z. -/
def route1251 : Chain :=
  ⟨⟨7389146962, 9663676416⟩, 30, [], 30⟩

theorem line1251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7389146962 9663676416 :=
  path (face J) hinv route1251 (by decide +kernel)

/-- n = 6414502 (mod 8388608): B = 7389506386 (mod 9663676416), clock 30, endpoint 296248142 + 387420489 z. -/
def route1252 : Chain :=
  ⟨⟨7389506386, 9663676416⟩, 30, [], 30⟩

theorem line1252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7389506386 9663676416 :=
  path (face J) hinv route1252 (by decide +kernel)

/-- n = 6415102 (mod 8388608): B = 7390197586 (mod 9663676416), clock 30, endpoint 296275853 + 387420489 z. -/
def route1253 : Chain :=
  ⟨⟨7390197586, 9663676416⟩, 30, [], 30⟩

theorem line1253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7390197586 9663676416 :=
  path (face J) hinv route1253 (by decide +kernel)

/-- n = 6415218 (mod 8388608): B = 7390331218 (mod 9663676416), clock 30, endpoint 98760404 + 129140163 z. -/
def route1254 : Chain :=
  ⟨⟨7390331218, 9663676416⟩, 30, [], 30⟩

theorem line1254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7390331218 9663676416 :=
  path (face J) hinv route1254 (by decide +kernel)

/-- n = 6415249 (mod 8388608): B = 7390366930 (mod 9663676416), clock 30, endpoint 98760881 + 129140163 z. -/
def route1255 : Chain :=
  ⟨⟨7390366930, 9663676416⟩, 30, [], 30⟩

theorem line1255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7390366930 9663676416 :=
  path (face J) hinv route1255 (by decide +kernel)

/-- n = 6415526 (mod 8388608): B = 7390686034 (mod 9663676416), clock 30, endpoint 2666658908 + 3486784401 z. -/
def route1256 : Chain :=
  ⟨⟨7390686034, 9663676416⟩, 30, [], 30⟩

theorem line1256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7390686034 9663676416 :=
  path (face J) hinv route1256 (by decide +kernel)

/-- n = 6415680 (mod 8388608): B = 7390863442 (mod 9663676416), clock 30, endpoint 296302547 + 387420489 z. -/
def route1257 : Chain :=
  ⟨⟨7390863442, 9663676416⟩, 30, [], 30⟩

theorem line1257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7390863442 9663676416 :=
  path (face J) hinv route1257 (by decide +kernel)

/-- n = 6416881 (mod 8388608): B = 7392246994 (mod 9663676416), clock 30, endpoint 296358014 + 387420489 z. -/
def route1258 : Chain :=
  ⟨⟨7392246994, 9663676416⟩, 30, [], 30⟩

theorem line1258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7392246994 9663676416 :=
  path (face J) hinv route1258 (by decide +kernel)

/-- n = 6416934 (mod 8388608): B = 7392308050 (mod 9663676416), clock 30, endpoint 296360462 + 387420489 z. -/
def route1259 : Chain :=
  ⟨⟨7392308050, 9663676416⟩, 30, [], 30⟩

theorem line1259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7392308050 9663676416 :=
  path (face J) hinv route1259 (by decide +kernel)

/-- n = 6417079 (mod 8388608): B = 7392475090 (mod 9663676416), clock 30, endpoint 2667304424 + 3486784401 z. -/
def route1260 : Chain :=
  ⟨⟨7392475090, 9663676416⟩, 30, [], 30⟩

theorem line1260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7392475090 9663676416 :=
  path (face J) hinv route1260 (by decide +kernel)

/-- n = 6417375 (mod 8388608): B = 7392816082 (mod 9663676416), clock 30, endpoint 296380829 + 387420489 z. -/
def route1261 : Chain :=
  ⟨⟨7392816082, 9663676416⟩, 30, [], 30⟩

theorem line1261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7392816082 9663676416 :=
  path (face J) hinv route1261 (by decide +kernel)

/-- n = 6418327 (mod 8388608): B = 7393912786 (mod 9663676416), clock 30, endpoint 98808266 + 129140163 z. -/
def route1262 : Chain :=
  ⟨⟨7393912786, 9663676416⟩, 30, [], 30⟩

theorem line1262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7393912786 9663676416 :=
  path (face J) hinv route1262 (by decide +kernel)

/-- n = 6418405 (mod 8388608): B = 7394002642 (mod 9663676416), clock 30, endpoint 889285196 + 1162261467 z. -/
def route1263 : Chain :=
  ⟨⟨7394002642, 9663676416⟩, 30, [], 30⟩

theorem line1263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7394002642 9663676416 :=
  path (face J) hinv route1263 (by decide +kernel)

/-- n = 6418548 (mod 8388608): B = 7394167378 (mod 9663676416), clock 30, endpoint 98811668 + 129140163 z. -/
def route1264 : Chain :=
  ⟨⟨7394167378, 9663676416⟩, 30, [], 30⟩

theorem line1264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7394167378 9663676416 :=
  path (face J) hinv route1264 (by decide +kernel)

/-- n = 6418798 (mod 8388608): B = 7394455378 (mod 9663676416), clock 30, endpoint 889339646 + 1162261467 z. -/
def route1265 : Chain :=
  ⟨⟨7394455378, 9663676416⟩, 30, [], 30⟩

theorem line1265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7394455378 9663676416 :=
  path (face J) hinv route1265 (by decide +kernel)

/-- n = 6419102 (mod 8388608): B = 7394805586 (mod 9663676416), clock 30, endpoint 889381766 + 1162261467 z. -/
def route1266 : Chain :=
  ⟨⟨7394805586, 9663676416⟩, 30, [], 30⟩

theorem line1266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7394805586 9663676416 :=
  path (face J) hinv route1266 (by decide +kernel)

/-- n = 6419254 (mod 8388608): B = 7394980690 (mod 9663676416), clock 30, endpoint 889402826 + 1162261467 z. -/
def route1267 : Chain :=
  ⟨⟨7394980690, 9663676416⟩, 30, [], 30⟩

theorem line1267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7394980690 9663676416 :=
  path (face J) hinv route1267 (by decide +kernel)

/-- n = 6419287 (mod 8388608): B = 7395018706 (mod 9663676416), clock 30, endpoint 8004666584 + 10460353203 z. -/
def route1268 : Chain :=
  ⟨⟨7395018706, 9663676416⟩, 30, [], 30⟩

theorem line1268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7395018706 9663676416 :=
  path (face J) hinv route1268 (by decide +kernel)

/-- n = 6419502 (mod 8388608): B = 7395266386 (mod 9663676416), clock 30, endpoint 2668311560 + 3486784401 z. -/
def route1269 : Chain :=
  ⟨⟨7395266386, 9663676416⟩, 30, [], 30⟩

theorem line1269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7395266386 9663676416 :=
  path (face J) hinv route1269 (by decide +kernel)

/-- n = 6420042 (mod 8388608): B = 7395888466 (mod 9663676416), clock 30, endpoint 889512005 + 1162261467 z. -/
def route1270 : Chain :=
  ⟨⟨7395888466, 9663676416⟩, 30, [], 30⟩

theorem line1270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7395888466 9663676416 :=
  path (face J) hinv route1270 (by decide +kernel)

/-- n = 6420360 (mod 8388608): B = 7396254802 (mod 9663676416), clock 30, endpoint 2668668194 + 3486784401 z. -/
def route1271 : Chain :=
  ⟨⟨7396254802, 9663676416⟩, 30, [], 30⟩

theorem line1271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7396254802 9663676416 :=
  path (face J) hinv route1271 (by decide +kernel)

/-- n = 6420486 (mod 8388608): B = 7396399954 (mod 9663676416), clock 30, endpoint 98841503 + 129140163 z. -/
def route1272 : Chain :=
  ⟨⟨7396399954, 9663676416⟩, 30, [], 30⟩

theorem line1272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7396399954 9663676416 :=
  path (face J) hinv route1272 (by decide +kernel)

/-- n = 6421289 (mod 8388608): B = 7397325010 (mod 9663676416), clock 30, endpoint 296561594 + 387420489 z. -/
def route1273 : Chain :=
  ⟨⟨7397325010, 9663676416⟩, 30, [], 30⟩

theorem line1273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7397325010 9663676416 :=
  path (face J) hinv route1273 (by decide +kernel)

/-- n = 6421631 (mod 8388608): B = 7397718994 (mod 9663676416), clock 30, endpoint 296577389 + 387420489 z. -/
def route1274 : Chain :=
  ⟨⟨7397718994, 9663676416⟩, 30, [], 30⟩

theorem line1274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7397718994 9663676416 :=
  path (face J) hinv route1274 (by decide +kernel)

/-- n = 6421645 (mod 8388608): B = 7397735122 (mod 9663676416), clock 30, endpoint 296578037 + 387420489 z. -/
def route1275 : Chain :=
  ⟨⟨7397735122, 9663676416⟩, 30, [], 30⟩

theorem line1275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7397735122 9663676416 :=
  path (face J) hinv route1275 (by decide +kernel)

/-- n = 6421747 (mod 8388608): B = 7397852626 (mod 9663676416), clock 30, endpoint 889748237 + 1162261467 z. -/
def route1276 : Chain :=
  ⟨⟨7397852626, 9663676416⟩, 30, [], 30⟩

theorem line1276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7397852626 9663676416 :=
  path (face J) hinv route1276 (by decide +kernel)

/-- n = 6422174 (mod 8388608): B = 7398344530 (mod 9663676416), clock 30, endpoint 2669422196 + 3486784401 z. -/
def route1277 : Chain :=
  ⟨⟨7398344530, 9663676416⟩, 30, [], 30⟩

theorem line1277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7398344530 9663676416 :=
  path (face J) hinv route1277 (by decide +kernel)

/-- n = 6422286 (mod 8388608): B = 7398473554 (mod 9663676416), clock 30, endpoint 98869214 + 129140163 z. -/
def route1278 : Chain :=
  ⟨⟨7398473554, 9663676416⟩, 30, [], 30⟩

theorem line1278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7398473554 9663676416 :=
  path (face J) hinv route1278 (by decide +kernel)

/-- n = 6422447 (mod 8388608): B = 7398659026 (mod 9663676416), clock 30, endpoint 10985744 + 14348907 z. -/
def route1279 : Chain :=
  ⟨⟨7398659026, 9663676416⟩, 30, [], 30⟩

theorem line1279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7398659026 9663676416 :=
  path (face J) hinv route1279 (by decide +kernel)

/-- n = 6423186 (mod 8388608): B = 7399510354 (mod 9663676416), clock 30, endpoint 889947614 + 1162261467 z. -/
def route1280 : Chain :=
  ⟨⟨7399510354, 9663676416⟩, 30, [], 30⟩

theorem line1280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7399510354 9663676416 :=
  path (face J) hinv route1280 (by decide +kernel)

/-- n = 6423224 (mod 8388608): B = 7399554130 (mod 9663676416), clock 30, endpoint 889952879 + 1162261467 z. -/
def route1281 : Chain :=
  ⟨⟨7399554130, 9663676416⟩, 30, [], 30⟩

theorem line1281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7399554130 9663676416 :=
  path (face J) hinv route1281 (by decide +kernel)

/-- n = 6423334 (mod 8388608): B = 7399680850 (mod 9663676416), clock 30, endpoint 2669904362 + 3486784401 z. -/
def route1282 : Chain :=
  ⟨⟨7399680850, 9663676416⟩, 30, [], 30⟩

theorem line1282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7399680850 9663676416 :=
  path (face J) hinv route1282 (by decide +kernel)

/-- n = 6423348 (mod 8388608): B = 7399696978 (mod 9663676416), clock 30, endpoint 296656688 + 387420489 z. -/
def route1283 : Chain :=
  ⟨⟨7399696978, 9663676416⟩, 30, [], 30⟩

theorem line1283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7399696978 9663676416 :=
  path (face J) hinv route1283 (by decide +kernel)

/-- n = 6423678 (mod 8388608): B = 7400077138 (mod 9663676416), clock 30, endpoint 98890643 + 129140163 z. -/
def route1284 : Chain :=
  ⟨⟨7400077138, 9663676416⟩, 30, [], 30⟩

theorem line1284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7400077138 9663676416 :=
  path (face J) hinv route1284 (by decide +kernel)

/-- n = 6423722 (mod 8388608): B = 7400127826 (mod 9663676416), clock 30, endpoint 2670065633 + 3486784401 z. -/
def route1285 : Chain :=
  ⟨⟨7400127826, 9663676416⟩, 30, [], 30⟩

theorem line1285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7400127826 9663676416 :=
  path (face J) hinv route1285 (by decide +kernel)

/-- n = 6423954 (mod 8388608): B = 7400395090 (mod 9663676416), clock 30, endpoint 2670162065 + 3486784401 z. -/
def route1286 : Chain :=
  ⟨⟨7400395090, 9663676416⟩, 30, [], 30⟩

theorem line1286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7400395090 9663676416 :=
  path (face J) hinv route1286 (by decide +kernel)

/-- n = 6423987 (mod 8388608): B = 7400433106 (mod 9663676416), clock 30, endpoint 296686199 + 387420489 z. -/
def route1287 : Chain :=
  ⟨⟨7400433106, 9663676416⟩, 30, [], 30⟩

theorem line1287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7400433106 9663676416 :=
  path (face J) hinv route1287 (by decide +kernel)

/-- n = 6424174 (mod 8388608): B = 7400648530 (mod 9663676416), clock 30, endpoint 890084504 + 1162261467 z. -/
def route1288 : Chain :=
  ⟨⟨7400648530, 9663676416⟩, 30, [], 30⟩

theorem line1288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7400648530 9663676416 :=
  path (face J) hinv route1288 (by decide +kernel)

/-- n = 6424216 (mod 8388608): B = 7400696914 (mod 9663676416), clock 30, endpoint 2670270968 + 3486784401 z. -/
def route1289 : Chain :=
  ⟨⟨7400696914, 9663676416⟩, 30, [], 30⟩

theorem line1289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7400696914 9663676416 :=
  path (face J) hinv route1289 (by decide +kernel)

/-- n = 6424375 (mod 8388608): B = 7400880082 (mod 9663676416), clock 30, endpoint 296704118 + 387420489 z. -/
def route1290 : Chain :=
  ⟨⟨7400880082, 9663676416⟩, 30, [], 30⟩

theorem line1290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7400880082 9663676416 :=
  path (face J) hinv route1290 (by decide +kernel)

/-- n = 6424773 (mod 8388608): B = 7401338578 (mod 9663676416), clock 30, endpoint 890167502 + 1162261467 z. -/
def route1291 : Chain :=
  ⟨⟨7401338578, 9663676416⟩, 30, [], 30⟩

theorem line1291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7401338578 9663676416 :=
  path (face J) hinv route1291 (by decide +kernel)

/-- n = 6425139 (mod 8388608): B = 7401760210 (mod 9663676416), clock 30, endpoint 890218208 + 1162261467 z. -/
def route1292 : Chain :=
  ⟨⟨7401760210, 9663676416⟩, 30, [], 30⟩

theorem line1292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7401760210 9663676416 :=
  path (face J) hinv route1292 (by decide +kernel)

/-- n = 6425342 (mod 8388608): B = 7401994066 (mod 9663676416), clock 30, endpoint 890246333 + 1162261467 z. -/
def route1293 : Chain :=
  ⟨⟨7401994066, 9663676416⟩, 30, [], 30⟩

theorem line1293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7401994066 9663676416 :=
  path (face J) hinv route1293 (by decide +kernel)

/-- n = 6425933 (mod 8388608): B = 7402674898 (mod 9663676416), clock 30, endpoint 32975120 + 43046721 z. -/
def route1294 : Chain :=
  ⟨⟨7402674898, 9663676416⟩, 30, [], 30⟩

theorem line1294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7402674898 9663676416 :=
  path (face J) hinv route1294 (by decide +kernel)

/-- n = 6426083 (mod 8388608): B = 7402847698 (mod 9663676416), clock 30, endpoint 98927669 + 129140163 z. -/
def route1295 : Chain :=
  ⟨⟨7402847698, 9663676416⟩, 30, [], 30⟩

theorem line1295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7402847698 9663676416 :=
  path (face J) hinv route1295 (by decide +kernel)

/-- n = 6426462 (mod 8388608): B = 7403284306 (mod 9663676416), clock 30, endpoint 72122522411 + 94143178827 z. -/
def route1296 : Chain :=
  ⟨⟨7403284306, 9663676416⟩, 30, [], 30⟩

theorem line1296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7403284306 9663676416 :=
  path (face J) hinv route1296 (by decide +kernel)

/-- n = 6426469 (mod 8388608): B = 7403292370 (mod 9663676416), clock 30, endpoint 890402483 + 1162261467 z. -/
def route1297 : Chain :=
  ⟨⟨7403292370, 9663676416⟩, 30, [], 30⟩

theorem line1297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7403292370 9663676416 :=
  path (face J) hinv route1297 (by decide +kernel)

/-- n = 6426975 (mod 8388608): B = 7403875282 (mod 9663676416), clock 30, endpoint 24042759896 + 31381059609 z. -/
def route1298 : Chain :=
  ⟨⟨7403875282, 9663676416⟩, 30, [], 30⟩

theorem line1298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7403875282 9663676416 :=
  path (face J) hinv route1298 (by decide +kernel)

/-- n = 6427354 (mod 8388608): B = 7404311890 (mod 9663676416), clock 30, endpoint 2671575299 + 3486784401 z. -/
def route1299 : Chain :=
  ⟨⟨7404311890, 9663676416⟩, 30, [], 30⟩

theorem line1299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7404311890 9663676416 :=
  path (face J) hinv route1299 (by decide +kernel)

/-- n = 6428198 (mod 8388608): B = 7405284178 (mod 9663676416), clock 30, endpoint 296880680 + 387420489 z. -/
def route1300 : Chain :=
  ⟨⟨7405284178, 9663676416⟩, 30, [], 30⟩

theorem line1300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7405284178 9663676416 :=
  path (face J) hinv route1300 (by decide +kernel)

/-- n = 6429253 (mod 8388608): B = 7406499538 (mod 9663676416), clock 30, endpoint 32992157 + 43046721 z. -/
def route1301 : Chain :=
  ⟨⟨7406499538, 9663676416⟩, 30, [], 30⟩

theorem line1301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7406499538 9663676416 :=
  path (face J) hinv route1301 (by decide +kernel)

/-- n = 6429447 (mod 8388608): B = 7406723026 (mod 9663676416), clock 30, endpoint 98979455 + 129140163 z. -/
def route1302 : Chain :=
  ⟨⟨7406723026, 9663676416⟩, 30, [], 30⟩

theorem line1302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7406723026 9663676416 :=
  path (face J) hinv route1302 (by decide +kernel)

/-- n = 6429696 (mod 8388608): B = 7407009874 (mod 9663676416), clock 30, endpoint 2672548769 + 3486784401 z. -/
def route1303 : Chain :=
  ⟨⟨7407009874, 9663676416⟩, 30, [], 30⟩

theorem line1303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7407009874 9663676416 :=
  path (face J) hinv route1303 (by decide +kernel)

/-- n = 6430022 (mod 8388608): B = 7407385426 (mod 9663676416), clock 30, endpoint 296964920 + 387420489 z. -/
def route1304 : Chain :=
  ⟨⟨7407385426, 9663676416⟩, 30, [], 30⟩

theorem line1304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7407385426 9663676416 :=
  path (face J) hinv route1304 (by decide +kernel)

/-- n = 6430328 (mod 8388608): B = 7407737938 (mod 9663676416), clock 30, endpoint 890937155 + 1162261467 z. -/
def route1305 : Chain :=
  ⟨⟨7407737938, 9663676416⟩, 30, [], 30⟩

theorem line1305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7407737938 9663676416 :=
  path (face J) hinv route1305 (by decide +kernel)

/-- n = 6430527 (mod 8388608): B = 7407967186 (mod 9663676416), clock 30, endpoint 2672894180 + 3486784401 z. -/
def route1306 : Chain :=
  ⟨⟨7407967186, 9663676416⟩, 30, [], 30⟩

theorem line1306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7407967186 9663676416 :=
  path (face J) hinv route1306 (by decide +kernel)

/-- n = 6430674 (mod 8388608): B = 7408136530 (mod 9663676416), clock 30, endpoint 2672955281 + 3486784401 z. -/
def route1307 : Chain :=
  ⟨⟨7408136530, 9663676416⟩, 30, [], 30⟩

theorem line1307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7408136530 9663676416 :=
  path (face J) hinv route1307 (by decide +kernel)

/-- n = 6430752 (mod 8388608): B = 7408226386 (mod 9663676416), clock 30, endpoint 296998634 + 387420489 z. -/
def route1308 : Chain :=
  ⟨⟨7408226386, 9663676416⟩, 30, [], 30⟩

theorem line1308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7408226386 9663676416 :=
  path (face J) hinv route1308 (by decide +kernel)

/-- n = 6430926 (mod 8388608): B = 7408426834 (mod 9663676416), clock 30, endpoint 891020009 + 1162261467 z. -/
def route1309 : Chain :=
  ⟨⟨7408426834, 9663676416⟩, 30, [], 30⟩

theorem line1309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7408426834 9663676416 :=
  path (face J) hinv route1309 (by decide +kernel)

/-- n = 6431284 (mod 8388608): B = 7408839250 (mod 9663676416), clock 30, endpoint 297023204 + 387420489 z. -/
def route1310 : Chain :=
  ⟨⟨7408839250, 9663676416⟩, 30, [], 30⟩

theorem line1310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7408839250 9663676416 :=
  path (face J) hinv route1310 (by decide +kernel)

/-- n = 6431550 (mod 8388608): B = 7409145682 (mod 9663676416), clock 30, endpoint 297035489 + 387420489 z. -/
def route1311 : Chain :=
  ⟨⟨7409145682, 9663676416⟩, 30, [], 30⟩

theorem line1311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7409145682 9663676416 :=
  path (face J) hinv route1311 (by decide +kernel)

/-- n = 6431765 (mod 8388608): B = 7409393362 (mod 9663676416), clock 30, endpoint 99015140 + 129140163 z. -/
def route1312 : Chain :=
  ⟨⟨7409393362, 9663676416⟩, 30, [], 30⟩

theorem line1312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7409393362 9663676416 :=
  path (face J) hinv route1312 (by decide +kernel)

/-- n = 6432170 (mod 8388608): B = 7409859922 (mod 9663676416), clock 30, endpoint 891192368 + 1162261467 z. -/
def route1313 : Chain :=
  ⟨⟨7409859922, 9663676416⟩, 30, [], 30⟩

theorem line1313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7409859922 9663676416 :=
  path (face J) hinv route1313 (by decide +kernel)

/-- n = 6432302 (mod 8388608): B = 7410011986 (mod 9663676416), clock 30, endpoint 297070220 + 387420489 z. -/
def route1314 : Chain :=
  ⟨⟨7410011986, 9663676416⟩, 30, [], 30⟩

theorem line1314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7410011986 9663676416 :=
  path (face J) hinv route1314 (by decide +kernel)

/-- n = 6432365 (mod 8388608): B = 7410084562 (mod 9663676416), clock 30, endpoint 11002709 + 14348907 z. -/
def route1315 : Chain :=
  ⟨⟨7410084562, 9663676416⟩, 30, [], 30⟩

theorem line1315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7410084562 9663676416 :=
  path (face J) hinv route1315 (by decide +kernel)

/-- n = 6432386 (mod 8388608): B = 7410108754 (mod 9663676416), clock 30, endpoint 297074099 + 387420489 z. -/
def route1316 : Chain :=
  ⟨⟨7410108754, 9663676416⟩, 30, [], 30⟩

theorem line1316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7410108754 9663676416 :=
  path (face J) hinv route1316 (by decide +kernel)

/-- n = 6432648 (mod 8388608): B = 7410410578 (mod 9663676416), clock 30, endpoint 891258596 + 1162261467 z. -/
def route1317 : Chain :=
  ⟨⟨7410410578, 9663676416⟩, 30, [], 30⟩

theorem line1317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7410410578 9663676416 :=
  path (face J) hinv route1317 (by decide +kernel)

/-- n = 6433222 (mod 8388608): B = 7411071826 (mod 9663676416), clock 30, endpoint 297112709 + 387420489 z. -/
def route1318 : Chain :=
  ⟨⟨7411071826, 9663676416⟩, 30, [], 30⟩

theorem line1318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7411071826 9663676416 :=
  path (face J) hinv route1318 (by decide +kernel)

/-- n = 6433590 (mod 8388608): B = 7411495762 (mod 9663676416), clock 30, endpoint 2674167338 + 3486784401 z. -/
def route1319 : Chain :=
  ⟨⟨7411495762, 9663676416⟩, 30, [], 30⟩

theorem line1319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7411495762 9663676416 :=
  path (face J) hinv route1319 (by decide +kernel)

/-- n = 6434171 (mod 8388608): B = 7412165074 (mod 9663676416), clock 30, endpoint 297156539 + 387420489 z. -/
def route1320 : Chain :=
  ⟨⟨7412165074, 9663676416⟩, 30, [], 30⟩

theorem line1320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7412165074 9663676416 :=
  path (face J) hinv route1320 (by decide +kernel)

/-- n = 6434440 (mod 8388608): B = 7412474962 (mod 9663676416), clock 30, endpoint 891506882 + 1162261467 z. -/
def route1321 : Chain :=
  ⟨⟨7412474962, 9663676416⟩, 30, [], 30⟩

theorem line1321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7412474962 9663676416 :=
  path (face J) hinv route1321 (by decide +kernel)

/-- n = 6434706 (mod 8388608): B = 7412781394 (mod 9663676416), clock 30, endpoint 891543737 + 1162261467 z. -/
def route1322 : Chain :=
  ⟨⟨7412781394, 9663676416⟩, 30, [], 30⟩

theorem line1322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7412781394 9663676416 :=
  path (face J) hinv route1322 (by decide +kernel)

/-- n = 6434744 (mod 8388608): B = 7412825170 (mod 9663676416), clock 30, endpoint 891549002 + 1162261467 z. -/
def route1323 : Chain :=
  ⟨⟨7412825170, 9663676416⟩, 30, [], 30⟩

theorem line1323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7412825170 9663676416 :=
  path (face J) hinv route1323 (by decide +kernel)

/-- n = 6435048 (mod 8388608): B = 7413175378 (mod 9663676416), clock 30, endpoint 891591122 + 1162261467 z. -/
def route1324 : Chain :=
  ⟨⟨7413175378, 9663676416⟩, 30, [], 30⟩

theorem line1324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7413175378 9663676416 :=
  path (face J) hinv route1324 (by decide +kernel)

/-- n = 6435182 (mod 8388608): B = 7413329746 (mod 9663676416), clock 30, endpoint 2674829063 + 3486784401 z. -/
def route1325 : Chain :=
  ⟨⟨7413329746, 9663676416⟩, 30, [], 30⟩

theorem line1325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7413329746 9663676416 :=
  path (face J) hinv route1325 (by decide +kernel)

/-- n = 6435480 (mod 8388608): B = 7413673042 (mod 9663676416), clock 30, endpoint 2674952930 + 3486784401 z. -/
def route1326 : Chain :=
  ⟨⟨7413673042, 9663676416⟩, 30, [], 30⟩

theorem line1326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7413673042 9663676416 :=
  path (face J) hinv route1326 (by decide +kernel)

/-- n = 6435568 (mod 8388608): B = 7413774418 (mod 9663676416), clock 30, endpoint 297221057 + 387420489 z. -/
def route1327 : Chain :=
  ⟨⟨7413774418, 9663676416⟩, 30, [], 30⟩

theorem line1327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7413774418 9663676416 :=
  path (face J) hinv route1327 (by decide +kernel)

/-- n = 6435582 (mod 8388608): B = 7413790546 (mod 9663676416), clock 30, endpoint 891665111 + 1162261467 z. -/
def route1328 : Chain :=
  ⟨⟨7413790546, 9663676416⟩, 30, [], 30⟩

theorem line1328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7413790546 9663676416 :=
  path (face J) hinv route1328 (by decide +kernel)

/-- n = 6435646 (mod 8388608): B = 7413864274 (mod 9663676416), clock 30, endpoint 297224660 + 387420489 z. -/
def route1329 : Chain :=
  ⟨⟨7413864274, 9663676416⟩, 30, [], 30⟩

theorem line1329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7413864274 9663676416 :=
  path (face J) hinv route1329 (by decide +kernel)

/-- n = 6435689 (mod 8388608): B = 7413913810 (mod 9663676416), clock 30, endpoint 8025119408 + 10460353203 z. -/
def route1330 : Chain :=
  ⟨⟨7413913810, 9663676416⟩, 30, [], 30⟩

theorem line1330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7413913810 9663676416 :=
  path (face J) hinv route1330 (by decide +kernel)

/-- n = 6435822 (mod 8388608): B = 7414067026 (mod 9663676416), clock 30, endpoint 2675095085 + 3486784401 z. -/
def route1331 : Chain :=
  ⟨⟨7414067026, 9663676416⟩, 30, [], 30⟩

theorem line1331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7414067026 9663676416 :=
  path (face J) hinv route1331 (by decide +kernel)

/-- n = 6436384 (mod 8388608): B = 7414714450 (mod 9663676416), clock 30, endpoint 297258743 + 387420489 z. -/
def route1332 : Chain :=
  ⟨⟨7414714450, 9663676416⟩, 30, [], 30⟩

theorem line1332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7414714450 9663676416 :=
  path (face J) hinv route1332 (by decide +kernel)

/-- n = 6436660 (mod 8388608): B = 7415032402 (mod 9663676416), clock 30, endpoint 99090497 + 129140163 z. -/
def route1333 : Chain :=
  ⟨⟨7415032402, 9663676416⟩, 30, [], 30⟩

theorem line1333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7415032402 9663676416 :=
  path (face J) hinv route1333 (by decide +kernel)

/-- n = 6437477 (mod 8388608): B = 7415973586 (mod 9663676416), clock 30, endpoint 297309224 + 387420489 z. -/
def route1334 : Chain :=
  ⟨⟨7415973586, 9663676416⟩, 30, [], 30⟩

theorem line1334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7415973586 9663676416 :=
  path (face J) hinv route1334 (by decide +kernel)

/-- n = 6438142 (mod 8388608): B = 7416739666 (mod 9663676416), clock 30, endpoint 99113312 + 129140163 z. -/
def route1335 : Chain :=
  ⟨⟨7416739666, 9663676416⟩, 30, [], 30⟩

theorem line1335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7416739666 9663676416 :=
  path (face J) hinv route1335 (by decide +kernel)

/-- n = 6438451 (mod 8388608): B = 7417095634 (mod 9663676416), clock 30, endpoint 297354206 + 387420489 z. -/
def route1336 : Chain :=
  ⟨⟨7417095634, 9663676416⟩, 30, [], 30⟩

theorem line1336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7417095634 9663676416 :=
  path (face J) hinv route1336 (by decide +kernel)

/-- n = 6438461 (mod 8388608): B = 7417107154 (mod 9663676416), clock 30, endpoint 99118223 + 129140163 z. -/
def route1337 : Chain :=
  ⟨⟨7417107154, 9663676416⟩, 30, [], 30⟩

theorem line1337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7417107154 9663676416 :=
  path (face J) hinv route1337 (by decide +kernel)

/-- n = 6439054 (mod 8388608): B = 7417790290 (mod 9663676416), clock 30, endpoint 99127352 + 129140163 z. -/
def route1338 : Chain :=
  ⟨⟨7417790290, 9663676416⟩, 30, [], 30⟩

theorem line1338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7417790290 9663676416 :=
  path (face J) hinv route1338 (by decide +kernel)

/-- n = 6439284 (mod 8388608): B = 7418055250 (mod 9663676416), clock 30, endpoint 892178030 + 1162261467 z. -/
def route1339 : Chain :=
  ⟨⟨7418055250, 9663676416⟩, 30, [], 30⟩

theorem line1339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7418055250 9663676416 :=
  path (face J) hinv route1339 (by decide +kernel)

/-- n = 6439322 (mod 8388608): B = 7418099026 (mod 9663676416), clock 30, endpoint 892183295 + 1162261467 z. -/
def route1340 : Chain :=
  ⟨⟨7418099026, 9663676416⟩, 30, [], 30⟩

theorem line1340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7418099026 9663676416 :=
  path (face J) hinv route1340 (by decide +kernel)

/-- n = 6439474 (mod 8388608): B = 7418274130 (mod 9663676416), clock 30, endpoint 892204355 + 1162261467 z. -/
def route1341 : Chain :=
  ⟨⟨7418274130, 9663676416⟩, 30, [], 30⟩

theorem line1341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7418274130 9663676416 :=
  path (face J) hinv route1341 (by decide +kernel)

/-- n = 6439512 (mod 8388608): B = 7418317906 (mod 9663676416), clock 30, endpoint 892209620 + 1162261467 z. -/
def route1342 : Chain :=
  ⟨⟨7418317906, 9663676416⟩, 30, [], 30⟩

theorem line1342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7418317906 9663676416 :=
  path (face J) hinv route1342 (by decide +kernel)

/-- n = 6439550 (mod 8388608): B = 7418361682 (mod 9663676416), clock 30, endpoint 892214885 + 1162261467 z. -/
def route1343 : Chain :=
  ⟨⟨7418361682, 9663676416⟩, 30, [], 30⟩

theorem line1343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7418361682 9663676416 :=
  path (face J) hinv route1343 (by decide +kernel)

/-- n = 6439892 (mod 8388608): B = 7418755666 (mod 9663676416), clock 30, endpoint 892262270 + 1162261467 z. -/
def route1344 : Chain :=
  ⟨⟨7418755666, 9663676416⟩, 30, [], 30⟩

theorem line1344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7418755666 9663676416 :=
  path (face J) hinv route1344 (by decide +kernel)

/-- n = 6440287 (mod 8388608): B = 7419210706 (mod 9663676416), clock 30, endpoint 892316999 + 1162261467 z. -/
def route1345 : Chain :=
  ⟨⟨7419210706, 9663676416⟩, 30, [], 30⟩

theorem line1345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7419210706 9663676416 :=
  path (face J) hinv route1345 (by decide +kernel)

/-- n = 6440472 (mod 8388608): B = 7419423826 (mod 9663676416), clock 30, endpoint 2677027889 + 3486784401 z. -/
def route1346 : Chain :=
  ⟨⟨7419423826, 9663676416⟩, 30, [], 30⟩

theorem line1346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7419423826 9663676416 :=
  path (face J) hinv route1346 (by decide +kernel)

/-- n = 6440815 (mod 8388608): B = 7419818962 (mod 9663676416), clock 30, endpoint 297463385 + 387420489 z. -/
def route1347 : Chain :=
  ⟨⟨7419818962, 9663676416⟩, 30, [], 30⟩

theorem line1347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7419818962 9663676416 :=
  path (face J) hinv route1347 (by decide +kernel)

/-- n = 6440952 (mod 8388608): B = 7419976786 (mod 9663676416), clock 30, endpoint 297469712 + 387420489 z. -/
def route1348 : Chain :=
  ⟨⟨7419976786, 9663676416⟩, 30, [], 30⟩

theorem line1348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7419976786 9663676416 :=
  path (face J) hinv route1348 (by decide +kernel)

/-- n = 6441592 (mod 8388608): B = 7420714066 (mod 9663676416), clock 30, endpoint 892497809 + 1162261467 z. -/
def route1349 : Chain :=
  ⟨⟨7420714066, 9663676416⟩, 30, [], 30⟩

theorem line1349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7420714066 9663676416 :=
  path (face J) hinv route1349 (by decide +kernel)

/-- n = 6441727 (mod 8388608): B = 7420869586 (mod 9663676416), clock 30, endpoint 297505505 + 387420489 z. -/
def route1350 : Chain :=
  ⟨⟨7420869586, 9663676416⟩, 30, [], 30⟩

theorem line1350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7420869586 9663676416 :=
  path (face J) hinv route1350 (by decide +kernel)

/-- n = 6441731 (mod 8388608): B = 7420874194 (mod 9663676416), clock 30, endpoint 892517069 + 1162261467 z. -/
def route1351 : Chain :=
  ⟨⟨7420874194, 9663676416⟩, 30, [], 30⟩

theorem line1351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7420874194 9663676416 :=
  path (face J) hinv route1351 (by decide +kernel)

/-- n = 6441879 (mod 8388608): B = 7421044690 (mod 9663676416), clock 30, endpoint 297512525 + 387420489 z. -/
def route1352 : Chain :=
  ⟨⟨7421044690, 9663676416⟩, 30, [], 30⟩

theorem line1352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7421044690 9663676416 :=
  path (face J) hinv route1352 (by decide +kernel)

/-- n = 6441902 (mod 8388608): B = 7421071186 (mod 9663676416), clock 30, endpoint 297513587 + 387420489 z. -/
def route1353 : Chain :=
  ⟨⟨7421071186, 9663676416⟩, 30, [], 30⟩

theorem line1353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7421071186 9663676416 :=
  path (face J) hinv route1353 (by decide +kernel)

/-- n = 6442011 (mod 8388608): B = 7421196754 (mod 9663676416), clock 30, endpoint 99172874 + 129140163 z. -/
def route1354 : Chain :=
  ⟨⟨7421196754, 9663676416⟩, 30, [], 30⟩

theorem line1354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7421196754 9663676416 :=
  path (face J) hinv route1354 (by decide +kernel)

/-- n = 6442479 (mod 8388608): B = 7421735890 (mod 9663676416), clock 30, endpoint 297540236 + 387420489 z. -/
def route1355 : Chain :=
  ⟨⟨7421735890, 9663676416⟩, 30, [], 30⟩

theorem line1355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7421735890 9663676416 :=
  path (face J) hinv route1355 (by decide +kernel)

/-- n = 6442689 (mod 8388608): B = 7421977810 (mod 9663676416), clock 30, endpoint 892649801 + 1162261467 z. -/
def route1356 : Chain :=
  ⟨⟨7421977810, 9663676416⟩, 30, [], 30⟩

theorem line1356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7421977810 9663676416 :=
  path (face J) hinv route1356 (by decide +kernel)

/-- n = 6443059 (mod 8388608): B = 7422404050 (mod 9663676416), clock 30, endpoint 892701065 + 1162261467 z. -/
def route1357 : Chain :=
  ⟨⟨7422404050, 9663676416⟩, 30, [], 30⟩

theorem line1357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7422404050 9663676416 :=
  path (face J) hinv route1357 (by decide +kernel)

/-- n = 6443379 (mod 8388608): B = 7422772690 (mod 9663676416), clock 30, endpoint 99193934 + 129140163 z. -/
def route1358 : Chain :=
  ⟨⟨7422772690, 9663676416⟩, 30, [], 30⟩

theorem line1358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7422772690 9663676416 :=
  path (face J) hinv route1358 (by decide +kernel)

/-- n = 6443662 (mod 8388608): B = 7423098706 (mod 9663676416), clock 30, endpoint 8035061510 + 10460353203 z. -/
def route1359 : Chain :=
  ⟨⟨7423098706, 9663676416⟩, 30, [], 30⟩

theorem line1359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7423098706 9663676416 :=
  path (face J) hinv route1359 (by decide +kernel)

/-- n = 6443733 (mod 8388608): B = 7423180498 (mod 9663676416), clock 30, endpoint 297598151 + 387420489 z. -/
def route1360 : Chain :=
  ⟨⟨7423180498, 9663676416⟩, 30, [], 30⟩

theorem line1360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7423180498 9663676416 :=
  path (face J) hinv route1360 (by decide +kernel)

/-- n = 6443797 (mod 8388608): B = 7423254226 (mod 9663676416), clock 30, endpoint 99200369 + 129140163 z. -/
def route1361 : Chain :=
  ⟨⟨7423254226, 9663676416⟩, 30, [], 30⟩

theorem line1361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7423254226 9663676416 :=
  path (face J) hinv route1361 (by decide +kernel)

/-- n = 6443949 (mod 8388608): B = 7423429330 (mod 9663676416), clock 30, endpoint 99202709 + 129140163 z. -/
def route1362 : Chain :=
  ⟨⟨7423429330, 9663676416⟩, 30, [], 30⟩

theorem line1362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7423429330 9663676416 :=
  path (face J) hinv route1362 (by decide +kernel)

/-- n = 6444980 (mod 8388608): B = 7424617042 (mod 9663676416), clock 30, endpoint 297655742 + 387420489 z. -/
def route1363 : Chain :=
  ⟨⟨7424617042, 9663676416⟩, 30, [], 30⟩

theorem line1363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7424617042 9663676416 :=
  path (face J) hinv route1363 (by decide +kernel)

/-- n = 6445015 (mod 8388608): B = 7424657362 (mod 9663676416), clock 30, endpoint 8036748659 + 10460353203 z. -/
def route1364 : Chain :=
  ⟨⟨7424657362, 9663676416⟩, 30, [], 30⟩

theorem line1364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7424657362 9663676416 :=
  path (face J) hinv route1364 (by decide +kernel)

/-- n = 6445094 (mod 8388608): B = 7424748370 (mod 9663676416), clock 30, endpoint 297661007 + 387420489 z. -/
def route1365 : Chain :=
  ⟨⟨7424748370, 9663676416⟩, 30, [], 30⟩

theorem line1365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7424748370 9663676416 :=
  path (face J) hinv route1365 (by decide +kernel)

/-- n = 6445270 (mod 8388608): B = 7424951122 (mod 9663676416), clock 30, endpoint 893007404 + 1162261467 z. -/
def route1366 : Chain :=
  ⟨⟨7424951122, 9663676416⟩, 30, [], 30⟩

theorem line1366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7424951122 9663676416 :=
  path (face J) hinv route1366 (by decide +kernel)

/-- n = 6445315 (mod 8388608): B = 7425002962 (mod 9663676416), clock 30, endpoint 2679040919 + 3486784401 z. -/
def route1367 : Chain :=
  ⟨⟨7425002962, 9663676416⟩, 30, [], 30⟩

theorem line1367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7425002962 9663676416 :=
  path (face J) hinv route1367 (by decide +kernel)

/-- n = 6445976 (mod 8388608): B = 7425764434 (mod 9663676416), clock 30, endpoint 297701741 + 387420489 z. -/
def route1368 : Chain :=
  ⟨⟨7425764434, 9663676416⟩, 30, [], 30⟩

theorem line1368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7425764434 9663676416 :=
  path (face J) hinv route1368 (by decide +kernel)

/-- n = 6446127 (mod 8388608): B = 7425938386 (mod 9663676416), clock 30, endpoint 297708716 + 387420489 z. -/
def route1369 : Chain :=
  ⟨⟨7425938386, 9663676416⟩, 30, [], 30⟩

theorem line1369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7425938386 9663676416 :=
  path (face J) hinv route1369 (by decide +kernel)

/-- n = 6446685 (mod 8388608): B = 7426581202 (mod 9663676416), clock 30, endpoint 99244829 + 129140163 z. -/
def route1370 : Chain :=
  ⟨⟨7426581202, 9663676416⟩, 30, [], 30⟩

theorem line1370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7426581202 9663676416 :=
  path (face J) hinv route1370 (by decide +kernel)

/-- n = 6446850 (mod 8388608): B = 7426771282 (mod 9663676416), clock 30, endpoint 297742106 + 387420489 z. -/
def route1371 : Chain :=
  ⟨⟨7426771282, 9663676416⟩, 30, [], 30⟩

theorem line1371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7426771282 9663676416 :=
  path (face J) hinv route1371 (by decide +kernel)

/-- n = 6446964 (mod 8388608): B = 7426902610 (mod 9663676416), clock 30, endpoint 297747371 + 387420489 z. -/
def route1372 : Chain :=
  ⟨⟨7426902610, 9663676416⟩, 30, [], 30⟩

theorem line1372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7426902610 9663676416 :=
  path (face J) hinv route1372 (by decide +kernel)

/-- n = 6446986 (mod 8388608): B = 7426927954 (mod 9663676416), clock 30, endpoint 893245160 + 1162261467 z. -/
def route1373 : Chain :=
  ⟨⟨7426927954, 9663676416⟩, 30, [], 30⟩

theorem line1373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7426927954 9663676416 :=
  path (face J) hinv route1373 (by decide +kernel)

/-- n = 6447006 (mod 8388608): B = 7426950994 (mod 9663676416), clock 30, endpoint 893247932 + 1162261467 z. -/
def route1374 : Chain :=
  ⟨⟨7426950994, 9663676416⟩, 30, [], 30⟩

theorem line1374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7426950994 9663676416 :=
  path (face J) hinv route1374 (by decide +kernel)

/-- n = 6447010 (mod 8388608): B = 7426955602 (mod 9663676416), clock 30, endpoint 2679745457 + 3486784401 z. -/
def route1375 : Chain :=
  ⟨⟨7426955602, 9663676416⟩, 30, [], 30⟩

theorem line1375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7426955602 9663676416 :=
  path (face J) hinv route1375 (by decide +kernel)

/-- n = 6447143 (mod 8388608): B = 7427108818 (mod 9663676416), clock 30, endpoint 893266913 + 1162261467 z. -/
def route1376 : Chain :=
  ⟨⟨7427108818, 9663676416⟩, 30, [], 30⟩

theorem line1376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7427108818 9663676416 :=
  path (face J) hinv route1376 (by decide +kernel)

/-- n = 6447762 (mod 8388608): B = 7427821906 (mod 9663676416), clock 30, endpoint 297784226 + 387420489 z. -/
def route1377 : Chain :=
  ⟨⟨7427821906, 9663676416⟩, 30, [], 30⟩

theorem line1377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7427821906 9663676416 :=
  path (face J) hinv route1377 (by decide +kernel)

/-- n = 6447929 (mod 8388608): B = 7428014290 (mod 9663676416), clock 30, endpoint 99263981 + 129140163 z. -/
def route1378 : Chain :=
  ⟨⟨7428014290, 9663676416⟩, 30, [], 30⟩

theorem line1378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7428014290 9663676416 :=
  path (face J) hinv route1378 (by decide +kernel)

/-- n = 6448134 (mod 8388608): B = 7428250450 (mod 9663676416), clock 30, endpoint 297801407 + 387420489 z. -/
def route1379 : Chain :=
  ⟨⟨7428250450, 9663676416⟩, 30, [], 30⟩

theorem line1379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7428250450 9663676416 :=
  path (face J) hinv route1379 (by decide +kernel)

/-- n = 6449001 (mod 8388608): B = 7429249234 (mod 9663676416), clock 30, endpoint 297841448 + 387420489 z. -/
def route1380 : Chain :=
  ⟨⟨7429249234, 9663676416⟩, 30, [], 30⟩

theorem line1380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7429249234 9663676416 :=
  path (face J) hinv route1380 (by decide +kernel)

/-- n = 6449799 (mod 8388608): B = 7430168530 (mod 9663676416), clock 30, endpoint 297878303 + 387420489 z. -/
def route1381 : Chain :=
  ⟨⟨7430168530, 9663676416⟩, 30, [], 30⟩

theorem line1381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7430168530 9663676416 :=
  path (face J) hinv route1381 (by decide +kernel)

/-- n = 6449991 (mod 8388608): B = 7430389714 (mod 9663676416), clock 30, endpoint 99295724 + 129140163 z. -/
def route1382 : Chain :=
  ⟨⟨7430389714, 9663676416⟩, 30, [], 30⟩

theorem line1382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7430389714 9663676416 :=
  path (face J) hinv route1382 (by decide +kernel)

/-- n = 6450016 (mod 8388608): B = 7430418514 (mod 9663676416), clock 30, endpoint 893664974 + 1162261467 z. -/
def route1383 : Chain :=
  ⟨⟨7430418514, 9663676416⟩, 30, [], 30⟩

theorem line1383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7430418514 9663676416 :=
  path (face J) hinv route1383 (by decide +kernel)

/-- n = 6450158 (mod 8388608): B = 7430582098 (mod 9663676416), clock 30, endpoint 893684648 + 1162261467 z. -/
def route1384 : Chain :=
  ⟨⟨7430582098, 9663676416⟩, 30, [], 30⟩

theorem line1384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7430582098 9663676416 :=
  path (face J) hinv route1384 (by decide +kernel)

/-- n = 6450647 (mod 8388608): B = 7431145426 (mod 9663676416), clock 30, endpoint 8043771602 + 10460353203 z. -/
def route1385 : Chain :=
  ⟨⟨7431145426, 9663676416⟩, 30, [], 30⟩

theorem line1385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7431145426 9663676416 :=
  path (face J) hinv route1385 (by decide +kernel)

/-- n = 6450766 (mod 8388608): B = 7431282514 (mod 9663676416), clock 30, endpoint 893768888 + 1162261467 z. -/
def route1386 : Chain :=
  ⟨⟨7431282514, 9663676416⟩, 30, [], 30⟩

theorem line1386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7431282514 9663676416 :=
  path (face J) hinv route1386 (by decide +kernel)

/-- n = 6450804 (mod 8388608): B = 7431326290 (mod 9663676416), clock 30, endpoint 893774153 + 1162261467 z. -/
def route1387 : Chain :=
  ⟨⟨7431326290, 9663676416⟩, 30, [], 30⟩

theorem line1387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7431326290 9663676416 :=
  path (face J) hinv route1387 (by decide +kernel)

/-- n = 6451015 (mod 8388608): B = 7431569362 (mod 9663676416), clock 30, endpoint 2681410169 + 3486784401 z. -/
def route1388 : Chain :=
  ⟨⟨7431569362, 9663676416⟩, 30, [], 30⟩

theorem line1388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7431569362 9663676416 :=
  path (face J) hinv route1388 (by decide +kernel)

/-- n = 6451016 (mod 8388608): B = 7431570514 (mod 9663676416), clock 30, endpoint 893803526 + 1162261467 z. -/
def route1389 : Chain :=
  ⟨⟨7431570514, 9663676416⟩, 30, [], 30⟩

theorem line1389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7431570514 9663676416 :=
  path (face J) hinv route1389 (by decide +kernel)

/-- n = 6451076 (mod 8388608): B = 7431639634 (mod 9663676416), clock 30, endpoint 297937280 + 387420489 z. -/
def route1390 : Chain :=
  ⟨⟨7431639634, 9663676416⟩, 30, [], 30⟩

theorem line1390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7431639634 9663676416 :=
  path (face J) hinv route1390 (by decide +kernel)

/-- n = 6451124 (mod 8388608): B = 7431694930 (mod 9663676416), clock 30, endpoint 99313166 + 129140163 z. -/
def route1391 : Chain :=
  ⟨⟨7431694930, 9663676416⟩, 30, [], 30⟩

theorem line1391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7431694930 9663676416 :=
  path (face J) hinv route1391 (by decide +kernel)

/-- n = 6451683 (mod 8388608): B = 7432338898 (mod 9663676416), clock 30, endpoint 33107258 + 43046721 z. -/
def route1392 : Chain :=
  ⟨⟨7432338898, 9663676416⟩, 30, [], 30⟩

theorem line1392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7432338898 9663676416 :=
  path (face J) hinv route1392 (by decide +kernel)

/-- n = 6451763 (mod 8388608): B = 7432431058 (mod 9663676416), clock 30, endpoint 2681721074 + 3486784401 z. -/
def route1393 : Chain :=
  ⟨⟨7432431058, 9663676416⟩, 30, [], 30⟩

theorem line1393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7432431058 9663676416 :=
  path (face J) hinv route1393 (by decide +kernel)

/-- n = 6452670 (mod 8388608): B = 7433475922 (mod 9663676416), clock 30, endpoint 2682098075 + 3486784401 z. -/
def route1394 : Chain :=
  ⟨⟨7433475922, 9663676416⟩, 30, [], 30⟩

theorem line1394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7433475922 9663676416 :=
  path (face J) hinv route1394 (by decide +kernel)

/-- n = 6453029 (mod 8388608): B = 7433889490 (mod 9663676416), clock 30, endpoint 298027478 + 387420489 z. -/
def route1395 : Chain :=
  ⟨⟨7433889490, 9663676416⟩, 30, [], 30⟩

theorem line1395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7433889490 9663676416 :=
  path (face J) hinv route1395 (by decide +kernel)

/-- n = 6453599 (mod 8388608): B = 7434546130 (mod 9663676416), clock 30, endpoint 298053803 + 387420489 z. -/
def route1396 : Chain :=
  ⟨⟨7434546130, 9663676416⟩, 30, [], 30⟩

theorem line1396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7434546130 9663676416 :=
  path (face J) hinv route1396 (by decide +kernel)

/-- n = 6453651 (mod 8388608): B = 7434606034 (mod 9663676416), clock 30, endpoint 298056206 + 387420489 z. -/
def route1397 : Chain :=
  ⟨⟨7434606034, 9663676416⟩, 30, [], 30⟩

theorem line1397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7434606034 9663676416 :=
  path (face J) hinv route1397 (by decide +kernel)

/-- n = 6453767 (mod 8388608): B = 7434739666 (mod 9663676416), clock 30, endpoint 2682554051 + 3486784401 z. -/
def route1398 : Chain :=
  ⟨⟨7434739666, 9663676416⟩, 30, [], 30⟩

theorem line1398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7434739666 9663676416 :=
  path (face J) hinv route1398 (by decide +kernel)

/-- n = 6453873 (mod 8388608): B = 7434861778 (mod 9663676416), clock 30, endpoint 298066457 + 387420489 z. -/
def route1399 : Chain :=
  ⟨⟨7434861778, 9663676416⟩, 30, [], 30⟩

theorem line1399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7434861778 9663676416 :=
  path (face J) hinv route1399 (by decide +kernel)

/-- n = 6454392 (mod 8388608): B = 7435459666 (mod 9663676416), clock 30, endpoint 99363476 + 129140163 z. -/
def route1400 : Chain :=
  ⟨⟨7435459666, 9663676416⟩, 30, [], 30⟩

theorem line1400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7435459666 9663676416 :=
  path (face J) hinv route1400 (by decide +kernel)

/-- n = 6455013 (mod 8388608): B = 7436175058 (mod 9663676416), clock 30, endpoint 298119107 + 387420489 z. -/
def route1401 : Chain :=
  ⟨⟨7436175058, 9663676416⟩, 30, [], 30⟩

theorem line1401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7436175058 9663676416 :=
  path (face J) hinv route1401 (by decide +kernel)

/-- n = 6455017 (mod 8388608): B = 7436179666 (mod 9663676416), clock 30, endpoint 894357875 + 1162261467 z. -/
def route1402 : Chain :=
  ⟨⟨7436179666, 9663676416⟩, 30, [], 30⟩

theorem line1402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7436179666 9663676416 :=
  path (face J) hinv route1402 (by decide +kernel)

/-- n = 6455306 (mod 8388608): B = 7436512594 (mod 9663676416), clock 30, endpoint 894397916 + 1162261467 z. -/
def route1403 : Chain :=
  ⟨⟨7436512594, 9663676416⟩, 30, [], 30⟩

theorem line1403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7436512594 9663676416 :=
  path (face J) hinv route1403 (by decide +kernel)

/-- n = 6455311 (mod 8388608): B = 7436518354 (mod 9663676416), clock 30, endpoint 99377624 + 129140163 z. -/
def route1404 : Chain :=
  ⟨⟨7436518354, 9663676416⟩, 30, [], 30⟩

theorem line1404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7436518354 9663676416 :=
  path (face J) hinv route1404 (by decide +kernel)

/-- n = 6455537 (mod 8388608): B = 7436778706 (mod 9663676416), clock 30, endpoint 298143308 + 387420489 z. -/
def route1405 : Chain :=
  ⟨⟨7436778706, 9663676416⟩, 30, [], 30⟩

theorem line1405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7436778706 9663676416 :=
  path (face J) hinv route1405 (by decide +kernel)

/-- n = 6455663 (mod 8388608): B = 7436923858 (mod 9663676416), clock 30, endpoint 894447380 + 1162261467 z. -/
def route1406 : Chain :=
  ⟨⟨7436923858, 9663676416⟩, 30, [], 30⟩

theorem line1406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7436923858 9663676416 :=
  path (face J) hinv route1406 (by decide +kernel)

/-- n = 6455800 (mod 8388608): B = 7437081682 (mod 9663676416), clock 30, endpoint 894466361 + 1162261467 z. -/
def route1407 : Chain :=
  ⟨⟨7437081682, 9663676416⟩, 30, [], 30⟩

theorem line1407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7437081682 9663676416 :=
  path (face J) hinv route1407 (by decide +kernel)

/-- n = 6455953 (mod 8388608): B = 7437257938 (mod 9663676416), clock 30, endpoint 298162520 + 387420489 z. -/
def route1408 : Chain :=
  ⟨⟨7437257938, 9663676416⟩, 30, [], 30⟩

theorem line1408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7437257938 9663676416 :=
  path (face J) hinv route1408 (by decide +kernel)

/-- n = 6456259 (mod 8388608): B = 7437610450 (mod 9663676416), clock 30, endpoint 298176653 + 387420489 z. -/
def route1409 : Chain :=
  ⟨⟨7437610450, 9663676416⟩, 30, [], 30⟩

theorem line1409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7437610450 9663676416 :=
  path (face J) hinv route1409 (by decide +kernel)

/-- n = 6456305 (mod 8388608): B = 7437663442 (mod 9663676416), clock 30, endpoint 298178777 + 387420489 z. -/
def route1410 : Chain :=
  ⟨⟨7437663442, 9663676416⟩, 30, [], 30⟩

theorem line1410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7437663442 9663676416 :=
  path (face J) hinv route1410 (by decide +kernel)

/-- n = 6456343 (mod 8388608): B = 7437707218 (mod 9663676416), clock 30, endpoint 298180532 + 387420489 z. -/
def route1411 : Chain :=
  ⟨⟨7437707218, 9663676416⟩, 30, [], 30⟩

theorem line1411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7437707218 9663676416 :=
  path (face J) hinv route1411 (by decide +kernel)

/-- n = 6456677 (mod 8388608): B = 7438091986 (mod 9663676416), clock 30, endpoint 298195958 + 387420489 z. -/
def route1412 : Chain :=
  ⟨⟨7438091986, 9663676416⟩, 30, [], 30⟩

theorem line1412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7438091986 9663676416 :=
  path (face J) hinv route1412 (by decide +kernel)

/-- n = 6456750 (mod 8388608): B = 7438176082 (mod 9663676416), clock 30, endpoint 894597986 + 1162261467 z. -/
def route1413 : Chain :=
  ⟨⟨7438176082, 9663676416⟩, 30, [], 30⟩

theorem line1413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7438176082 9663676416 :=
  path (face J) hinv route1413 (by decide +kernel)

/-- n = 6456921 (mod 8388608): B = 7438373074 (mod 9663676416), clock 30, endpoint 99402410 + 129140163 z. -/
def route1414 : Chain :=
  ⟨⟨7438373074, 9663676416⟩, 30, [], 30⟩

theorem line1414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7438373074 9663676416 :=
  path (face J) hinv route1414 (by decide +kernel)

/-- n = 6457133 (mod 8388608): B = 7438617298 (mod 9663676416), clock 30, endpoint 298217018 + 387420489 z. -/
def route1415 : Chain :=
  ⟨⟨7438617298, 9663676416⟩, 30, [], 30⟩

theorem line1415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7438617298 9663676416 :=
  path (face J) hinv route1415 (by decide +kernel)

/-- n = 6457179 (mod 8388608): B = 7438670290 (mod 9663676416), clock 30, endpoint 298219142 + 387420489 z. -/
def route1416 : Chain :=
  ⟨⟨7438670290, 9663676416⟩, 30, [], 30⟩

theorem line1416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7438670290 9663676416 :=
  path (face J) hinv route1416 (by decide +kernel)

/-- n = 6457591 (mod 8388608): B = 7439144914 (mod 9663676416), clock 30, endpoint 99412724 + 129140163 z. -/
def route1417 : Chain :=
  ⟨⟨7439144914, 9663676416⟩, 30, [], 30⟩

theorem line1417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7439144914 9663676416 :=
  path (face J) hinv route1417 (by decide +kernel)

/-- n = 6457605 (mod 8388608): B = 7439161042 (mod 9663676416), clock 30, endpoint 99412940 + 129140163 z. -/
def route1418 : Chain :=
  ⟨⟨7439161042, 9663676416⟩, 30, [], 30⟩

theorem line1418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7439161042 9663676416 :=
  path (face J) hinv route1418 (by decide +kernel)

/-- n = 6457775 (mod 8388608): B = 7439356882 (mod 9663676416), clock 30, endpoint 2684220005 + 3486784401 z. -/
def route1419 : Chain :=
  ⟨⟨7439356882, 9663676416⟩, 30, [], 30⟩

theorem line1419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7439356882 9663676416 :=
  path (face J) hinv route1419 (by decide +kernel)

/-- n = 6457829 (mod 8388608): B = 7439419090 (mod 9663676416), clock 30, endpoint 894747485 + 1162261467 z. -/
def route1420 : Chain :=
  ⟨⟨7439419090, 9663676416⟩, 30, [], 30⟩

theorem line1420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7439419090 9663676416 :=
  path (face J) hinv route1420 (by decide +kernel)

/-- n = 6458277 (mod 8388608): B = 7439935186 (mod 9663676416), clock 30, endpoint 894809555 + 1162261467 z. -/
def route1421 : Chain :=
  ⟨⟨7439935186, 9663676416⟩, 30, [], 30⟩

theorem line1421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7439935186 9663676416 :=
  path (face J) hinv route1421 (by decide +kernel)

/-- n = 6458595 (mod 8388608): B = 7440301522 (mod 9663676416), clock 30, endpoint 33142727 + 43046721 z. -/
def route1422 : Chain :=
  ⟨⟨7440301522, 9663676416⟩, 30, [], 30⟩

theorem line1422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7440301522 9663676416 :=
  path (face J) hinv route1422 (by decide +kernel)

/-- n = 6459443 (mod 8388608): B = 7441278418 (mod 9663676416), clock 30, endpoint 2684913320 + 3486784401 z. -/
def route1423 : Chain :=
  ⟨⟨7441278418, 9663676416⟩, 30, [], 30⟩

theorem line1423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7441278418 9663676416 :=
  path (face J) hinv route1423 (by decide +kernel)

/-- n = 6459643 (mod 8388608): B = 7441508818 (mod 9663676416), clock 30, endpoint 99444314 + 129140163 z. -/
def route1424 : Chain :=
  ⟨⟨7441508818, 9663676416⟩, 30, [], 30⟩

theorem line1424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7441508818 9663676416 :=
  path (face J) hinv route1424 (by decide +kernel)

/-- n = 6459895 (mod 8388608): B = 7441799122 (mod 9663676416), clock 30, endpoint 99448193 + 129140163 z. -/
def route1425 : Chain :=
  ⟨⟨7441799122, 9663676416⟩, 30, [], 30⟩

theorem line1425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7441799122 9663676416 :=
  path (face J) hinv route1425 (by decide +kernel)

/-- n = 6460579 (mod 8388608): B = 7442587090 (mod 9663676416), clock 30, endpoint 99458723 + 129140163 z. -/
def route1426 : Chain :=
  ⟨⟨7442587090, 9663676416⟩, 30, [], 30⟩

theorem line1426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7442587090 9663676416 :=
  path (face J) hinv route1426 (by decide +kernel)

/-- n = 6461263 (mod 8388608): B = 7443375058 (mod 9663676416), clock 30, endpoint 99469253 + 129140163 z. -/
def route1427 : Chain :=
  ⟨⟨7443375058, 9663676416⟩, 30, [], 30⟩

theorem line1427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7443375058 9663676416 :=
  path (face J) hinv route1427 (by decide +kernel)

/-- n = 6461368 (mod 8388608): B = 7443496018 (mod 9663676416), clock 30, endpoint 895237820 + 1162261467 z. -/
def route1428 : Chain :=
  ⟨⟨7443496018, 9663676416⟩, 30, [], 30⟩

theorem line1428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7443496018 9663676416 :=
  path (face J) hinv route1428 (by decide +kernel)

/-- n = 6461541 (mod 8388608): B = 7443695314 (mod 9663676416), clock 30, endpoint 895261790 + 1162261467 z. -/
def route1429 : Chain :=
  ⟨⟨7443695314, 9663676416⟩, 30, [], 30⟩

theorem line1429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7443695314 9663676416 :=
  path (face J) hinv route1429 (by decide +kernel)

/-- n = 6461669 (mod 8388608): B = 7443842770 (mod 9663676416), clock 30, endpoint 2685838574 + 3486784401 z. -/
def route1430 : Chain :=
  ⟨⟨7443842770, 9663676416⟩, 30, [], 30⟩

theorem line1430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7443842770 9663676416 :=
  path (face J) hinv route1430 (by decide +kernel)

/-- n = 6461701 (mod 8388608): B = 7443879634 (mod 9663676416), clock 30, endpoint 33158666 + 43046721 z. -/
def route1431 : Chain :=
  ⟨⟨7443879634, 9663676416⟩, 30, [], 30⟩

theorem line1431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7443879634 9663676416 :=
  path (face J) hinv route1431 (by decide +kernel)

/-- n = 6461719 (mod 8388608): B = 7443900370 (mod 9663676416), clock 30, endpoint 99476273 + 129140163 z. -/
def route1432 : Chain :=
  ⟨⟨7443900370, 9663676416⟩, 30, [], 30⟩

theorem line1432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7443900370 9663676416 :=
  path (face J) hinv route1432 (by decide +kernel)

/-- n = 6461862 (mod 8388608): B = 7444065106 (mod 9663676416), clock 30, endpoint 895306265 + 1162261467 z. -/
def route1433 : Chain :=
  ⟨⟨7444065106, 9663676416⟩, 30, [], 30⟩

theorem line1433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7444065106 9663676416 :=
  path (face J) hinv route1433 (by decide +kernel)

/-- n = 6462090 (mod 8388608): B = 7444327762 (mod 9663676416), clock 30, endpoint 895337855 + 1162261467 z. -/
def route1434 : Chain :=
  ⟨⟨7444327762, 9663676416⟩, 30, [], 30⟩

theorem line1434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7444327762 9663676416 :=
  path (face J) hinv route1434 (by decide +kernel)

/-- n = 6462112 (mod 8388608): B = 7444353106 (mod 9663676416), clock 30, endpoint 298446968 + 387420489 z. -/
def route1435 : Chain :=
  ⟨⟨7444353106, 9663676416⟩, 30, [], 30⟩

theorem line1435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7444353106 9663676416 :=
  path (face J) hinv route1435 (by decide +kernel)

/-- n = 6462128 (mod 8388608): B = 7444371538 (mod 9663676416), clock 30, endpoint 895343120 + 1162261467 z. -/
def route1436 : Chain :=
  ⟨⟨7444371538, 9663676416⟩, 30, [], 30⟩

theorem line1436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7444371538 9663676416 :=
  path (face J) hinv route1436 (by decide +kernel)

/-- n = 6462403 (mod 8388608): B = 7444688338 (mod 9663676416), clock 30, endpoint 99486803 + 129140163 z. -/
def route1437 : Chain :=
  ⟨⟨7444688338, 9663676416⟩, 30, [], 30⟩

theorem line1437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7444688338 9663676416 :=
  path (face J) hinv route1437 (by decide +kernel)

/-- n = 6462712 (mod 8388608): B = 7445044306 (mod 9663676416), clock 30, endpoint 298474679 + 387420489 z. -/
def route1438 : Chain :=
  ⟨⟨7445044306, 9663676416⟩, 30, [], 30⟩

theorem line1438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7445044306 9663676416 :=
  path (face J) hinv route1438 (by decide +kernel)

/-- n = 6462821 (mod 8388608): B = 7445169874 (mod 9663676416), clock 30, endpoint 99493238 + 129140163 z. -/
def route1439 : Chain :=
  ⟨⟨7445169874, 9663676416⟩, 30, [], 30⟩

theorem line1439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7445169874 9663676416 :=
  path (face J) hinv route1439 (by decide +kernel)

/-- n = 6462870 (mod 8388608): B = 7445226322 (mod 9663676416), clock 30, endpoint 2686337777 + 3486784401 z. -/
def route1440 : Chain :=
  ⟨⟨7445226322, 9663676416⟩, 30, [], 30⟩

theorem line1440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7445226322 9663676416 :=
  path (face J) hinv route1440 (by decide +kernel)

/-- n = 6463030 (mod 8388608): B = 7445410642 (mod 9663676416), clock 30, endpoint 895468094 + 1162261467 z. -/
def route1441 : Chain :=
  ⟨⟨7445410642, 9663676416⟩, 30, [], 30⟩

theorem line1441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7445410642 9663676416 :=
  path (face J) hinv route1441 (by decide +kernel)

/-- n = 6463408 (mod 8388608): B = 7445846098 (mod 9663676416), clock 30, endpoint 895520468 + 1162261467 z. -/
def route1442 : Chain :=
  ⟨⟨7445846098, 9663676416⟩, 30, [], 30⟩

theorem line1442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7445846098 9663676416 :=
  path (face J) hinv route1442 (by decide +kernel)

/-- n = 6463416 (mod 8388608): B = 7445855314 (mod 9663676416), clock 30, endpoint 8059694177 + 10460353203 z. -/
def route1443 : Chain :=
  ⟨⟨7445855314, 9663676416⟩, 30, [], 30⟩

theorem line1443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7445855314 9663676416 :=
  path (face J) hinv route1443 (by decide +kernel)

/-- n = 6463427 (mod 8388608): B = 7445867986 (mod 9663676416), clock 30, endpoint 2686569302 + 3486784401 z. -/
def route1444 : Chain :=
  ⟨⟨7445867986, 9663676416⟩, 30, [], 30⟩

theorem line1444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7445867986 9663676416 :=
  path (face J) hinv route1444 (by decide +kernel)

/-- n = 6463507 (mod 8388608): B = 7445960146 (mod 9663676416), clock 30, endpoint 895534184 + 1162261467 z. -/
def route1445 : Chain :=
  ⟨⟨7445960146, 9663676416⟩, 30, [], 30⟩

theorem line1445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7445960146 9663676416 :=
  path (face J) hinv route1445 (by decide +kernel)

/-- n = 6463583 (mod 8388608): B = 7446047698 (mod 9663676416), clock 30, endpoint 895544714 + 1162261467 z. -/
def route1446 : Chain :=
  ⟨⟨7446047698, 9663676416⟩, 30, [], 30⟩

theorem line1446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7446047698 9663676416 :=
  path (face J) hinv route1446 (by decide +kernel)

/-- n = 6463746 (mod 8388608): B = 7446235474 (mod 9663676416), clock 30, endpoint 298522433 + 387420489 z. -/
def route1447 : Chain :=
  ⟨⟨7446235474, 9663676416⟩, 30, [], 30⟩

theorem line1447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7446235474 9663676416 :=
  path (face J) hinv route1447 (by decide +kernel)

/-- n = 6464024 (mod 8388608): B = 7446555730 (mod 9663676416), clock 30, endpoint 895605815 + 1162261467 z. -/
def route1448 : Chain :=
  ⟨⟨7446555730, 9663676416⟩, 30, [], 30⟩

theorem line1448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7446555730 9663676416 :=
  path (face J) hinv route1448 (by decide +kernel)

/-- n = 6464658 (mod 8388608): B = 7447286098 (mod 9663676416), clock 30, endpoint 298564553 + 387420489 z. -/
def route1449 : Chain :=
  ⟨⟨7447286098, 9663676416⟩, 30, [], 30⟩

theorem line1449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7447286098 9663676416 :=
  path (face J) hinv route1449 (by decide +kernel)

/-- n = 6465376 (mod 8388608): B = 7448113234 (mod 9663676416), clock 30, endpoint 895793138 + 1162261467 z. -/
def route1450 : Chain :=
  ⟨⟨7448113234, 9663676416⟩, 30, [], 30⟩

theorem line1450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7448113234 9663676416 :=
  path (face J) hinv route1450 (by decide +kernel)

/-- n = 6465709 (mod 8388608): B = 7448496850 (mod 9663676416), clock 30, endpoint 99537698 + 129140163 z. -/
def route1451 : Chain :=
  ⟨⟨7448496850, 9663676416⟩, 30, [], 30⟩

theorem line1451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7448496850 9663676416 :=
  path (face J) hinv route1451 (by decide +kernel)

/-- n = 6465777 (mod 8388608): B = 7448575186 (mod 9663676416), clock 30, endpoint 895848698 + 1162261467 z. -/
def route1452 : Chain :=
  ⟨⟨7448575186, 9663676416⟩, 30, [], 30⟩

theorem line1452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7448575186 9663676416 :=
  path (face J) hinv route1452 (by decide +kernel)

/-- n = 6466190 (mod 8388608): B = 7449050962 (mod 9663676416), clock 30, endpoint 895905920 + 1162261467 z. -/
def route1453 : Chain :=
  ⟨⟨7449050962, 9663676416⟩, 30, [], 30⟩

theorem line1453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7449050962 9663676416 :=
  path (face J) hinv route1453 (by decide +kernel)

/-- n = 6466386 (mod 8388608): B = 7449276754 (mod 9663676416), clock 30, endpoint 99548120 + 129140163 z. -/
def route1454 : Chain :=
  ⟨⟨7449276754, 9663676416⟩, 30, [], 30⟩

theorem line1454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7449276754 9663676416 :=
  path (face J) hinv route1454 (by decide +kernel)

/-- n = 6466658 (mod 8388608): B = 7449590098 (mod 9663676416), clock 30, endpoint 895970762 + 1162261467 z. -/
def route1455 : Chain :=
  ⟨⟨7449590098, 9663676416⟩, 30, [], 30⟩

theorem line1455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7449590098 9663676416 :=
  path (face J) hinv route1455 (by decide +kernel)

/-- n = 6466712 (mod 8388608): B = 7449652306 (mod 9663676416), clock 30, endpoint 895978244 + 1162261467 z. -/
def route1456 : Chain :=
  ⟨⟨7449652306, 9663676416⟩, 30, [], 30⟩

theorem line1456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7449652306 9663676416 :=
  path (face J) hinv route1456 (by decide +kernel)

/-- n = 6466832 (mod 8388608): B = 7449790546 (mod 9663676416), clock 30, endpoint 298664957 + 387420489 z. -/
def route1457 : Chain :=
  ⟨⟨7449790546, 9663676416⟩, 30, [], 30⟩

theorem line1457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7449790546 9663676416 :=
  path (face J) hinv route1457 (by decide +kernel)

/-- n = 6467150 (mod 8388608): B = 7450156882 (mod 9663676416), clock 30, endpoint 2688116789 + 3486784401 z. -/
def route1458 : Chain :=
  ⟨⟨7450156882, 9663676416⟩, 30, [], 30⟩

theorem line1458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7450156882 9663676416 :=
  path (face J) hinv route1458 (by decide +kernel)

/-- n = 6467220 (mod 8388608): B = 7450237522 (mod 9663676416), clock 30, endpoint 2688145886 + 3486784401 z. -/
def route1459 : Chain :=
  ⟨⟨7450237522, 9663676416⟩, 30, [], 30⟩

theorem line1459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7450237522 9663676416 :=
  path (face J) hinv route1459 (by decide +kernel)

/-- n = 6467970 (mod 8388608): B = 7451101522 (mod 9663676416), clock 30, endpoint 2688457628 + 3486784401 z. -/
def route1460 : Chain :=
  ⟨⟨7451101522, 9663676416⟩, 30, [], 30⟩

theorem line1460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7451101522 9663676416 :=
  path (face J) hinv route1460 (by decide +kernel)

/-- n = 6468227 (mod 8388608): B = 7451397586 (mod 9663676416), clock 30, endpoint 896188151 + 1162261467 z. -/
def route1461 : Chain :=
  ⟨⟨7451397586, 9663676416⟩, 30, [], 30⟩

theorem line1461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7451397586 9663676416 :=
  path (face J) hinv route1461 (by decide +kernel)

/-- n = 6468390 (mod 8388608): B = 7451585362 (mod 9663676416), clock 30, endpoint 298736912 + 387420489 z. -/
def route1462 : Chain :=
  ⟨⟨7451585362, 9663676416⟩, 30, [], 30⟩

theorem line1462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7451585362 9663676416 :=
  path (face J) hinv route1462 (by decide +kernel)

/-- n = 6468502 (mod 8388608): B = 7451714386 (mod 9663676416), clock 30, endpoint 2688678758 + 3486784401 z. -/
def route1463 : Chain :=
  ⟨⟨7451714386, 9663676416⟩, 30, [], 30⟩

theorem line1463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7451714386 9663676416 :=
  path (face J) hinv route1463 (by decide +kernel)

/-- n = 6468614 (mod 8388608): B = 7451843410 (mod 9663676416), clock 30, endpoint 896241773 + 1162261467 z. -/
def route1464 : Chain :=
  ⟨⟨7451843410, 9663676416⟩, 30, [], 30⟩

theorem line1464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7451843410 9663676416 :=
  path (face J) hinv route1464 (by decide +kernel)

/-- n = 6469122 (mod 8388608): B = 7452428626 (mod 9663676416), clock 30, endpoint 99590240 + 129140163 z. -/
def route1465 : Chain :=
  ⟨⟨7452428626, 9663676416⟩, 30, [], 30⟩

theorem line1465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7452428626 9663676416 :=
  path (face J) hinv route1465 (by decide +kernel)

/-- n = 6469362 (mod 8388608): B = 7452705106 (mod 9663676416), clock 30, endpoint 298781804 + 387420489 z. -/
def route1466 : Chain :=
  ⟨⟨7452705106, 9663676416⟩, 30, [], 30⟩

theorem line1466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7452705106 9663676416 :=
  path (face J) hinv route1466 (by decide +kernel)

/-- n = 6469475 (mod 8388608): B = 7452835282 (mod 9663676416), clock 30, endpoint 99595676 + 129140163 z. -/
def route1467 : Chain :=
  ⟨⟨7452835282, 9663676416⟩, 30, [], 30⟩

theorem line1467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7452835282 9663676416 :=
  path (face J) hinv route1467 (by decide +kernel)

/-- n = 6469599 (mod 8388608): B = 7452978130 (mod 9663676416), clock 30, endpoint 2689134734 + 3486784401 z. -/
def route1468 : Chain :=
  ⟨⟨7452978130, 9663676416⟩, 30, [], 30⟩

theorem line1468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7452978130 9663676416 :=
  path (face J) hinv route1468 (by decide +kernel)

/-- n = 6470438 (mod 8388608): B = 7453944658 (mod 9663676416), clock 30, endpoint 896494493 + 1162261467 z. -/
def route1469 : Chain :=
  ⟨⟨7453944658, 9663676416⟩, 30, [], 30⟩

theorem line1469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7453944658 9663676416 :=
  path (face J) hinv route1469 (by decide +kernel)

/-- n = 6470627 (mod 8388608): B = 7454162386 (mod 9663676416), clock 30, endpoint 11068157 + 14348907 z. -/
def route1470 : Chain :=
  ⟨⟨7454162386, 9663676416⟩, 30, [], 30⟩

theorem line1470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7454162386 9663676416 :=
  path (face J) hinv route1470 (by decide +kernel)

/-- n = 6471214 (mod 8388608): B = 7454838610 (mod 9663676416), clock 30, endpoint 896602007 + 1162261467 z. -/
def route1471 : Chain :=
  ⟨⟨7454838610, 9663676416⟩, 30, [], 30⟩

theorem line1471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7454838610 9663676416 :=
  path (face J) hinv route1471 (by decide +kernel)

/-- n = 6471470 (mod 8388608): B = 7455133522 (mod 9663676416), clock 30, endpoint 896637476 + 1162261467 z. -/
def route1472 : Chain :=
  ⟨⟨7455133522, 9663676416⟩, 30, [], 30⟩

theorem line1472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7455133522 9663676416 :=
  path (face J) hinv route1472 (by decide +kernel)

/-- n = 6471978 (mod 8388608): B = 7455718738 (mod 9663676416), clock 30, endpoint 2690123582 + 3486784401 z. -/
def route1473 : Chain :=
  ⟨⟨7455718738, 9663676416⟩, 30, [], 30⟩

theorem line1473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7455718738 9663676416 :=
  path (face J) hinv route1473 (by decide +kernel)

/-- n = 6472167 (mod 8388608): B = 7455936466 (mod 9663676416), clock 30, endpoint 298911350 + 387420489 z. -/
def route1474 : Chain :=
  ⟨⟨7455936466, 9663676416⟩, 30, [], 30⟩

theorem line1474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7455936466 9663676416 :=
  path (face J) hinv route1474 (by decide +kernel)

/-- n = 6472464 (mod 8388608): B = 7456278610 (mod 9663676416), clock 30, endpoint 298925066 + 387420489 z. -/
def route1475 : Chain :=
  ⟨⟨7456278610, 9663676416⟩, 30, [], 30⟩

theorem line1475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7456278610 9663676416 :=
  path (face J) hinv route1475 (by decide +kernel)

/-- n = 6472914 (mod 8388608): B = 7456797010 (mod 9663676416), clock 30, endpoint 896837546 + 1162261467 z. -/
def route1476 : Chain :=
  ⟨⟨7456797010, 9663676416⟩, 30, [], 30⟩

theorem line1476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7456797010 9663676416 :=
  path (face J) hinv route1476 (by decide +kernel)

/-- n = 6473108 (mod 8388608): B = 7457020498 (mod 9663676416), clock 30, endpoint 2690593274 + 3486784401 z. -/
def route1477 : Chain :=
  ⟨⟨7457020498, 9663676416⟩, 30, [], 30⟩

theorem line1477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7457020498 9663676416 :=
  path (face J) hinv route1477 (by decide +kernel)

/-- n = 6473577 (mod 8388608): B = 7457560786 (mod 9663676416), clock 30, endpoint 896929406 + 1162261467 z. -/
def route1478 : Chain :=
  ⟨⟨7457560786, 9663676416⟩, 30, [], 30⟩

theorem line1478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7457560786 9663676416 :=
  path (face J) hinv route1478 (by decide +kernel)

/-- n = 6474206 (mod 8388608): B = 7458285394 (mod 9663676416), clock 30, endpoint 33222836 + 43046721 z. -/
def route1479 : Chain :=
  ⟨⟨7458285394, 9663676416⟩, 30, [], 30⟩

theorem line1479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7458285394 9663676416 :=
  path (face J) hinv route1479 (by decide +kernel)

/-- n = 6474245 (mod 8388608): B = 7458330322 (mod 9663676416), clock 30, endpoint 99669107 + 129140163 z. -/
def route1480 : Chain :=
  ⟨⟨7458330322, 9663676416⟩, 30, [], 30⟩

theorem line1480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7458330322 9663676416 :=
  path (face J) hinv route1480 (by decide +kernel)

/-- n = 6475215 (mod 8388608): B = 7459447762 (mod 9663676416), clock 30, endpoint 299052119 + 387420489 z. -/
def route1481 : Chain :=
  ⟨⟨7459447762, 9663676416⟩, 30, [], 30⟩

theorem line1481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7459447762 9663676416 :=
  path (face J) hinv route1481 (by decide +kernel)

/-- n = 6475727 (mod 8388608): B = 7460037586 (mod 9663676416), clock 30, endpoint 99691922 + 129140163 z. -/
def route1482 : Chain :=
  ⟨⟨7460037586, 9663676416⟩, 30, [], 30⟩

theorem line1482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7460037586 9663676416 :=
  path (face J) hinv route1482 (by decide +kernel)

/-- n = 6475945 (mod 8388608): B = 7460288722 (mod 9663676416), clock 30, endpoint 299085833 + 387420489 z. -/
def route1483 : Chain :=
  ⟨⟨7460288722, 9663676416⟩, 30, [], 30⟩

theorem line1483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7460288722 9663676416 :=
  path (face J) hinv route1483 (by decide +kernel)

/-- n = 6476159 (mod 8388608): B = 7460535250 (mod 9663676416), clock 30, endpoint 99698573 + 129140163 z. -/
def route1484 : Chain :=
  ⟨⟨7460535250, 9663676416⟩, 30, [], 30⟩

theorem line1484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7460535250 9663676416 :=
  path (face J) hinv route1484 (by decide +kernel)

/-- n = 6476244 (mod 8388608): B = 7460633170 (mod 9663676416), clock 30, endpoint 33233294 + 43046721 z. -/
def route1485 : Chain :=
  ⟨⟨7460633170, 9663676416⟩, 30, [], 30⟩

theorem line1485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7460633170 9663676416 :=
  path (face J) hinv route1485 (by decide +kernel)

/-- n = 6476419 (mod 8388608): B = 7460834770 (mod 9663676416), clock 30, endpoint 2691969515 + 3486784401 z. -/
def route1486 : Chain :=
  ⟨⟨7460834770, 9663676416⟩, 30, [], 30⟩

theorem line1486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7460834770 9663676416 :=
  path (face J) hinv route1486 (by decide +kernel)

/-- n = 6476601 (mod 8388608): B = 7461044434 (mod 9663676416), clock 30, endpoint 99705377 + 129140163 z. -/
def route1487 : Chain :=
  ⟨⟨7461044434, 9663676416⟩, 30, [], 30⟩

theorem line1487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7461044434 9663676416 :=
  path (face J) hinv route1487 (by decide +kernel)

/-- n = 6476979 (mod 8388608): B = 7461479890 (mod 9663676416), clock 30, endpoint 2692202285 + 3486784401 z. -/
def route1488 : Chain :=
  ⟨⟨7461479890, 9663676416⟩, 30, [], 30⟩

theorem line1488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7461479890 9663676416 :=
  path (face J) hinv route1488 (by decide +kernel)

/-- n = 6477157 (mod 8388608): B = 7461684946 (mod 9663676416), clock 30, endpoint 897425426 + 1162261467 z. -/
def route1489 : Chain :=
  ⟨⟨7461684946, 9663676416⟩, 30, [], 30⟩

theorem line1489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7461684946 9663676416 :=
  path (face J) hinv route1489 (by decide +kernel)

/-- n = 6477285 (mod 8388608): B = 7461832402 (mod 9663676416), clock 30, endpoint 99715907 + 129140163 z. -/
def route1490 : Chain :=
  ⟨⟨7461832402, 9663676416⟩, 30, [], 30⟩

theorem line1490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7461832402 9663676416 :=
  path (face J) hinv route1490 (by decide +kernel)

/-- n = 6477620 (mod 8388608): B = 7462218322 (mod 9663676416), clock 30, endpoint 897489578 + 1162261467 z. -/
def route1491 : Chain :=
  ⟨⟨7462218322, 9663676416⟩, 30, [], 30⟩

theorem line1491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7462218322 9663676416 :=
  path (face J) hinv route1491 (by decide +kernel)

/-- n = 6478430 (mod 8388608): B = 7463151442 (mod 9663676416), clock 30, endpoint 299200601 + 387420489 z. -/
def route1492 : Chain :=
  ⟨⟨7463151442, 9663676416⟩, 30, [], 30⟩

theorem line1492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7463151442 9663676416 :=
  path (face J) hinv route1492 (by decide +kernel)

/-- n = 6478666 (mod 8388608): B = 7463423314 (mod 9663676416), clock 30, endpoint 299211500 + 387420489 z. -/
def route1493 : Chain :=
  ⟨⟨7463423314, 9663676416⟩, 30, [], 30⟩

theorem line1493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7463423314 9663676416 :=
  path (face J) hinv route1493 (by decide +kernel)

/-- n = 6478740 (mod 8388608): B = 7463508562 (mod 9663676416), clock 30, endpoint 2692934255 + 3486784401 z. -/
def route1494 : Chain :=
  ⟨⟨7463508562, 9663676416⟩, 30, [], 30⟩

theorem line1494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7463508562 9663676416 :=
  path (face J) hinv route1494 (by decide +kernel)

/-- n = 6479198 (mod 8388608): B = 7464036178 (mod 9663676416), clock 30, endpoint 299236070 + 387420489 z. -/
def route1495 : Chain :=
  ⟨⟨7464036178, 9663676416⟩, 30, [], 30⟩

theorem line1495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7464036178 9663676416 :=
  path (face J) hinv route1495 (by decide +kernel)

/-- n = 6479261 (mod 8388608): B = 7464108754 (mod 9663676416), clock 30, endpoint 99746327 + 129140163 z. -/
def route1496 : Chain :=
  ⟨⟨7464108754, 9663676416⟩, 30, [], 30⟩

theorem line1496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7464108754 9663676416 :=
  path (face J) hinv route1496 (by decide +kernel)

/-- n = 6479263 (mod 8388608): B = 7464111058 (mod 9663676416), clock 30, endpoint 897717215 + 1162261467 z. -/
def route1497 : Chain :=
  ⟨⟨7464111058, 9663676416⟩, 30, [], 30⟩

theorem line1497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7464111058 9663676416 :=
  path (face J) hinv route1497 (by decide +kernel)

/-- n = 6480479 (mod 8388608): B = 7465511890 (mod 9663676416), clock 30, endpoint 897885695 + 1162261467 z. -/
def route1498 : Chain :=
  ⟨⟨7465511890, 9663676416⟩, 30, [], 30⟩

theorem line1498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7465511890 9663676416 :=
  path (face J) hinv route1498 (by decide +kernel)

/-- n = 6481078 (mod 8388608): B = 7466201938 (mod 9663676416), clock 30, endpoint 99774299 + 129140163 z. -/
def route1499 : Chain :=
  ⟨⟨7466201938, 9663676416⟩, 30, [], 30⟩

theorem line1499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7466201938 9663676416 :=
  path (face J) hinv route1499 (by decide +kernel)

/-- n = 6481125 (mod 8388608): B = 7466256082 (mod 9663676416), clock 30, endpoint 897975200 + 1162261467 z. -/
def route1500 : Chain :=
  ⟨⟨7466256082, 9663676416⟩, 30, [], 30⟩

theorem line1500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7466256082 9663676416 :=
  path (face J) hinv route1500 (by decide +kernel)

/-- n = 6481787 (mod 8388608): B = 7467018706 (mod 9663676416), clock 30, endpoint 99785216 + 129140163 z. -/
def route1501 : Chain :=
  ⟨⟨7467018706, 9663676416⟩, 30, [], 30⟩

theorem line1501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7467018706 9663676416 :=
  path (face J) hinv route1501 (by decide +kernel)

/-- n = 6482453 (mod 8388608): B = 7467785938 (mod 9663676416), clock 30, endpoint 99795467 + 129140163 z. -/
def route1502 : Chain :=
  ⟨⟨7467785938, 9663676416⟩, 30, [], 30⟩

theorem line1502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7467785938 9663676416 :=
  path (face J) hinv route1502 (by decide +kernel)

/-- n = 6482793 (mod 8388608): B = 7468177618 (mod 9663676416), clock 30, endpoint 299402102 + 387420489 z. -/
def route1503 : Chain :=
  ⟨⟨7468177618, 9663676416⟩, 30, [], 30⟩

theorem line1503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7468177618 9663676416 :=
  path (face J) hinv route1503 (by decide +kernel)

/-- n = 6482853 (mod 8388608): B = 7468246738 (mod 9663676416), clock 30, endpoint 898214618 + 1162261467 z. -/
def route1504 : Chain :=
  ⟨⟨7468246738, 9663676416⟩, 30, [], 30⟩

theorem line1504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7468246738 9663676416 :=
  path (face J) hinv route1504 (by decide +kernel)

/-- n = 6482854 (mod 8388608): B = 7468247890 (mod 9663676416), clock 30, endpoint 299404919 + 387420489 z. -/
def route1505 : Chain :=
  ⟨⟨7468247890, 9663676416⟩, 30, [], 30⟩

theorem line1505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7468247890 9663676416 :=
  path (face J) hinv route1505 (by decide +kernel)

/-- n = 6483266 (mod 8388608): B = 7468722514 (mod 9663676416), clock 30, endpoint 898271840 + 1162261467 z. -/
def route1506 : Chain :=
  ⟨⟨7468722514, 9663676416⟩, 30, [], 30⟩

theorem line1506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7468722514 9663676416 :=
  path (face J) hinv route1506 (by decide +kernel)

/-- n = 6483598 (mod 8388608): B = 7469104978 (mod 9663676416), clock 30, endpoint 299439281 + 387420489 z. -/
def route1507 : Chain :=
  ⟨⟨7469104978, 9663676416⟩, 30, [], 30⟩

theorem line1507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7469104978 9663676416 :=
  path (face J) hinv route1507 (by decide +kernel)

/-- n = 6484453 (mod 8388608): B = 7470089938 (mod 9663676416), clock 30, endpoint 2695308905 + 3486784401 z. -/
def route1508 : Chain :=
  ⟨⟨7470089938, 9663676416⟩, 30, [], 30⟩

theorem line1508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7470089938 9663676416 :=
  path (face J) hinv route1508 (by decide +kernel)

/-- n = 6484959 (mod 8388608): B = 7470672850 (mod 9663676416), clock 30, endpoint 299502137 + 387420489 z. -/
def route1509 : Chain :=
  ⟨⟨7470672850, 9663676416⟩, 30, [], 30⟩

theorem line1509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7470672850 9663676416 :=
  path (face J) hinv route1509 (by decide +kernel)

/-- n = 6485363 (mod 8388608): B = 7471138258 (mod 9663676416), clock 30, endpoint 898562384 + 1162261467 z. -/
def route1510 : Chain :=
  ⟨⟨7471138258, 9663676416⟩, 30, [], 30⟩

theorem line1510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7471138258 9663676416 :=
  path (face J) hinv route1510 (by decide +kernel)

/-- n = 6485475 (mod 8388608): B = 7471267282 (mod 9663676416), clock 30, endpoint 11093555 + 14348907 z. -/
def route1511 : Chain :=
  ⟨⟨7471267282, 9663676416⟩, 30, [], 30⟩

theorem line1511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7471267282 9663676416 :=
  path (face J) hinv route1511 (by decide +kernel)

/-- n = 6485999 (mod 8388608): B = 7471870930 (mod 9663676416), clock 30, endpoint 299550170 + 387420489 z. -/
def route1512 : Chain :=
  ⟨⟨7471870930, 9663676416⟩, 30, [], 30⟩

theorem line1512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7471870930 9663676416 :=
  path (face J) hinv route1512 (by decide +kernel)

/-- n = 6486259 (mod 8388608): B = 7472170450 (mod 9663676416), clock 30, endpoint 299562176 + 387420489 z. -/
def route1513 : Chain :=
  ⟨⟨7472170450, 9663676416⟩, 30, [], 30⟩

theorem line1513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7472170450 9663676416 :=
  path (face J) hinv route1513 (by decide +kernel)

/-- n = 6486398 (mod 8388608): B = 7472330578 (mod 9663676416), clock 30, endpoint 99856199 + 129140163 z. -/
def route1514 : Chain :=
  ⟨⟨7472330578, 9663676416⟩, 30, [], 30⟩

theorem line1514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7472330578 9663676416 :=
  path (face J) hinv route1514 (by decide +kernel)

/-- n = 6486631 (mod 8388608): B = 7472598994 (mod 9663676416), clock 30, endpoint 299579357 + 387420489 z. -/
def route1515 : Chain :=
  ⟨⟨7472598994, 9663676416⟩, 30, [], 30⟩

theorem line1515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7472598994 9663676416 :=
  path (face J) hinv route1515 (by decide +kernel)

/-- n = 6486865 (mod 8388608): B = 7472868562 (mod 9663676416), clock 30, endpoint 2696311469 + 3486784401 z. -/
def route1516 : Chain :=
  ⟨⟨7472868562, 9663676416⟩, 30, [], 30⟩

theorem line1516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7472868562 9663676416 :=
  path (face J) hinv route1516 (by decide +kernel)

/-- n = 6486975 (mod 8388608): B = 7472995282 (mod 9663676416), clock 30, endpoint 99865082 + 129140163 z. -/
def route1517 : Chain :=
  ⟨⟨7472995282, 9663676416⟩, 30, [], 30⟩

theorem line1517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7472995282 9663676416 :=
  path (face J) hinv route1517 (by decide +kernel)

/-- n = 6487122 (mod 8388608): B = 7473164626 (mod 9663676416), clock 30, endpoint 898806098 + 1162261467 z. -/
def route1518 : Chain :=
  ⟨⟨7473164626, 9663676416⟩, 30, [], 30⟩

theorem line1518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7473164626 9663676416 :=
  path (face J) hinv route1518 (by decide +kernel)

/-- n = 6487283 (mod 8388608): B = 7473350098 (mod 9663676416), clock 30, endpoint 2696485214 + 3486784401 z. -/
def route1519 : Chain :=
  ⟨⟨7473350098, 9663676416⟩, 30, [], 30⟩

theorem line1519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7473350098 9663676416 :=
  path (face J) hinv route1519 (by decide +kernel)

/-- n = 6487350 (mod 8388608): B = 7473427282 (mod 9663676416), clock 30, endpoint 898837688 + 1162261467 z. -/
def route1520 : Chain :=
  ⟨⟨7473427282, 9663676416⟩, 30, [], 30⟩

theorem line1520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7473427282 9663676416 :=
  path (face J) hinv route1520 (by decide +kernel)

/-- n = 6487361 (mod 8388608): B = 7473439954 (mod 9663676416), clock 30, endpoint 299613071 + 387420489 z. -/
def route1521 : Chain :=
  ⟨⟨7473439954, 9663676416⟩, 30, [], 30⟩

theorem line1521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7473439954 9663676416 :=
  path (face J) hinv route1521 (by decide +kernel)

/-- n = 6487399 (mod 8388608): B = 7473483730 (mod 9663676416), clock 30, endpoint 299614826 + 387420489 z. -/
def route1522 : Chain :=
  ⟨⟨7473483730, 9663676416⟩, 30, [], 30⟩

theorem line1522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7473483730 9663676416 :=
  path (face J) hinv route1522 (by decide +kernel)

/-- n = 6487502 (mod 8388608): B = 7473602386 (mod 9663676416), clock 30, endpoint 898858748 + 1162261467 z. -/
def route1523 : Chain :=
  ⟨⟨7473602386, 9663676416⟩, 30, [], 30⟩

theorem line1523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7473602386 9663676416 :=
  path (face J) hinv route1523 (by decide +kernel)

/-- n = 6487657 (mod 8388608): B = 7473780946 (mod 9663676416), clock 30, endpoint 299626742 + 387420489 z. -/
def route1524 : Chain :=
  ⟨⟨7473780946, 9663676416⟩, 30, [], 30⟩

theorem line1524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7473780946 9663676416 :=
  path (face J) hinv route1524 (by decide +kernel)

/-- n = 6487806 (mod 8388608): B = 7473952594 (mod 9663676416), clock 30, endpoint 898900868 + 1162261467 z. -/
def route1525 : Chain :=
  ⟨⟨7473952594, 9663676416⟩, 30, [], 30⟩

theorem line1525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7473952594 9663676416 :=
  path (face J) hinv route1525 (by decide +kernel)

/-- n = 6487859 (mod 8388608): B = 7474013650 (mod 9663676416), clock 30, endpoint 898908212 + 1162261467 z. -/
def route1526 : Chain :=
  ⟨⟨7474013650, 9663676416⟩, 30, [], 30⟩

theorem line1526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7474013650 9663676416 :=
  path (face J) hinv route1526 (by decide +kernel)

/-- n = 6487887 (mod 8388608): B = 7474045906 (mod 9663676416), clock 30, endpoint 99879122 + 129140163 z. -/
def route1527 : Chain :=
  ⟨⟨7474045906, 9663676416⟩, 30, [], 30⟩

theorem line1527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7474045906 9663676416 :=
  path (face J) hinv route1527 (by decide +kernel)

/-- n = 6489089 (mod 8388608): B = 7475430610 (mod 9663676416), clock 30, endpoint 99897626 + 129140163 z. -/
def route1528 : Chain :=
  ⟨⟨7475430610, 9663676416⟩, 30, [], 30⟩

theorem line1528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7475430610 9663676416 :=
  path (face J) hinv route1528 (by decide +kernel)

/-- n = 6489208 (mod 8388608): B = 7475567698 (mod 9663676416), clock 30, endpoint 299698373 + 387420489 z. -/
def route1529 : Chain :=
  ⟨⟨7475567698, 9663676416⟩, 30, [], 30⟩

theorem line1529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7475567698 9663676416 :=
  path (face J) hinv route1529 (by decide +kernel)

/-- n = 6489311 (mod 8388608): B = 7475686354 (mod 9663676416), clock 30, endpoint 899109389 + 1162261467 z. -/
def route1530 : Chain :=
  ⟨⟨7475686354, 9663676416⟩, 30, [], 30⟩

theorem line1530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7475686354 9663676416 :=
  path (face J) hinv route1530 (by decide +kernel)

/-- n = 6489963 (mod 8388608): B = 7476437458 (mod 9663676416), clock 30, endpoint 99911081 + 129140163 z. -/
def route1531 : Chain :=
  ⟨⟨7476437458, 9663676416⟩, 30, [], 30⟩

theorem line1531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7476437458 9663676416 :=
  path (face J) hinv route1531 (by decide +kernel)

/-- n = 6490094 (mod 8388608): B = 7476588370 (mod 9663676416), clock 30, endpoint 8092960877 + 10460353203 z. -/
def route1532 : Chain :=
  ⟨⟨7476588370, 9663676416⟩, 30, [], 30⟩

theorem line1532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7476588370 9663676416 :=
  path (face J) hinv route1532 (by decide +kernel)

/-- n = 6490437 (mod 8388608): B = 7476983506 (mod 9663676416), clock 30, endpoint 99918380 + 129140163 z. -/
def route1533 : Chain :=
  ⟨⟨7476983506, 9663676416⟩, 30, [], 30⟩

theorem line1533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7476983506 9663676416 :=
  path (face J) hinv route1533 (by decide +kernel)

/-- n = 6490467 (mod 8388608): B = 7477018066 (mod 9663676416), clock 30, endpoint 299756519 + 387420489 z. -/
def route1534 : Chain :=
  ⟨⟨7477018066, 9663676416⟩, 30, [], 30⟩

theorem line1534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7477018066 9663676416 :=
  path (face J) hinv route1534 (by decide +kernel)

/-- n = 6490481 (mod 8388608): B = 7477034194 (mod 9663676416), clock 30, endpoint 899271497 + 1162261467 z. -/
def route1535 : Chain :=
  ⟨⟨7477034194, 9663676416⟩, 30, [], 30⟩

theorem line1535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7477034194 9663676416 :=
  path (face J) hinv route1535 (by decide +kernel)

/-- n = 6490631 (mod 8388608): B = 7477206994 (mod 9663676416), clock 30, endpoint 899292278 + 1162261467 z. -/
def route1536 : Chain :=
  ⟨⟨7477206994, 9663676416⟩, 30, [], 30⟩

theorem line1536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7477206994 9663676416 :=
  path (face J) hinv route1536 (by decide +kernel)

/-- n = 6490647 (mod 8388608): B = 7477225426 (mod 9663676416), clock 30, endpoint 99921611 + 129140163 z. -/
def route1537 : Chain :=
  ⟨⟨7477225426, 9663676416⟩, 30, [], 30⟩

theorem line1537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7477225426 9663676416 :=
  path (face J) hinv route1537 (by decide +kernel)

/-- n = 6490827 (mod 8388608): B = 7477432786 (mod 9663676416), clock 30, endpoint 299773145 + 387420489 z. -/
def route1538 : Chain :=
  ⟨⟨7477432786, 9663676416⟩, 30, [], 30⟩

theorem line1538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7477432786 9663676416 :=
  path (face J) hinv route1538 (by decide +kernel)

/-- n = 6491695 (mod 8388608): B = 7478432722 (mod 9663676416), clock 30, endpoint 899439698 + 1162261467 z. -/
def route1539 : Chain :=
  ⟨⟨7478432722, 9663676416⟩, 30, [], 30⟩

theorem line1539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7478432722 9663676416 :=
  path (face J) hinv route1539 (by decide +kernel)

/-- n = 6492333 (mod 8388608): B = 7479167698 (mod 9663676416), clock 30, endpoint 99947567 + 129140163 z. -/
def route1540 : Chain :=
  ⟨⟨7479167698, 9663676416⟩, 30, [], 30⟩

theorem line1540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7479167698 9663676416 :=
  path (face J) hinv route1540 (by decide +kernel)

/-- n = 6493314 (mod 8388608): B = 7480297810 (mod 9663676416), clock 30, endpoint 899664014 + 1162261467 z. -/
def route1541 : Chain :=
  ⟨⟨7480297810, 9663676416⟩, 30, [], 30⟩

theorem line1541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7480297810 9663676416 :=
  path (face J) hinv route1541 (by decide +kernel)

/-- n = 6493412 (mod 8388608): B = 7480410706 (mod 9663676416), clock 30, endpoint 899677592 + 1162261467 z. -/
def route1542 : Chain :=
  ⟨⟨7480410706, 9663676416⟩, 30, [], 30⟩

theorem line1542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7480410706 9663676416 :=
  path (face J) hinv route1542 (by decide +kernel)

/-- n = 6493801 (mod 8388608): B = 7480858834 (mod 9663676416), clock 30, endpoint 99970166 + 129140163 z. -/
def route1543 : Chain :=
  ⟨⟨7480858834, 9663676416⟩, 30, [], 30⟩

theorem line1543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7480858834 9663676416 :=
  path (face J) hinv route1543 (by decide +kernel)

/-- n = 6494034 (mod 8388608): B = 7481127250 (mod 9663676416), clock 30, endpoint 299921258 + 387420489 z. -/
def route1544 : Chain :=
  ⟨⟨7481127250, 9663676416⟩, 30, [], 30⟩

theorem line1544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7481127250 9663676416 :=
  path (face J) hinv route1544 (by decide +kernel)

/-- n = 6494096 (mod 8388608): B = 7481198674 (mod 9663676416), clock 30, endpoint 899772362 + 1162261467 z. -/
def route1545 : Chain :=
  ⟨⟨7481198674, 9663676416⟩, 30, [], 30⟩

theorem line1545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7481198674 9663676416 :=
  path (face J) hinv route1545 (by decide +kernel)

/-- n = 6494262 (mod 8388608): B = 7481389906 (mod 9663676416), clock 30, endpoint 299931788 + 387420489 z. -/
def route1546 : Chain :=
  ⟨⟨7481389906, 9663676416⟩, 30, [], 30⟩

theorem line1546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7481389906 9663676416 :=
  path (face J) hinv route1546 (by decide +kernel)

/-- n = 6494295 (mod 8388608): B = 7481427922 (mod 9663676416), clock 30, endpoint 99977771 + 129140163 z. -/
def route1547 : Chain :=
  ⟨⟨7481427922, 9663676416⟩, 30, [], 30⟩

theorem line1547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7481427922 9663676416 :=
  path (face J) hinv route1547 (by decide +kernel)

/-- n = 6494502 (mod 8388608): B = 7481666386 (mod 9663676416), clock 30, endpoint 899828615 + 1162261467 z. -/
def route1548 : Chain :=
  ⟨⟨7481666386, 9663676416⟩, 30, [], 30⟩

theorem line1548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7481666386 9663676416 :=
  path (face J) hinv route1548 (by decide +kernel)

/-- n = 6494612 (mod 8388608): B = 7481793106 (mod 9663676416), clock 30, endpoint 299947952 + 387420489 z. -/
def route1549 : Chain :=
  ⟨⟨7481793106, 9663676416⟩, 30, [], 30⟩

theorem line1549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7481793106 9663676416 :=
  path (face J) hinv route1549 (by decide +kernel)

/-- n = 6494730 (mod 8388608): B = 7481929042 (mod 9663676416), clock 30, endpoint 899860205 + 1162261467 z. -/
def route1550 : Chain :=
  ⟨⟨7481929042, 9663676416⟩, 30, [], 30⟩

theorem line1550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7481929042 9663676416 :=
  path (face J) hinv route1550 (by decide +kernel)

/-- n = 6495091 (mod 8388608): B = 7482344914 (mod 9663676416), clock 30, endpoint 2699730668 + 3486784401 z. -/
def route1551 : Chain :=
  ⟨⟨7482344914, 9663676416⟩, 30, [], 30⟩

theorem line1551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7482344914 9663676416 :=
  path (face J) hinv route1551 (by decide +kernel)

/-- n = 6495551 (mod 8388608): B = 7482874834 (mod 9663676416), clock 30, endpoint 899973956 + 1162261467 z. -/
def route1552 : Chain :=
  ⟨⟨7482874834, 9663676416⟩, 30, [], 30⟩

theorem line1552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7482874834 9663676416 :=
  path (face J) hinv route1552 (by decide +kernel)

/-- n = 6495752 (mod 8388608): B = 7483106386 (mod 9663676416), clock 30, endpoint 300000602 + 387420489 z. -/
def route1553 : Chain :=
  ⟨⟨7483106386, 9663676416⟩, 30, [], 30⟩

theorem line1553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7483106386 9663676416 :=
  path (face J) hinv route1553 (by decide +kernel)

/-- n = 6496056 (mod 8388608): B = 7483456594 (mod 9663676416), clock 30, endpoint 300014642 + 387420489 z. -/
def route1554 : Chain :=
  ⟨⟨7483456594, 9663676416⟩, 30, [], 30⟩

theorem line1554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7483456594 9663676416 :=
  path (face J) hinv route1554 (by decide +kernel)

/-- n = 6496398 (mod 8388608): B = 7483850578 (mod 9663676416), clock 30, endpoint 300030437 + 387420489 z. -/
def route1555 : Chain :=
  ⟨⟨7483850578, 9663676416⟩, 30, [], 30⟩

theorem line1555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7483850578 9663676416 :=
  path (face J) hinv route1555 (by decide +kernel)

/-- n = 6496695 (mod 8388608): B = 7484192722 (mod 9663676416), clock 30, endpoint 2700397379 + 3486784401 z. -/
def route1556 : Chain :=
  ⟨⟨7484192722, 9663676416⟩, 30, [], 30⟩

theorem line1556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7484192722 9663676416 :=
  path (face J) hinv route1556 (by decide +kernel)

/-- n = 6496871 (mod 8388608): B = 7484395474 (mod 9663676416), clock 30, endpoint 900156845 + 1162261467 z. -/
def route1557 : Chain :=
  ⟨⟨7484395474, 9663676416⟩, 30, [], 30⟩

theorem line1557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7484395474 9663676416 :=
  path (face J) hinv route1557 (by decide +kernel)

/-- n = 6497157 (mod 8388608): B = 7484724946 (mod 9663676416), clock 30, endpoint 300065492 + 387420489 z. -/
def route1558 : Chain :=
  ⟨⟨7484724946, 9663676416⟩, 30, [], 30⟩

theorem line1558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7484724946 9663676416 :=
  path (face J) hinv route1558 (by decide +kernel)

/-- n = 6497882 (mod 8388608): B = 7485560146 (mod 9663676416), clock 30, endpoint 900296921 + 1162261467 z. -/
def route1559 : Chain :=
  ⟨⟨7485560146, 9663676416⟩, 30, [], 30⟩

theorem line1559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7485560146 9663676416 :=
  path (face J) hinv route1559 (by decide +kernel)

/-- n = 6497936 (mod 8388608): B = 7485622354 (mod 9663676416), clock 30, endpoint 100033823 + 129140163 z. -/
def route1560 : Chain :=
  ⟨⟨7485622354, 9663676416⟩, 30, [], 30⟩

theorem line1560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7485622354 9663676416 :=
  path (face J) hinv route1560 (by decide +kernel)

/-- n = 6498359 (mod 8388608): B = 7486109650 (mod 9663676416), clock 30, endpoint 300121004 + 387420489 z. -/
def route1561 : Chain :=
  ⟨⟨7486109650, 9663676416⟩, 30, [], 30⟩

theorem line1561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7486109650 9663676416 :=
  path (face J) hinv route1561 (by decide +kernel)

/-- n = 6498642 (mod 8388608): B = 7486435666 (mod 9663676416), clock 30, endpoint 900402221 + 1162261467 z. -/
def route1562 : Chain :=
  ⟨⟨7486435666, 9663676416⟩, 30, [], 30⟩

theorem line1562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7486435666 9663676416 :=
  path (face J) hinv route1562 (by decide +kernel)

/-- n = 6498664 (mod 8388608): B = 7486461010 (mod 9663676416), clock 30, endpoint 900405269 + 1162261467 z. -/
def route1563 : Chain :=
  ⟨⟨7486461010, 9663676416⟩, 30, [], 30⟩

theorem line1563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7486461010 9663676416 :=
  path (face J) hinv route1563 (by decide +kernel)

/-- n = 6498718 (mod 8388608): B = 7486523218 (mod 9663676416), clock 30, endpoint 900412751 + 1162261467 z. -/
def route1564 : Chain :=
  ⟨⟨7486523218, 9663676416⟩, 30, [], 30⟩

theorem line1564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7486523218 9663676416 :=
  path (face J) hinv route1564 (by decide +kernel)

/-- n = 6498751 (mod 8388608): B = 7486561234 (mod 9663676416), clock 30, endpoint 8103755909 + 10460353203 z. -/
def route1565 : Chain :=
  ⟨⟨7486561234, 9663676416⟩, 30, [], 30⟩

theorem line1565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7486561234 9663676416 :=
  path (face J) hinv route1565 (by decide +kernel)

/-- n = 6499150 (mod 8388608): B = 7487020882 (mod 9663676416), clock 30, endpoint 2701417817 + 3486784401 z. -/
def route1566 : Chain :=
  ⟨⟨7487020882, 9663676416⟩, 30, [], 30⟩

theorem line1566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7487020882 9663676416 :=
  path (face J) hinv route1566 (by decide +kernel)

/-- n = 6499378 (mod 8388608): B = 7487283538 (mod 9663676416), clock 30, endpoint 2701512587 + 3486784401 z. -/
def route1567 : Chain :=
  ⟨⟨7487283538, 9663676416⟩, 30, [], 30⟩

theorem line1567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7487283538 9663676416 :=
  path (face J) hinv route1567 (by decide +kernel)

/-- n = 6499943 (mod 8388608): B = 7487934418 (mod 9663676416), clock 30, endpoint 2701747433 + 3486784401 z. -/
def route1568 : Chain :=
  ⟨⟨7487934418, 9663676416⟩, 30, [], 30⟩

theorem line1568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7487934418 9663676416 :=
  path (face J) hinv route1568 (by decide +kernel)

/-- n = 6499976 (mod 8388608): B = 7487972434 (mod 9663676416), clock 30, endpoint 2701761149 + 3486784401 z. -/
def route1569 : Chain :=
  ⟨⟨7487972434, 9663676416⟩, 30, [], 30⟩

theorem line1569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7487972434 9663676416 :=
  path (face J) hinv route1569 (by decide +kernel)

/-- n = 6500069 (mod 8388608): B = 7488079570 (mod 9663676416), clock 30, endpoint 300199979 + 387420489 z. -/
def route1570 : Chain :=
  ⟨⟨7488079570, 9663676416⟩, 30, [], 30⟩

theorem line1570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7488079570 9663676416 :=
  path (face J) hinv route1570 (by decide +kernel)

/-- n = 6500178 (mod 8388608): B = 7488205138 (mod 9663676416), clock 30, endpoint 100068338 + 129140163 z. -/
def route1571 : Chain :=
  ⟨⟨7488205138, 9663676416⟩, 30, [], 30⟩

theorem line1571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7488205138 9663676416 :=
  path (face J) hinv route1571 (by decide +kernel)

/-- n = 6500370 (mod 8388608): B = 7488426322 (mod 9663676416), clock 30, endpoint 8105774753 + 10460353203 z. -/
def route1572 : Chain :=
  ⟨⟨7488426322, 9663676416⟩, 30, [], 30⟩

theorem line1572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7488426322 9663676416 :=
  path (face J) hinv route1572 (by decide +kernel)

/-- n = 6501703 (mod 8388608): B = 7489961938 (mod 9663676416), clock 30, endpoint 300275444 + 387420489 z. -/
def route1573 : Chain :=
  ⟨⟨7489961938, 9663676416⟩, 30, [], 30⟩

theorem line1573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7489961938 9663676416 :=
  path (face J) hinv route1573 (by decide +kernel)

/-- n = 6502235 (mod 8388608): B = 7490574802 (mod 9663676416), clock 30, endpoint 300300014 + 387420489 z. -/
def route1574 : Chain :=
  ⟨⟨7490574802, 9663676416⟩, 30, [], 30⟩

theorem line1574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7490574802 9663676416 :=
  path (face J) hinv route1574 (by decide +kernel)

/-- n = 6502463 (mod 8388608): B = 7490837458 (mod 9663676416), clock 30, endpoint 300310544 + 387420489 z. -/
def route1575 : Chain :=
  ⟨⟨7490837458, 9663676416⟩, 30, [], 30⟩

theorem line1575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7490837458 9663676416 :=
  path (face J) hinv route1575 (by decide +kernel)

/-- n = 6502954 (mod 8388608): B = 7491403090 (mod 9663676416), clock 30, endpoint 900999659 + 1162261467 z. -/
def route1576 : Chain :=
  ⟨⟨7491403090, 9663676416⟩, 30, [], 30⟩

theorem line1576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7491403090 9663676416 :=
  path (face J) hinv route1576 (by decide +kernel)

/-- n = 6503013 (mod 8388608): B = 7491471058 (mod 9663676416), clock 30, endpoint 33370661 + 43046721 z. -/
def route1577 : Chain :=
  ⟨⟨7491471058, 9663676416⟩, 30, [], 30⟩

theorem line1577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7491471058 9663676416 :=
  path (face J) hinv route1577 (by decide +kernel)

/-- n = 6503375 (mod 8388608): B = 7491888082 (mod 9663676416), clock 30, endpoint 300352664 + 387420489 z. -/
def route1578 : Chain :=
  ⟨⟨7491888082, 9663676416⟩, 30, [], 30⟩

theorem line1578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7491888082 9663676416 :=
  path (face J) hinv route1578 (by decide +kernel)

/-- n = 6503785 (mod 8388608): B = 7492360402 (mod 9663676416), clock 30, endpoint 901114796 + 1162261467 z. -/
def route1579 : Chain :=
  ⟨⟨7492360402, 9663676416⟩, 30, [], 30⟩

theorem line1579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7492360402 9663676416 :=
  path (face J) hinv route1579 (by decide +kernel)

/-- n = 6503790 (mod 8388608): B = 7492366162 (mod 9663676416), clock 30, endpoint 901115489 + 1162261467 z. -/
def route1580 : Chain :=
  ⟨⟨7492366162, 9663676416⟩, 30, [], 30⟩

theorem line1580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7492366162 9663676416 :=
  path (face J) hinv route1580 (by decide +kernel)

/-- n = 6503839 (mod 8388608): B = 7492422610 (mod 9663676416), clock 30, endpoint 300374093 + 387420489 z. -/
def route1581 : Chain :=
  ⟨⟨7492422610, 9663676416⟩, 30, [], 30⟩

theorem line1581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7492422610 9663676416 :=
  path (face J) hinv route1581 (by decide +kernel)

/-- n = 6504478 (mod 8388608): B = 7493158738 (mod 9663676416), clock 30, endpoint 2703632438 + 3486784401 z. -/
def route1582 : Chain :=
  ⟨⟨7493158738, 9663676416⟩, 30, [], 30⟩

theorem line1582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7493158738 9663676416 :=
  path (face J) hinv route1582 (by decide +kernel)

/-- n = 6505087 (mod 8388608): B = 7493860306 (mod 9663676416), clock 30, endpoint 100143911 + 129140163 z. -/
def route1583 : Chain :=
  ⟨⟨7493860306, 9663676416⟩, 30, [], 30⟩

theorem line1583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7493860306 9663676416 :=
  path (face J) hinv route1583 (by decide +kernel)

/-- n = 6505335 (mod 8388608): B = 7494146002 (mod 9663676416), clock 30, endpoint 33382577 + 43046721 z. -/
def route1584 : Chain :=
  ⟨⟨7494146002, 9663676416⟩, 30, [], 30⟩

theorem line1584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7494146002 9663676416 :=
  path (face J) hinv route1584 (by decide +kernel)

/-- n = 6505415 (mod 8388608): B = 7494238162 (mod 9663676416), clock 30, endpoint 100148960 + 129140163 z. -/
def route1585 : Chain :=
  ⟨⟨7494238162, 9663676416⟩, 30, [], 30⟩

theorem line1585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7494238162 9663676416 :=
  path (face J) hinv route1585 (by decide +kernel)

/-- n = 6505871 (mod 8388608): B = 7494763474 (mod 9663676416), clock 30, endpoint 100155980 + 129140163 z. -/
def route1586 : Chain :=
  ⟨⟨7494763474, 9663676416⟩, 30, [], 30⟩

theorem line1586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7494763474 9663676416 :=
  path (face J) hinv route1586 (by decide +kernel)

/-- n = 6506091 (mod 8388608): B = 7495016914 (mod 9663676416), clock 30, endpoint 33386456 + 43046721 z. -/
def route1587 : Chain :=
  ⟨⟨7495016914, 9663676416⟩, 30, [], 30⟩

theorem line1587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7495016914 9663676416 :=
  path (face J) hinv route1587 (by decide +kernel)

/-- n = 6506331 (mod 8388608): B = 7495293394 (mod 9663676416), clock 30, endpoint 901467551 + 1162261467 z. -/
def route1588 : Chain :=
  ⟨⟨7495293394, 9663676416⟩, 30, [], 30⟩

theorem line1588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7495293394 9663676416 :=
  path (face J) hinv route1588 (by decide +kernel)

/-- n = 6506463 (mod 8388608): B = 7495445458 (mod 9663676416), clock 30, endpoint 901485839 + 1162261467 z. -/
def route1589 : Chain :=
  ⟨⟨7495445458, 9663676416⟩, 30, [], 30⟩

theorem line1589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7495445458 9663676416 :=
  path (face J) hinv route1589 (by decide +kernel)

/-- n = 6507358 (mod 8388608): B = 7496476498 (mod 9663676416), clock 30, endpoint 300536615 + 387420489 z. -/
def route1590 : Chain :=
  ⟨⟨7496476498, 9663676416⟩, 30, [], 30⟩

theorem line1590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7496476498 9663676416 :=
  path (face J) hinv route1590 (by decide +kernel)

/-- n = 6507387 (mod 8388608): B = 7496509906 (mod 9663676416), clock 30, endpoint 33393107 + 43046721 z. -/
def route1591 : Chain :=
  ⟨⟨7496509906, 9663676416⟩, 30, [], 30⟩

theorem line1591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7496509906 9663676416 :=
  path (face J) hinv route1591 (by decide +kernel)

/-- n = 6508023 (mod 8388608): B = 7497242578 (mod 9663676416), clock 30, endpoint 901701983 + 1162261467 z. -/
def route1592 : Chain :=
  ⟨⟨7497242578, 9663676416⟩, 30, [], 30⟩

theorem line1592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7497242578 9663676416 :=
  path (face J) hinv route1592 (by decide +kernel)

/-- n = 6508225 (mod 8388608): B = 7497475282 (mod 9663676416), clock 30, endpoint 2705189906 + 3486784401 z. -/
def route1593 : Chain :=
  ⟨⟨7497475282, 9663676416⟩, 30, [], 30⟩

theorem line1593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7497475282 9663676416 :=
  path (face J) hinv route1593 (by decide +kernel)

/-- n = 6508341 (mod 8388608): B = 7497608914 (mod 9663676416), clock 30, endpoint 100194005 + 129140163 z. -/
def route1594 : Chain :=
  ⟨⟨7497608914, 9663676416⟩, 30, [], 30⟩

theorem line1594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7497608914 9663676416 :=
  path (face J) hinv route1594 (by decide +kernel)

/-- n = 6508483 (mod 8388608): B = 7497772498 (mod 9663676416), clock 30, endpoint 300588572 + 387420489 z. -/
def route1595 : Chain :=
  ⟨⟨7497772498, 9663676416⟩, 30, [], 30⟩

theorem line1595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7497772498 9663676416 :=
  path (face J) hinv route1595 (by decide +kernel)

/-- n = 6508607 (mod 8388608): B = 7497915346 (mod 9663676416), clock 30, endpoint 100198100 + 129140163 z. -/
def route1596 : Chain :=
  ⟨⟨7497915346, 9663676416⟩, 30, [], 30⟩

theorem line1596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7497915346 9663676416 :=
  path (face J) hinv route1596 (by decide +kernel)

/-- n = 6508759 (mod 8388608): B = 7498090450 (mod 9663676416), clock 30, endpoint 100200440 + 129140163 z. -/
def route1597 : Chain :=
  ⟨⟨7498090450, 9663676416⟩, 30, [], 30⟩

theorem line1597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7498090450 9663676416 :=
  path (face J) hinv route1597 (by decide +kernel)

/-- n = 6508978 (mod 8388608): B = 7498342738 (mod 9663676416), clock 30, endpoint 901834298 + 1162261467 z. -/
def route1598 : Chain :=
  ⟨⟨7498342738, 9663676416⟩, 30, [], 30⟩

theorem line1598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7498342738 9663676416 :=
  path (face J) hinv route1598 (by decide +kernel)

/-- n = 6509167 (mod 8388608): B = 7498560466 (mod 9663676416), clock 30, endpoint 300620162 + 387420489 z. -/
def route1599 : Chain :=
  ⟨⟨7498560466, 9663676416⟩, 30, [], 30⟩

theorem line1599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7498560466 9663676416 :=
  path (face J) hinv route1599 (by decide +kernel)

/-- n = 6509524 (mod 8388608): B = 7498971730 (mod 9663676416), clock 30, endpoint 300636650 + 387420489 z. -/
def route1600 : Chain :=
  ⟨⟨7498971730, 9663676416⟩, 30, [], 30⟩

theorem line1600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7498971730 9663676416 :=
  path (face J) hinv route1600 (by decide +kernel)

/-- n = 6509608 (mod 8388608): B = 7499068498 (mod 9663676416), clock 30, endpoint 300640529 + 387420489 z. -/
def route1601 : Chain :=
  ⟨⟨7499068498, 9663676416⟩, 30, [], 30⟩

theorem line1601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7499068498 9663676416 :=
  path (face J) hinv route1601 (by decide +kernel)

/-- n = 6509797 (mod 8388608): B = 7499286226 (mod 9663676416), clock 30, endpoint 300649259 + 387420489 z. -/
def route1602 : Chain :=
  ⟨⟨7499286226, 9663676416⟩, 30, [], 30⟩

theorem line1602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7499286226 9663676416 :=
  path (face J) hinv route1602 (by decide +kernel)

/-- n = 6509802 (mod 8388608): B = 7499291986 (mod 9663676416), clock 30, endpoint 901948466 + 1162261467 z. -/
def route1603 : Chain :=
  ⟨⟨7499291986, 9663676416⟩, 30, [], 30⟩

theorem line1603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7499291986 9663676416 :=
  path (face J) hinv route1603 (by decide +kernel)

/-- n = 6509928 (mod 8388608): B = 7499437138 (mod 9663676416), clock 30, endpoint 901965923 + 1162261467 z. -/
def route1604 : Chain :=
  ⟨⟨7499437138, 9663676416⟩, 30, [], 30⟩

theorem line1604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7499437138 9663676416 :=
  path (face J) hinv route1604 (by decide +kernel)

/-- n = 6510094 (mod 8388608): B = 7499628370 (mod 9663676416), clock 30, endpoint 300662975 + 387420489 z. -/
def route1605 : Chain :=
  ⟨⟨7499628370, 9663676416⟩, 30, [], 30⟩

theorem line1605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7499628370 9663676416 :=
  path (face J) hinv route1605 (by decide +kernel)

/-- n = 6510253 (mod 8388608): B = 7499811538 (mod 9663676416), clock 30, endpoint 300670319 + 387420489 z. -/
def route1606 : Chain :=
  ⟨⟨7499811538, 9663676416⟩, 30, [], 30⟩

theorem line1606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7499811538 9663676416 :=
  path (face J) hinv route1606 (by decide +kernel)

/-- n = 6510290 (mod 8388608): B = 7499854162 (mod 9663676416), clock 30, endpoint 2706048236 + 3486784401 z. -/
def route1607 : Chain :=
  ⟨⟨7499854162, 9663676416⟩, 30, [], 30⟩

theorem line1607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7499854162 9663676416 :=
  path (face J) hinv route1607 (by decide +kernel)

/-- n = 6510520 (mod 8388608): B = 7500119122 (mod 9663676416), clock 30, endpoint 300682649 + 387420489 z. -/
def route1608 : Chain :=
  ⟨⟨7500119122, 9663676416⟩, 30, [], 30⟩

theorem line1608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7500119122 9663676416 :=
  path (face J) hinv route1608 (by decide +kernel)

/-- n = 6510531 (mod 8388608): B = 7500131794 (mod 9663676416), clock 30, endpoint 902049473 + 1162261467 z. -/
def route1609 : Chain :=
  ⟨⟨7500131794, 9663676416⟩, 30, [], 30⟩

theorem line1609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7500131794 9663676416 :=
  path (face J) hinv route1609 (by decide +kernel)

/-- n = 6510542 (mod 8388608): B = 7500144466 (mod 9663676416), clock 30, endpoint 902050994 + 1162261467 z. -/
def route1610 : Chain :=
  ⟨⟨7500144466, 9663676416⟩, 30, [], 30⟩

theorem line1610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7500144466 9663676416 :=
  path (face J) hinv route1610 (by decide +kernel)

/-- n = 6510695 (mod 8388608): B = 7500320722 (mod 9663676416), clock 30, endpoint 2706216581 + 3486784401 z. -/
def route1611 : Chain :=
  ⟨⟨7500320722, 9663676416⟩, 30, [], 30⟩

theorem line1611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7500320722 9663676416 :=
  path (face J) hinv route1611 (by decide +kernel)

/-- n = 6510710 (mod 8388608): B = 7500338002 (mod 9663676416), clock 30, endpoint 300691424 + 387420489 z. -/
def route1612 : Chain :=
  ⟨⟨7500338002, 9663676416⟩, 30, [], 30⟩

theorem line1612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7500338002 9663676416 :=
  path (face J) hinv route1612 (by decide +kernel)

/-- n = 6510765 (mod 8388608): B = 7500401362 (mod 9663676416), clock 30, endpoint 33410441 + 43046721 z. -/
def route1613 : Chain :=
  ⟨⟨7500401362, 9663676416⟩, 30, [], 30⟩

theorem line1613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7500401362 9663676416 :=
  path (face J) hinv route1613 (by decide +kernel)

/-- n = 6511470 (mod 8388608): B = 7501213522 (mod 9663676416), clock 30, endpoint 300726524 + 387420489 z. -/
def route1614 : Chain :=
  ⟨⟨7501213522, 9663676416⟩, 30, [], 30⟩

theorem line1614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7501213522 9663676416 :=
  path (face J) hinv route1614 (by decide +kernel)

/-- n = 6511568 (mod 8388608): B = 7501326418 (mod 9663676416), clock 30, endpoint 902193149 + 1162261467 z. -/
def route1615 : Chain :=
  ⟨⟨7501326418, 9663676416⟩, 30, [], 30⟩

theorem line1615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7501326418 9663676416 :=
  path (face J) hinv route1615 (by decide +kernel)

/-- n = 6511682 (mod 8388608): B = 7501457746 (mod 9663676416), clock 30, endpoint 902208944 + 1162261467 z. -/
def route1616 : Chain :=
  ⟨⟨7501457746, 9663676416⟩, 30, [], 30⟩

theorem line1616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7501457746 9663676416 :=
  path (face J) hinv route1616 (by decide +kernel)

/-- n = 6511926 (mod 8388608): B = 7501738834 (mod 9663676416), clock 30, endpoint 300747584 + 387420489 z. -/
def route1617 : Chain :=
  ⟨⟨7501738834, 9663676416⟩, 30, [], 30⟩

theorem line1617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7501738834 9663676416 :=
  path (face J) hinv route1617 (by decide +kernel)

/-- n = 6512264 (mod 8388608): B = 7502128210 (mod 9663676416), clock 30, endpoint 902289581 + 1162261467 z. -/
def route1618 : Chain :=
  ⟨⟨7502128210, 9663676416⟩, 30, [], 30⟩

theorem line1618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7502128210 9663676416 :=
  path (face J) hinv route1618 (by decide +kernel)

/-- n = 6513271 (mod 8388608): B = 7503288274 (mod 9663676416), clock 30, endpoint 300809702 + 387420489 z. -/
def route1619 : Chain :=
  ⟨⟨7503288274, 9663676416⟩, 30, [], 30⟩

theorem line1619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7503288274 9663676416 :=
  path (face J) hinv route1619 (by decide +kernel)

/-- n = 6513393 (mod 8388608): B = 7503428818 (mod 9663676416), clock 30, endpoint 300815336 + 387420489 z. -/
def route1620 : Chain :=
  ⟨⟨7503428818, 9663676416⟩, 30, [], 30⟩

theorem line1620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7503428818 9663676416 :=
  path (face J) hinv route1620 (by decide +kernel)

/-- n = 6513654 (mod 8388608): B = 7503729490 (mod 9663676416), clock 30, endpoint 100275797 + 129140163 z. -/
def route1621 : Chain :=
  ⟨⟨7503729490, 9663676416⟩, 30, [], 30⟩

theorem line1621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7503729490 9663676416 :=
  path (face J) hinv route1621 (by decide +kernel)

/-- n = 6514314 (mod 8388608): B = 7504489810 (mod 9663676416), clock 30, endpoint 100285958 + 129140163 z. -/
def route1622 : Chain :=
  ⟨⟨7504489810, 9663676416⟩, 30, [], 30⟩

theorem line1622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7504489810 9663676416 :=
  path (face J) hinv route1622 (by decide +kernel)

/-- n = 6514496 (mod 8388608): B = 7504699474 (mod 9663676416), clock 30, endpoint 902598830 + 1162261467 z. -/
def route1623 : Chain :=
  ⟨⟨7504699474, 9663676416⟩, 30, [], 30⟩

theorem line1623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7504699474 9663676416 :=
  path (face J) hinv route1623 (by decide +kernel)

/-- n = 6514806 (mod 8388608): B = 7505056594 (mod 9663676416), clock 30, endpoint 300880595 + 387420489 z. -/
def route1624 : Chain :=
  ⟨⟨7505056594, 9663676416⟩, 30, [], 30⟩

theorem line1624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7505056594 9663676416 :=
  path (face J) hinv route1624 (by decide +kernel)

/-- n = 6514930 (mod 8388608): B = 7505199442 (mod 9663676416), clock 30, endpoint 902658962 + 1162261467 z. -/
def route1625 : Chain :=
  ⟨⟨7505199442, 9663676416⟩, 30, [], 30⟩

theorem line1625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7505199442 9663676416 :=
  path (face J) hinv route1625 (by decide +kernel)

/-- n = 6515326 (mod 8388608): B = 7505655634 (mod 9663676416), clock 30, endpoint 100301537 + 129140163 z. -/
def route1626 : Chain :=
  ⟨⟨7505655634, 9663676416⟩, 30, [], 30⟩

theorem line1626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7505655634 9663676416 :=
  path (face J) hinv route1626 (by decide +kernel)

/-- n = 6515694 (mod 8388608): B = 7506079570 (mod 9663676416), clock 30, endpoint 2708294447 + 3486784401 z. -/
def route1627 : Chain :=
  ⟨⟨7506079570, 9663676416⟩, 30, [], 30⟩

theorem line1627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7506079570 9663676416 :=
  path (face J) hinv route1627 (by decide +kernel)

/-- n = 6515832 (mod 8388608): B = 7506238546 (mod 9663676416), clock 30, endpoint 300927980 + 387420489 z. -/
def route1628 : Chain :=
  ⟨⟨7506238546, 9663676416⟩, 30, [], 30⟩

theorem line1628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7506238546 9663676416 :=
  path (face J) hinv route1628 (by decide +kernel)

/-- n = 6516037 (mod 8388608): B = 7506474706 (mod 9663676416), clock 30, endpoint 33437495 + 43046721 z. -/
def route1629 : Chain :=
  ⟨⟨7506474706, 9663676416⟩, 30, [], 30⟩

theorem line1629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7506474706 9663676416 :=
  path (face J) hinv route1629 (by decide +kernel)

/-- n = 6516340 (mod 8388608): B = 7506823762 (mod 9663676416), clock 30, endpoint 2708562962 + 3486784401 z. -/
def route1630 : Chain :=
  ⟨⟨7506823762, 9663676416⟩, 30, [], 30⟩

theorem line1630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7506823762 9663676416 :=
  path (face J) hinv route1630 (by decide +kernel)

/-- n = 6516351 (mod 8388608): B = 7506836434 (mod 9663676416), clock 30, endpoint 33439106 + 43046721 z. -/
def route1631 : Chain :=
  ⟨⟨7506836434, 9663676416⟩, 30, [], 30⟩

theorem line1631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7506836434 9663676416 :=
  path (face J) hinv route1631 (by decide +kernel)

/-- n = 6517361 (mod 8388608): B = 7507999954 (mod 9663676416), clock 30, endpoint 2708987348 + 3486784401 z. -/
def route1632 : Chain :=
  ⟨⟨7507999954, 9663676416⟩, 30, [], 30⟩

theorem line1632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7507999954 9663676416 :=
  path (face J) hinv route1632 (by decide +kernel)

/-- n = 6517394 (mod 8388608): B = 7508037970 (mod 9663676416), clock 30, endpoint 2709001064 + 3486784401 z. -/
def route1633 : Chain :=
  ⟨⟨7508037970, 9663676416⟩, 30, [], 30⟩

theorem line1633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7508037970 9663676416 :=
  path (face J) hinv route1633 (by decide +kernel)

/-- n = 6517915 (mod 8388608): B = 7508638162 (mod 9663676416), clock 30, endpoint 301024181 + 387420489 z. -/
def route1634 : Chain :=
  ⟨⟨7508638162, 9663676416⟩, 30, [], 30⟩

theorem line1634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7508638162 9663676416 :=
  path (face J) hinv route1634 (by decide +kernel)

/-- n = 6517953 (mod 8388608): B = 7508681938 (mod 9663676416), clock 30, endpoint 301025936 + 387420489 z. -/
def route1635 : Chain :=
  ⟨⟨7508681938, 9663676416⟩, 30, [], 30⟩

theorem line1635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7508681938 9663676416 :=
  path (face J) hinv route1635 (by decide +kernel)

/-- n = 6518015 (mod 8388608): B = 7508753362 (mod 9663676416), clock 30, endpoint 903086396 + 1162261467 z. -/
def route1636 : Chain :=
  ⟨⟨7508753362, 9663676416⟩, 30, [], 30⟩

theorem line1636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7508753362 9663676416 :=
  path (face J) hinv route1636 (by decide +kernel)

/-- n = 6518079 (mod 8388608): B = 7508827090 (mod 9663676416), clock 30, endpoint 903095264 + 1162261467 z. -/
def route1637 : Chain :=
  ⟨⟨7508827090, 9663676416⟩, 30, [], 30⟩

theorem line1637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7508827090 9663676416 :=
  path (face J) hinv route1637 (by decide +kernel)

/-- n = 6518482 (mod 8388608): B = 7509291346 (mod 9663676416), clock 30, endpoint 903151100 + 1162261467 z. -/
def route1638 : Chain :=
  ⟨⟨7509291346, 9663676416⟩, 30, [], 30⟩

theorem line1638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7509291346 9663676416 :=
  path (face J) hinv route1638 (by decide +kernel)

/-- n = 6518558 (mod 8388608): B = 7509378898 (mod 9663676416), clock 30, endpoint 903161630 + 1162261467 z. -/
def route1639 : Chain :=
  ⟨⟨7509378898, 9663676416⟩, 30, [], 30⟩

theorem line1639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7509378898 9663676416 :=
  path (face J) hinv route1639 (by decide +kernel)

/-- n = 6518763 (mod 8388608): B = 7509615058 (mod 9663676416), clock 30, endpoint 903190034 + 1162261467 z. -/
def route1640 : Chain :=
  ⟨⟨7509615058, 9663676416⟩, 30, [], 30⟩

theorem line1640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7509615058 9663676416 :=
  path (face J) hinv route1640 (by decide +kernel)

/-- n = 6518938 (mod 8388608): B = 7509816658 (mod 9663676416), clock 30, endpoint 903214280 + 1162261467 z. -/
def route1641 : Chain :=
  ⟨⟨7509816658, 9663676416⟩, 30, [], 30⟩

theorem line1641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7509816658 9663676416 :=
  path (face J) hinv route1641 (by decide +kernel)

/-- n = 6518976 (mod 8388608): B = 7509860434 (mod 9663676416), clock 30, endpoint 903219545 + 1162261467 z. -/
def route1642 : Chain :=
  ⟨⟨7509860434, 9663676416⟩, 30, [], 30⟩

theorem line1642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7509860434 9663676416 :=
  path (face J) hinv route1642 (by decide +kernel)

/-- n = 6519063 (mod 8388608): B = 7509960658 (mod 9663676416), clock 30, endpoint 301077200 + 387420489 z. -/
def route1643 : Chain :=
  ⟨⟨7509960658, 9663676416⟩, 30, [], 30⟩

theorem line1643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7509960658 9663676416 :=
  path (face J) hinv route1643 (by decide +kernel)

/-- n = 6519187 (mod 8388608): B = 7510103506 (mod 9663676416), clock 30, endpoint 33453659 + 43046721 z. -/
def route1644 : Chain :=
  ⟨⟨7510103506, 9663676416⟩, 30, [], 30⟩

theorem line1644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7510103506 9663676416 :=
  path (face J) hinv route1644 (by decide +kernel)

/-- n = 6519384 (mod 8388608): B = 7510330450 (mod 9663676416), clock 30, endpoint 903276074 + 1162261467 z. -/
def route1645 : Chain :=
  ⟨⟨7510330450, 9663676416⟩, 30, [], 30⟩

theorem line1645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7510330450 9663676416 :=
  path (face J) hinv route1645 (by decide +kernel)

/-- n = 6519444 (mod 8388608): B = 7510399570 (mod 9663676416), clock 30, endpoint 903284387 + 1162261467 z. -/
def route1646 : Chain :=
  ⟨⟨7510399570, 9663676416⟩, 30, [], 30⟩

theorem line1646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7510399570 9663676416 :=
  path (face J) hinv route1646 (by decide +kernel)

/-- n = 6519447 (mod 8388608): B = 7510403026 (mod 9663676416), clock 30, endpoint 903284804 + 1162261467 z. -/
def route1647 : Chain :=
  ⟨⟨7510403026, 9663676416⟩, 30, [], 30⟩

theorem line1647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7510403026 9663676416 :=
  path (face J) hinv route1647 (by decide +kernel)

/-- n = 6519508 (mod 8388608): B = 7510473298 (mod 9663676416), clock 30, endpoint 903293255 + 1162261467 z. -/
def route1648 : Chain :=
  ⟨⟨7510473298, 9663676416⟩, 30, [], 30⟩

theorem line1648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7510473298 9663676416 :=
  path (face J) hinv route1648 (by decide +kernel)

/-- n = 6519512 (mod 8388608): B = 7510477906 (mod 9663676416), clock 30, endpoint 2709881426 + 3486784401 z. -/
def route1649 : Chain :=
  ⟨⟨7510477906, 9663676416⟩, 30, [], 30⟩

theorem line1649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7510477906 9663676416 :=
  path (face J) hinv route1649 (by decide +kernel)

/-- n = 6519715 (mod 8388608): B = 7510711762 (mod 9663676416), clock 30, endpoint 301107314 + 387420489 z. -/
def route1650 : Chain :=
  ⟨⟨7510711762, 9663676416⟩, 30, [], 30⟩

theorem line1650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7510711762 9663676416 :=
  path (face J) hinv route1650 (by decide +kernel)

/-- n = 6519926 (mod 8388608): B = 7510954834 (mod 9663676416), clock 30, endpoint 903351170 + 1162261467 z. -/
def route1651 : Chain :=
  ⟨⟨7510954834, 9663676416⟩, 30, [], 30⟩

theorem line1651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7510954834 9663676416 :=
  path (face J) hinv route1651 (by decide +kernel)

/-- n = 6519975 (mod 8388608): B = 7511011282 (mod 9663676416), clock 30, endpoint 301119320 + 387420489 z. -/
def route1652 : Chain :=
  ⟨⟨7511011282, 9663676416⟩, 30, [], 30⟩

theorem line1652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7511011282 9663676416 :=
  path (face J) hinv route1652 (by decide +kernel)

/-- n = 6520279 (mod 8388608): B = 7511361490 (mod 9663676416), clock 30, endpoint 8130600704 + 10460353203 z. -/
def route1653 : Chain :=
  ⟨⟨7511361490, 9663676416⟩, 30, [], 30⟩

theorem line1653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7511361490 9663676416 :=
  path (face J) hinv route1653 (by decide +kernel)

/-- n = 6520302 (mod 8388608): B = 7511387986 (mod 9663676416), clock 30, endpoint 301134422 + 387420489 z. -/
def route1654 : Chain :=
  ⟨⟨7511387986, 9663676416⟩, 30, [], 30⟩

theorem line1654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7511387986 9663676416 :=
  path (face J) hinv route1654 (by decide +kernel)

/-- n = 6520575 (mod 8388608): B = 7511702482 (mod 9663676416), clock 30, endpoint 301147031 + 387420489 z. -/
def route1655 : Chain :=
  ⟨⟨7511702482, 9663676416⟩, 30, [], 30⟩

theorem line1655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7511702482 9663676416 :=
  path (face J) hinv route1655 (by decide +kernel)

/-- n = 6520583 (mod 8388608): B = 7511711698 (mod 9663676416), clock 30, endpoint 301147400 + 387420489 z. -/
def route1656 : Chain :=
  ⟨⟨7511711698, 9663676416⟩, 30, [], 30⟩

theorem line1656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7511711698 9663676416 :=
  path (face J) hinv route1656 (by decide +kernel)

/-- n = 6521261 (mod 8388608): B = 7512492754 (mod 9663676416), clock 30, endpoint 100392905 + 129140163 z. -/
def route1657 : Chain :=
  ⟨⟨7512492754, 9663676416⟩, 30, [], 30⟩

theorem line1657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7512492754 9663676416 :=
  path (face J) hinv route1657 (by decide +kernel)

/-- n = 6521267 (mod 8388608): B = 7512499666 (mod 9663676416), clock 30, endpoint 301178990 + 387420489 z. -/
def route1658 : Chain :=
  ⟨⟨7512499666, 9663676416⟩, 30, [], 30⟩

theorem line1658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7512499666 9663676416 :=
  path (face J) hinv route1658 (by decide +kernel)

/-- n = 6521986 (mod 8388608): B = 7513327954 (mod 9663676416), clock 30, endpoint 8132729285 + 10460353203 z. -/
def route1659 : Chain :=
  ⟨⟨7513327954, 9663676416⟩, 30, [], 30⟩

theorem line1659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7513327954 9663676416 :=
  path (face J) hinv route1659 (by decide +kernel)

/-- n = 6522115 (mod 8388608): B = 7513476562 (mod 9663676416), clock 30, endpoint 903654461 + 1162261467 z. -/
def route1660 : Chain :=
  ⟨⟨7513476562, 9663676416⟩, 30, [], 30⟩

theorem line1660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7513476562 9663676416 :=
  path (face J) hinv route1660 (by decide +kernel)

/-- n = 6522311 (mod 8388608): B = 7513702354 (mod 9663676416), clock 30, endpoint 100409069 + 129140163 z. -/
def route1661 : Chain :=
  ⟨⟨7513702354, 9663676416⟩, 30, [], 30⟩

theorem line1661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7513702354 9663676416 :=
  path (face J) hinv route1661 (by decide +kernel)

/-- n = 6522675 (mod 8388608): B = 7514121682 (mod 9663676416), clock 30, endpoint 903732050 + 1162261467 z. -/
def route1662 : Chain :=
  ⟨⟨7514121682, 9663676416⟩, 30, [], 30⟩

theorem line1662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7514121682 9663676416 :=
  path (face J) hinv route1662 (by decide +kernel)

/-- n = 6522903 (mod 8388608): B = 7514384338 (mod 9663676416), clock 30, endpoint 903763640 + 1162261467 z. -/
def route1663 : Chain :=
  ⟨⟨7514384338, 9663676416⟩, 30, [], 30⟩

theorem line1663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7514384338 9663676416 :=
  path (face J) hinv route1663 (by decide +kernel)

/-- n = 6523303 (mod 8388608): B = 7514845138 (mod 9663676416), clock 30, endpoint 2711457182 + 3486784401 z. -/
def route1664 : Chain :=
  ⟨⟨7514845138, 9663676416⟩, 30, [], 30⟩

theorem line1664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7514845138 9663676416 :=
  path (face J) hinv route1664 (by decide +kernel)

/-- n = 6523855 (mod 8388608): B = 7515481042 (mod 9663676416), clock 30, endpoint 903895544 + 1162261467 z. -/
def route1665 : Chain :=
  ⟨⟨7515481042, 9663676416⟩, 30, [], 30⟩

theorem line1665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7515481042 9663676416 :=
  path (face J) hinv route1665 (by decide +kernel)

/-- n = 6524017 (mod 8388608): B = 7515667666 (mod 9663676416), clock 30, endpoint 903917987 + 1162261467 z. -/
def route1666 : Chain :=
  ⟨⟨7515667666, 9663676416⟩, 30, [], 30⟩

theorem line1666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7515667666 9663676416 :=
  path (face J) hinv route1666 (by decide +kernel)

/-- n = 6524315 (mod 8388608): B = 7516010962 (mod 9663676416), clock 30, endpoint 301319759 + 387420489 z. -/
def route1667 : Chain :=
  ⟨⟨7516010962, 9663676416⟩, 30, [], 30⟩

theorem line1667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7516010962 9663676416 :=
  path (face J) hinv route1667 (by decide +kernel)

/-- n = 6524933 (mod 8388608): B = 7516722898 (mod 9663676416), clock 30, endpoint 100449434 + 129140163 z. -/
def route1668 : Chain :=
  ⟨⟨7516722898, 9663676416⟩, 30, [], 30⟩

theorem line1668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7516722898 9663676416 :=
  path (face J) hinv route1668 (by decide +kernel)

/-- n = 6525275 (mod 8388608): B = 7517116882 (mod 9663676416), clock 30, endpoint 100454699 + 129140163 z. -/
def route1669 : Chain :=
  ⟨⟨7517116882, 9663676416⟩, 30, [], 30⟩

theorem line1669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7517116882 9663676416 :=
  path (face J) hinv route1669 (by decide +kernel)

/-- n = 6525389 (mod 8388608): B = 7517248210 (mod 9663676416), clock 30, endpoint 100456454 + 129140163 z. -/
def route1670 : Chain :=
  ⟨⟨7517248210, 9663676416⟩, 30, [], 30⟩

theorem line1670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7517248210 9663676416 :=
  path (face J) hinv route1670 (by decide +kernel)

/-- n = 6525630 (mod 8388608): B = 7517525842 (mod 9663676416), clock 30, endpoint 301380491 + 387420489 z. -/
def route1671 : Chain :=
  ⟨⟨7517525842, 9663676416⟩, 30, [], 30⟩

theorem line1671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7517525842 9663676416 :=
  path (face J) hinv route1671 (by decide +kernel)

/-- n = 6525685 (mod 8388608): B = 7517589202 (mod 9663676416), clock 30, endpoint 33487004 + 43046721 z. -/
def route1672 : Chain :=
  ⟨⟨7517589202, 9663676416⟩, 30, [], 30⟩

theorem line1672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7517589202 9663676416 :=
  path (face J) hinv route1672 (by decide +kernel)

/-- n = 6525707 (mod 8388608): B = 7517614546 (mod 9663676416), clock 30, endpoint 100461350 + 129140163 z. -/
def route1673 : Chain :=
  ⟨⟨7517614546, 9663676416⟩, 30, [], 30⟩

theorem line1673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7517614546 9663676416 :=
  path (face J) hinv route1673 (by decide +kernel)

/-- n = 6525760 (mod 8388608): B = 7517675602 (mod 9663676416), clock 30, endpoint 904159484 + 1162261467 z. -/
def route1674 : Chain :=
  ⟨⟨7517675602, 9663676416⟩, 30, [], 30⟩

theorem line1674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7517675602 9663676416 :=
  path (face J) hinv route1674 (by decide +kernel)

/-- n = 6526350 (mod 8388608): B = 7518355282 (mod 9663676416), clock 30, endpoint 2712723689 + 3486784401 z. -/
def route1675 : Chain :=
  ⟨⟨7518355282, 9663676416⟩, 30, [], 30⟩

theorem line1675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7518355282 9663676416 :=
  path (face J) hinv route1675 (by decide +kernel)

/-- n = 6526466 (mod 8388608): B = 7518488914 (mod 9663676416), clock 30, endpoint 301419101 + 387420489 z. -/
def route1676 : Chain :=
  ⟨⟨7518488914, 9663676416⟩, 30, [], 30⟩

theorem line1676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7518488914 9663676416 :=
  path (face J) hinv route1676 (by decide +kernel)

/-- n = 6526705 (mod 8388608): B = 7518764242 (mod 9663676416), clock 30, endpoint 904290419 + 1162261467 z. -/
def route1677 : Chain :=
  ⟨⟨7518764242, 9663676416⟩, 30, [], 30⟩

theorem line1677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7518764242 9663676416 :=
  path (face J) hinv route1677 (by decide +kernel)

/-- n = 6526808 (mod 8388608): B = 7518882898 (mod 9663676416), clock 30, endpoint 301434896 + 387420489 z. -/
def route1678 : Chain :=
  ⟨⟨7518882898, 9663676416⟩, 30, [], 30⟩

theorem line1678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7518882898 9663676416 :=
  path (face J) hinv route1678 (by decide +kernel)

/-- n = 6526830 (mod 8388608): B = 7518908242 (mod 9663676416), clock 30, endpoint 904307735 + 1162261467 z. -/
def route1679 : Chain :=
  ⟨⟨7518908242, 9663676416⟩, 30, [], 30⟩

theorem line1679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7518908242 9663676416 :=
  path (face J) hinv route1679 (by decide +kernel)

/-- n = 6526838 (mod 8388608): B = 7518917458 (mod 9663676416), clock 30, endpoint 301436282 + 387420489 z. -/
def route1680 : Chain :=
  ⟨⟨7518917458, 9663676416⟩, 30, [], 30⟩

theorem line1680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7518917458 9663676416 :=
  path (face J) hinv route1680 (by decide +kernel)

/-- n = 6527302 (mod 8388608): B = 7519451986 (mod 9663676416), clock 30, endpoint 301457711 + 387420489 z. -/
def route1681 : Chain :=
  ⟨⟨7519451986, 9663676416⟩, 30, [], 30⟩

theorem line1681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7519451986 9663676416 :=
  path (face J) hinv route1681 (by decide +kernel)

/-- n = 6527395 (mod 8388608): B = 7519559122 (mod 9663676416), clock 30, endpoint 33495779 + 43046721 z. -/
def route1682 : Chain :=
  ⟨⟨7519559122, 9663676416⟩, 30, [], 30⟩

theorem line1682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7519559122 9663676416 :=
  path (face J) hinv route1682 (by decide +kernel)

/-- n = 6527416 (mod 8388608): B = 7519583314 (mod 9663676416), clock 30, endpoint 301462976 + 387420489 z. -/
def route1683 : Chain :=
  ⟨⟨7519583314, 9663676416⟩, 30, [], 30⟩

theorem line1683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7519583314 9663676416 :=
  path (face J) hinv route1683 (by decide +kernel)

/-- n = 6527443 (mod 8388608): B = 7519614418 (mod 9663676416), clock 30, endpoint 904392668 + 1162261467 z. -/
def route1684 : Chain :=
  ⟨⟨7519614418, 9663676416⟩, 30, [], 30⟩

theorem line1684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7519614418 9663676416 :=
  path (face J) hinv route1684 (by decide +kernel)

/-- n = 6527534 (mod 8388608): B = 7519719250 (mod 9663676416), clock 30, endpoint 904405277 + 1162261467 z. -/
def route1685 : Chain :=
  ⟨⟨7519719250, 9663676416⟩, 30, [], 30⟩

theorem line1685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7519719250 9663676416 :=
  path (face J) hinv route1685 (by decide +kernel)

/-- n = 6527796 (mod 8388608): B = 7520021074 (mod 9663676416), clock 30, endpoint 301480526 + 387420489 z. -/
def route1686 : Chain :=
  ⟨⟨7520021074, 9663676416⟩, 30, [], 30⟩

theorem line1686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7520021074 9663676416 :=
  path (face J) hinv route1686 (by decide +kernel)

/-- n = 6528051 (mod 8388608): B = 7520314834 (mod 9663676416), clock 30, endpoint 904476908 + 1162261467 z. -/
def route1687 : Chain :=
  ⟨⟨7520314834, 9663676416⟩, 30, [], 30⟩

theorem line1687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7520314834 9663676416 :=
  path (face J) hinv route1687 (by decide +kernel)

/-- n = 6528279 (mod 8388608): B = 7520577490 (mod 9663676416), clock 30, endpoint 904508498 + 1162261467 z. -/
def route1688 : Chain :=
  ⟨⟨7520577490, 9663676416⟩, 30, [], 30⟩

theorem line1688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7520577490 9663676416 :=
  path (face J) hinv route1688 (by decide +kernel)

/-- n = 6528435 (mod 8388608): B = 7520757202 (mod 9663676416), clock 30, endpoint 2713590335 + 3486784401 z. -/
def route1689 : Chain :=
  ⟨⟨7520757202, 9663676416⟩, 30, [], 30⟩

theorem line1689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7520757202 9663676416 :=
  path (face J) hinv route1689 (by decide +kernel)

/-- n = 6528991 (mod 8388608): B = 7521397714 (mod 9663676416), clock 30, endpoint 904607147 + 1162261467 z. -/
def route1690 : Chain :=
  ⟨⟨7521397714, 9663676416⟩, 30, [], 30⟩

theorem line1690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7521397714 9663676416 :=
  path (face J) hinv route1690 (by decide +kernel)

/-- n = 6529043 (mod 8388608): B = 7521457618 (mod 9663676416), clock 30, endpoint 2713843055 + 3486784401 z. -/
def route1691 : Chain :=
  ⟨⟨7521457618, 9663676416⟩, 30, [], 30⟩

theorem line1691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7521457618 9663676416 :=
  path (face J) hinv route1691 (by decide +kernel)

/-- n = 6529949 (mod 8388608): B = 7522501330 (mod 9663676416), clock 30, endpoint 100526654 + 129140163 z. -/
def route1692 : Chain :=
  ⟨⟨7522501330, 9663676416⟩, 30, [], 30⟩

theorem line1692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7522501330 9663676416 :=
  path (face J) hinv route1692 (by decide +kernel)

/-- n = 6530289 (mod 8388608): B = 7522893010 (mod 9663676416), clock 30, endpoint 301595663 + 387420489 z. -/
def route1693 : Chain :=
  ⟨⟨7522893010, 9663676416⟩, 30, [], 30⟩

theorem line1693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7522893010 9663676416 :=
  path (face J) hinv route1693 (by decide +kernel)

/-- n = 6530306 (mod 8388608): B = 7522912594 (mod 9663676416), clock 30, endpoint 904789343 + 1162261467 z. -/
def route1694 : Chain :=
  ⟨⟨7522912594, 9663676416⟩, 30, [], 30⟩

theorem line1694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7522912594 9663676416 :=
  path (face J) hinv route1694 (by decide +kernel)

/-- n = 6530382 (mod 8388608): B = 7523000146 (mod 9663676416), clock 30, endpoint 904799873 + 1162261467 z. -/
def route1695 : Chain :=
  ⟨⟨7523000146, 9663676416⟩, 30, [], 30⟩

theorem line1695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7523000146 9663676416 :=
  path (face J) hinv route1695 (by decide +kernel)

/-- n = 6530479 (mod 8388608): B = 7523111890 (mod 9663676416), clock 30, endpoint 301604438 + 387420489 z. -/
def route1696 : Chain :=
  ⟨⟨7523111890, 9663676416⟩, 30, [], 30⟩

theorem line1696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7523111890 9663676416 :=
  path (face J) hinv route1696 (by decide +kernel)

/-- n = 6530702 (mod 8388608): B = 7523368786 (mod 9663676416), clock 30, endpoint 100538246 + 129140163 z. -/
def route1697 : Chain :=
  ⟨⟨7523368786, 9663676416⟩, 30, [], 30⟩

theorem line1697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7523368786 9663676416 :=
  path (face J) hinv route1697 (by decide +kernel)

/-- n = 6530707 (mod 8388608): B = 7523374546 (mod 9663676416), clock 30, endpoint 301614968 + 387420489 z. -/
def route1698 : Chain :=
  ⟨⟨7523374546, 9663676416⟩, 30, [], 30⟩

theorem line1698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7523374546 9663676416 :=
  path (face J) hinv route1698 (by decide +kernel)

/-- n = 6531279 (mod 8388608): B = 7524033490 (mod 9663676416), clock 30, endpoint 100547129 + 129140163 z. -/
def route1699 : Chain :=
  ⟨⟨7524033490, 9663676416⟩, 30, [], 30⟩

theorem line1699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7524033490 9663676416 :=
  path (face J) hinv route1699 (by decide +kernel)

/-- n = 6531941 (mod 8388608): B = 7524796114 (mod 9663676416), clock 30, endpoint 33519107 + 43046721 z. -/
def route1700 : Chain :=
  ⟨⟨7524796114, 9663676416⟩, 30, [], 30⟩

theorem line1700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7524796114 9663676416 :=
  path (face J) hinv route1700 (by decide +kernel)

/-- n = 6532245 (mod 8388608): B = 7525146322 (mod 9663676416), clock 30, endpoint 11173556 + 14348907 z. -/
def route1701 : Chain :=
  ⟨⟨7525146322, 9663676416⟩, 30, [], 30⟩

theorem line1701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7525146322 9663676416 :=
  path (face J) hinv route1701 (by decide +kernel)

/-- n = 6532336 (mod 8388608): B = 7525251154 (mod 9663676416), clock 30, endpoint 100563401 + 129140163 z. -/
def route1702 : Chain :=
  ⟨⟨7525251154, 9663676416⟩, 30, [], 30⟩

theorem line1702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7525251154 9663676416 :=
  path (face J) hinv route1702 (by decide +kernel)

/-- n = 6532482 (mod 8388608): B = 7525419346 (mod 9663676416), clock 30, endpoint 2715272498 + 3486784401 z. -/
def route1703 : Chain :=
  ⟨⟨7525419346, 9663676416⟩, 30, [], 30⟩

theorem line1703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7525419346 9663676416 :=
  path (face J) hinv route1703 (by decide +kernel)

/-- n = 6532562 (mod 8388608): B = 7525511506 (mod 9663676416), clock 30, endpoint 2715305753 + 3486784401 z. -/
def route1704 : Chain :=
  ⟨⟨7525511506, 9663676416⟩, 30, [], 30⟩

theorem line1704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7525511506 9663676416 :=
  path (face J) hinv route1704 (by decide +kernel)

/-- n = 6532678 (mod 8388608): B = 7525645138 (mod 9663676416), clock 30, endpoint 100568666 + 129140163 z. -/
def route1705 : Chain :=
  ⟨⟨7525645138, 9663676416⟩, 30, [], 30⟩

theorem line1705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7525645138 9663676416 :=
  path (face J) hinv route1705 (by decide +kernel)

/-- n = 6533246 (mod 8388608): B = 7526299474 (mod 9663676416), clock 30, endpoint 2715590063 + 3486784401 z. -/
def route1706 : Chain :=
  ⟨⟨7526299474, 9663676416⟩, 30, [], 30⟩

theorem line1706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7526299474 9663676416 :=
  path (face J) hinv route1706 (by decide +kernel)

/-- n = 6533395 (mod 8388608): B = 7526471122 (mod 9663676416), clock 30, endpoint 301739114 + 387420489 z. -/
def route1707 : Chain :=
  ⟨⟨7526471122, 9663676416⟩, 30, [], 30⟩

theorem line1707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7526471122 9663676416 :=
  path (face J) hinv route1707 (by decide +kernel)

/-- n = 6533495 (mod 8388608): B = 7526586322 (mod 9663676416), clock 30, endpoint 301743731 + 387420489 z. -/
def route1708 : Chain :=
  ⟨⟨7526586322, 9663676416⟩, 30, [], 30⟩

theorem line1708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7526586322 9663676416 :=
  path (face J) hinv route1708 (by decide +kernel)

/-- n = 6533641 (mod 8388608): B = 7526754514 (mod 9663676416), clock 30, endpoint 301750472 + 387420489 z. -/
def route1709 : Chain :=
  ⟨⟨7526754514, 9663676416⟩, 30, [], 30⟩

theorem line1709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7526754514 9663676416 :=
  path (face J) hinv route1709 (by decide +kernel)

/-- n = 6533651 (mod 8388608): B = 7526766034 (mod 9663676416), clock 30, endpoint 33527882 + 43046721 z. -/
def route1710 : Chain :=
  ⟨⟨7526766034, 9663676416⟩, 30, [], 30⟩

theorem line1710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7526766034 9663676416 :=
  path (face J) hinv route1710 (by decide +kernel)

/-- n = 6533683 (mod 8388608): B = 7526802898 (mod 9663676416), clock 30, endpoint 905257235 + 1162261467 z. -/
def route1711 : Chain :=
  ⟨⟨7526802898, 9663676416⟩, 30, [], 30⟩

theorem line1711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7526802898 9663676416 :=
  path (face J) hinv route1711 (by decide +kernel)

/-- n = 6533787 (mod 8388608): B = 7526922706 (mod 9663676416), clock 30, endpoint 100585739 + 129140163 z. -/
def route1712 : Chain :=
  ⟨⟨7526922706, 9663676416⟩, 30, [], 30⟩

theorem line1712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7526922706 9663676416 :=
  path (face J) hinv route1712 (by decide +kernel)

/-- n = 6534059 (mod 8388608): B = 7527236050 (mod 9663676416), clock 30, endpoint 301769777 + 387420489 z. -/
def route1713 : Chain :=
  ⟨⟨7527236050, 9663676416⟩, 30, [], 30⟩

theorem line1713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7527236050 9663676416 :=
  path (face J) hinv route1713 (by decide +kernel)

/-- n = 6534063 (mod 8388608): B = 7527240658 (mod 9663676416), clock 30, endpoint 905309885 + 1162261467 z. -/
def route1714 : Chain :=
  ⟨⟨7527240658, 9663676416⟩, 30, [], 30⟩

theorem line1714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7527240658 9663676416 :=
  path (face J) hinv route1714 (by decide +kernel)

/-- n = 6534211 (mod 8388608): B = 7527411154 (mod 9663676416), clock 30, endpoint 301776797 + 387420489 z. -/
def route1715 : Chain :=
  ⟨⟨7527411154, 9663676416⟩, 30, [], 30⟩

theorem line1715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7527411154 9663676416 :=
  path (face J) hinv route1715 (by decide +kernel)

/-- n = 6534481 (mod 8388608): B = 7527722194 (mod 9663676416), clock 30, endpoint 905367800 + 1162261467 z. -/
def route1716 : Chain :=
  ⟨⟨7527722194, 9663676416⟩, 30, [], 30⟩

theorem line1716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7527722194 9663676416 :=
  path (face J) hinv route1716 (by decide +kernel)

/-- n = 6534705 (mod 8388608): B = 7527980242 (mod 9663676416), clock 30, endpoint 301799612 + 387420489 z. -/
def route1717 : Chain :=
  ⟨⟨7527980242, 9663676416⟩, 30, [], 30⟩

theorem line1717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7527980242 9663676416 :=
  path (face J) hinv route1717 (by decide +kernel)

/-- n = 6534808 (mod 8388608): B = 7528098898 (mod 9663676416), clock 30, endpoint 905413106 + 1162261467 z. -/
def route1718 : Chain :=
  ⟨⟨7528098898, 9663676416⟩, 30, [], 30⟩

theorem line1718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7528098898 9663676416 :=
  path (face J) hinv route1718 (by decide +kernel)

/-- n = 6534895 (mod 8388608): B = 7528199122 (mod 9663676416), clock 30, endpoint 301808387 + 387420489 z. -/
def route1719 : Chain :=
  ⟨⟨7528199122, 9663676416⟩, 30, [], 30⟩

theorem line1719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7528199122 9663676416 :=
  path (face J) hinv route1719 (by decide +kernel)

/-- n = 6534981 (mod 8388608): B = 7528298194 (mod 9663676416), clock 30, endpoint 11178236 + 14348907 z. -/
def route1720 : Chain :=
  ⟨⟨7528298194, 9663676416⟩, 30, [], 30⟩

theorem line1720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7528298194 9663676416 :=
  path (face J) hinv route1720 (by decide +kernel)

/-- n = 6535033 (mod 8388608): B = 7528358098 (mod 9663676416), clock 30, endpoint 33534974 + 43046721 z. -/
def route1721 : Chain :=
  ⟨⟨7528358098, 9663676416⟩, 30, [], 30⟩

theorem line1721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7528358098 9663676416 :=
  path (face J) hinv route1721 (by decide +kernel)

/-- n = 6535682 (mod 8388608): B = 7529105746 (mod 9663676416), clock 30, endpoint 905534201 + 1162261467 z. -/
def route1722 : Chain :=
  ⟨⟨7529105746, 9663676416⟩, 30, [], 30⟩

theorem line1722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7529105746 9663676416 :=
  path (face J) hinv route1722 (by decide +kernel)

/-- n = 6535769 (mod 8388608): B = 7529205970 (mod 9663676416), clock 30, endpoint 301848752 + 387420489 z. -/
def route1723 : Chain :=
  ⟨⟨7529205970, 9663676416⟩, 30, [], 30⟩

theorem line1723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7529205970 9663676416 :=
  path (face J) hinv route1723 (by decide +kernel)

/-- n = 6535838 (mod 8388608): B = 7529285458 (mod 9663676416), clock 30, endpoint 2716667444 + 3486784401 z. -/
def route1724 : Chain :=
  ⟨⟨7529285458, 9663676416⟩, 30, [], 30⟩

theorem line1724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7529285458 9663676416 :=
  path (face J) hinv route1724 (by decide +kernel)

/-- n = 6535931 (mod 8388608): B = 7529392594 (mod 9663676416), clock 30, endpoint 33539582 + 43046721 z. -/
def route1725 : Chain :=
  ⟨⟨7529392594, 9663676416⟩, 30, [], 30⟩

theorem line1725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7529392594 9663676416 :=
  path (face J) hinv route1725 (by decide +kernel)

/-- n = 6536513 (mod 8388608): B = 7530063058 (mod 9663676416), clock 30, endpoint 905649338 + 1162261467 z. -/
def route1726 : Chain :=
  ⟨⟨7530063058, 9663676416⟩, 30, [], 30⟩

theorem line1726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7530063058 9663676416 :=
  path (face J) hinv route1726 (by decide +kernel)

/-- n = 6536643 (mod 8388608): B = 7530212818 (mod 9663676416), clock 30, endpoint 301889117 + 387420489 z. -/
def route1727 : Chain :=
  ⟨⟨7530212818, 9663676416⟩, 30, [], 30⟩

theorem line1727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7530212818 9663676416 :=
  path (face J) hinv route1727 (by decide +kernel)

/-- n = 6537011 (mod 8388608): B = 7530636754 (mod 9663676416), clock 30, endpoint 2717155010 + 3486784401 z. -/
def route1728 : Chain :=
  ⟨⟨7530636754, 9663676416⟩, 30, [], 30⟩

theorem line1728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7530636754 9663676416 :=
  path (face J) hinv route1728 (by decide +kernel)

/-- n = 6537065 (mod 8388608): B = 7530698962 (mod 9663676416), clock 30, endpoint 905725820 + 1162261467 z. -/
def route1729 : Chain :=
  ⟨⟨7530698962, 9663676416⟩, 30, [], 30⟩

theorem line1729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7530698962 9663676416 :=
  path (face J) hinv route1729 (by decide +kernel)

/-- n = 6537299 (mod 8388608): B = 7530968530 (mod 9663676416), clock 30, endpoint 33546602 + 43046721 z. -/
def route1730 : Chain :=
  ⟨⟨7530968530, 9663676416⟩, 30, [], 30⟩

theorem line1730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7530968530 9663676416 :=
  path (face J) hinv route1730 (by decide +kernel)

/-- n = 6537669 (mod 8388608): B = 7531394770 (mod 9663676416), clock 30, endpoint 301936502 + 387420489 z. -/
def route1731 : Chain :=
  ⟨⟨7531394770, 9663676416⟩, 30, [], 30⟩

theorem line1731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7531394770 9663676416 :=
  path (face J) hinv route1731 (by decide +kernel)

/-- n = 6537763 (mod 8388608): B = 7531503058 (mod 9663676416), clock 30, endpoint 100646948 + 129140163 z. -/
def route1732 : Chain :=
  ⟨⟨7531503058, 9663676416⟩, 30, [], 30⟩

theorem line1732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7531503058 9663676416 :=
  path (face J) hinv route1732 (by decide +kernel)

/-- n = 6538575 (mod 8388608): B = 7532438482 (mod 9663676416), clock 30, endpoint 100659449 + 129140163 z. -/
def route1733 : Chain :=
  ⟨⟨7532438482, 9663676416⟩, 30, [], 30⟩

theorem line1733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7532438482 9663676416 :=
  path (face J) hinv route1733 (by decide +kernel)

/-- n = 6538661 (mod 8388608): B = 7532537554 (mod 9663676416), clock 30, endpoint 905946950 + 1162261467 z. -/
def route1734 : Chain :=
  ⟨⟨7532537554, 9663676416⟩, 30, [], 30⟩

theorem line1734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7532537554 9663676416 :=
  path (face J) hinv route1734 (by decide +kernel)

/-- n = 6539059 (mod 8388608): B = 7532996050 (mod 9663676416), clock 30, endpoint 2718006275 + 3486784401 z. -/
def route1735 : Chain :=
  ⟨⟨7532996050, 9663676416⟩, 30, [], 30⟩

theorem line1735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7532996050 9663676416 :=
  path (face J) hinv route1735 (by decide +kernel)

/-- n = 6539110 (mod 8388608): B = 7533054802 (mod 9663676416), clock 30, endpoint 8154082424 + 10460353203 z. -/
def route1736 : Chain :=
  ⟨⟨7533054802, 9663676416⟩, 30, [], 30⟩

theorem line1736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7533054802 9663676416 :=
  path (face J) hinv route1736 (by decide +kernel)

/-- n = 6539699 (mod 8388608): B = 7533733330 (mod 9663676416), clock 30, endpoint 2718272297 + 3486784401 z. -/
def route1737 : Chain :=
  ⟨⟨7533733330, 9663676416⟩, 30, [], 30⟩

theorem line1737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7533733330 9663676416 :=
  path (face J) hinv route1737 (by decide +kernel)

/-- n = 6539733 (mod 8388608): B = 7533772498 (mod 9663676416), clock 30, endpoint 906095477 + 1162261467 z. -/
def route1738 : Chain :=
  ⟨⟨7533772498, 9663676416⟩, 30, [], 30⟩

theorem line1738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7533772498 9663676416 :=
  path (face J) hinv route1738 (by decide +kernel)

/-- n = 6540274 (mod 8388608): B = 7534395730 (mod 9663676416), clock 30, endpoint 2718511298 + 3486784401 z. -/
def route1739 : Chain :=
  ⟨⟨7534395730, 9663676416⟩, 30, [], 30⟩

theorem line1739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7534395730 9663676416 :=
  path (face J) hinv route1739 (by decide +kernel)

/-- n = 6540861 (mod 8388608): B = 7535071954 (mod 9663676416), clock 30, endpoint 33564881 + 43046721 z. -/
def route1740 : Chain :=
  ⟨⟨7535071954, 9663676416⟩, 30, [], 30⟩

theorem line1740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7535071954 9663676416 :=
  path (face J) hinv route1740 (by decide +kernel)

/-- n = 6540891 (mod 8388608): B = 7535106514 (mod 9663676416), clock 30, endpoint 302085308 + 387420489 z. -/
def route1741 : Chain :=
  ⟨⟨7535106514, 9663676416⟩, 30, [], 30⟩

theorem line1741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7535106514 9663676416 :=
  path (face J) hinv route1741 (by decide +kernel)

/-- n = 6541454 (mod 8388608): B = 7535755090 (mod 9663676416), clock 30, endpoint 302111309 + 387420489 z. -/
def route1742 : Chain :=
  ⟨⟨7535755090, 9663676416⟩, 30, [], 30⟩

theorem line1742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7535755090 9663676416 :=
  path (face J) hinv route1742 (by decide +kernel)

/-- n = 6541575 (mod 8388608): B = 7535894482 (mod 9663676416), clock 30, endpoint 302116898 + 387420489 z. -/
def route1743 : Chain :=
  ⟨⟨7535894482, 9663676416⟩, 30, [], 30⟩

theorem line1743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7535894482 9663676416 :=
  path (face J) hinv route1743 (by decide +kernel)

/-- n = 6541656 (mod 8388608): B = 7535987794 (mod 9663676416), clock 30, endpoint 906361913 + 1162261467 z. -/
def route1744 : Chain :=
  ⟨⟨7535987794, 9663676416⟩, 30, [], 30⟩

theorem line1744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7535987794 9663676416 :=
  path (face J) hinv route1744 (by decide +kernel)

/-- n = 6541872 (mod 8388608): B = 7536236626 (mod 9663676416), clock 30, endpoint 302130614 + 387420489 z. -/
def route1745 : Chain :=
  ⟨⟨7536236626, 9663676416⟩, 30, [], 30⟩

theorem line1745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7536236626 9663676416 :=
  path (face J) hinv route1745 (by decide +kernel)

/-- n = 6542184 (mod 8388608): B = 7536596050 (mod 9663676416), clock 30, endpoint 302145023 + 387420489 z. -/
def route1746 : Chain :=
  ⟨⟨7536596050, 9663676416⟩, 30, [], 30⟩

theorem line1746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7536596050 9663676416 :=
  path (face J) hinv route1746 (by decide +kernel)

/-- n = 6542568 (mod 8388608): B = 7537038418 (mod 9663676416), clock 30, endpoint 906488273 + 1162261467 z. -/
def route1747 : Chain :=
  ⟨⟨7537038418, 9663676416⟩, 30, [], 30⟩

theorem line1747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7537038418 9663676416 :=
  path (face J) hinv route1747 (by decide +kernel)

/-- n = 6542682 (mod 8388608): B = 7537169746 (mod 9663676416), clock 30, endpoint 2719512200 + 3486784401 z. -/
def route1748 : Chain :=
  ⟨⟨7537169746, 9663676416⟩, 30, [], 30⟩

theorem line1748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7537169746 9663676416 :=
  path (face J) hinv route1748 (by decide +kernel)

/-- n = 6542705 (mod 8388608): B = 7537196242 (mod 9663676416), clock 30, endpoint 906507254 + 1162261467 z. -/
def route1749 : Chain :=
  ⟨⟨7537196242, 9663676416⟩, 30, [], 30⟩

theorem line1749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7537196242 9663676416 :=
  path (face J) hinv route1749 (by decide +kernel)

/-- n = 6543096 (mod 8388608): B = 7537646674 (mod 9663676416), clock 30, endpoint 302187143 + 387420489 z. -/
def route1750 : Chain :=
  ⟨⟨7537646674, 9663676416⟩, 30, [], 30⟩

theorem line1750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7537646674 9663676416 :=
  path (face J) hinv route1750 (by decide +kernel)

/-- n = 6543480 (mod 8388608): B = 7538089042 (mod 9663676416), clock 30, endpoint 906614633 + 1162261467 z. -/
def route1751 : Chain :=
  ⟨⟨7538089042, 9663676416⟩, 30, [], 30⟩

theorem line1751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7538089042 9663676416 :=
  path (face J) hinv route1751 (by decide +kernel)

/-- n = 6543773 (mod 8388608): B = 7538426578 (mod 9663676416), clock 30, endpoint 11193275 + 14348907 z. -/
def route1752 : Chain :=
  ⟨⟨7538426578, 9663676416⟩, 30, [], 30⟩

theorem line1752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7538426578 9663676416 :=
  path (face J) hinv route1752 (by decide +kernel)

/-- n = 6543909 (mod 8388608): B = 7538583250 (mod 9663676416), clock 30, endpoint 302224691 + 387420489 z. -/
def route1753 : Chain :=
  ⟨⟨7538583250, 9663676416⟩, 30, [], 30⟩

theorem line1753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7538583250 9663676416 :=
  path (face J) hinv route1753 (by decide +kernel)

/-- n = 6543911 (mod 8388608): B = 7538585554 (mod 9663676416), clock 30, endpoint 906674348 + 1162261467 z. -/
def route1754 : Chain :=
  ⟨⟨7538585554, 9663676416⟩, 30, [], 30⟩

theorem line1754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7538585554 9663676416 :=
  path (face J) hinv route1754 (by decide +kernel)

/-- n = 6544198 (mod 8388608): B = 7538916178 (mod 9663676416), clock 30, endpoint 302238038 + 387420489 z. -/
def route1755 : Chain :=
  ⟨⟨7538916178, 9663676416⟩, 30, [], 30⟩

theorem line1755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7538916178 9663676416 :=
  path (face J) hinv route1755 (by decide +kernel)

/-- n = 6545508 (mod 8388608): B = 7540425298 (mod 9663676416), clock 30, endpoint 100766180 + 129140163 z. -/
def route1756 : Chain :=
  ⟨⟨7540425298, 9663676416⟩, 30, [], 30⟩

theorem line1756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7540425298 9663676416 :=
  path (face J) hinv route1756 (by decide +kernel)

/-- n = 6546464 (mod 8388608): B = 7541526610 (mod 9663676416), clock 30, endpoint 907028072 + 1162261467 z. -/
def route1757 : Chain :=
  ⟨⟨7541526610, 9663676416⟩, 30, [], 30⟩

theorem line1757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7541526610 9663676416 :=
  path (face J) hinv route1757 (by decide +kernel)

/-- n = 6546615 (mod 8388608): B = 7541700562 (mod 9663676416), clock 30, endpoint 8163440939 + 10460353203 z. -/
def route1758 : Chain :=
  ⟨⟨7541700562, 9663676416⟩, 30, [], 30⟩

theorem line1758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7541700562 9663676416 :=
  path (face J) hinv route1758 (by decide +kernel)

/-- n = 6546690 (mod 8388608): B = 7541786962 (mod 9663676416), clock 30, endpoint 2721178154 + 3486784401 z. -/
def route1759 : Chain :=
  ⟨⟨7541786962, 9663676416⟩, 30, [], 30⟩

theorem line1759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7541786962 9663676416 :=
  path (face J) hinv route1759 (by decide +kernel)

/-- n = 6546990 (mod 8388608): B = 7542132562 (mod 9663676416), clock 30, endpoint 100788995 + 129140163 z. -/
def route1760 : Chain :=
  ⟨⟨7542132562, 9663676416⟩, 30, [], 30⟩

theorem line1760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7542132562 9663676416 :=
  path (face J) hinv route1760 (by decide +kernel)

/-- n = 6547102 (mod 8388608): B = 7542261586 (mod 9663676416), clock 30, endpoint 2721349406 + 3486784401 z. -/
def route1761 : Chain :=
  ⟨⟨7542261586, 9663676416⟩, 30, [], 30⟩

theorem line1761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7542261586 9663676416 :=
  path (face J) hinv route1761 (by decide +kernel)

/-- n = 6547256 (mod 8388608): B = 7542438994 (mod 9663676416), clock 30, endpoint 100793090 + 129140163 z. -/
def route1762 : Chain :=
  ⟨⟨7542438994, 9663676416⟩, 30, [], 30⟩

theorem line1762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7542438994 9663676416 :=
  path (face J) hinv route1762 (by decide +kernel)

/-- n = 6548077 (mod 8388608): B = 7543384786 (mod 9663676416), clock 30, endpoint 11200637 + 14348907 z. -/
def route1763 : Chain :=
  ⟨⟨7543384786, 9663676416⟩, 30, [], 30⟩

theorem line1763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7543384786 9663676416 :=
  path (face J) hinv route1763 (by decide +kernel)

/-- n = 6548234 (mod 8388608): B = 7543565650 (mod 9663676416), clock 30, endpoint 302424437 + 387420489 z. -/
def route1764 : Chain :=
  ⟨⟨7543565650, 9663676416⟩, 30, [], 30⟩

theorem line1764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7543565650 9663676416 :=
  path (face J) hinv route1764 (by decide +kernel)

/-- n = 6548466 (mod 8388608): B = 7543832914 (mod 9663676416), clock 30, endpoint 2721916361 + 3486784401 z. -/
def route1765 : Chain :=
  ⟨⟨7543832914, 9663676416⟩, 30, [], 30⟩

theorem line1765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7543832914 9663676416 :=
  path (face J) hinv route1765 (by decide +kernel)

/-- n = 6549087 (mod 8388608): B = 7544548306 (mod 9663676416), clock 30, endpoint 907391495 + 1162261467 z. -/
def route1766 : Chain :=
  ⟨⟨7544548306, 9663676416⟩, 30, [], 30⟩

theorem line1766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7544548306 9663676416 :=
  path (face J) hinv route1766 (by decide +kernel)

/-- n = 6549210 (mod 8388608): B = 7544690002 (mod 9663676416), clock 30, endpoint 2722225610 + 3486784401 z. -/
def route1767 : Chain :=
  ⟨⟨7544690002, 9663676416⟩, 30, [], 30⟩

theorem line1767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7544690002 9663676416 :=
  path (face J) hinv route1767 (by decide +kernel)

/-- n = 6549262 (mod 8388608): B = 7544749906 (mod 9663676416), clock 30, endpoint 33607991 + 43046721 z. -/
def route1768 : Chain :=
  ⟨⟨7544749906, 9663676416⟩, 30, [], 30⟩

theorem line1768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7544749906 9663676416 :=
  path (face J) hinv route1768 (by decide +kernel)

/-- n = 6549287 (mod 8388608): B = 7544778706 (mod 9663676416), clock 30, endpoint 907419206 + 1162261467 z. -/
def route1769 : Chain :=
  ⟨⟨7544778706, 9663676416⟩, 30, [], 30⟩

theorem line1769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7544778706 9663676416 :=
  path (face J) hinv route1769 (by decide +kernel)

/-- n = 6549327 (mod 8388608): B = 7544824786 (mod 9663676416), clock 30, endpoint 302474918 + 387420489 z. -/
def route1770 : Chain :=
  ⟨⟨7544824786, 9663676416⟩, 30, [], 30⟩

theorem line1770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7544824786 9663676416 :=
  path (face J) hinv route1770 (by decide +kernel)

/-- n = 6549829 (mod 8388608): B = 7545403090 (mod 9663676416), clock 30, endpoint 11203634 + 14348907 z. -/
def route1771 : Chain :=
  ⟨⟨7545403090, 9663676416⟩, 30, [], 30⟩

theorem line1771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7545403090 9663676416 :=
  path (face J) hinv route1771 (by decide +kernel)

/-- n = 6549940 (mod 8388608): B = 7545530962 (mod 9663676416), clock 30, endpoint 907509683 + 1162261467 z. -/
def route1772 : Chain :=
  ⟨⟨7545530962, 9663676416⟩, 30, [], 30⟩

theorem line1772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7545530962 9663676416 :=
  path (face J) hinv route1772 (by decide +kernel)

/-- n = 6550043 (mod 8388608): B = 7545649618 (mod 9663676416), clock 30, endpoint 302507984 + 387420489 z. -/
def route1773 : Chain :=
  ⟨⟨7545649618, 9663676416⟩, 30, [], 30⟩

theorem line1773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7545649618 9663676416 :=
  path (face J) hinv route1773 (by decide +kernel)

/-- n = 6550111 (mod 8388608): B = 7545727954 (mod 9663676416), clock 30, endpoint 302511125 + 387420489 z. -/
def route1774 : Chain :=
  ⟨⟨7545727954, 9663676416⟩, 30, [], 30⟩

theorem line1774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7545727954 9663676416 :=
  path (face J) hinv route1774 (by decide +kernel)

/-- n = 6550271 (mod 8388608): B = 7545912274 (mod 9663676416), clock 30, endpoint 302518514 + 387420489 z. -/
def route1775 : Chain :=
  ⟨⟨7545912274, 9663676416⟩, 30, [], 30⟩

theorem line1775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7545912274 9663676416 :=
  path (face J) hinv route1775 (by decide +kernel)

/-- n = 6550531 (mod 8388608): B = 7546211794 (mod 9663676416), clock 30, endpoint 100843508 + 129140163 z. -/
def route1776 : Chain :=
  ⟨⟨7546211794, 9663676416⟩, 30, [], 30⟩

theorem line1776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7546211794 9663676416 :=
  path (face J) hinv route1776 (by decide +kernel)

/-- n = 6550678 (mod 8388608): B = 7546381138 (mod 9663676416), clock 30, endpoint 907611932 + 1162261467 z. -/
def route1777 : Chain :=
  ⟨⟨7546381138, 9663676416⟩, 30, [], 30⟩

theorem line1777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7546381138 9663676416 :=
  path (face J) hinv route1777 (by decide +kernel)

/-- n = 6551091 (mod 8388608): B = 7546856914 (mod 9663676416), clock 30, endpoint 907669154 + 1162261467 z. -/
def route1778 : Chain :=
  ⟨⟨7546856914, 9663676416⟩, 30, [], 30⟩

theorem line1778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7546856914 9663676416 :=
  path (face J) hinv route1778 (by decide +kernel)

/-- n = 6551107 (mod 8388608): B = 7546875346 (mod 9663676416), clock 30, endpoint 302557124 + 387420489 z. -/
def route1779 : Chain :=
  ⟨⟨7546875346, 9663676416⟩, 30, [], 30⟩

theorem line1779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7546875346 9663676416 :=
  path (face J) hinv route1779 (by decide +kernel)

/-- n = 6551400 (mod 8388608): B = 7547212882 (mod 9663676416), clock 30, endpoint 907711967 + 1162261467 z. -/
def route1780 : Chain :=
  ⟨⟨7547212882, 9663676416⟩, 30, [], 30⟩

theorem line1780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7547212882 9663676416 :=
  path (face J) hinv route1780 (by decide +kernel)

/-- n = 6551442 (mod 8388608): B = 7547261266 (mod 9663676416), clock 30, endpoint 2723153357 + 3486784401 z. -/
def route1781 : Chain :=
  ⟨⟨7547261266, 9663676416⟩, 30, [], 30⟩

theorem line1781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7547261266 9663676416 :=
  path (face J) hinv route1781 (by decide +kernel)

/-- n = 6551590 (mod 8388608): B = 7547431762 (mod 9663676416), clock 30, endpoint 907738292 + 1162261467 z. -/
def route1782 : Chain :=
  ⟨⟨7547431762, 9663676416⟩, 30, [], 30⟩

theorem line1782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7547431762 9663676416 :=
  path (face J) hinv route1782 (by decide +kernel)

/-- n = 6551743 (mod 8388608): B = 7547608018 (mod 9663676416), clock 30, endpoint 302586497 + 387420489 z. -/
def route1783 : Chain :=
  ⟨⟨7547608018, 9663676416⟩, 30, [], 30⟩

theorem line1783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7547608018 9663676416 :=
  path (face J) hinv route1783 (by decide +kernel)

/-- n = 6552147 (mod 8388608): B = 7548073426 (mod 9663676416), clock 30, endpoint 33622796 + 43046721 z. -/
def route1784 : Chain :=
  ⟨⟨7548073426, 9663676416⟩, 30, [], 30⟩

theorem line1784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7548073426 9663676416 :=
  path (face J) hinv route1784 (by decide +kernel)

/-- n = 6552536 (mod 8388608): B = 7548521554 (mod 9663676416), clock 30, endpoint 302623121 + 387420489 z. -/
def route1785 : Chain :=
  ⟨⟨7548521554, 9663676416⟩, 30, [], 30⟩

theorem line1785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7548521554 9663676416 :=
  path (face J) hinv route1785 (by decide +kernel)

/-- n = 6552568 (mod 8388608): B = 7548558418 (mod 9663676416), clock 30, endpoint 907873796 + 1162261467 z. -/
def route1786 : Chain :=
  ⟨⟨7548558418, 9663676416⟩, 30, [], 30⟩

theorem line1786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7548558418 9663676416 :=
  path (face J) hinv route1786 (by decide +kernel)

/-- n = 6552578 (mod 8388608): B = 7548569938 (mod 9663676416), clock 30, endpoint 907875182 + 1162261467 z. -/
def route1787 : Chain :=
  ⟨⟨7548569938, 9663676416⟩, 30, [], 30⟩

theorem line1787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7548569938 9663676416 :=
  path (face J) hinv route1787 (by decide +kernel)

/-- n = 6552686 (mod 8388608): B = 7548694354 (mod 9663676416), clock 30, endpoint 2723670434 + 3486784401 z. -/
def route1788 : Chain :=
  ⟨⟨7548694354, 9663676416⟩, 30, [], 30⟩

theorem line1788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7548694354 9663676416 :=
  path (face J) hinv route1788 (by decide +kernel)

/-- n = 6553443 (mod 8388608): B = 7549566418 (mod 9663676416), clock 30, endpoint 100888337 + 129140163 z. -/
def route1789 : Chain :=
  ⟨⟨7549566418, 9663676416⟩, 30, [], 30⟩

theorem line1789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7549566418 9663676416 :=
  path (face J) hinv route1789 (by decide +kernel)

/-- n = 6553665 (mod 8388608): B = 7549822162 (mod 9663676416), clock 30, endpoint 908025788 + 1162261467 z. -/
def route1790 : Chain :=
  ⟨⟨7549822162, 9663676416⟩, 30, [], 30⟩

theorem line1790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7549822162 9663676416 :=
  path (face J) hinv route1790 (by decide +kernel)

/-- n = 6554539 (mod 8388608): B = 7550829010 (mod 9663676416), clock 30, endpoint 908146883 + 1162261467 z. -/
def route1791 : Chain :=
  ⟨⟨7550829010, 9663676416⟩, 30, [], 30⟩

theorem line1791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7550829010 9663676416 :=
  path (face J) hinv route1791 (by decide +kernel)

/-- n = 6554611 (mod 8388608): B = 7550911954 (mod 9663676416), clock 30, endpoint 302718953 + 387420489 z. -/
def route1792 : Chain :=
  ⟨⟨7550911954, 9663676416⟩, 30, [], 30⟩

theorem line1792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7550911954 9663676416 :=
  path (face J) hinv route1792 (by decide +kernel)

/-- n = 6554676 (mod 8388608): B = 7550986834 (mod 9663676416), clock 30, endpoint 8173492778 + 10460353203 z. -/
def route1793 : Chain :=
  ⟨⟨7550986834, 9663676416⟩, 30, [], 30⟩

theorem line1793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7550986834 9663676416 :=
  path (face J) hinv route1793 (by decide +kernel)

/-- n = 6554821 (mod 8388608): B = 7551153874 (mod 9663676416), clock 30, endpoint 302728652 + 387420489 z. -/
def route1794 : Chain :=
  ⟨⟨7551153874, 9663676416⟩, 30, [], 30⟩

theorem line1794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7551153874 9663676416 :=
  path (face J) hinv route1794 (by decide +kernel)

/-- n = 6555462 (mod 8388608): B = 7551892306 (mod 9663676416), clock 30, endpoint 2724824306 + 3486784401 z. -/
def route1795 : Chain :=
  ⟨⟨7551892306, 9663676416⟩, 30, [], 30⟩

theorem line1795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7551892306 9663676416 :=
  path (face J) hinv route1795 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow1Depth23N
